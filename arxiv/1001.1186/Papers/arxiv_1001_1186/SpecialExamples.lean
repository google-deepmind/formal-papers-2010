module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoying Wang, Shugong Zhang, Tian Dong, "A
   Bivariate Preprocessing Paradigm for Buchberger-Möller Algorithm", arXiv:1001.1186v1,
   https://arxiv.org/abs/1001.1186. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_1186.SpecialOrders
public import PaperLib.RingTheory.Groebner.BuchbergerMoller.Algorithm
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Classical BM Bridge, SPBM Algorithm, and Lex/Inlex Examples

Formalizes the classical Buchberger--Möller bridge (`\label{BMalg}`), SPBM (`\label{pBMlex}`),
its matrix $B_{\mu\times\mu}$, and concrete examples inside `namespace Papers.«arxiv-1001.1186»`
from Wang, Zhang, and Dong (`arXiv:1001.1186v1`), under standard Lean axioms (`WZD2009.tex` lines
408–440, 671–771).
-/

public section
namespace Papers.arxiv_1001_1186
open MvPolynomial MonomialOrder
open scoped MonomialOrder

private lemma ext_point_fin_two {F : Type*} {p q : Fin 2 → F} :
    p = q ↔ p 0 = q 0 ∧ p 1 = q 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ funext fun k ↦ by fin_cases k <;> assumption⟩

/-! ### 1. Classical Buchberger--Möller Algorithm (`\label{BMalg}`) -/
section ClassicalBM
/-- Classical bivariate Buchberger--Möller initial state `(∅, ∅, [], [], {0})`. -/
def classicalBMState (F : Type*) [CommSemiring F] : BuchbergerMollerState (Fin 2) F :=
  bmClassicalInit (Fin 2) F
/-- Definitional formula for `classicalBMState`. -/
theorem classicalBMState_def (F : Type*) [CommSemiring F] :
    classicalBMState F = bmClassicalInit (Fin 2) F := by unfold classicalBMState; rfl
@[simp] theorem classicalBMState_groebner (F : Type*) [CommSemiring F] :
    (classicalBMState F).groebner = ∅ := by rw [classicalBMState_def, bmClassicalInit_def]
@[simp] theorem classicalBMState_escalier (F : Type*) [CommSemiring F] :
    (classicalBMState F).escalier = ∅ := by rw [classicalBMState_def, bmClassicalInit_def]
@[simp] theorem classicalBMState_pivots (F : Type*) [CommSemiring F] :
    (classicalBMState F).pivots = [] := by rw [classicalBMState_def, bmClassicalInit_def]
@[simp] theorem classicalBMState_newton (F : Type*) [CommSemiring F] :
    (classicalBMState F).newton = [] := by rw [classicalBMState_def, bmClassicalInit_def]
@[simp] theorem classicalBMState_border (F : Type*) [CommSemiring F] :
    (classicalBMState F).border = {0} := by rw [classicalBMState_def, bmClassicalInit_def]

private lemma isReducedGroebnerBasis_reducedGroebnerFinset {F : Type*} [Field F]
    (m : MonomialOrder (Fin 2)) (Ξ : Finset (Fin 2 → F)) :
    m.IsReducedGroebnerBasis (reducedGroebnerFinset m Ξ : Set (MvPolynomial (Fin 2) F))
      (vanishingIdeal F (Ξ : Set (Fin 2 → F))) := by
  classical
  have hc := m.isReducedGroebnerBasis_image_minimalCompl (vanishingIdeal F (Ξ : Set (Fin 2 → F)))
  by_cases hΞ : Ξ.Nonempty
  · have h0 : (0 : Fin 2 →₀ ℕ) ∈ m.standardMonomialsFinset Ξ := by
      rw [MonomialOrder.mem_standardMonomialsFinset,
        m.zero_mem_standardMonomials_vanishingIdeal_iff]; exact Finset.coe_nonempty.2 hΞ
    have hset : (((MonomialOrder.monomialBorder (m.standardMonomialsFinset Ξ)).filter fun β ↦
          Minimal (· ∉ (m.standardMonomialsFinset Ξ : Set _)) β : Finset _) : Set _) =
        {β | Minimal (· ∉ m.standardMonomials (vanishingIdeal F (Ξ : Set (Fin 2 → F)))) β} := by
      ext β; rw [Finset.mem_coe, Finset.mem_filter, MonomialOrder.coe_standardMonomialsFinset]
      exact ⟨And.right, fun h ↦ ⟨MonomialOrder.mem_monomialBorder_of_minimal_notMem h0
        (by simpa [MonomialOrder.coe_standardMonomialsFinset] using h), h⟩⟩
    rwa [reducedGroebnerFinset_of_nonempty m hΞ, Finset.coe_image, hset]
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hΞ
    have hns : ∀ γ, γ ∉ m.standardMonomials (⊤ : Ideal (MvPolynomial (Fin 2) F)) := fun γ hγ ↦
      (MonomialOrder.mem_standardMonomials_iff.1 hγ) 1 Submodule.mem_top one_ne_zero (by simp)
    have hmin : {β | Minimal (· ∉ m.standardMonomials
        (⊤ : Ideal (MvPolynomial (Fin 2) F))) β} = {0} := by
      ext β; exact ⟨fun h ↦ Set.mem_singleton_iff.2 <| le_bot_iff.1 <| h.2 (hns 0) bot_le,
        fun h ↦ by rw [Set.mem_singleton_iff.1 h]; exact ⟨hns 0, fun _ _ _ ↦ bot_le⟩⟩
    rw [show vanishingIdeal F ((∅ : Finset (Fin 2 → F)) : Set (Fin 2 → F)) = ⊤ by
      simp [vanishingIdeal_empty]] at hc ⊢
    rw [hmin, Set.image_singleton, monomial_zero', show m.normalForm ⊤ (C (1 : F)) = 0 from
      (m.normalForm_eq_zero_iff).2 Submodule.mem_top, map_one, sub_zero] at hc
    simpa [reducedGroebnerFinset_empty] using hc

/-- Classical Buchberger--Möller execution on `[]` (`\label{BMalg}`). -/
theorem classicalBM_empty_correct {F : Type*} [Field F] (m : MonomialOrder (Fin 2)) :
    let S_out := m.bmRun ([] : List (Fin 2 → F)) (classicalBMState F)
    S_out.groebner = {1} ∧ S_out.escalier = ∅ ∧ S_out.pivots = [] ∧ S_out.newton = [] ∧
    S_out.border = ∅ ∧ m.IsReducedGroebnerBasis (S_out.groebner : Set (MvPolynomial (Fin 2) F))
      (vanishingIdeal F (∅ : Set (Fin 2 → F))) ∧ S_out.groebner = reducedGroebnerFinset m ∅ ∧
    S_out.escalier = m.standardMonomialsFinset (∅ : Finset (Fin 2 → F)) := by
  classical rw [classicalBMState_def]
  obtain ⟨hG, hE, hP, hN, hB, hr, hRGB, hstd⟩ := m.bmRun_classical_empty (σ := Fin 2) (K := F)
  exact ⟨hr.symm ▸ hG, hr.symm ▸ hE, hr.symm ▸ hP, hr.symm ▸ hN, hr.symm ▸ hB, by simpa [hr, hG]
    using hRGB, by rw [hr, hG, reducedGroebnerFinset_empty], by rw [hr, hE, hstd]⟩

/-- Classical Buchberger--Möller execution on a nonempty enumeration `ξ₁ :: rest` of `Ξ`
(`\label{BMalg}`). -/
theorem classicalBM_nonempty_correct {F : Type*} [Field F] (m : MonomialOrder (Fin 2))
    {Ξ : Finset (Fin 2 → F)} {ξ₁ : Fin 2 → F} {rest : List (Fin 2 → F)}
    (henum : ∀ x, x ∈ ξ₁ :: rest ↔ x ∈ Ξ) :
    let S_out := m.bmRun (ξ₁ :: rest) (classicalBMState F)
    S_out.border = ∅ ∧ m.IsReducedGroebnerBasis (S_out.groebner : Set (MvPolynomial (Fin 2) F))
      (vanishingIdeal F (Ξ : Set (Fin 2 → F))) ∧ S_out.groebner = reducedGroebnerFinset m Ξ ∧
    S_out.escalier = m.standardMonomialsFinset Ξ ∧ [ξ₁] <+: S_out.pivots ∧
    [(1 : MvPolynomial (Fin 2) F)] <+: S_out.newton ∧ S_out.pivots.Nodup ∧
    (∀ x, x ∈ S_out.pivots ↔ x ∈ Ξ) ∧ S_out.pivots.length = Ξ.card ∧
    Submodule.span F {q | q ∈ S_out.newton} = escalierSubmodule m Ξ ∧
    ∃ (hlen : S_out.pivots.length = S_out.newton.length) (hnodup : S_out.pivots.Nodup)
      (hmem : ∀ x, x ∈ S_out.pivots ↔ x ∈ Ξ), IsDegreeReducingNewtonBasis m Ξ
        (fun j : Fin S_out.pivots.length ↦ S_out.newton[j.1]'(hlen ▸ j.2))
        (pivotsEquivOfNodup hnodup hmem) := by
  classical rw [classicalBMState_def]
  obtain ⟨hB, hRGB, hE, hP, hN, hnd, hmem, hl, hs, hD⟩ := m.bmRun_classical_nonempty_correct henum
  exact ⟨hB, hRGB, Finset.coe_inj.1 (hRGB.eq (isReducedGroebnerBasis_reducedGroebnerFinset m Ξ)),
    hE, hP, hN, hnd, hmem, hl, hs, hD⟩
end ClassicalBM

/-! ### 2. SPBM Algorithm (`\label{pBMlex}`) and Matrix $B_{\mu\times\mu}$ -/
section SPBM
private lemma list_eq_of_isPrefix_of_length_eq {α : Type*} {l₁ l₂ : List α}
    (hpref : l₁ <+: l₂) (hlen : l₁.length = l₂.length) : l₂ = l₁ := by
  obtain ⟨t, rfl⟩ := hpref; cases t with | nil => simp | cons _ _ => simp at hlen

variable {F : Type*} [Field F] {Ξ : Finset (Fin 2 → F)}

/-- Preprocessed Buchberger--Möller initial state for `bivarLex` from `H`. -/
noncomputable def spbmLexInit (H : HorizontalIndexing Ξ) : BuchbergerMollerState (Fin 2) F :=
  bmPreprocessedInit (rowLowerSet Ξ) (List.ofFn fun r ↦ (H.pointSeqEquiv r).1)
    (List.ofFn H.newtonSeq)
/-- Definitional formula for `spbmLexInit`. -/
theorem spbmLexInit_def (H : HorizontalIndexing Ξ) : spbmLexInit H = bmPreprocessedInit
    (rowLowerSet Ξ) (List.ofFn fun r ↦ (H.pointSeqEquiv r).1) (List.ofFn H.newtonSeq) := by
  unfold spbmLexInit; rfl
@[simp] theorem spbmLexInit_groebner (H : HorizontalIndexing Ξ) :
    (spbmLexInit H).groebner = ∅ := by rw [spbmLexInit_def, bmPreprocessedInit_def]
@[simp] theorem spbmLexInit_escalier (H : HorizontalIndexing Ξ) :
    (spbmLexInit H).escalier = rowLowerSet Ξ := by rw [spbmLexInit_def, bmPreprocessedInit_def]
@[simp] theorem spbmLexInit_pivots (H : HorizontalIndexing Ξ) : (spbmLexInit H).pivots =
    List.ofFn fun r ↦ (H.pointSeqEquiv r).1 := by rw [spbmLexInit_def, bmPreprocessedInit_def]
@[simp] theorem spbmLexInit_newton (H : HorizontalIndexing Ξ) :
    (spbmLexInit H).newton = List.ofFn H.newtonSeq := by
  rw [spbmLexInit_def, bmPreprocessedInit_def]
@[simp] theorem spbmLexInit_border (H : HorizontalIndexing Ξ) : (spbmLexInit H).border =
    monomialBorder (rowLowerSet Ξ) := by rw [spbmLexInit_def, bmPreprocessedInit_def]

/-- Preprocessed Buchberger--Möller initial state for `bivarInlex` from `V`. -/
noncomputable def spbmInlexInit (V : VerticalIndexing Ξ) : BuchbergerMollerState (Fin 2) F :=
  bmPreprocessedInit (colLowerSet Ξ) (List.ofFn fun r ↦ (V.pointSeqEquiv r).1)
    (List.ofFn V.newtonSeq)
/-- Definitional formula for `spbmInlexInit`. -/
theorem spbmInlexInit_def (V : VerticalIndexing Ξ) : spbmInlexInit V = bmPreprocessedInit
    (colLowerSet Ξ) (List.ofFn fun r ↦ (V.pointSeqEquiv r).1) (List.ofFn V.newtonSeq) := by
  unfold spbmInlexInit; rfl
@[simp] theorem spbmInlexInit_groebner (V : VerticalIndexing Ξ) :
    (spbmInlexInit V).groebner = ∅ := by rw [spbmInlexInit_def, bmPreprocessedInit_def]
@[simp] theorem spbmInlexInit_escalier (V : VerticalIndexing Ξ) :
    (spbmInlexInit V).escalier = colLowerSet Ξ := by rw [spbmInlexInit_def, bmPreprocessedInit_def]
@[simp] theorem spbmInlexInit_pivots (V : VerticalIndexing Ξ) : (spbmInlexInit V).pivots =
    List.ofFn fun r ↦ (V.pointSeqEquiv r).1 := by
  rw [spbmInlexInit_def, bmPreprocessedInit_def]
@[simp] theorem spbmInlexInit_newton (V : VerticalIndexing Ξ) : (spbmInlexInit V).newton =
    List.ofFn V.newtonSeq := by rw [spbmInlexInit_def, bmPreprocessedInit_def]
@[simp] theorem spbmInlexInit_border (V : VerticalIndexing Ξ) : (spbmInlexInit V).border =
    monomialBorder (colLowerSet Ξ) := by rw [spbmInlexInit_def, bmPreprocessedInit_def]

/-- Evaluation matrix $B_{\mu\times\mu}$ with $(i, j)$ entry $\phi_i^x(u_j^x)$
(`\label{pBMlex}`). -/
noncomputable def spbmRowMatrix (H : HorizontalIndexing Ξ) : Matrix (Fin Ξ.card) (Fin Ξ.card) F :=
  Matrix.of fun i j ↦ aeval (H.pointSeqEquiv j).1 (H.newtonSeq i)
/-- Definitional formula for `spbmRowMatrix`. -/
theorem spbmRowMatrix_def (H : HorizontalIndexing Ξ) : spbmRowMatrix H = Matrix.of fun i j ↦
    aeval (H.pointSeqEquiv j).1 (H.newtonSeq i) := by unfold spbmRowMatrix; rfl
@[simp] theorem spbmRowMatrix_apply (H : HorizontalIndexing Ξ) (i j : Fin Ξ.card) :
    spbmRowMatrix H i j = aeval (H.pointSeqEquiv j).1 (H.newtonSeq i) := by
  rw [spbmRowMatrix_def, Matrix.of_apply]
/-- `spbmRowMatrix H` is upper triangular. -/
theorem spbmRowMatrix_isUpperTriangular (H : HorizontalIndexing Ξ) :
    (spbmRowMatrix H).IsUpperTriangular := fun _ _ hji ↦ by
  rw [spbmRowMatrix_apply]; exact H.isNewtonBasis_rowLowerSet.aeval_of_lt hji
/-- Diagonal entries of `spbmRowMatrix H` equal `1`. -/
theorem spbmRowMatrix_diag (H : HorizontalIndexing Ξ) (i : Fin Ξ.card) :
    spbmRowMatrix H i i = 1 := by
  rw [spbmRowMatrix_apply]; exact H.isNewtonBasis_rowLowerSet.aeval_self i
/-- Determinant of the upper unitriangular matrix `spbmRowMatrix H` equals `1`. -/
theorem det_spbmRowMatrix (H : HorizontalIndexing Ξ) : (spbmRowMatrix H).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (spbmRowMatrix_isUpperTriangular H)]
  exact Finset.prod_eq_one fun i _ ↦ spbmRowMatrix_diag H i

/-- Evaluation matrix $B_{\mu\times\mu}$ with $(i, j)$ entry $\phi_i^y(u_j^y)$
(`\label{pBMlex}`). -/
noncomputable def spbmColMatrix (V : VerticalIndexing Ξ) : Matrix (Fin Ξ.card) (Fin Ξ.card) F :=
  Matrix.of fun i j ↦ aeval (V.pointSeqEquiv j).1 (V.newtonSeq i)
/-- Definitional formula for `spbmColMatrix`. -/
theorem spbmColMatrix_def (V : VerticalIndexing Ξ) : spbmColMatrix V = Matrix.of fun i j ↦
    aeval (V.pointSeqEquiv j).1 (V.newtonSeq i) := by unfold spbmColMatrix; rfl
@[simp] theorem spbmColMatrix_apply (V : VerticalIndexing Ξ) (i j : Fin Ξ.card) :
    spbmColMatrix V i j = aeval (V.pointSeqEquiv j).1 (V.newtonSeq i) := by
  rw [spbmColMatrix_def, Matrix.of_apply]
/-- `spbmColMatrix V` is upper triangular. -/
theorem spbmColMatrix_isUpperTriangular (V : VerticalIndexing Ξ) :
    (spbmColMatrix V).IsUpperTriangular := fun _ _ hji ↦ by
  rw [spbmColMatrix_apply]; exact V.isNewtonBasis_colLowerSet.aeval_of_lt hji
/-- Diagonal entries of `spbmColMatrix V` equal `1`. -/
theorem spbmColMatrix_diag (V : VerticalIndexing Ξ) (i : Fin Ξ.card) :
    spbmColMatrix V i i = 1 := by
  rw [spbmColMatrix_apply]; exact V.isNewtonBasis_colLowerSet.aeval_self i
/-- Determinant of the upper unitriangular matrix `spbmColMatrix V` equals `1`. -/
theorem det_spbmColMatrix (V : VerticalIndexing Ξ) : (spbmColMatrix V).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (spbmColMatrix_isUpperTriangular V)]
  exact Finset.prod_eq_one fun i _ ↦ spbmColMatrix_diag V i

private lemma spbmRun_correct_aux (m : MonomialOrder (Fin 2)) (hΞ : Ξ.Nonempty)
    {N₀ : Finset (Fin 2 →₀ ℕ)} {q : Fin Ξ.card → MvPolynomial (Fin 2) F} {ξ : Fin Ξ.card ≃ Ξ}
    {enumΞ : List (Fin 2 → F)} (henum : ∀ x, x ∈ enumΞ ↔ x ∈ Ξ)
    (hDR : IsDegreeReducingSpace m Ξ (bivarMonomialSubmodule F N₀))
    (hN₀_eq : N₀ = m.standardMonomialsFinset Ξ)
    (hNB : IsNewtonBasis Ξ (bivarMonomialSubmodule F N₀) q ξ)
    (hNB_esc : IsNewtonBasis Ξ (escalierSubmodule m Ξ) q ξ) :
    let S_out := m.bmRun enumΞ (bmPreprocessedInit N₀ (List.ofFn fun r ↦ (ξ r).1) (List.ofFn q))
    S_out.border = ∅ ∧ m.IsReducedGroebnerBasis (S_out.groebner : Set (MvPolynomial (Fin 2) F))
      (vanishingIdeal F (Ξ : Set (Fin 2 → F))) ∧ S_out.groebner = reducedGroebnerFinset m Ξ ∧
    S_out.escalier = N₀ ∧ S_out.escalier = m.standardMonomialsFinset Ξ ∧
    S_out.pivots = List.ofFn (fun r ↦ (ξ r).1) ∧ S_out.newton = List.ofFn q ∧
    IsNewtonBasis Ξ (escalierSubmodule m Ξ) q ξ := by
  classical
  let p₀ : List (Fin 2 → F) := List.ofFn fun r ↦ (ξ r).1; let Q₀ := List.ofFn q
  obtain ⟨hB, hRGB, -, hE, hP, hN, -, -, hlp, -, ⟨hlpn, -⟩⟩ := m.bmRun_preprocessed_correct
    henum Finset.Subset.rfl hΞ (pivots₀ := p₀) (Q₀ := Q₀) (N₀ := N₀)
    (fun x ↦ by simp only [p₀, List.mem_ofFn]; exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (ξ r).2, fun hx ↦
      ⟨ξ.symm ⟨x, hx⟩, by simp⟩⟩) (by rw [← bivarMonomialSubmodule_def]; exact hDR)
    (by simp [p₀, Q₀]) (fun j ↦ by
      rw [← bivarMonomialSubmodule_def]
      simpa [Q₀] using hNB.mem_submodule ⟨j.1, by simpa [Q₀] using j.2⟩) (fun i j hij ↦ by
      have hij' : (⟨i.1, by simpa [p₀] using i.2⟩ : Fin Ξ.card) ≤
        ⟨j.1, by simpa [p₀] using j.2⟩ := hij
      simpa [p₀, Q₀, Fin.ext_iff] using hNB.aeval_le hij')
  have hP_eq := list_eq_of_isPrefix_of_length_eq hP (by simp [p₀, hlp])
  have hN_eq := list_eq_of_isPrefix_of_length_eq hN (by simp [Q₀, ← hlpn, hlp])
  exact ⟨hB, hRGB, Finset.coe_inj.1 <| (m.eq_image_minimalCompl_of_isReducedGroebnerBasis
    hRGB).trans (m.eq_image_minimalCompl_of_isReducedGroebnerBasis
      (isReducedGroebnerBasis_reducedGroebnerFinset m Ξ)).symm, hE.trans hN₀_eq.symm, hE,
    hP_eq, hN_eq, hNB_esc⟩

/-- **Lexicographic SPBM `bmRun` correctness (`\label{pBMlex}`).** -/
theorem spbmLexRun_correct (hΞ : Ξ.Nonempty) (H : HorizontalIndexing Ξ) {enumΞ : List (Fin 2 → F)}
    (henum : ∀ x, x ∈ enumΞ ↔ x ∈ Ξ) :
    let S_out := bivarLex.bmRun enumΞ (spbmLexInit H)
    S_out.border = ∅ ∧ bivarLex.IsReducedGroebnerBasis
      (S_out.groebner : Set (MvPolynomial (Fin 2) F)) (vanishingIdeal F (Ξ : Set (Fin 2 → F))) ∧
    S_out.groebner = reducedGroebnerFinset bivarLex Ξ ∧ S_out.escalier = rowLowerSet Ξ ∧
    S_out.escalier = bivarLex.standardMonomialsFinset Ξ ∧ S_out.pivots =
      List.ofFn (fun r ↦ (H.pointSeqEquiv r).1) ∧ S_out.newton = List.ofFn H.newtonSeq ∧
    IsNewtonBasis Ξ (escalierSubmodule bivarLex Ξ) H.newtonSeq H.pointSeqEquiv := by
  dsimp only; rw [spbmLexInit_def]
  exact spbmRun_correct_aux bivarLex hΞ henum (isDegreeReducingSpace_bivarLex_rowLowerSet Ξ)
    (rowLowerSet_eq_standardMonomialsFinset_bivarLex Ξ) H.isNewtonBasis_rowLowerSet
    H.isNewtonBasis_escalierSubmodule_bivarLex

/-- **Inverse-lexicographic SPBM `bmRun` correctness (`\label{pBMlex}`).** -/
theorem spbmInlexRun_correct (hΞ : Ξ.Nonempty) (V : VerticalIndexing Ξ) {enumΞ : List (Fin 2 → F)}
    (henum : ∀ x, x ∈ enumΞ ↔ x ∈ Ξ) :
    let S_out := bivarInlex.bmRun enumΞ (spbmInlexInit V)
    S_out.border = ∅ ∧ bivarInlex.IsReducedGroebnerBasis
      (S_out.groebner : Set (MvPolynomial (Fin 2) F)) (vanishingIdeal F (Ξ : Set (Fin 2 → F))) ∧
    S_out.groebner = reducedGroebnerFinset bivarInlex Ξ ∧ S_out.escalier = colLowerSet Ξ ∧
    S_out.escalier = bivarInlex.standardMonomialsFinset Ξ ∧ S_out.pivots =
      List.ofFn (fun r ↦ (V.pointSeqEquiv r).1) ∧ S_out.newton = List.ofFn V.newtonSeq ∧
    IsNewtonBasis Ξ (escalierSubmodule bivarInlex Ξ) V.newtonSeq V.pointSeqEquiv := by
  dsimp only; rw [spbmInlexInit_def]
  exact spbmRun_correct_aux bivarInlex hΞ henum (isDegreeReducingSpace_bivarInlex_colLowerSet Ξ)
    (colLowerSet_eq_standardMonomialsFinset_bivarInlex Ξ) V.isNewtonBasis_colLowerSet
    V.isNewtonBasis_escalierSubmodule_bivarInlex

private lemma degree_monomial_sub_normalForm (m : MonomialOrder (Fin 2)) {β : Fin 2 →₀ ℕ}
    (hβ : β ∉ m.standardMonomials (vanishingIdeal F (Ξ : Set (Fin 2 → F)))) :
    m.degree (monomial β (1 : F) - m.normalForm (vanishingIdeal F (Ξ : Set (Fin 2 → F)))
      (monomial β (1 : F))) = β := by
  classical
  set nf := m.normalForm (vanishingIdeal F (Ξ : Set (Fin 2 → F))) (monomial β (1 : F))
  have hnf : nf.coeff β = 0 := by_contra fun hne ↦ hβ <| (mem_restrictSupport_iff F).1
    (MonomialOrder.normalForm_mem_restrictSupport _ _ _) (mem_support_iff.2 hne)
  refine m.toSyn.injective (le_antisymm (m.degree_le_iff.2 fun γ hγ ↦ ?_)
    (m.le_degree (mem_support_iff.2 (by simp [hnf]))))
  rcases Finset.mem_union.1 (support_sub _ _ _ hγ) with h1 | h2
  · rw [Finset.mem_singleton.1 (support_monomial_subset h1)]
  · have hle := m.withBotDegree_normalForm_le (vanishingIdeal F (Ξ : Set (Fin 2 → F)))
      (monomial β (1 : F))
    rw [(m.withBotDegree_eq_coe_degree_iff nf).2 (fun h0 ↦ by simp [nf, h0] at h2),
      show m.withBotDegree (monomial β (1 : F)) = (β : WithBot _) from by simp
      [m.withBotDegree_monomial], MonomialOrder.toWithBotSyn_apply_coe,
      MonomialOrder.toWithBotSyn_apply_coe, WithBot.coe_le_coe] at hle
    exact (m.le_degree h2).trans hle

private lemma spbm_border_degree_mem {m : MonomialOrder (Fin 2)} {L : Finset (Fin 2 →₀ ℕ)}
    (hL : L = m.standardMonomialsFinset Ξ) (hΞ : Ξ.Nonempty) {g : MvPolynomial (Fin 2) F}
    (hg : g ∈ reducedGroebnerFinset m Ξ) : m.degree g ∈ MonomialOrder.monomialBorder L := by
  classical
  rw [reducedGroebnerFinset_of_nonempty m hΞ, Finset.mem_image] at hg
  rcases hg with ⟨β, hβ, rfl⟩; rw [Finset.mem_filter] at hβ
  rw [degree_monomial_sub_normalForm (Ξ := Ξ) m (by
    simpa [MonomialOrder.coe_standardMonomialsFinset] using hβ.2.prop), hL]; exact hβ.1

/-- **Lexicographic SPBM specification (`\label{pBMlex}`).** -/
theorem HorizontalIndexing.spbm_bivarLex_spec (H : HorizontalIndexing Ξ) :
    rowLowerSet Ξ = bivarLex.standardMonomialsFinset Ξ ∧ bivarLex.IsReducedGroebnerBasis
      (reducedGroebnerFinset bivarLex Ξ : Set (MvPolynomial (Fin 2) F))
      (vanishingIdeal F (Ξ : Set (Fin 2 → F))) ∧
    IsNewtonBasis Ξ (escalierSubmodule bivarLex Ξ) H.newtonSeq H.pointSeqEquiv ∧
    (Ξ.Nonempty → ∀ g ∈ reducedGroebnerFinset bivarLex Ξ,
      bivarLex.degree g ∈ MonomialOrder.monomialBorder (rowLowerSet Ξ)) :=
  ⟨rowLowerSet_eq_standardMonomialsFinset_bivarLex Ξ,
    isReducedGroebnerBasis_reducedGroebnerFinset bivarLex Ξ,
    H.isNewtonBasis_escalierSubmodule_bivarLex, fun hΞ _ hg ↦
      spbm_border_degree_mem (rowLowerSet_eq_standardMonomialsFinset_bivarLex Ξ) hΞ hg⟩

/-- **Inverse-lexicographic SPBM specification (`\label{pBMlex}`).** -/
theorem VerticalIndexing.spbm_bivarInlex_spec (V : VerticalIndexing Ξ) :
    colLowerSet Ξ = bivarInlex.standardMonomialsFinset Ξ ∧ bivarInlex.IsReducedGroebnerBasis
      (reducedGroebnerFinset bivarInlex Ξ : Set (MvPolynomial (Fin 2) F))
      (vanishingIdeal F (Ξ : Set (Fin 2 → F))) ∧
    IsNewtonBasis Ξ (escalierSubmodule bivarInlex Ξ) V.newtonSeq V.pointSeqEquiv ∧
    (Ξ.Nonempty → ∀ g ∈ reducedGroebnerFinset bivarInlex Ξ,
      bivarInlex.degree g ∈ MonomialOrder.monomialBorder (colLowerSet Ξ)) :=
  ⟨colLowerSet_eq_standardMonomialsFinset_bivarInlex Ξ,
    isReducedGroebnerBasis_reducedGroebnerFinset bivarInlex Ξ,
    V.isNewtonBasis_escalierSubmodule_bivarInlex, fun hΞ _ hg ↦
      spbm_border_degree_mem (colLowerSet_eq_standardMonomialsFinset_bivarInlex Ξ) hΞ hg⟩
end SPBM

/-! ### 3. Examples 1 & 2 (`\label{eg21}`, `\label{eg11}`) and Finite-Field Witness -/
section Examples
private lemma bivarInlex_lt_bivarExp {i₁ j₁ i₂ j₂ : ℕ} (h : j₁ < j₂ ∨ j₁ = j₂ ∧ i₁ < i₂) :
    bivarExp i₁ j₁ ≺[bivarInlex] bivarExp i₂ j₂ := by simpa [bivarInlex_lt_iff] using h
private lemma bivarLex_lt_bivarExp {i₁ j₁ i₂ j₂ : ℕ} (h : i₁ < i₂ ∨ i₁ = i₂ ∧ j₁ < j₂) :
    bivarExp i₁ j₁ ≺[bivarLex] bivarExp i₂ j₂ := by simpa [bivarLex_lt_iff] using h
private lemma forall_support_add {P : (Fin 2 →₀ ℕ) → Prop} {p q : MvPolynomial (Fin 2) ℚ}
    (hp : ∀ γ ∈ p.support, P γ) (hq : ∀ γ ∈ q.support, P γ) : ∀ γ ∈ (p + q).support, P γ :=
  fun γ hγ ↦ (Finset.mem_union.1 (support_add hγ)).elim (hp γ) (hq γ)
private lemma forall_support_sub {P : (Fin 2 →₀ ℕ) → Prop} {p q : MvPolynomial (Fin 2) ℚ}
    (hp : ∀ γ ∈ p.support, P γ) (hq : ∀ γ ∈ q.support, P γ) : ∀ γ ∈ (p - q).support, P γ :=
  fun γ hγ ↦ (Finset.mem_union.1 (support_sub _ _ _ hγ)).elim (hp γ) (hq γ)
private lemma forall_support_monomial {P : (Fin 2 →₀ ℕ) → Prop} (α : Fin 2 →₀ ℕ) (c : ℚ)
    (h : P α) : ∀ γ ∈ (monomial α c).support, P γ := fun _ hγ ↦
  Finset.mem_singleton.1 (support_monomial_subset hγ) ▸ h
private lemma C_mul_C {a b c : ℚ} (h : a * b = c) :
    (C a * C b : MvPolynomial (Fin 2) ℚ) = C c := by rw [← C_mul, h]
private lemma C_add_C_mul {a b c d : ℚ} (h : a + b * c = d) :
    (C a + C b * C c : MvPolynomial (Fin 2) ℚ) = C d := by rw [← C_mul, ← map_add, h]
private lemma C_mul_add_C_mul {a b c d : ℚ} (h : a * b + a * c = d) :
    (C a * C b + C a * C c : MvPolynomial (Fin 2) ℚ) = C d := by rw [← C_mul, ← C_mul, ← map_add, h]
private lemma C_mul_C_mul_C {a b c d : ℚ} (h : a * b * c = d) :
    (C a * C b * C c : MvPolynomial (Fin 2) ℚ) = C d := by rw [← C_mul, ← C_mul, h]

private lemma isReducedGroebnerBasis_four_of_monomial_sub {m : MonomialOrder (Fin 2)}
    {Ξ : Finset (Fin 2 → ℚ)} {S : Finset (Fin 2 →₀ ℕ)} {α : Fin 4 → Fin 2 →₀ ℕ}
    {g tail : Fin 4 → MvPolynomial (Fin 2) ℚ} (hS : m.standardMonomialsFinset Ξ = S)
    (hg_eq : ∀ i, g i = monomial (α i) 1 - tail i) (hg_van : ∀ i, ∀ p ∈ Ξ, aeval p (g i) = 0)
    (htail : ∀ i, ∀ γ ∈ (tail i).support, γ ∈ S ∧ γ ≺[m] α i)
    (hcover : ∀ β ∉ S, ∃ i, α i ≤ β) (hanti : ∀ i j, i ≠ j → ¬ α j ≤ α i) :
    m.IsReducedGroebnerBasis ((Finset.univ.image g : Finset _) : Set _)
      (vanishingIdeal ℚ (Ξ : Set (Fin 2 → ℚ))) := by
  classical
  have hg_c : ∀ i, (g i).coeff (α i) = 1 := fun i ↦ by
    have h1 : (monomial (α i) (1 : ℚ)).coeff (α i) = 1 := by simp
    rw [hg_eq i, coeff_sub, h1, notMem_support_iff.1 (fun h ↦ lt_irrefl _ (htail i _ h).2),
      sub_zero]
  have hg_ne : ∀ i, g i ≠ 0 := fun i h0 ↦ (one_ne_zero : (1 : ℚ) ≠ 0)
    (by simpa [h0] using (hg_c i).symm)
  have hg_deg : ∀ i, m.degree (g i) = α i := fun i ↦ m.toSyn.injective <| le_antisymm
    (m.degree_le_iff.2 fun γ hγ ↦ by
      rw [hg_eq i] at hγ; rcases Finset.mem_union.1 (support_sub _ _ _ hγ) with h1 | h2
      · rw [Finset.mem_singleton.1 (support_monomial_subset h1)]
      · exact (htail i γ h2).2.le)
    (m.le_degree (mem_support_iff.2 (by rw [hg_c i]; exact one_ne_zero)))
  have hg_mon : ∀ i, m.Monic (g i) := fun i ↦ by
    rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, hg_deg i, hg_c i]
  have hg_v : ∀ i, g i ∈ vanishingIdeal ℚ (Ξ : Set (Fin 2 → ℚ)) :=
    fun i ↦ mem_vanishingIdeal_iff.2 (hg_van i)
  have him : ∀ p ∈ ((Finset.univ.image g : Finset _) : Set _), ∃ i, g i = p :=
    fun _ hp ↦ let ⟨i, _, hi⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp); ⟨i, hi⟩
  refine ⟨(m.isGroebnerBasis_iff_forall_exists_degree_le_degree ?_).2 ⟨?_, fun p hp hp0 ↦ ?_⟩,
    fun _ hg ↦ let ⟨i, hi⟩ := him _ hg; hi ▸ hg_ne i,
    fun _ hg ↦ let ⟨i, hi⟩ := him _ hg; hi ▸ hg_mon i, ?_⟩
  · exact fun _ hg _ ↦ let ⟨i, hi⟩ := him _ hg; hi ▸ (hg_mon i).leadingCoeff_eq_one ▸ isUnit_one
  · exact fun _ hg ↦ let ⟨i, hi⟩ := him _ hg; hi ▸ hg_v i
  · by_contra hnot; push Not at hnot
    have hdeg : m.degree p ∈ S := by_contra fun hnotS ↦ let ⟨i, hi⟩ := hcover (m.degree p) hnotS
      hnot (g i) (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))) (hg_ne i)
        (by rwa [hg_deg i])
    rw [← hS, MonomialOrder.mem_standardMonomialsFinset,
      MonomialOrder.mem_standardMonomials_iff] at hdeg; exact hdeg p hp hp0 le_rfl
  · rintro _ hg c hc _ hh hne hle; obtain ⟨i, rfl⟩ := him _ hg; obtain ⟨j, rfl⟩ := him _ hh
    rw [hg_deg j] at hle; rw [hg_eq i] at hc
    rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc1 | hc2
    · exact hanti i j (fun h ↦ hne (h.symm ▸ rfl))
        (Finset.mem_singleton.1 (support_monomial_subset hc1) ▸ hle)
    · have hαj : α j ∈ S := by
        rw [← hS, MonomialOrder.mem_standardMonomialsFinset]
        exact (m.isLowerSet_standardMonomials _) hle
          (MonomialOrder.mem_standardMonomialsFinset.1 (hS ▸ (htail i c hc2).1))
      rw [← hS, MonomialOrder.mem_standardMonomialsFinset,
        MonomialOrder.mem_standardMonomials_iff] at hαj
      exact hαj (g j) (hg_v j) (hg_ne j) (hg_deg j).le

private lemma bivarExp_le_eta_iff {α : Fin 2 →₀ ℕ} {i j : ℕ} :
    bivarExp i j ≤ α ↔ i ≤ α 0 ∧ j ≤ α 1 := by
  have h := bivarExp_le_bivarExp (i₁ := i) (j₁ := j) (i₂ := α 0) (j₂ := α 1)
  rwa [bivarExp_eta] at h
private lemma not_lt_of_not_exists_le {α : Fin 2 →₀ ℕ} {k : ℕ} (h : ¬ bivarExp k 0 ≤ α) :
    α 0 < k := by rw [bivarExp_le_eta_iff] at h; omega
private lemma not_lt_of_not_exists_le' {α : Fin 2 →₀ ℕ} {k : ℕ} (h : ¬ bivarExp 0 k ≤ α) :
    α 1 < k := by rw [bivarExp_le_eta_iff] at h; omega
private lemma strictMono_equiv_apply_eq {n : ℕ} {S : Finset (Fin 2 →₀ ℕ)} (e : Fin n ≃ S)
    (hstrict : StrictMono fun k ↦ bivarLex.toSyn (e k).1) (k : Fin n) (α : Fin 2 →₀ ℕ)
    (hα : α ∈ S) (hprev : ∀ i : Fin n, i < k → (e i).1 ≠ α)
    (hbelow : ∀ β ∈ S, β ≺[bivarLex] α → ∃ i : Fin n, i < k ∧ (e i).1 = β) : (e k).1 = α := by
  let j := e.symm ⟨α, hα⟩; have hj : (e j).1 = α := congrArg Subtype.val (e.apply_symm_apply _)
  suffices hkj : k = j by subst hkj; exact hj
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · obtain ⟨i, hik, hi_eq⟩ := hbelow (e k).1 (e k).2 (hj ▸ hstrict hlt)
    exact absurd (e.injective (Subtype.ext hi_eq.symm)) (ne_of_gt hik)
  · rfl
  · exact absurd hj (hprev j hgt)
private lemma lower_fin4_mem_iff {n : ℕ} (hn : n = 4) (f : Fin n → ℕ) (g : Fin 4 → ℕ)
    (hfg : ∀ (i : ℕ) (hi : i < n), f ⟨i, hi⟩ = g ⟨i, hn ▸ hi⟩) (a b : ℕ) :
    (∃ hi : a < n, b < f ⟨a, hi⟩) ↔
      (a = 0 ∧ b < g 0) ∨ (a = 1 ∧ b < g 1) ∨ (a = 2 ∧ b < g 2) ∨ (a = 3 ∧ b < g 3) := by
  refine ⟨fun ⟨hi, hb⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hi4 : a < 4 := hn ▸ hi; rw [hfg a hi] at hb; interval_cases ha : a <;> simp_all
  · rcases h with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;>
      exact ⟨by omega, by rwa [hfg _ (by omega)]⟩

/-- 9-point set `Ξ ⊂ ℚ²` of Example 1 (`\label{eg21}`). -/
noncomputable def example1Points : Finset (Fin 2 → ℚ) := by
  classical exact {![0, 1], ![0, 3], ![1, 0], ![1, 2], ![1, 3], ![1, 4], ![2, 1], ![2, 2], ![3, 1]}
/-- Definitional formula for `example1Points`. -/
theorem example1Points_def : example1Points = by classical exact
    {![0, 1], ![0, 3], ![1, 0], ![1, 2], ![1, 3], ![1, 4], ![2, 1], ![2, 2], ![3, 1]} := by
  unfold example1Points; rfl
@[simp] theorem mem_example1Points {p : Fin 2 → ℚ} : p ∈ example1Points ↔
    p = ![0, 1] ∨ p = ![0, 3] ∨ p = ![1, 0] ∨ p = ![1, 2] ∨ p = ![1, 3] ∨ p = ![1, 4] ∨
      p = ![2, 1] ∨ p = ![2, 2] ∨ p = ![3, 1] := by classical simp [example1Points_def]
private lemma colSlice_example1 (k : Fin 4) :
    colSlice example1Points ([1, 0, 2, 3] : List ℚ)[k.1] =
      (![{0, 2, 3, 4}, {1, 3}, {1, 2}, {1}] : Fin 4 → Finset ℚ) k := by
  classical ext y; fin_cases k <;>
    (dsimp; simp only [mem_colSlice, mem_example1Points, Finset.mem_insert, Finset.mem_singleton])
  all_goals exact ⟨fun h ↦ by
    rcases h with h | h | h | h | h | h | h | h | h <;>
      have := ext_point_fin_two.1 h <;> simp_all,
    fun h ↦ by simp_all⟩
private lemma card_colSlice_example1 (k : Fin 4) :
    (colSlice example1Points ([1, 0, 2, 3] : List ℚ)[k.1]).card =
      (![4, 2, 2, 1] : Fin 4 → ℕ) k := by
  classical rw [colSlice_example1 k]; fin_cases k <;> simp [Finset.card_insert_of_notMem,
    show (1 : ℚ) ≠ 3 by norm_num, show (1 : ℚ) ≠ 2 by norm_num]

/-- Concrete `VerticalIndexing` `[1, 0, 2, 3]` for `example1Points` (`\label{eg21}`). -/
noncomputable def example1VerticalIndexing : VerticalIndexing example1Points where
  cols := [1, 0, 2, 3]; cols_nodup := by decide
  mem_cols_iff x := by
    classical simp only [List.mem_cons, List.not_mem_nil, or_false, mem_xCoords, mem_example1Points]
    refine ⟨?_, fun ⟨p, hp, hx⟩ ↦ ?_⟩
    · rintro (rfl | rfl | rfl | rfl); exacts [⟨![1, 0], by simp, rfl⟩,
        ⟨![0, 1], by simp, rfl⟩, ⟨![2, 1], by simp, rfl⟩, ⟨![3, 1], by simp, rfl⟩]
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [← hx]
  antitone_card i j hij := by
    change (colSlice example1Points ([1, 0, 2, 3] : List ℚ)[j.1]).card ≤
      (colSlice example1Points ([1, 0, 2, 3] : List ℚ)[i.1]).card
    rw [card_colSlice_example1 j, card_colSlice_example1 i]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  colPoints := ![[0, 2, 3, 4], [1, 3], [1, 2], [1]]; colPoints_nodup i := by fin_cases i <;> decide
  mem_colPoints_iff i y := by rw [colSlice_example1 i]; fin_cases i <;> simp
@[simp] theorem example1VerticalIndexing_cols :
    example1VerticalIndexing.cols = [1, 0, 2, 3] := by unfold example1VerticalIndexing; rfl
theorem example1VerticalIndexing_colPoints (i : Fin 4) :
    example1VerticalIndexing.colPoints ⟨i.1, by rw [example1VerticalIndexing_cols]; exact i.2⟩ =
      (![[0, 2, 3, 4], [1, 3], [1, 2], [1]] : Fin 4 → List ℚ) i := by
  unfold example1VerticalIndexing; fin_cases i <;> rfl
@[simp] theorem example1VerticalIndexing_point (i j : ℕ) :
    example1VerticalIndexing.point i j = if hi : i < 4 then
      if hj : j < ((![[0, 2, 3, 4], [1, 3], [1, 2], [1]] : Fin 4 → List ℚ) ⟨i, hi⟩).length
      then ![([1, 0, 2, 3] : List ℚ)[i],
        ((![[0, 2, 3, 4], [1, 3], [1, 2], [1]] : Fin 4 → List ℚ) ⟨i, hi⟩)[j]] else 0 else 0 := by
  rw [VerticalIndexing.point_def]; unfold example1VerticalIndexing; rfl

/-- The vertical lower set $S_y(\Xi)$ of Example 1 (`\label{eg21}`). -/
theorem colLowerSet_example1Points :
    colLowerSet example1Points = ({bivarExp 0 0, bivarExp 0 1, bivarExp 0 2, bivarExp 0 3,
      bivarExp 1 0, bivarExp 1 1, bivarExp 2 0, bivarExp 2 1, bivarExp 3 0} :
        Finset (Fin 2 →₀ ℕ)) := by
  classical ext α; rw [example1VerticalIndexing.mem_colLowerSet_iff, lower_fin4_mem_iff
    (by unfold example1VerticalIndexing; rfl) (fun i ↦ (example1VerticalIndexing.slice i).card)
    ![4, 2, 2, 1] fun i hi ↦ by
      simpa [VerticalIndexing.slice_def, example1VerticalIndexing] using
        card_colSlice_example1 ⟨i, by simpa [example1VerticalIndexing_cols] using hi⟩]
  simp only [Finset.mem_insert, Finset.mem_singleton, ext_fin_two, bivarExp_zero, bivarExp_one]
  dsimp; omega
@[simp] theorem card_example1Points : example1Points.card = 9 := by
  rw [← card_colLowerSet, colLowerSet_example1Points]
  simp [-bivarExp_zero_zero, Finset.card_insert_of_notMem]

/-- Border set $L = \{y^4, xy^2, xy^3, x^2y^2, x^3y, x^4\}$ (`\label{eg21}`). -/
theorem monomialBorder_example1 :
    MonomialOrder.monomialBorder (colLowerSet example1Points) = ({bivarExp 0 4, bivarExp 1 2,
      bivarExp 1 3, bivarExp 2 2, bivarExp 3 1, bivarExp 4 0} : Finset (Fin 2 →₀ ℕ)) := by
  classical rw [colLowerSet_example1Points]; ext α; rw [MonomialOrder.mem_monomialBorder_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, ext_fin_two, bivarExp_zero, bivarExp_one]
  refine ⟨fun ⟨_, ⟨β, hβ, i, ⟨_, _⟩⟩⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hβ with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
      ⟨_, _⟩ <;> fin_cases i <;> simp_all
  · rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp only [h0, h1]
    exacts [⟨by norm_num, bivarExp 0 3, by simp, 1, by simp⟩, ⟨by norm_num, bivarExp 1 1, by simp,
      1, by simp⟩, ⟨by norm_num, bivarExp 0 3, by simp, 0, by simp⟩, ⟨by norm_num, bivarExp 2 1,
      by simp, 1, by simp⟩, ⟨by norm_num, bivarExp 2 1, by simp, 0, by simp⟩,
      ⟨by norm_num, bivarExp 3 0, by simp, 0, by simp⟩]

/-- Explicit Newton basis formulas for Example 1 (`\label{eg21}`). -/
theorem example1_newtonPoly_values : example1VerticalIndexing.newtonPoly 0 0 = 1 ∧
    example1VerticalIndexing.newtonPoly 0 1 = C (1 / 2) * X 1 ∧
    example1VerticalIndexing.newtonPoly 0 2 = C (1 / 3) * X 1 ^ 2 - C (2 / 3) * X 1 ∧
    example1VerticalIndexing.newtonPoly 0 3 =
      C (1 / 8) * X 1 ^ 3 - C (5 / 8) * X 1 ^ 2 + C (3 / 4) * X 1 ∧
    example1VerticalIndexing.newtonPoly 1 0 = -X 0 + 1 ∧ example1VerticalIndexing.newtonPoly 1 1 =
      C (-1 / 2) * X 0 * X 1 + C (1 / 2) * X 1 + C (1 / 2) * X 0 - C (1 / 2) ∧
    example1VerticalIndexing.newtonPoly 2 0 = C (1 / 2) * X 0 ^ 2 - C (1 / 2) * X 0 ∧
    example1VerticalIndexing.newtonPoly 2 1 =
      C (1 / 2) * X 0 ^ 2 * X 1 - C (1 / 2) * X 0 * X 1 - C (1 / 2) * X 0 ^ 2 + C (1 / 2) * X 0 ∧
    example1VerticalIndexing.newtonPoly 3 0 =
      C (1 / 6) * X 0 ^ 3 - C (1 / 2) * X 0 ^ 2 + C (1 / 3) * X 0 := by
  simp only [VerticalIndexing.newtonPoly_def, VerticalIndexing.newtonCoeff_def,
    VerticalIndexing.newtonDenom_def, example1VerticalIndexing_point,
    Finset.prod_range_succ, Finset.prod_range_zero, mul_one, one_mul]
  refine ⟨by norm_num, by norm_num, ?_, ?_, by norm_num; ring, by norm_num; ring,
    by norm_num; ring, by norm_num; ring, ?_⟩
  · norm_num; linear_combination -X 1 * C_mul_C (by norm_num : (1 / 3 : ℚ) * 2 = 2 / 3)
  · norm_num; linear_combination
      -X 1 ^ 2 * C_mul_add_C_mul (by norm_num : (1 / 8 : ℚ) * 2 + 1 / 8 * 3 = 5 / 8) +
      X 1 * C_mul_C_mul_C (by norm_num : (1 / 8 : ℚ) * 2 * 3 = 3 / 4)
  · norm_num; linear_combination
      -X 0 ^ 2 * C_add_C_mul (by norm_num : (1 / 6 : ℚ) + 1 / 6 * 2 = 1 / 2) +
      X 0 * C_mul_C (by norm_num : (1 / 6 : ℚ) * 2 = 1 / 3)

private lemma colLowerSetSeqEquiv_example1_lt_three (r : Fin 3) :
    (colLowerSetSeqEquiv example1Points
      ⟨r.1, lt_of_lt_of_eq (lt_trans r.2 (by decide)) card_example1Points.symm⟩).1 =
      bivarExp 0 r.1 := by
  set e := colLowerSetSeqEquiv example1Points
  have hstrict : StrictMono (fun k : Fin example1Points.card ↦ bivarLex.toSyn (e k).1) := by
    simpa [e, colLowerSetSeqEquiv_def] using strictMono_monomialOrderFinsetEquiv bivarLex
      (colLowerSet example1Points) (card_colLowerSet example1Points)
  suffices ∀ k < 3, ∀ hk : k < example1Points.card, (e ⟨k, hk⟩).1 = bivarExp 0 k from
    this _ r.2 _
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk3 hk
    refine strictMono_equiv_apply_eq e hstrict ⟨k, hk⟩ _ (by
      rw [colLowerSet_example1Points]; interval_cases k <;> simp) (fun i hi heq ↦ ?_) ?_
    · have h1 := congrArg (· 1) ((ih i.1 hi (lt_trans hi hk3) i.2).symm.trans heq)
      simp only [bivarExp_one] at h1; exact absurd h1 (ne_of_lt hi)
    · intro β _ hβ; rw [bivarLex_lt_iff, bivarExp_zero, bivarExp_one] at hβ
      have h0 : β 0 = 0 := by omega
      have h1 : β 1 < k := by rcases hβ with h | ⟨_, h⟩ <;> omega
      refine ⟨⟨β 1, by rw [card_example1Points]; omega⟩, h1, ?_⟩
      rw [ih (β 1) h1 (lt_trans h1 hk3)]; ext t; fin_cases t <;> simp [h0]

/-- Visible $3 \times 3$ leading principal block of `spbmColMatrix example1VerticalIndexing`
matching `WZD2009.tex` lines 723–730 (`\label{eg21}`). -/
theorem example1_matrix_topLeft : ∀ i j : Fin 3,
    spbmColMatrix example1VerticalIndexing
      ⟨i.1, lt_of_lt_of_eq (lt_trans i.2 (by decide)) card_example1Points.symm⟩
      ⟨j.1, lt_of_lt_of_eq (lt_trans j.2 (by decide)) card_example1Points.symm⟩ =
      (![![1, 1, 1], ![0, 1, 3 / 2], ![0, 0, 1]] : Matrix (Fin 3) (Fin 3) ℚ) i j := by
  intro i j
  rw [spbmColMatrix_apply, VerticalIndexing.coe_pointSeqEquiv_apply,
    VerticalIndexing.newtonSeq_def, colLowerSetSeqEquiv_example1_lt_three i,
    colLowerSetSeqEquiv_example1_lt_three j, bivarExp_zero, bivarExp_one, bivarExp_zero,
    bivarExp_one]
  obtain ⟨hq0, hq1, hq2, -⟩ := example1_newtonPoly_values
  fin_cases i <;> fin_cases j <;> simp [hq0, hq1, hq2] <;> norm_num

/-- Generating vector for `example1GroebnerSet` (`\label{eg21}`). -/
noncomputable def example1GVec : Fin 4 → MvPolynomial (Fin 2) ℚ :=
  ![X 0 ^ 4 - 6 * X 0 ^ 3 + 11 * X 0 ^ 2 - 6 * X 0,
    X 0 ^ 3 * X 1 - 3 * X 0 ^ 2 * X 1 + 2 * X 0 * X 1 - X 0 ^ 3 + 3 * X 0 ^ 2 - 2 * X 0,
    X 0 * X 1 ^ 2 - X 1 ^ 2 + C (1 / 2) * X 0 ^ 2 * X 1 - C (9 / 2) * X 0 * X 1 + 4 * X 1 -
      C (1 / 2) * X 0 ^ 2 + C (7 / 2) * X 0 - 3,
    X 1 ^ 4 - 9 * X 1 ^ 3 + 26 * X 1 ^ 2 - C (9 / 2) * X 0 ^ 2 * X 1 + C (15 / 2) * X 0 * X 1 -
      27 * X 1 - 3 * X 0 ^ 3 + C (39 / 2) * X 0 ^ 2 - C (51 / 2) * X 0 + 9]
/-- Definitional formula for `example1GVec`. -/
theorem example1GVec_def : example1GVec =
    ![X 0 ^ 4 - 6 * X 0 ^ 3 + 11 * X 0 ^ 2 - 6 * X 0,
      X 0 ^ 3 * X 1 - 3 * X 0 ^ 2 * X 1 + 2 * X 0 * X 1 - X 0 ^ 3 + 3 * X 0 ^ 2 - 2 * X 0,
      X 0 * X 1 ^ 2 - X 1 ^ 2 + C (1 / 2) * X 0 ^ 2 * X 1 - C (9 / 2) * X 0 * X 1 + 4 * X 1 -
        C (1 / 2) * X 0 ^ 2 + C (7 / 2) * X 0 - 3,
      X 1 ^ 4 - 9 * X 1 ^ 3 + 26 * X 1 ^ 2 - C (9 / 2) * X 0 ^ 2 * X 1 + C (15 / 2) * X 0 * X 1 -
        27 * X 1 - 3 * X 0 ^ 3 + C (39 / 2) * X 0 ^ 2 - C (51 / 2) * X 0 + 9] := by
  unfold example1GVec; rfl
/-- Reduced `bivarInlex` Gröbner basis $G$ of `example1Points` (`\label{eg21}`). -/
noncomputable def example1GroebnerSet : Finset (MvPolynomial (Fin 2) ℚ) := by
  classical exact Finset.univ.image example1GVec
/-- Definitional formula for `example1GroebnerSet`. -/
theorem example1GroebnerSet_def :
    example1GroebnerSet = by classical exact Finset.univ.image example1GVec := by
  unfold example1GroebnerSet; rfl
@[simp] theorem mem_example1GroebnerSet {g : MvPolynomial (Fin 2) ℚ} :
    g ∈ example1GroebnerSet ↔ ∃ i : Fin 4, example1GVec i = g := by
  classical simp [example1GroebnerSet_def]

/-- `example1GroebnerSet` is the reduced `bivarInlex` Gröbner basis for `example1Points`. -/
theorem isReducedGroebnerBasis_example1 : bivarInlex.IsReducedGroebnerBasis
    (example1GroebnerSet : Set (MvPolynomial (Fin 2) ℚ))
    (vanishingIdeal ℚ (example1Points : Set (Fin 2 → ℚ))) := by
  classical
  let α : Fin 4 → Fin 2 →₀ ℕ := ![bivarExp 4 0, bivarExp 3 1, bivarExp 1 2, bivarExp 0 4]
  let M (i j : ℕ) (c : ℚ) : MvPolynomial (Fin 2) ℚ := monomial (bivarExp i j) c
  let tail : Fin 4 → MvPolynomial (Fin 2) ℚ :=
    ![M 3 0 6 - M 2 0 11 + M 1 0 6, M 2 1 3 - M 1 1 2 + M 3 0 1 - M 2 0 3 + M 1 0 2,
      M 0 2 1 - M 2 1 (1 / 2) + M 1 1 (9 / 2) - M 0 1 4 + M 2 0 (1 / 2) - M 1 0 (7 / 2) + M 0 0 3,
      M 0 3 9 - M 0 2 26 + M 2 1 (9 / 2) - M 1 1 (15 / 2) + M 0 1 27 + M 3 0 3 - M 2 0 (39 / 2) +
        M 1 0 (51 / 2) - M 0 0 9]
  rw [example1GroebnerSet_def]
  refine isReducedGroebnerBasis_four_of_monomial_sub (α := α) (g := example1GVec) (tail := tail)
    (colLowerSet_eq_standardMonomialsFinset_bivarInlex example1Points ▸ colLowerSet_example1Points)
    (fun i ↦ by fin_cases i <;>
      (simp [example1GVec_def, α, tail, M, monomial_bivarExp, map_ofNat]; norm_num; ring))
    (fun i p hp ↦ by rw [mem_example1Points] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> fin_cases i <;> simp [example1GVec_def] <;> norm_num)
    (fun i ↦ by fin_cases i <;> dsimp only [tail] <;>
      (repeat' (first | apply forall_support_add | apply forall_support_sub |
        apply forall_support_monomial)) <;>
      exact ⟨by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true],
        bivarInlex_lt_bivarExp (by decide)⟩)
    (fun β hβ ↦ by
      by_contra hnot; push Not at hnot
      have h0 := not_lt_of_not_exists_le (hnot 0); have h1 := not_lt_of_not_exists_le' (hnot 3)
      have hn1 := hnot 1; have hn2 := hnot 2; dsimp [α] at hn1 hn2
      rw [bivarExp_le_eta_iff] at hn1 hn2; simp only [Finset.mem_insert, Finset.mem_singleton,
        ext_fin_two, bivarExp_zero, bivarExp_one] at hβ; omega)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
      simp [α, bivarExp_le_bivarExp])

/-- SPBM `bmRun` output equals `example1GroebnerSet` (`\label{eg21}`). -/
theorem example1_spbm_output : ∀ enum₁, (∀ x, x ∈ enum₁ ↔ x ∈ example1Points) →
    (bivarInlex.bmRun enum₁ (spbmInlexInit example1VerticalIndexing)).groebner =
      example1GroebnerSet := fun enum₁ henum ↦
  Finset.coe_inj.1 ((spbmInlexRun_correct ⟨![0, 1], by simp⟩ example1VerticalIndexing
    henum).2.1.eq isReducedGroebnerBasis_example1)

/-- 9-point set `Ξ ⊂ ℚ²` of Example 2 (`\label{eg11}`). -/
noncomputable def example2Points : Finset (Fin 2 → ℚ) := by
  classical exact {![0, 0], ![0, 2], ![0, 3], ![1, 1], ![5 / 2, 0], ![5 / 2, 1], ![5 / 2, 2],
    ![4, 0], ![4, 2]}
/-- Definitional formula for `example2Points`. -/
theorem example2Points_def : example2Points = by classical exact
    {![0, 0], ![0, 2], ![0, 3], ![1, 1], ![5 / 2, 0], ![5 / 2, 1], ![5 / 2, 2], ![4, 0],
      ![4, 2]} := by unfold example2Points; rfl
@[simp] theorem mem_example2Points {p : Fin 2 → ℚ} : p ∈ example2Points ↔
    p = ![0, 0] ∨ p = ![0, 2] ∨ p = ![0, 3] ∨ p = ![1, 1] ∨ p = ![5 / 2, 0] ∨ p = ![5 / 2, 1] ∨
      p = ![5 / 2, 2] ∨ p = ![4, 0] ∨ p = ![4, 2] := by classical simp [example2Points_def]
private lemma rowSlice_example2 (k : Fin 4) :
    rowSlice example2Points ([0, 2, 1, 3] : List ℚ)[k.1] =
      (![{0, 5 / 2, 4}, {0, 5 / 2, 4}, {1, 5 / 2}, {0}] : Fin 4 → Finset ℚ) k := by
  classical ext x; fin_cases k <;>
    (dsimp; simp only [mem_rowSlice, mem_example2Points, Finset.mem_insert, Finset.mem_singleton])
  all_goals exact ⟨fun h ↦ by
    rcases h with h | h | h | h | h | h | h | h | h <;>
      have := ext_point_fin_two.1 h <;> simp_all,
    fun h ↦ by simp_all⟩
private lemma card_rowSlice_example2 (k : Fin 4) :
    (rowSlice example2Points ([0, 2, 1, 3] : List ℚ)[k.1]).card =
      (![3, 3, 2, 1] : Fin 4 → ℕ) k := by
  classical rw [rowSlice_example2 k]; fin_cases k <;> simp [Finset.card_insert_of_notMem,
    show (0 : ℚ) ≠ 5 / 2 by norm_num, show (5 / 2 : ℚ) ≠ 4 by norm_num,
    show (1 : ℚ) ≠ 5 / 2 by norm_num]

/-- Concrete `HorizontalIndexing` `[0, 2, 1, 3]` for `example2Points` (`\label{eg11}`). -/
noncomputable def example2HorizontalIndexing : HorizontalIndexing example2Points where
  rows := [0, 2, 1, 3]; rows_nodup := by decide
  mem_rows_iff y := by
    classical simp only [List.mem_cons, List.not_mem_nil, or_false, mem_yCoords, mem_example2Points]
    refine ⟨?_, fun ⟨p, hp, hy⟩ ↦ ?_⟩
    · rintro (rfl | rfl | rfl | rfl); exacts [⟨![0, 0], by simp, rfl⟩,
        ⟨![0, 2], by simp, rfl⟩, ⟨![1, 1], by simp, rfl⟩, ⟨![0, 3], by simp, rfl⟩]
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [← hy]
  antitone_card i j hij := by
    change (rowSlice example2Points ([0, 2, 1, 3] : List ℚ)[j.1]).card ≤
      (rowSlice example2Points ([0, 2, 1, 3] : List ℚ)[i.1]).card
    rw [card_rowSlice_example2 j, card_rowSlice_example2 i]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  rowPoints := ![[0, 4, 5 / 2], [0, 4, 5 / 2], [1, 5 / 2], [0]]
  rowPoints_nodup j := by fin_cases j <;> norm_num [List.nodup_cons]
  mem_rowPoints_iff j x := by rw [rowSlice_example2 j]; fin_cases j <;> simp <;> tauto
@[simp] theorem example2HorizontalIndexing_rows :
    example2HorizontalIndexing.rows = [0, 2, 1, 3] := by unfold example2HorizontalIndexing; rfl
theorem example2HorizontalIndexing_rowPoints (j : Fin 4) :
    example2HorizontalIndexing.rowPoints
      ⟨j.1, by rw [example2HorizontalIndexing_rows]; exact j.2⟩ =
        (![[0, 4, 5 / 2], [0, 4, 5 / 2], [1, 5 / 2], [0]] : Fin 4 → List ℚ) j := by
  unfold example2HorizontalIndexing; fin_cases j <;> rfl
@[simp] theorem example2HorizontalIndexing_point (i j : ℕ) :
    example2HorizontalIndexing.point i j = if hj : j < 4 then
      if hi : i < ((![[0, 4, 5 / 2], [0, 4, 5 / 2], [1, 5 / 2], [0]] :
        Fin 4 → List ℚ) ⟨j, hj⟩).length
      then ![((![[0, 4, 5 / 2], [0, 4, 5 / 2], [1, 5 / 2], [0]] : Fin 4 → List ℚ) ⟨j, hj⟩)[i],
        ([0, 2, 1, 3] : List ℚ)[j]] else 0 else 0 := by
  rw [HorizontalIndexing.point_def]; unfold example2HorizontalIndexing; rfl

/-- The horizontal lower set $S_x(\Xi)$ of Example 2 (`\label{eg11}`). -/
theorem rowLowerSet_example2Points :
    rowLowerSet example2Points = ({bivarExp 0 0, bivarExp 1 0, bivarExp 2 0, bivarExp 0 1,
      bivarExp 1 1, bivarExp 2 1, bivarExp 0 2, bivarExp 1 2, bivarExp 0 3} :
        Finset (Fin 2 →₀ ℕ)) := by
  classical ext α; rw [example2HorizontalIndexing.mem_rowLowerSet_iff, lower_fin4_mem_iff
    (by unfold example2HorizontalIndexing; rfl) (fun j ↦ (example2HorizontalIndexing.slice j).card)
    ![3, 3, 2, 1] fun j hj ↦ by
      simpa [HorizontalIndexing.slice_def, example2HorizontalIndexing] using
        card_rowSlice_example2 ⟨j, by simpa [example2HorizontalIndexing_rows] using hj⟩]
  simp only [Finset.mem_insert, Finset.mem_singleton, ext_fin_two, bivarExp_zero, bivarExp_one]
  dsimp; omega
@[simp] theorem card_example2Points : example2Points.card = 9 := by
  rw [← card_rowLowerSet, rowLowerSet_example2Points]
  simp [-bivarExp_zero_zero, Finset.card_insert_of_notMem]

/-- Explicit Newton basis formulas for Example 2 (`\label{eg11}`). -/
theorem example2_newtonPoly_values : example2HorizontalIndexing.newtonPoly 0 0 = 1 ∧
    example2HorizontalIndexing.newtonPoly 1 0 = C (1 / 4) * X 0 ∧
    example2HorizontalIndexing.newtonPoly 2 0 = C (-4 / 15) * X 0 ^ 2 + C (16 / 15) * X 0 ∧
    example2HorizontalIndexing.newtonPoly 0 1 = C (1 / 2) * X 1 ∧
    example2HorizontalIndexing.newtonPoly 1 1 = C (1 / 8) * X 0 * X 1 ∧
    example2HorizontalIndexing.newtonPoly 2 1 =
      C (-2 / 15) * X 0 ^ 2 * X 1 + C (8 / 15) * X 0 * X 1 ∧
    example2HorizontalIndexing.newtonPoly 0 2 = -X 1 ^ 2 + 2 * X 1 ∧
    example2HorizontalIndexing.newtonPoly 1 2 =
      C (-2 / 3) * X 0 * X 1 ^ 2 + C (2 / 3) * X 1 ^ 2 + C (4 / 3) * X 0 * X 1 - C (4 / 3) * X 1 ∧
    example2HorizontalIndexing.newtonPoly 0 3 =
      C (1 / 6) * X 1 ^ 3 - C (1 / 2) * X 1 ^ 2 + C (1 / 3) * X 1 := by
  simp only [HorizontalIndexing.newtonPoly_def, HorizontalIndexing.newtonCoeff_def,
    HorizontalIndexing.newtonDenom_def, example2HorizontalIndexing_point,
    Finset.prod_range_succ, Finset.prod_range_zero, mul_one, one_mul]
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num; ring, ?_, ?_, ?_, ?_⟩
  · norm_num; linear_combination X 0 * C_mul_C (by norm_num : (4 / 15 : ℚ) * 4 = 16 / 15)
  · norm_num; linear_combination X 0 * X 1 * C_mul_C (by norm_num : (2 / 15 : ℚ) * 4 = 8 / 15)
  · have h : (C (2 : ℚ) : MvPolynomial (Fin 2) ℚ) = 2 := by simp [map_ofNat]
    norm_num; linear_combination X 1 * h
  · norm_num; linear_combination
      (X 0 - 1) * X 1 * C_mul_C (by norm_num : (2 / 3 : ℚ) * 2 = 4 / 3)
  · norm_num; linear_combination
      -X 1 ^ 2 * C_add_C_mul (by norm_num : (1 / 6 : ℚ) + 1 / 6 * 2 = 1 / 2) +
      X 1 * C_mul_C (by norm_num : (1 / 6 : ℚ) * 2 = 1 / 3)

/-- Generating vector for `example2GroebnerSet` (`\label{eg11}`). -/
noncomputable def example2GVec : Fin 4 → MvPolynomial (Fin 2) ℚ :=
  ![X 1 ^ 4 - 6 * X 1 ^ 3 + 11 * X 1 ^ 2 - 6 * X 1,
    X 0 * X 1 ^ 3 - 3 * X 0 * X 1 ^ 2 + 2 * X 0 * X 1,
    X 0 ^ 2 * X 1 ^ 2 - 2 * X 0 ^ 2 * X 1 - C (7 / 2) * X 0 * X 1 ^ 2 + 7 * X 0 * X 1 -
      C (5 / 4) * X 1 ^ 3 + C (25 / 4) * X 1 ^ 2 - C (15 / 2) * X 1,
    X 0 ^ 3 - C (13 / 2) * X 0 ^ 2 - 3 * X 0 * X 1 ^ 2 + 6 * X 0 * X 1 + 10 * X 0 -
      C (15 / 4) * X 1 ^ 3 + C (75 / 4) * X 1 ^ 2 - C (45 / 2) * X 1]
/-- Definitional formula for `example2GVec`. -/
theorem example2GVec_def : example2GVec =
    ![X 1 ^ 4 - 6 * X 1 ^ 3 + 11 * X 1 ^ 2 - 6 * X 1,
      X 0 * X 1 ^ 3 - 3 * X 0 * X 1 ^ 2 + 2 * X 0 * X 1,
      X 0 ^ 2 * X 1 ^ 2 - 2 * X 0 ^ 2 * X 1 - C (7 / 2) * X 0 * X 1 ^ 2 + 7 * X 0 * X 1 -
        C (5 / 4) * X 1 ^ 3 + C (25 / 4) * X 1 ^ 2 - C (15 / 2) * X 1,
      X 0 ^ 3 - C (13 / 2) * X 0 ^ 2 - 3 * X 0 * X 1 ^ 2 + 6 * X 0 * X 1 + 10 * X 0 -
        C (15 / 4) * X 1 ^ 3 + C (75 / 4) * X 1 ^ 2 - C (45 / 2) * X 1] := by
  unfold example2GVec; rfl
/-- Reduced `bivarLex` Gröbner basis $G$ of `example2Points` (`\label{eg11}`). -/
noncomputable def example2GroebnerSet : Finset (MvPolynomial (Fin 2) ℚ) := by
  classical exact Finset.univ.image example2GVec
/-- Definitional formula for `example2GroebnerSet`. -/
theorem example2GroebnerSet_def :
    example2GroebnerSet = by classical exact Finset.univ.image example2GVec := by
  unfold example2GroebnerSet; rfl
@[simp] theorem mem_example2GroebnerSet {g : MvPolynomial (Fin 2) ℚ} :
    g ∈ example2GroebnerSet ↔ ∃ i : Fin 4, example2GVec i = g := by
  classical simp [example2GroebnerSet_def]

/-- `example2GroebnerSet` is the reduced `bivarLex` Gröbner basis for `example2Points`. -/
theorem isReducedGroebnerBasis_example2 : bivarLex.IsReducedGroebnerBasis
    (example2GroebnerSet : Set (MvPolynomial (Fin 2) ℚ))
    (vanishingIdeal ℚ (example2Points : Set (Fin 2 → ℚ))) := by
  classical
  let α : Fin 4 → Fin 2 →₀ ℕ := ![bivarExp 0 4, bivarExp 1 3, bivarExp 2 2, bivarExp 3 0]
  let M (i j : ℕ) (c : ℚ) : MvPolynomial (Fin 2) ℚ := monomial (bivarExp i j) c
  let tail : Fin 4 → MvPolynomial (Fin 2) ℚ :=
    ![M 0 3 6 - M 0 2 11 + M 0 1 6, M 1 2 3 - M 1 1 2,
      M 2 1 2 + M 1 2 (7 / 2) - M 1 1 7 + M 0 3 (5 / 4) - M 0 2 (25 / 4) + M 0 1 (15 / 2),
      M 2 0 (13 / 2) + M 1 2 3 - M 1 1 6 - M 1 0 10 + M 0 3 (15 / 4) - M 0 2 (75 / 4) +
        M 0 1 (45 / 2)]
  rw [example2GroebnerSet_def]
  refine isReducedGroebnerBasis_four_of_monomial_sub (α := α) (g := example2GVec) (tail := tail)
    (rowLowerSet_eq_standardMonomialsFinset_bivarLex example2Points ▸ rowLowerSet_example2Points)
    (fun i ↦ by fin_cases i <;>
      (simp [example2GVec_def, α, tail, M, monomial_bivarExp, map_ofNat]; norm_num; ring))
    (fun i p hp ↦ by rw [mem_example2Points] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> fin_cases i <;> simp [example2GVec_def] <;> norm_num)
    (fun i ↦ by fin_cases i <;> dsimp only [tail] <;>
      (repeat' (first | apply forall_support_add | apply forall_support_sub |
        apply forall_support_monomial)) <;>
      exact ⟨by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true],
        bivarLex_lt_bivarExp (by decide)⟩)
    (fun β hβ ↦ by
      by_contra hnot; push Not at hnot
      have h0 := not_lt_of_not_exists_le (hnot 3); have h1 := not_lt_of_not_exists_le' (hnot 0)
      have hn1 := hnot 1; have hn2 := hnot 2; dsimp [α] at hn1 hn2
      rw [bivarExp_le_eta_iff] at hn1 hn2; simp only [Finset.mem_insert, Finset.mem_singleton,
        ext_fin_two, bivarExp_zero, bivarExp_one] at hβ; omega)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
      simp [α, bivarExp_le_bivarExp])

/-- SPBM `bmRun` output equals `example2GroebnerSet` (`\label{eg11}`). -/
theorem example2_spbm_output : ∀ enum₂, (∀ x, x ∈ enum₂ ↔ x ∈ example2Points) →
    (bivarLex.bmRun enum₂ (spbmLexInit example2HorizontalIndexing)).groebner =
      example2GroebnerSet := fun enum₂ henum ↦
  Finset.coe_inj.1 ((spbmLexRun_correct ⟨![0, 0], by simp⟩ example2HorizontalIndexing
    henum).2.1.eq isReducedGroebnerBasis_example2)

/-- Finite-field `ZMod 7` SPBM execution witness on `lShapePoints (ZMod 7)`. -/
theorem spbm_lShape_zmod7 : let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∀ enum : List (Fin 2 → ZMod 7), (∀ x, x ∈ enum ↔ x ∈ lShapePoints (ZMod 7)) →
      let S_lex := bivarLex.bmRun enum (spbmLexInit (lShapeHorizontalIndexing (ZMod 7)))
      let S_inlex := bivarInlex.bmRun enum (spbmInlexInit (lShapeVerticalIndexing (ZMod 7)))
      (S_lex.border = ∅ ∧ bivarLex.IsReducedGroebnerBasis
          (S_lex.groebner : Set (MvPolynomial (Fin 2) (ZMod 7)))
          (vanishingIdeal (ZMod 7) (lShapePoints (ZMod 7) : Set (Fin 2 → ZMod 7))) ∧
        S_lex.groebner = reducedGroebnerFinset bivarLex (lShapePoints (ZMod 7)) ∧
        S_lex.escalier = rowLowerSet (lShapePoints (ZMod 7)) ∧
        S_lex.escalier = bivarLex.standardMonomialsFinset (lShapePoints (ZMod 7)) ∧
        (spbmRowMatrix (lShapeHorizontalIndexing (ZMod 7))).det = 1) ∧
      (S_inlex.border = ∅ ∧ bivarInlex.IsReducedGroebnerBasis
          (S_inlex.groebner : Set (MvPolynomial (Fin 2) (ZMod 7)))
          (vanishingIdeal (ZMod 7) (lShapePoints (ZMod 7) : Set (Fin 2 → ZMod 7))) ∧
        S_inlex.groebner = reducedGroebnerFinset bivarInlex (lShapePoints (ZMod 7)) ∧
        S_inlex.escalier = colLowerSet (lShapePoints (ZMod 7)) ∧
        S_inlex.escalier = bivarInlex.standardMonomialsFinset (lShapePoints (ZMod 7)) ∧
        (spbmColMatrix (lShapeVerticalIndexing (ZMod 7))).det = 1) := by
  intro _ enum henum; have hne : (lShapePoints (ZMod 7)).Nonempty := ⟨![0, 0], by simp⟩
  obtain ⟨hB₁, hRGB₁, hG₁, hE₁, hS₁, _⟩ := spbmLexRun_correct hne _ henum
  obtain ⟨hB₂, hRGB₂, hG₂, hE₂, hS₂, _⟩ := spbmInlexRun_correct hne _ henum
  exact ⟨⟨hB₁, hRGB₁, hG₁, hE₁, hS₁, det_spbmRowMatrix _⟩,
    ⟨hB₂, hRGB₂, hG₂, hE₂, hS₂, det_spbmColMatrix _⟩⟩
end Examples
end Papers.arxiv_1001_1186
