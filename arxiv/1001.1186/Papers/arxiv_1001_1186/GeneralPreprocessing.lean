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
public import Papers.arxiv_1001_1186.MaximalCartesianAlg
public import PaperLib.RingTheory.Groebner.BuchbergerMoller.Preprocessed
public import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# General Preprocessing Paradigm for the Buchberger--Möller Algorithm (`\label{prBM}`)

Formalizes Section 4 (`WZD2009.tex`, lines 992–1064) of Xiaoying Wang, Shugong Zhang, and Tian
Dong, *"A Bivariate Preprocessing Paradigm for Buchberger-Möller Algorithm"*
(`arXiv:1001.1186v1`), under standard Lean axioms inside `namespace Papers.«arxiv-1001.1186»`:

1. **Preprocessing order $\prec_\Xi$ & linear extensions (lines 996–1010)**: `PreprocessLt`,
   `preprocessLt_iff_inlex`, `isStrictOrder_preprocessLt`,
   `not_trichotomous_preprocessLt_of_card_sdiff_ge_two`,
   `not_trichotomous_preprocessLt_witness_rat`, `IsPreprocessOrdered`,
   `isPreprocessOrdered_iff_prefix_append`, `IsPreprocessOrdered.take_eq`,
   `exists_isPreprocessOrdered`.
2. **Escalier subset & border generators (lines 1012–1016)**: `gpbm_escalier_subset`,
   `exists_mem_monomialBorder_le_of_notMem`, `gpbm_tail_standardMonomial_divisible_by_border`.
3. **Matrix $B$ (`\label{matrix}`) & Newton basis of $\Xi'$ (lines 1018–1035)**:
   `preprocessMatrix`, `preprocessMatrix_isUpperTriangular`,
   `preprocessMatrix_isUpperUnitriangular`, `det_preprocessMatrix`,
   `bivarMonomialSubmodule_rowLowerSet_eq_escalierSubmodule`,
   `isDegreeReducingSpace_rowLowerSet_of_isCartesian`,
   `HorizontalIndexing.isNewtonBasis_escalierSubmodule_of_isCartesian`,
   `HorizontalIndexing.span_newtonSeq_eq_escalierSubmodule_of_isCartesian`.
4. **Algorithm 4 (`\label{prBM}` GPBM), correctness, and `bivarTdinlex` witness (lines
   1041–1063)**: `isReducedGroebnerBasis_reducedGroebnerFinset`,
   `groebnerFinset_eq_reducedGroebnerFinset`, `gpbmInit`, `gpbmRun`, `gpbm_step_measure_lt`,
   `gpbmRun_correct`, `gpbm_with_mcs_correct`, `gpbm_tdinlex_eg111_witness`.

## Source correspondence

Corresponds to `WZD2009.tex` (`arXiv:1001.1186v1`, lines 992–1064). Lines 1007–1010 clarify that
points in $\Xi \setminus \Xi'$ are placed in arbitrary increasing order after $\Xi'$, modeled by
`IsPreprocessOrdered`.
-/

public section

namespace Papers.arxiv_1001_1186

open MvPolynomial MonomialOrder
open scoped MonomialOrder

/-! ### 1. Preprocessing strict partial order, non-totality, and linear extensions -/

section PreprocessOrder

/-- Strict partial order $\prec_\Xi$ induced by a horizontal indexing `H'` of `Ξ'`: points in
`Ξ'` precede points in `Ξ \ Ξ'`, and points inside `Ξ'` follow `H'.pointSeqEquiv.symm`. -/
def PreprocessLt {F : Type*} [Field F] (Ξ Ξ' : Finset (Fin 2 → F))
    (H' : HorizontalIndexing Ξ') (ξ₁ ξ₂ : Fin 2 → F) : Prop := by
  classical
  exact (ξ₁ ∈ Ξ' ∧ ξ₂ ∈ Ξ \ Ξ') ∨
    ∃ (h₁ : ξ₁ ∈ Ξ') (h₂ : ξ₂ ∈ Ξ'),
      H'.pointSeqEquiv.symm ⟨ξ₁, h₁⟩ < H'.pointSeqEquiv.symm ⟨ξ₂, h₂⟩

/-- Definitional characterization of `PreprocessLt`. -/
theorem preprocessLt_def {F : Type*} [Field F] [DecidableEq F] (Ξ Ξ' : Finset (Fin 2 → F))
    (H' : HorizontalIndexing Ξ') (ξ₁ ξ₂ : Fin 2 → F) :
    PreprocessLt Ξ Ξ' H' ξ₁ ξ₂ ↔
      (ξ₁ ∈ Ξ' ∧ ξ₂ ∈ Ξ \ Ξ') ∨
        ∃ (h₁ : ξ₁ ∈ Ξ') (h₂ : ξ₂ ∈ Ξ'),
          H'.pointSeqEquiv.symm ⟨ξ₁, h₁⟩ < H'.pointSeqEquiv.symm ⟨ξ₂, h₂⟩ := by
  unfold PreprocessLt; convert Iff.rfl

/-- `DecidableEq`-free characterization of `PreprocessLt`. -/
theorem preprocessLt_iff {F : Type*} [Field F] (Ξ Ξ' : Finset (Fin 2 → F))
    (H' : HorizontalIndexing Ξ') (ξ₁ ξ₂ : Fin 2 → F) :
    PreprocessLt Ξ Ξ' H' ξ₁ ξ₂ ↔
      (ξ₁ ∈ Ξ' ∧ ξ₂ ∈ Ξ ∧ ξ₂ ∉ Ξ') ∨
        ∃ (h₁ : ξ₁ ∈ Ξ') (h₂ : ξ₂ ∈ Ξ'),
          H'.pointSeqEquiv.symm ⟨ξ₁, h₁⟩ < H'.pointSeqEquiv.symm ⟨ξ₂, h₂⟩ := by
  classical rw [preprocessLt_def, Finset.mem_sdiff]

/-- On points of `Ξ'`, `PreprocessLt` coincides with `bivarInlex` comparison on `rowLowerSet Ξ'`.
-/
theorem preprocessLt_iff_inlex {F : Type*} [Field F] {Ξ Ξ' : Finset (Fin 2 → F)}
    {H' : HorizontalIndexing Ξ'} {ξ₁ ξ₂ : Fin 2 → F} (h₁ : ξ₁ ∈ Ξ') (h₂ : ξ₂ ∈ Ξ') :
    PreprocessLt Ξ Ξ' H' ξ₁ ξ₂ ↔
      (H'.pointEquivOfRowLowerSet.symm ⟨ξ₁, h₁⟩).1 ≺[bivarInlex]
        (H'.pointEquivOfRowLowerSet.symm ⟨ξ₂, h₂⟩).1 := by
  rw [preprocessLt_iff]
  simp only [show ¬ (ξ₁ ∈ Ξ' ∧ ξ₂ ∈ Ξ ∧ ξ₂ ∉ Ξ') from fun ⟨_, _, h⟩ ↦ h h₂, false_or]
  have hmono := strictMono_monomialOrderFinsetEquiv bivarInlex (rowLowerSet Ξ')
    (card_rowLowerSet Ξ')
  simp_rw [← rowLowerSetSeqEquiv_def Ξ'] at hmono
  have hcoe : ∀ (ξ : Fin 2 → F) (hξ : ξ ∈ Ξ'),
      rowLowerSetSeqEquiv Ξ' (H'.pointSeqEquiv.symm ⟨ξ, hξ⟩) =
        H'.pointEquivOfRowLowerSet.symm ⟨ξ, hξ⟩ := fun ξ hξ ↦ by
    rw [H'.pointSeqEquiv_def, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  refine ⟨fun ⟨h₁', h₂', hlt⟩ ↦ by simpa only [hcoe ξ₁ h₁', hcoe ξ₂ h₂'] using hmono hlt,
    fun hlt ↦ ⟨h₁, h₂, hmono.lt_iff_lt.1 (by rwa [hcoe ξ₁ h₁, hcoe ξ₂ h₂])⟩⟩

/-- Any point outside `Ξ'` has no `PreprocessLt`-successors. -/
@[simp]
theorem not_preprocessLt_of_notMem {F : Type*} [Field F] {Ξ Ξ' : Finset (Fin 2 → F)}
    {H' : HorizontalIndexing Ξ'} {ξ₁ : Fin 2 → F} (h₁ : ξ₁ ∉ Ξ') (ξ₂ : Fin 2 → F) :
    ¬ PreprocessLt Ξ Ξ' H' ξ₁ ξ₂ := by
  rw [preprocessLt_iff]; rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h₁ h

/-- `PreprocessLt` is irreflexive on all points. -/
@[simp]
theorem not_preprocessLt_self {F : Type*} [Field F] (Ξ Ξ' : Finset (Fin 2 → F))
    (H' : HorizontalIndexing Ξ') (ξ : Fin 2 → F) : ¬ PreprocessLt Ξ Ξ' H' ξ ξ := by
  rw [preprocessLt_iff]
  rintro (⟨h₁, _, h₂⟩ | ⟨_, _, hlt⟩)
  · exact h₂ h₁
  · exact lt_irrefl _ hlt

/-- `PreprocessLt Ξ Ξ' H'` is a strict partial order (`IsStrictOrder`). -/
theorem isStrictOrder_preprocessLt {F : Type*} [Field F] (Ξ Ξ' : Finset (Fin 2 → F))
    (H' : HorizontalIndexing Ξ') :
    IsStrictOrder (Fin 2 → F) (PreprocessLt Ξ Ξ' H') where
  irrefl := not_preprocessLt_self Ξ Ξ' H'
  trans ξ₁ ξ₂ ξ₃ h₁₂ h₂₃ := by
    rw [preprocessLt_iff] at h₁₂ h₂₃ ⊢
    rcases h₁₂ with ⟨h₁, _, h₂⟩ | ⟨h₁, h₂, rlt₁₂⟩
    · rcases h₂₃ with ⟨h₂', -⟩ | ⟨h₂', -⟩ <;> exact absurd h₂' h₂
    · rcases h₂₃ with ⟨_, h₃⟩ | ⟨_, h₃, rlt₂₃⟩
      · exact Or.inl ⟨h₁, h₃⟩
      · exact Or.inr ⟨h₁, h₃, lt_trans rlt₁₂ rlt₂₃⟩

/-- Two points of `Ξ \ Ξ'` are incomparable under `PreprocessLt Ξ Ξ' H'`. -/
theorem not_preprocessLt_of_mem_sdiff {F : Type*} [Field F] [DecidableEq F]
    {Ξ Ξ' : Finset (Fin 2 → F)} {H' : HorizontalIndexing Ξ'} {ξ₁ ξ₂ : Fin 2 → F}
    (h₁ : ξ₁ ∈ Ξ \ Ξ') (h₂ : ξ₂ ∈ Ξ \ Ξ') :
    ¬ PreprocessLt Ξ Ξ' H' ξ₁ ξ₂ ∧ ¬ PreprocessLt Ξ Ξ' H' ξ₂ ξ₁ :=
  ⟨not_preprocessLt_of_notMem (Finset.mem_sdiff.1 h₁).2 ξ₂,
    not_preprocessLt_of_notMem (Finset.mem_sdiff.1 h₂).2 ξ₁⟩

/-- Whenever `#(Ξ \ Ξ') ≥ 2`, the restriction of `PreprocessLt Ξ Ξ' H'` to `Ξ` is not
trichotomous (non-totality of $\prec_\Xi$, lines 1006–1007). -/
theorem not_trichotomous_preprocessLt_of_card_sdiff_ge_two {F : Type*} [Field F] [DecidableEq F]
    {Ξ Ξ' : Finset (Fin 2 → F)} {H' : HorizontalIndexing Ξ'} (hcard : 2 ≤ (Ξ \ Ξ').card) :
    ¬ Std.Trichotomous (fun a b : {x // x ∈ Ξ} ↦ PreprocessLt Ξ Ξ' H' a.1 b.1) := by
  intro htri
  obtain ⟨ξ₁, h₁, ξ₂, h₂, hne⟩ := Finset.one_lt_card.1 (lt_of_lt_of_le (by decide : 1 < 2) hcard)
  have hinc := not_preprocessLt_of_mem_sdiff (H' := H') h₁ h₂
  exact hne (congrArg Subtype.val (htri.trichotomous ⟨ξ₁, (Finset.mem_sdiff.1 h₁).1⟩
    ⟨ξ₂, (Finset.mem_sdiff.1 h₂).1⟩ hinc.1 hinc.2))

/-- Concrete `ℚ²` non-totality witness for $\prec_\Xi$ on `eg111AmbientPoints` (`9` points)
with maximal Cartesian subset `eg111MaxSub1` (`7` points, leaving `2` incomparable tail points).
-/
theorem not_trichotomous_preprocessLt_witness_rat (H' : HorizontalIndexing eg111MaxSub1) :
    ¬ Std.Trichotomous
      (fun a b : {x // x ∈ eg111AmbientPoints} ↦
        PreprocessLt eg111AmbientPoints eg111MaxSub1 H' a.1 b.1) := by
  have hsum := Finset.card_sdiff_add_card_eq_card isMaximalCartesianSubset_eg111MaxSub1.subset
  rw [card_eg111MaxSub1, card_eg111AmbientPoints] at hsum
  exact not_trichotomous_preprocessLt_of_card_sdiff_ge_two (by omega)

/-- A duplicate-free enumeration `enumΞ` of `Ξ` extends `PreprocessLt Ξ Ξ' H'` when pairs inside
`Ξ'` follow `PreprocessLt` and no tail point in `Ξ \ Ξ'` precedes a point of `Ξ'`. -/
def IsPreprocessOrdered {F : Type*} [Field F] (Ξ Ξ' : Finset (Fin 2 → F))
    (H' : HorizontalIndexing Ξ') (enumΞ : List (Fin 2 → F)) : Prop := by
  classical
  exact enumΞ.Nodup ∧ (∀ x, x ∈ enumΞ ↔ x ∈ Ξ) ∧
    ∀ (i j : Fin enumΞ.length), i < j →
      (enumΞ[i.1] ∈ Ξ' ∧ enumΞ[j.1] ∈ Ξ' → PreprocessLt Ξ Ξ' H' enumΞ[i.1] enumΞ[j.1]) ∧
        ¬ (enumΞ[i.1] ∈ Ξ \ Ξ' ∧ enumΞ[j.1] ∈ Ξ')

/-- Definitional characterization of `IsPreprocessOrdered`. -/
theorem isPreprocessOrdered_def {F : Type*} [Field F] [DecidableEq F]
    (Ξ Ξ' : Finset (Fin 2 → F)) (H' : HorizontalIndexing Ξ') (enumΞ : List (Fin 2 → F)) :
    IsPreprocessOrdered Ξ Ξ' H' enumΞ ↔
      enumΞ.Nodup ∧ (∀ x, x ∈ enumΞ ↔ x ∈ Ξ) ∧
        ∀ (i j : Fin enumΞ.length), i < j →
          (enumΞ[i.1] ∈ Ξ' ∧ enumΞ[j.1] ∈ Ξ' → PreprocessLt Ξ Ξ' H' enumΞ[i.1] enumΞ[j.1]) ∧
            ¬ (enumΞ[i.1] ∈ Ξ \ Ξ' ∧ enumΞ[j.1] ∈ Ξ') := by
  unfold IsPreprocessOrdered; convert Iff.rfl

/-- `DecidableEq`-free characterization of `IsPreprocessOrdered`. -/
theorem isPreprocessOrdered_iff {F : Type*} [Field F] (Ξ Ξ' : Finset (Fin 2 → F))
    (H' : HorizontalIndexing Ξ') (enumΞ : List (Fin 2 → F)) :
    IsPreprocessOrdered Ξ Ξ' H' enumΞ ↔
      enumΞ.Nodup ∧ (∀ x, x ∈ enumΞ ↔ x ∈ Ξ) ∧
        ∀ (i j : Fin enumΞ.length), i < j →
          (enumΞ[i.1] ∈ Ξ' ∧ enumΞ[j.1] ∈ Ξ' → PreprocessLt Ξ Ξ' H' enumΞ[i.1] enumΞ[j.1]) ∧
            ¬ (enumΞ[i.1] ∈ Ξ ∧ enumΞ[i.1] ∉ Ξ' ∧ enumΞ[j.1] ∈ Ξ') := by
  classical rw [isPreprocessOrdered_def]; simp only [Finset.mem_sdiff, and_assoc]

private lemma fin_strictMono_eq_id {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f)
    (i : Fin k) : f i = i := by
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf.injective)
  have he : StrictMono e.symm := fun a b hab ↦
    hf.lt_iff_lt.1 (by change e (e.symm a) < e (e.symm b); simpa using hab)
  exact le_antisymm ((he.id_le (f i)).trans_eq (e.symm_apply_apply i)) (hf.id_le i)

/-- For `Ξ' ⊆ Ξ`, `IsPreprocessOrdered Ξ Ξ' H' enumΞ` holds if and only if `enumΞ` is the
`bivarInlex`-ordered prefix of `Ξ'` followed by an arbitrary duplicate-free enumeration of
`Ξ \ Ξ'`. -/
theorem isPreprocessOrdered_iff_prefix_append {F : Type*} [Field F] [DecidableEq F]
    {Ξ Ξ' : Finset (Fin 2 → F)} {H' : HorizontalIndexing Ξ'} (hsub : Ξ' ⊆ Ξ)
    (enumΞ : List (Fin 2 → F)) :
    IsPreprocessOrdered Ξ Ξ' H' enumΞ ↔
      ∃ tail : List (Fin 2 → F), tail.Nodup ∧ (∀ x, x ∈ tail ↔ x ∈ Ξ \ Ξ') ∧
        enumΞ = (List.ofFn fun r : Fin Ξ'.card ↦ (H'.pointSeqEquiv r).1) ++ tail := by
  classical
  let pref : List (Fin 2 → F) := List.ofFn fun r : Fin Ξ'.card ↦ (H'.pointSeqEquiv r).1
  have hpref_len : pref.length = Ξ'.card := List.length_ofFn
  have hpref_nodup : pref.Nodup := List.nodup_ofFn.2 fun r₁ r₂ h ↦
    H'.pointSeqEquiv.injective (Subtype.ext h)
  have hpref_mem : ∀ x, x ∈ pref ↔ x ∈ Ξ' := fun x ↦ by
    rw [List.mem_ofFn]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (H'.pointSeqEquiv r).2, fun hx ↦
      ⟨H'.pointSeqEquiv.symm ⟨x, hx⟩, congrArg Subtype.val (H'.pointSeqEquiv.apply_symm_apply _)⟩⟩
  rw [isPreprocessOrdered_iff]
  refine ⟨fun ⟨hnodup, hmem, hord⟩ ↦ ?_, fun ⟨tail, htail_nodup, htail_mem, heq⟩ ↦ ?_⟩
  · have hlen_le : Ξ'.card ≤ enumΞ.length := by
      have htoF : enumΞ.toFinset = Ξ := by ext x; simp [hmem]
      simpa [← htoF, List.toFinset_card_of_nodup hnodup] using Finset.card_le_card hsub
    have hlt_iff_mem : ∀ i : Fin enumΞ.length, i.1 < Ξ'.card ↔ enumΞ[i.1] ∈ Ξ' := fun i ↦ by
      refine ⟨fun hi_lt ↦ by_contra fun hnot ↦ ?_, fun hi_mem ↦ by_contra fun hge ↦ ?_⟩
      · have hmem_i := (hmem _).1 (List.getElem_mem i.2)
        have himg : Ξ' ⊆ (Finset.Iio i).image fun j ↦ enumΞ[j.1] := fun x hx ↦ by
          obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.1 ((hmem x).2 (hsub hx))
          refine Finset.mem_image.2 ⟨⟨j, hj_lt⟩,
            Finset.mem_Iio.2 (by_contra fun hnot_lt ↦ ?_), rfl⟩
          rcases eq_or_lt_of_le (not_lt.1 hnot_lt) with heq_ij | hlt_ij
          · exact hnot ((congrArg (fun idx : Fin enumΞ.length ↦ enumΞ[idx.1]) heq_ij) ▸ hx)
          · exact (hord i ⟨j, hj_lt⟩ hlt_ij).2 ⟨hmem_i, hnot, hx⟩
        have := (Finset.card_le_card himg).trans (Finset.card_image_le.trans_eq (Fin.card_Iio i))
        omega
      · have hS : ∀ j ∈ Finset.Iic i, enumΞ[j.1] ∈ Ξ' := fun j hj ↦ by
          rcases eq_or_lt_of_le (Finset.mem_Iic.1 hj) with rfl | hlt_ji
          · exact hi_mem
          · exact by_contra fun hj_not ↦
              (hord j i hlt_ji).2 ⟨(hmem _).1 (List.getElem_mem j.2), hj_not, hi_mem⟩
        have hle := Fintype.card_le_of_injective
          (fun j : Finset.Iic i ↦ (⟨enumΞ[j.1.1], hS j.1 j.2⟩ : Ξ'))
          fun j₁ j₂ h ↦ Subtype.ext <| Fin.ext <|
            (hnodup.getElem_inj_iff).1 (congrArg Subtype.val h)
        rw [Fintype.card_coe, Fintype.card_coe, Fin.card_Iic] at hle; omega
    let f : Fin Ξ'.card → Fin Ξ'.card := fun r ↦ H'.pointSeqEquiv.symm
      ⟨enumΞ[r.1]'(lt_of_lt_of_le r.2 hlen_le),
        (hlt_iff_mem ⟨r.1, lt_of_lt_of_le r.2 hlen_le⟩).1 r.2⟩
    have hf_mono : StrictMono f := fun r₁ r₂ hr ↦ by
      have hm₁ := (hlt_iff_mem ⟨r₁.1, lt_of_lt_of_le r₁.2 hlen_le⟩).1 r₁.2
      have hm₂ := (hlt_iff_mem ⟨r₂.1, lt_of_lt_of_le r₂.2 hlen_le⟩).1 r₂.2
      have hplt := (hord ⟨r₁.1, _⟩ ⟨r₂.1, _⟩ hr).1 ⟨hm₁, hm₂⟩
      rw [preprocessLt_iff] at hplt
      rcases hplt with ⟨_, _, hnot⟩ | ⟨_, _, hsymm⟩
      · exact absurd hm₂ hnot
      · exact hsymm
    have htake : enumΞ.take Ξ'.card = pref := by
      refine List.ext_getElem (by rw [List.length_take_of_le hlen_le, hpref_len]) fun r _ hr₂ ↦ ?_
      rw [List.getElem_take, List.getElem_ofFn]
      simpa [f] using congrArg (fun s : Fin Ξ'.card ↦ (H'.pointSeqEquiv s).1)
        (fin_strictMono_eq_id hf_mono ⟨r, hpref_len ▸ hr₂⟩)
    refine ⟨enumΞ.drop Ξ'.card, hnodup.sublist (List.drop_sublist _ _),
      fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩,
      by change enumΞ = pref ++ enumΞ.drop Ξ'.card; rw [← htake, List.take_append_drop]⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
      rw [List.getElem_drop]
      have hidx : Ξ'.card + j < enumΞ.length := by rw [List.length_drop] at hj; omega
      refine Finset.mem_sdiff.2 ⟨(hmem _).1 (List.getElem_mem hidx), fun hm ↦ ?_⟩
      have hlt : Ξ'.card + j < Ξ'.card := (hlt_iff_mem ⟨Ξ'.card + j, hidx⟩).2 hm; omega
    · obtain ⟨hmΞ, hnot⟩ := Finset.mem_sdiff.1 hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ((hmem _).2 hmΞ)
      have hj_ge : Ξ'.card ≤ j := not_lt.1 fun hlt ↦ hnot ((hlt_iff_mem ⟨j, hj⟩).1 hlt)
      have hj_d : j - Ξ'.card < (enumΞ.drop Ξ'.card).length := by rw [List.length_drop]; omega
      have hget : (enumΞ.drop Ξ'.card)[j - Ξ'.card]'hj_d = enumΞ[j]'hj := by
        rw [List.getElem_drop]; congr 1; omega
      exact hget ▸ List.getElem_mem hj_d
  · subst heq
    have hdisj : List.Disjoint pref tail := fun x hxp hxt ↦
      (Finset.mem_sdiff.1 ((htail_mem x).1 hxt)).2 ((hpref_mem x).1 hxp)
    refine ⟨List.nodup_append.2 ⟨hpref_nodup, htail_nodup, fun a ha b hb h ↦ hdisj (h ▸ ha) hb⟩,
      fun x ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [List.mem_append, hpref_mem, htail_mem]
      exact ⟨fun h ↦ h.elim (fun h' ↦ hsub h') (fun h' ↦ (Finset.mem_sdiff.1 h').1),
        fun h ↦ by_cases (fun h' : x ∈ Ξ' ↦ Or.inl h')
          (fun h' ↦ Or.inr (Finset.mem_sdiff.2 ⟨h, h'⟩))⟩
    · have hnot_tail : ∀ {k : ℕ} (hk : k < (pref ++ tail).length),
          (pref ++ tail)[k] ∈ Ξ' → k < pref.length := fun {k} hk hmem' ↦ by_contra fun hge ↦ by
        rw [List.getElem_append_right (not_lt.1 hge)] at hmem'
        exact (Finset.mem_sdiff.1 ((htail_mem _).1 (List.getElem_mem _))).2 hmem'
      refine ⟨fun ⟨hi', hj'⟩ ↦ ?_, fun ⟨_, hi_not, hj'⟩ ↦ ?_⟩
      · have hi_lt := hnot_tail i.2 hi'
        have hj_lt := hnot_tail j.2 hj'
        have hi_c : i.1 < Ξ'.card := by omega
        have hj_c : j.1 < Ξ'.card := by omega
        rw [List.getElem_append_left hi_lt, List.getElem_append_left hj_lt,
          List.getElem_ofFn, List.getElem_ofFn, preprocessLt_iff]
        refine Or.inr ⟨(H'.pointSeqEquiv ⟨i.1, hi_c⟩).2, (H'.pointSeqEquiv ⟨j.1, hj_c⟩).2, ?_⟩
        simp only [Subtype.coe_eta, Equiv.symm_apply_apply]; exact hij
      · have hi_lt : i.1 < pref.length := lt_trans (Fin.lt_def.1 hij) (hnot_tail j.2 hj')
        rw [List.getElem_append_left hi_lt] at hi_not
        exact hi_not ((hpref_mem _).1 (List.getElem_mem hi_lt))

/-- For any `IsPreprocessOrdered` enumeration `enumΞ`, the first `Ξ'.card` elements coincide with
`List.ofFn fun r ↦ (H'.pointSeqEquiv r).1`. -/
theorem IsPreprocessOrdered.take_eq {F : Type*} [Field F] {Ξ Ξ' : Finset (Fin 2 → F)}
    {H' : HorizontalIndexing Ξ'} {enumΞ : List (Fin 2 → F)} (hsub : Ξ' ⊆ Ξ)
    (hord : IsPreprocessOrdered Ξ Ξ' H' enumΞ) :
    enumΞ.take Ξ'.card = List.ofFn fun r : Fin Ξ'.card ↦ (H'.pointSeqEquiv r).1 := by
  classical
  obtain ⟨tail, -, -, heq⟩ := (isPreprocessOrdered_iff_prefix_append hsub enumΞ).1 hord
  rw [heq, List.take_left' List.length_ofFn]

/-- Every subset pair `Ξ' ⊆ Ξ` with horizontal indexing `H'` of `Ξ'` admits an
`IsPreprocessOrdered` enumeration of `Ξ`. -/
theorem exists_isPreprocessOrdered {F : Type*} [Field F] {Ξ Ξ' : Finset (Fin 2 → F)}
    {H' : HorizontalIndexing Ξ'} (hsub : Ξ' ⊆ Ξ) :
    ∃ enumΞ : List (Fin 2 → F), IsPreprocessOrdered Ξ Ξ' H' enumΞ := by
  classical
  exact ⟨(List.ofFn fun r : Fin Ξ'.card ↦ (H'.pointSeqEquiv r).1) ++ (Ξ \ Ξ').toList,
    (isPreprocessOrdered_iff_prefix_append hsub _).2
      ⟨(Ξ \ Ξ').toList, Finset.nodup_toList _, fun _ ↦ Finset.mem_toList, rfl⟩⟩

end PreprocessOrder

/-! ### 2. Escalier subset & border generators of $\mathbb{T}^2 \setminus N'$ -/

section EscalierAndBorder

/-- For ANY monomial order `m` and any Cartesian subset `Ξ' ⊆ Ξ`, `rowLowerSet Ξ'` equals
`m.standardMonomialsFinset Ξ'` and is contained in `m.standardMonomialsFinset Ξ`
(`\label{subcon}`, lines 1012–1014). -/
theorem gpbm_escalier_subset {F : Type*} [Field F] (m : MonomialOrder (Fin 2))
    {Ξ Ξ' : Finset (Fin 2 → F)} (hcart : IsCartesian Ξ') (hsub : Ξ' ⊆ Ξ) :
    rowLowerSet Ξ' = m.standardMonomialsFinset Ξ' ∧
      rowLowerSet Ξ' ⊆ m.standardMonomialsFinset Ξ := by
  obtain ⟨A', hA'⟩ := (isCartesian_def Ξ').1 hcart
  obtain ⟨hA_eq, hA_sub⟩ := hA'.eq_standardMonomialsFinset_and_subset_of_subset m hsub
  rw [hA'.rowLowerSet_eq, ← hA_eq]
  exact ⟨rfl, hA_eq ▸ hA_sub⟩

/-- If `Ξ'` is nonempty, every exponent `γ ∉ rowLowerSet Ξ'` is divisible by some element `β` of
`monomialBorder (rowLowerSet Ξ')` (`\label{prBM}`, lines 1014–1016). -/
theorem exists_mem_monomialBorder_le_of_notMem {F : Type*} {Ξ' : Finset (Fin 2 → F)}
    (hne : Ξ'.Nonempty) {γ : Fin 2 →₀ ℕ} (hγ : γ ∉ rowLowerSet Ξ') :
    ∃ β ∈ MonomialOrder.monomialBorder (rowLowerSet Ξ'), β ≤ γ := by
  have h0 : (0 : Fin 2 →₀ ℕ) ∈ rowLowerSet Ξ' := zero_mem_of_isLowerSet
    (isLowerSet_rowLowerSet Ξ') (Finset.card_pos.1 (by rw [card_rowLowerSet]; exact hne.card_pos))
  obtain ⟨β, hmin, hβγ⟩ := MonomialOrder.exists_minimal_le_of_notMem
    (N := (rowLowerSet Ξ' : Set (Fin 2 →₀ ℕ))) (Finset.mem_coe.not.2 hγ)
  exact ⟨β, MonomialOrder.mem_monomialBorder_of_minimal_notMem h0 hmin, hβγ⟩

/-- Every remaining standard monomial `γ ∈ m.standardMonomialsFinset Ξ \ rowLowerSet Ξ'` is
divisible by some border generator in `monomialBorder (rowLowerSet Ξ')`. -/
theorem gpbm_tail_standardMonomial_divisible_by_border {F : Type*} [Field F]
    (m : MonomialOrder (Fin 2)) {Ξ Ξ' : Finset (Fin 2 → F)} (hne : Ξ'.Nonempty)
    {γ : Fin 2 →₀ ℕ} (hγ : γ ∈ m.standardMonomialsFinset Ξ \ rowLowerSet Ξ') :
    ∃ β ∈ MonomialOrder.monomialBorder (rowLowerSet Ξ'), β ≤ γ :=
  exists_mem_monomialBorder_le_of_notMem hne (Finset.mem_sdiff.1 hγ).2

end EscalierAndBorder

/-! ### 3. Preprocessing matrix $B$ (`\label{matrix}`) and Newton basis of $\Xi'$ -/

section PreprocessMatrix

/-- Preprocessing evaluation matrix $B = (q_i(\xi^{(j)}))$ (`\label{matrix}`, line 1023) for
`H' : HorizontalIndexing Ξ'`, where `q_i = H'.newtonSeq i` and `ξ^{(j)} = H'.pointSeqEquiv j`. -/
noncomputable def preprocessMatrix {F : Type*} [Field F] {Ξ' : Finset (Fin 2 → F)}
    (H' : HorizontalIndexing Ξ') : Matrix (Fin Ξ'.card) (Fin Ξ'.card) F :=
  Matrix.of fun i j ↦ aeval (H'.pointSeqEquiv j).1 (H'.newtonSeq i)

/-- Definitional formula for `preprocessMatrix`. -/
theorem preprocessMatrix_def {F : Type*} [Field F] {Ξ' : Finset (Fin 2 → F)}
    (H' : HorizontalIndexing Ξ') :
    preprocessMatrix H' = Matrix.of fun i j ↦ aeval (H'.pointSeqEquiv j).1 (H'.newtonSeq i) := by
  unfold preprocessMatrix; rfl

@[simp] theorem preprocessMatrix_apply {F : Type*} [Field F] {Ξ' : Finset (Fin 2 → F)}
    (H' : HorizontalIndexing Ξ') (i j : Fin Ξ'.card) :
    preprocessMatrix H' i j = aeval (H'.pointSeqEquiv j).1 (H'.newtonSeq i) := by
  rw [preprocessMatrix_def, Matrix.of_apply]

/-- Diagonal entries of `preprocessMatrix H'` equal `1`. -/
theorem preprocessMatrix_diag {F : Type*} [Field F] {Ξ' : Finset (Fin 2 → F)}
    (H' : HorizontalIndexing Ξ') (i : Fin Ξ'.card) : preprocessMatrix H' i i = 1 := by
  rw [preprocessMatrix_apply]; exact H'.isNewtonBasis_rowLowerSet.aeval_self i

/-- `preprocessMatrix H'` is upper triangular (`\label{matrix}`, line 1032). -/
theorem preprocessMatrix_isUpperTriangular {F : Type*} [Field F] {Ξ' : Finset (Fin 2 → F)}
    (H' : HorizontalIndexing Ξ') : (preprocessMatrix H').IsUpperTriangular := fun _ _ hij ↦ by
  rw [preprocessMatrix_apply]; exact H'.isNewtonBasis_rowLowerSet.aeval_of_lt hij

/-- `preprocessMatrix H'` is upper unitriangular (`\label{matrix}`, line 1032). -/
theorem preprocessMatrix_isUpperUnitriangular {F : Type*} [Field F] {Ξ' : Finset (Fin 2 → F)}
    (H' : HorizontalIndexing Ξ') : (preprocessMatrix H').IsUpperUnitriangular :=
  (Matrix.isUpperUnitriangular_def _).2
    ⟨preprocessMatrix_isUpperTriangular H', preprocessMatrix_diag H'⟩

@[simp] theorem det_preprocessMatrix {F : Type*} [Field F] {Ξ' : Finset (Fin 2 → F)}
    (H' : HorizontalIndexing Ξ') : (preprocessMatrix H').det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (preprocessMatrix_isUpperTriangular H')]
  simp only [preprocessMatrix_diag, Finset.prod_const_one]

/-- For ANY monomial order `m` and any Cartesian set `Ξ'`,
`bivarMonomialSubmodule F (rowLowerSet Ξ') = escalierSubmodule m Ξ'`. -/
theorem bivarMonomialSubmodule_rowLowerSet_eq_escalierSubmodule {F : Type*} [Field F]
    (m : MonomialOrder (Fin 2)) {Ξ' : Finset (Fin 2 → F)} (hcart : IsCartesian Ξ') :
    bivarMonomialSubmodule F (rowLowerSet Ξ') = escalierSubmodule m Ξ' := by
  obtain ⟨A', hA'⟩ := (isCartesian_def Ξ').1 hcart
  rw [hA'.rowLowerSet_eq, hA'.bivarMonomialSubmodule_eq_escalierSubmodule m]

/-- For ANY monomial order `m` and any Cartesian set `Ξ'`, `bivarMonomialSubmodule F (rowLowerSet
Ξ')` is an `m`-degree-reducing interpolation space for `Ξ'`. -/
theorem isDegreeReducingSpace_rowLowerSet_of_isCartesian {F : Type*} [Field F]
    (m : MonomialOrder (Fin 2)) {Ξ' : Finset (Fin 2 → F)} (hcart : IsCartesian Ξ') :
    IsDegreeReducingSpace m Ξ' (bivarMonomialSubmodule F (rowLowerSet Ξ')) := by
  rw [bivarMonomialSubmodule_rowLowerSet_eq_escalierSubmodule m hcart]
  exact isDegreeReducingSpace_escalierSubmodule m Ξ'

/-- For ANY monomial order `m` and any Cartesian set `Ξ'`, `(H'.newtonSeq, H'.pointSeqEquiv)` is
a Newton basis of `escalierSubmodule m Ξ'` (lines 1032–1034). -/
theorem HorizontalIndexing.isNewtonBasis_escalierSubmodule_of_isCartesian {F : Type*} [Field F]
    (m : MonomialOrder (Fin 2)) {Ξ' : Finset (Fin 2 → F)} (H' : HorizontalIndexing Ξ')
    (hcart : IsCartesian Ξ') :
    IsNewtonBasis Ξ' (escalierSubmodule m Ξ') H'.newtonSeq H'.pointSeqEquiv := by
  rw [← bivarMonomialSubmodule_rowLowerSet_eq_escalierSubmodule m hcart]
  exact H'.isNewtonBasis_rowLowerSet

/-- For ANY monomial order `m` and any Cartesian set `Ξ'`, `H'.newtonSeq` spans
`escalierSubmodule m Ξ'`. -/
theorem HorizontalIndexing.span_newtonSeq_eq_escalierSubmodule_of_isCartesian {F : Type*}
    [Field F] (m : MonomialOrder (Fin 2)) {Ξ' : Finset (Fin 2 → F)} (H' : HorizontalIndexing Ξ')
    (hcart : IsCartesian Ξ') :
    Submodule.span F (Set.range H'.newtonSeq) = escalierSubmodule m Ξ' :=
  (H'.isNewtonBasis_escalierSubmodule_of_isCartesian m hcart).span_eq

end PreprocessMatrix

/-! ### 4. Algorithm 4 (`\label{prBM}` GPBM), correctness, and `bivarTdinlex` witness -/

section GPBMAlgorithm

/-- `(reducedGroebnerFinset m Ξ : Set _)` is the unique reduced monic `m`-Gröbner basis of
`vanishingIdeal F ↑Ξ` for every `m : MonomialOrder (Fin 2)` and `Ξ : Finset (Fin 2 → F)`. -/
theorem isReducedGroebnerBasis_reducedGroebnerFinset {F : Type*} [Field F]
    (m : MonomialOrder (Fin 2)) (Ξ : Finset (Fin 2 → F)) :
    m.IsReducedGroebnerBasis (reducedGroebnerFinset m Ξ : Set (MvPolynomial (Fin 2) F))
      (vanishingIdeal F (Ξ : Set (Fin 2 → F))) := by
  classical
  have hcanon :=
    m.isReducedGroebnerBasis_image_minimalCompl (vanishingIdeal F (Ξ : Set (Fin 2 → F)))
  by_cases hΞ : Ξ.Nonempty
  · have h0 : (0 : Fin 2 →₀ ℕ) ∈ m.standardMonomialsFinset Ξ := by
      rw [MonomialOrder.mem_standardMonomialsFinset,
        m.zero_mem_standardMonomials_vanishingIdeal_iff]
      exact Finset.coe_nonempty.2 hΞ
    have hset :
        (((MonomialOrder.monomialBorder (m.standardMonomialsFinset Ξ)).filter
            fun β ↦ Minimal (· ∉ (m.standardMonomialsFinset Ξ : Set (Fin 2 →₀ ℕ))) β :
              Finset (Fin 2 →₀ ℕ)) : Set (Fin 2 →₀ ℕ)) =
          {β | Minimal (· ∉ m.standardMonomials (vanishingIdeal F (Ξ : Set (Fin 2 → F)))) β} := by
      ext β; rw [Finset.mem_coe, Finset.mem_filter, MonomialOrder.coe_standardMonomialsFinset]
      exact ⟨And.right, fun hmin ↦ ⟨MonomialOrder.mem_monomialBorder_of_minimal_notMem h0
        (by simpa [MonomialOrder.coe_standardMonomialsFinset] using hmin), hmin⟩⟩
    rwa [reducedGroebnerFinset_of_nonempty m hΞ, Finset.coe_image, hset]
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.1 hΞ
    have hI_top : vanishingIdeal F ((∅ : Finset (Fin 2 → F)) : Set (Fin 2 → F)) = ⊤ := by
      rw [vanishingIdeal_eq_top_iff]; simp
    have hmin_zero :
        {β : Fin 2 →₀ ℕ |
          Minimal (· ∉ m.standardMonomials (⊤ : Ideal (MvPolynomial (Fin 2) F))) β} = {0} := by
      have hstd_empty : m.standardMonomials (⊤ : Ideal (MvPolynomial (Fin 2) F)) = ∅ :=
        MonomialOrder.standardMonomials_eq_empty_iff.2 rfl
      ext β
      simp only [hstd_empty, Set.mem_empty_iff_false, not_false_eq_true, Minimal,
        Set.mem_singleton_iff, Set.mem_ofPred_eq, true_and]
      exact ⟨fun h ↦ le_bot_iff.1 (h trivial bot_le), fun h _ _ _ ↦ h ▸ bot_le⟩
    rw [hI_top] at hcanon ⊢
    rw [hmin_zero, Set.image_singleton, monomial_zero',
      show m.normalForm (⊤ : Ideal (MvPolynomial (Fin 2) F)) (C 1) = 0 from
        (m.normalForm_eq_zero_iff).2 Submodule.mem_top, map_one, sub_zero] at hcanon
    rwa [reducedGroebnerFinset_empty m, Finset.coe_singleton]

/-- Any finite reduced monic `m`-Gröbner basis `G` of `vanishingIdeal F ↑Ξ` equals
`reducedGroebnerFinset m Ξ`. -/
theorem groebnerFinset_eq_reducedGroebnerFinset {F : Type*} [Field F]
    (m : MonomialOrder (Fin 2)) {Ξ : Finset (Fin 2 → F)}
    {G : Finset (MvPolynomial (Fin 2) F)}
    (hG : m.IsReducedGroebnerBasis (G : Set (MvPolynomial (Fin 2) F))
      (vanishingIdeal F (Ξ : Set (Fin 2 → F)))) :
    G = reducedGroebnerFinset m Ξ :=
  Finset.coe_injective <| (m.eq_image_minimalCompl_of_isReducedGroebnerBasis hG).trans
    (m.eq_image_minimalCompl_of_isReducedGroebnerBasis
      (isReducedGroebnerBasis_reducedGroebnerFinset m Ξ)).symm

/-- Preprocessed initial state (`GPBM2`–`GPBM3`) for Algorithm 4 (`\label{prBM}` GPBM) seeded from
`H' : HorizontalIndexing Ξ'`. -/
noncomputable def gpbmInit {F : Type*} [Field F] {Ξ' : Finset (Fin 2 → F)}
    (H' : HorizontalIndexing Ξ') : BuchbergerMollerState (Fin 2) F :=
  bmPreprocessedInit (rowLowerSet Ξ')
    (List.ofFn fun r ↦ (H'.pointSeqEquiv r).1) (List.ofFn H'.newtonSeq)

/-- Definitional formula for `gpbmInit`. -/
theorem gpbmInit_def {F : Type*} [Field F] {Ξ' : Finset (Fin 2 → F)}
    (H' : HorizontalIndexing Ξ') :
    gpbmInit H' = bmPreprocessedInit (rowLowerSet Ξ')
      (List.ofFn fun r ↦ (H'.pointSeqEquiv r).1) (List.ofFn H'.newtonSeq) := by
  unfold gpbmInit; rfl

@[simp] theorem gpbmInit_groebner {F : Type*} [Field F] {Ξ' : Finset (Fin 2 → F)}
    (H' : HorizontalIndexing Ξ') : (gpbmInit H').groebner = ∅ := by
  rw [gpbmInit_def, bmPreprocessedInit_def]

@[simp] theorem gpbmInit_escalier {F : Type*} [Field F] {Ξ' : Finset (Fin 2 → F)}
    (H' : HorizontalIndexing Ξ') : (gpbmInit H').escalier = rowLowerSet Ξ' := by
  rw [gpbmInit_def, bmPreprocessedInit_def]

@[simp] theorem gpbmInit_pivots {F : Type*} [Field F] {Ξ' : Finset (Fin 2 → F)}
    (H' : HorizontalIndexing Ξ') :
    (gpbmInit H').pivots = List.ofFn fun r ↦ (H'.pointSeqEquiv r).1 := by
  rw [gpbmInit_def, bmPreprocessedInit_def]

@[simp] theorem gpbmInit_newton {F : Type*} [Field F] {Ξ' : Finset (Fin 2 → F)}
    (H' : HorizontalIndexing Ξ') : (gpbmInit H').newton = List.ofFn H'.newtonSeq := by
  rw [gpbmInit_def, bmPreprocessedInit_def]

@[simp] theorem gpbmInit_border {F : Type*} [Field F] {Ξ' : Finset (Fin 2 → F)}
    (H' : HorizontalIndexing Ξ') :
    (gpbmInit H').border = MonomialOrder.monomialBorder (rowLowerSet Ξ') := by
  rw [gpbmInit_def, bmPreprocessedInit_def]

/-- Complete execution of Algorithm 4 (`\label{prBM}` GPBM) from `gpbmInit H'` on `enumΞ` under
an arbitrary bivariate monomial order `m`. -/
noncomputable def gpbmRun {F : Type*} [Field F] (m : MonomialOrder (Fin 2))
    {Ξ' : Finset (Fin 2 → F)} (H' : HorizontalIndexing Ξ') (enumΞ : List (Fin 2 → F)) :
    BuchbergerMollerState (Fin 2) F :=
  m.bmRun enumΞ (gpbmInit H')

/-- Definitional formula for `gpbmRun`. -/
theorem gpbmRun_def {F : Type*} [Field F] (m : MonomialOrder (Fin 2))
    {Ξ' : Finset (Fin 2 → F)} (H' : HorizontalIndexing Ξ') (enumΞ : List (Fin 2 → F)) :
    gpbmRun m H' enumΞ = m.bmRun enumΞ (gpbmInit H') := by
  unfold gpbmRun; rfl

private lemma gpbm_init_hypotheses {F : Type*} [Field F] (m : MonomialOrder (Fin 2))
    {Ξ' : Finset (Fin 2 → F)} (hcart : IsCartesian Ξ') (H' : HorizontalIndexing Ξ') :
    (∀ x, x ∈ (List.ofFn fun r : Fin Ξ'.card ↦ (H'.pointSeqEquiv r).1) ↔ x ∈ Ξ') ∧
      IsDegreeReducingSpace m Ξ'
        (restrictSupport F ((rowLowerSet Ξ' : Finset (Fin 2 →₀ ℕ)) : Set (Fin 2 →₀ ℕ))) ∧
      (List.ofFn fun r : Fin Ξ'.card ↦ (H'.pointSeqEquiv r).1).length =
        (List.ofFn H'.newtonSeq).length ∧
      (∀ j : Fin (List.ofFn H'.newtonSeq).length,
        (List.ofFn H'.newtonSeq)[j.1] ∈
          restrictSupport F ((rowLowerSet Ξ' : Finset (Fin 2 →₀ ℕ)) : Set (Fin 2 →₀ ℕ))) ∧
      (∀ i j : Fin (List.ofFn fun r : Fin Ξ'.card ↦ (H'.pointSeqEquiv r).1).length, i ≤ j →
        aeval (List.ofFn fun r : Fin Ξ'.card ↦ (H'.pointSeqEquiv r).1)[i.1]
            ((List.ofFn H'.newtonSeq)[j.1]'(by simpa using j.2)) =
          if i = j then 1 else 0) := by
  refine ⟨fun x ↦ ?_, ?_, by simp, fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [List.mem_ofFn]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (H'.pointSeqEquiv r).2, fun hx ↦
      ⟨H'.pointSeqEquiv.symm ⟨x, hx⟩,
        congrArg Subtype.val (H'.pointSeqEquiv.apply_symm_apply ⟨x, hx⟩)⟩⟩
  · rw [← bivarMonomialSubmodule_def]
    exact isDegreeReducingSpace_rowLowerSet_of_isCartesian m hcart
  · rw [List.getElem_ofFn, ← bivarMonomialSubmodule_def]
    exact H'.isNewtonBasis_rowLowerSet.mem_submodule ⟨j.1, by simpa using j.2⟩
  · have hi' : i.1 < Ξ'.card := by simpa using i.2
    have hj' : j.1 < Ξ'.card := by simpa using j.2
    rw [List.getElem_ofFn, List.getElem_ofFn]
    simpa [Fin.ext_iff] using H'.isNewtonBasis_rowLowerSet.aeval_le (i := ⟨i.1, hi'⟩)
      (j := ⟨j.1, hj'⟩) hij

/-- Each non-halted step of Algorithm 4 (`\label{prBM}` GPBM) strictly decreases both the
lexicographic measure `(Ξ.card - S.escalier.card, S.border.card)` and `bmStepBound`. -/
theorem gpbm_step_measure_lt {F : Type*} [Field F] (m : MonomialOrder (Fin 2))
    {Ξ Ξ' : Finset (Fin 2 → F)} {H' : HorizontalIndexing Ξ'} {enumΞ : List (Fin 2 → F)}
    (henum : ∀ x, x ∈ enumΞ ↔ x ∈ Ξ) (hsub : Ξ' ⊆ Ξ) (hne : Ξ'.Nonempty)
    (hcart : IsCartesian Ξ') (k : ℕ)
    (hL : (((m.bmStep enumΞ)^[k] (gpbmInit H')).border).Nonempty) :
    let S_k := (m.bmStep enumΞ)^[k] (gpbmInit H')
    let S_next := (m.bmStep enumΞ)^[k + 1] (gpbmInit H')
    Prod.Lex (· < ·) (· < ·)
      (Ξ.card - S_next.escalier.card, S_next.border.card)
      (Ξ.card - S_k.escalier.card, S_k.border.card) ∧
      bmStepBound (Fin 2) Ξ S_next < bmStepBound (Fin 2) Ξ S_k := by
  obtain ⟨hpiv_mem, hN₀, hlen₀, hQ₀_supp, hQ₀_tri⟩ := gpbm_init_hypotheses m hcart H'
  rw [gpbmInit_def] at hL ⊢
  exact m.bmStep_measure_lt_of_preprocessed henum hsub hne hpiv_mem hN₀ hlen₀ hQ₀_supp hQ₀_tri
    k hL

/-- **GPBM Correctness Theorem (`\label{prBM}`):** for ANY field `F`, ANY monomial order `m`,
ANY nonempty Cartesian subset `Ξ' ⊆ Ξ`, and ANY `IsPreprocessOrdered` enumeration `enumΞ` of `Ξ`,
`gpbmRun m H' enumΞ` halts and computes the unique reduced monic `m`-Gröbner basis, the
monomial escalier extending `rowLowerSet Ξ'`, and a unitriangular Newton basis of
`escalierSubmodule m Ξ` extending `H'.newtonSeq` with `m`-increasing tail degrees. -/
theorem gpbmRun_correct {F : Type*} [Field F] (m : MonomialOrder (Fin 2))
    {Ξ Ξ' : Finset (Fin 2 → F)} {H' : HorizontalIndexing Ξ'} {enumΞ : List (Fin 2 → F)}
    (hsub : Ξ' ⊆ Ξ) (hne : Ξ'.Nonempty) (hcart : IsCartesian Ξ')
    (hord : IsPreprocessOrdered Ξ Ξ' H' enumΞ) :
    let S_out := gpbmRun m H' enumΞ
    S_out.border = ∅ ∧
    m.IsReducedGroebnerBasis (S_out.groebner : Set (MvPolynomial (Fin 2) F))
      (vanishingIdeal F (Ξ : Set (Fin 2 → F))) ∧
    S_out.groebner = reducedGroebnerFinset m Ξ ∧
    (∀ g ∈ S_out.groebner, ∀ h ∈ S_out.groebner, h ≠ g → ¬ m.degree h ≤ m.degree g) ∧
    S_out.escalier = m.standardMonomialsFinset Ξ ∧ rowLowerSet Ξ' ⊆ S_out.escalier ∧
    (List.ofFn fun r : Fin Ξ'.card ↦ (H'.pointSeqEquiv r).1) <+: S_out.pivots ∧
    List.ofFn H'.newtonSeq <+: S_out.newton ∧ S_out.pivots.Nodup ∧
    (∀ x, x ∈ S_out.pivots ↔ x ∈ Ξ) ∧ S_out.pivots.length = Ξ.card ∧
    Submodule.span F {q | q ∈ S_out.newton} = escalierSubmodule m Ξ ∧
    ∃ (hlen : S_out.pivots.length = S_out.newton.length)
      (hnodup : S_out.pivots.Nodup) (hmem : ∀ x, x ∈ S_out.pivots ↔ x ∈ Ξ)
      (hpiv_le : Ξ'.card ≤ S_out.newton.length),
      IsNewtonBasis Ξ (escalierSubmodule m Ξ)
        (fun j : Fin S_out.pivots.length ↦ S_out.newton[j.1]'(hlen ▸ j.2))
        (pivotsEquivOfNodup hnodup hmem) ∧
      (∀ i j : Fin S_out.pivots.length, i ≤ j →
        aeval S_out.pivots[i.1] (S_out.newton[j.1]'(hlen ▸ j.2)) = if i = j then 1 else 0) ∧
      (∀ s₁ s₂ : ℕ, (hlt : s₁ < s₂) → (hs₂ : Ξ'.card + s₂ < S_out.newton.length) →
        m.degree (S_out.newton[Ξ'.card + s₁]'(lt_trans (Nat.add_lt_add_left hlt _) hs₂)) ≺[m]
          m.degree S_out.newton[Ξ'.card + s₂]) ∧
      (∀ s : ℕ, (hs : Ξ'.card + s < S_out.newton.length) →
        m.degree S_out.newton[Ξ'.card + s] ∉ rowLowerSet Ξ' ∧
          m.degree S_out.newton[Ξ'.card + s] ∈ m.standardMonomialsFinset Ξ) ∧
      Disjoint (rowLowerSet Ξ')
        ((Finset.univ : Finset (Fin (S_out.newton.length - Ξ'.card))).image
          (fun s ↦ m.degree (S_out.newton[Ξ'.card + s.1]'(by omega)))) ∧
      m.standardMonomialsFinset Ξ = rowLowerSet Ξ' ∪
        ((Finset.univ : Finset (Fin (S_out.newton.length - Ξ'.card))).image
          (fun s ↦ m.degree (S_out.newton[Ξ'.card + s.1]'(by omega)))) := by
  classical
  have henum : ∀ x, x ∈ enumΞ ↔ x ∈ Ξ := ((isPreprocessOrdered_iff _ _ _ _).1 hord).2.1
  obtain ⟨hpiv_mem, hN₀, hlen₀, hQ₀_supp, hQ₀_tri⟩ := gpbm_init_hypotheses m hcart H'
  have hmain := m.bmRun_preprocessed_correct henum hsub hne hpiv_mem hN₀ hlen₀ hQ₀_supp hQ₀_tri
  dsimp only at hmain
  obtain ⟨hbord, hRGB, hanti, hesc, hpiv_pre, hnew_pre, hpiv_nodup, hpiv_mem_out, hpiv_len,
    hspan, hlen_out, hnodup_out, hmem_out, hpiv_le, hNB, htri_out, hmono, hdeg_mem, hdisj,
    hunion⟩ := hmain
  have hlen_piv : (List.ofFn fun r : Fin Ξ'.card ↦ (H'.pointSeqEquiv r).1).length = Ξ'.card :=
    List.length_ofFn
  simp only [hlen_piv] at hpiv_le hmono hdeg_mem
  let S_out := gpbmRun m H' enumΞ
  have himg_eq :
      ((Finset.univ : Finset (Fin (S_out.newton.length -
          (List.ofFn fun r : Fin Ξ'.card ↦ (H'.pointSeqEquiv r).1).length))).image
        (fun s ↦ m.degree (S_out.newton[
          (List.ofFn fun r : Fin Ξ'.card ↦ (H'.pointSeqEquiv r).1).length + s.1]'(by omega)))) =
      ((Finset.univ : Finset (Fin (S_out.newton.length - Ξ'.card))).image
        (fun s ↦ m.degree (S_out.newton[Ξ'.card + s.1]'(by omega)))) := by
    ext α; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨⟨s.1, by omega⟩, by simpa [hlen_piv] using hs⟩,
      fun ⟨s, hs⟩ ↦ ⟨⟨s.1, by omega⟩, by simpa [hlen_piv] using hs⟩⟩
  have hdisj' : Disjoint (rowLowerSet Ξ')
      ((Finset.univ : Finset (Fin (S_out.newton.length - Ξ'.card))).image
        (fun s ↦ m.degree (S_out.newton[Ξ'.card + s.1]'(by omega)))) := by
    rw [← himg_eq]; exact hdisj
  have hunion' : m.standardMonomialsFinset Ξ = rowLowerSet Ξ' ∪
      ((Finset.univ : Finset (Fin (S_out.newton.length - Ξ'.card))).image
        (fun s ↦ m.degree (S_out.newton[Ξ'.card + s.1]'(by omega)))) := by
    rw [← himg_eq]; exact hunion
  exact ⟨hbord, hRGB, groebnerFinset_eq_reducedGroebnerFinset m hRGB, hanti, hesc,
    hesc ▸ (gpbm_escalier_subset m hcart hsub).2, hpiv_pre, hnew_pre, hpiv_nodup, hpiv_mem_out,
    hpiv_len, hspan, hlen_out, hnodup_out, hmem_out, hpiv_le, hNB, htri_out, hmono, hdeg_mem,
    hdisj', hunion'⟩

/-- **End-to-end GPBM + MCS Correctness Corollary:** for ANY field `F`, ANY monomial order `m`,
and ANY nonempty finite point set `Ξ : Finset (Fin 2 → F)`, seeding `gpbmRun` from Algorithm MCS's
output `Ξ' := maxCartesianSubset Ξ` produces an upper-unitriangular preprocessing matrix `B` with
`B.det = 1`, a valid `IsPreprocessOrdered` enumeration `enumΞ`, the unique reduced `m`-Gröbner
basis of `vanishingIdeal F ↑Ξ`, the escalier extending `rowLowerSet Ξ'`, and a Newton basis of
`escalierSubmodule m Ξ` extending `H'.newtonSeq`. -/
theorem gpbm_with_mcs_correct {F : Type*} [Field F] (m : MonomialOrder (Fin 2))
    {Ξ : Finset (Fin 2 → F)} (hΞ : Ξ.Nonempty) :
    let Ξ' := maxCartesianSubset Ξ
    IsMaximalCartesianSubset Ξ Ξ' ∧ Ξ'.Nonempty ∧
      ∃ (H' : HorizontalIndexing Ξ') (enumΞ : List (Fin 2 → F)),
        IsPreprocessOrdered Ξ Ξ' H' enumΞ ∧ (preprocessMatrix H').det = 1 ∧
        let S_out := gpbmRun m H' enumΞ
        S_out.border = ∅ ∧
        m.IsReducedGroebnerBasis (S_out.groebner : Set (MvPolynomial (Fin 2) F))
          (vanishingIdeal F (Ξ : Set (Fin 2 → F))) ∧
        S_out.groebner = reducedGroebnerFinset m Ξ ∧
        S_out.escalier = m.standardMonomialsFinset Ξ ∧ rowLowerSet Ξ' ⊆ S_out.escalier ∧
        (List.ofFn fun r ↦ (H'.pointSeqEquiv r).1) <+: S_out.pivots ∧
        List.ofFn H'.newtonSeq <+: S_out.newton ∧ S_out.pivots.Nodup ∧
        (∀ x, x ∈ S_out.pivots ↔ x ∈ Ξ) ∧ S_out.pivots.length = Ξ.card ∧
        Submodule.span F {q | q ∈ S_out.newton} = escalierSubmodule m Ξ := by
  classical
  dsimp only
  set Ξ' := maxCartesianSubset Ξ
  have hmax : IsMaximalCartesianSubset Ξ Ξ' := isMaximalCartesianSubset_maxCartesianSubset Ξ
  have hne : Ξ'.Nonempty := maxCartesianSubset_nonempty hΞ
  obtain ⟨H'⟩ := nonempty_horizontalIndexing Ξ'
  obtain ⟨enumΞ, hord⟩ := exists_isPreprocessOrdered (H' := H') hmax.subset
  obtain ⟨hbord, hRGB, hred, _, hesc, hsub_esc, hpiv_pre, hnew_pre, hnodup, hmem, hlen, hspan,
    _⟩ := gpbmRun_correct m hmax.subset hne hmax.isCartesian hord
  exact ⟨hmax, hne, H', enumΞ, hord, det_preprocessMatrix H', hbord, hRGB, hred, hesc, hsub_esc,
    hpiv_pre, hnew_pre, hnodup, hmem, hlen, hspan⟩

/-- Concrete `bivarTdinlex` GPBM witness on `eg111AmbientPoints` (`9` points in `ℚ²`) seeded from
its maximal Cartesian subset `eg111MaxSub1` (`7` points), verifying `IsPreprocessOrdered`,
`(preprocessMatrix H').det = 1`, `gpbmRun_correct`, and equality with
`reducedGroebnerFinset bivarTdinlex eg111AmbientPoints`. -/
theorem gpbm_tdinlex_eg111_witness :
    ∃ (H' : HorizontalIndexing eg111MaxSub1) (enumΞ : List (Fin 2 → ℚ)),
      IsPreprocessOrdered eg111AmbientPoints eg111MaxSub1 H' enumΞ ∧
      (preprocessMatrix H').det = 1 ∧
      let S_out := gpbmRun bivarTdinlex H' enumΞ
      S_out.border = ∅ ∧
      bivarTdinlex.IsReducedGroebnerBasis (S_out.groebner : Set (MvPolynomial (Fin 2) ℚ))
        (vanishingIdeal ℚ (eg111AmbientPoints : Set (Fin 2 → ℚ))) ∧
      S_out.groebner = reducedGroebnerFinset bivarTdinlex eg111AmbientPoints ∧
      S_out.escalier = bivarTdinlex.standardMonomialsFinset eg111AmbientPoints ∧
      rowLowerSet eg111MaxSub1 ⊆ S_out.escalier ∧
      (rowLowerSet eg111MaxSub1).card = 7 ∧ S_out.escalier.card = 9 ∧
      (List.ofFn fun r ↦ (H'.pointSeqEquiv r).1) <+: S_out.pivots ∧
      List.ofFn H'.newtonSeq <+: S_out.newton ∧
      Submodule.span ℚ {q | q ∈ S_out.newton} =
        escalierSubmodule bivarTdinlex eg111AmbientPoints := by
  have hmax := isMaximalCartesianSubset_eg111MaxSub1
  have hne : eg111MaxSub1.Nonempty := Finset.card_pos.1 (by rw [card_eg111MaxSub1]; omega)
  obtain ⟨H'⟩ := nonempty_horizontalIndexing eg111MaxSub1
  obtain ⟨enumΞ, hord⟩ := exists_isPreprocessOrdered (H' := H') hmax.subset
  obtain ⟨hbord, hRGB, hred, _, hesc, hsub_esc, hpiv_pre, hnew_pre, _, _, _, hspan, _⟩ :=
    gpbmRun_correct bivarTdinlex hmax.subset hne hmax.isCartesian hord
  exact ⟨H', enumΞ, hord, det_preprocessMatrix H', hbord, hRGB, hred, hesc, hsub_esc,
    by rw [card_rowLowerSet, card_eg111MaxSub1],
    by rw [hesc, bivarTdinlex.card_standardMonomialsFinset, card_eg111AmbientPoints],
    hpiv_pre, hnew_pre, hspan⟩

end GPBMAlgorithm

end Papers.arxiv_1001_1186
