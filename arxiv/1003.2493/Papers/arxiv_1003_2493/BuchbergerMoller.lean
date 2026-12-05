module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian Dong, Xiaoying Wang, Shugong Zhang,
   Peng Li, "Bivariate Quasi-Tower Sets and Their Associated Lagrange Interpolation Bases",
   arXiv:1003.2493 (v2), https://arxiv.org/abs/1003.2493v2. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced
import Mathlib.Data.Finset.Sort

/-!
# The Buchberger–Möller Algorithm and Warm-Start Border Reduction

This module formalizes the classical Buchberger–Möller algorithm on finite sets of distinct points
in $\mathbb{F}^d$ under standard Lean axioms, together with the pivot-normalized degree-reducing
interpolation Newton basis and warm-start border reduction against an upper-unitriangular
evaluation matrix.

## Main declarations

* `Papers.arxiv_1003_2493.BMState`, `Papers.arxiv_1003_2493.bmInit`,
  `Papers.arxiv_1003_2493.bmReduceVec`, `Papers.arxiv_1003_2493.bmStep`,
  `Papers.arxiv_1003_2493.bmLoop`, `Papers.arxiv_1003_2493.bmAlgorithm`: step-by-step model and
  well-founded execution of the classical Buchberger–Möller algorithm.
* `Papers.arxiv_1003_2493.bmAlgorithm_isReducedGroebnerBasis`,
  `Papers.arxiv_1003_2493.bmAlgorithm_standardMonomials`,
  `Papers.arxiv_1003_2493.bmAlgorithm_escalier_length`,
  `Papers.arxiv_1003_2493.bmAlgorithm_escalier_pairwise`,
  `Papers.arxiv_1003_2493.bmAlgorithm_newton_length`,
  `Papers.arxiv_1003_2493.bmAlgorithm_newton_monic_degree_support`: full correctness of
  `bmAlgorithm` producing the reduced Gröbner basis of `MvPolynomial.vanishingIdeal`, the Gröbner
  escalier `MonomialOrder.standardMonomials`, and the monic Newton-like basis polynomials.
* `Papers.arxiv_1003_2493.bmPivotPerm`, `Papers.arxiv_1003_2493.bmNormalizedBasis`,
  `Papers.arxiv_1003_2493.bmNormalizedBasis_eval_le`,
  `Papers.arxiv_1003_2493.bmNormalizedBasis_strictMono`,
  `Papers.arxiv_1003_2493.span_bmNormalizedBasis`: pivot-normalized Newton basis satisfying the
  upper-unitriangular interpolation property and spanning the standard-monomial subspace.
* `Papers.arxiv_1003_2493.borderExp`, `Papers.arxiv_1003_2493.bmEvalMatrix`,
  `Papers.arxiv_1003_2493.bmWarmStartState`, `Papers.arxiv_1003_2493.bmWarmStartReduce`,
  `Papers.arxiv_1003_2493.bmWarmStartReduce_isReducedGroebnerBasis`,
  `Papers.arxiv_1003_2493.bmWarmStartReduce_eq_bmAlgorithm_fst`: warm-start border reduction
  producing the reduced Gröbner basis without entering the escalier-extension branch.

## Source correspondence

Corresponds to `DWZL2010.tex`:
* Section 1: `bmNormalizedBasis`, `bmNormalizedBasis_eval_le`,
  `bmNormalizedBasis_strictMono`, `span_bmNormalizedBasis`.
* Section 5, Algorithm 1 (steps `BM1`–`BM5`, lines 904–940): `BMState`, `bmInit`,
  `bmReduceVec`, `bmStep`, `bmLoop`, `bmAlgorithm`, `bmAlgorithm_isReducedGroebnerBasis`,
  `bmAlgorithm_standardMonomials`.
* Section 5, Algorithm 2 (steps `QTBM3`–`QTBM5`, lines 960–974): `borderExp`,
  `bmEvalMatrix`, `bmWarmStartState`, `bmWarmStartReduce`, `bmLoop_warmStart_preserves_NQB`,
  `bmWarmStartReduce_isReducedGroebnerBasis`.

## Formalization notes

See `Papers/arxiv_1003_2493/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1003_2493

open scoped MonomialOrder

/-! ### Vanishing Ideals, Indicator Polynomials, and Monic Remainder Helpers -/

section Helpers

variable {F : Type*} [Field F] {d μ : ℕ}

private theorem mem_vanishingIdeal_range_iff (ξ : Fin μ ↪ (Fin d → F))
    (p : MvPolynomial (Fin d) F) :
    p ∈ MvPolynomial.vanishingIdeal F (Set.range ξ) ↔ ∀ k, MvPolynomial.eval (ξ k) p = 0 := by
  simp [MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.aeval_def, MvPolynomial.eval_eq']

private noncomputable def bmSepCoord {α : Type*} (ξ : Fin μ ↪ (Fin d → α)) {k₀ k : Fin μ}
    (hne : k ≠ k₀) : Fin d := Classical.choose (Function.ne_iff.1 (ξ.injective.ne hne))

private theorem bmSepCoord_spec {α : Type*} (ξ : Fin μ ↪ (Fin d → α)) {k₀ k : Fin μ}
    (hne : k ≠ k₀) : ξ k (bmSepCoord ξ hne) ≠ ξ k₀ (bmSepCoord ξ hne) :=
  Classical.choose_spec (Function.ne_iff.1 (ξ.injective.ne hne))

private noncomputable def bmIndicatorPoly (ξ : Fin μ ↪ (Fin d → F)) (k₀ : Fin μ) :
    MvPolynomial (Fin d) F :=
  ∏ k : {k : Fin μ // k ≠ k₀},
    MvPolynomial.C (ξ k₀ (bmSepCoord ξ k.2) - ξ k.1 (bmSepCoord ξ k.2))⁻¹ *
      (MvPolynomial.X (bmSepCoord ξ k.2) - MvPolynomial.C (ξ k.1 (bmSepCoord ξ k.2)))

private theorem eval_bmIndicatorPoly (ξ : Fin μ ↪ (Fin d → F)) (k₀ k : Fin μ) :
    MvPolynomial.eval (ξ k) (bmIndicatorPoly ξ k₀) = if k = k₀ then 1 else 0 := by
  classical
  unfold bmIndicatorPoly; rw [map_prod]; split_ifs with hkk₀
  · subst hkk₀; exact Finset.prod_eq_one fun j _ ↦ by
      simp [inv_mul_cancel₀ (sub_ne_zero.2 (bmSepCoord_spec ξ j.2).symm)]
  · exact Finset.prod_eq_zero (Finset.mem_univ ⟨k, hkk₀⟩) (by simp)

private noncomputable def bmVanishingNF (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F))
    (p : MvPolynomial (Fin d) F) : MvPolynomial (Fin d) F :=
  let I := MvPolynomial.vanishingIdeal F (Set.range ξ)
  (m.isGroebnerBasis_self I).normalForm
    (fun _ _ hp ↦ m.isUnit_leadingCoeff.2 hp) p

private theorem bmVanishingNF_mem_restrictSupport (m : MonomialOrder (Fin d))
    (ξ : Fin μ ↪ (Fin d → F)) (p : MvPolynomial (Fin d) F) :
    bmVanishingNF m ξ p ∈ MvPolynomial.restrictSupport F
      (m.standardMonomials (MvPolynomial.vanishingIdeal F (Set.range ξ))) :=
  (m.isGroebnerBasis_self _).normalForm_mem_restrictSupport
    (fun _ _ hp ↦ m.isUnit_leadingCoeff.2 hp) p

private theorem sub_bmVanishingNF_mem (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F))
    (p : MvPolynomial (Fin d) F) :
    p - bmVanishingNF m ξ p ∈ MvPolynomial.vanishingIdeal F (Set.range ξ) :=
  (m.isGroebnerBasis_self _).sub_normalForm_mem (fun _ _ hp ↦ m.isUnit_leadingCoeff.2 hp) p

private theorem zero_mem_standardMonomials_vanishingIdeal (m : MonomialOrder (Fin d))
    (ξ : Fin μ ↪ (Fin d → F)) (hμ : 0 < μ) :
    (0 : Fin d →₀ ℕ) ∈ m.standardMonomials (MvPolynomial.vanishingIdeal F (Set.range ξ)) := by
  rw [MonomialOrder.mem_standardMonomials_iff]; intro p hp hp0 hle
  have hdeg0 : m.degree p = 0 := le_bot_iff.1 hle
  have hsupp : ∀ c ∈ p.support, c = 0 := fun c hc ↦
    m.toSyn.injective (le_antisymm (hdeg0 ▸ m.le_degree hc) (m.toSyn_monotone bot_le))
  have hpC : p = MvPolynomial.C (p.coeff 0) := by
    ext c; rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [MvPolynomial.coeff_C]; split_ifs with h0
      · exact absurd h0.symm hc
      · exact MvPolynomial.notMem_support_iff.1 fun hmem ↦ hc (hsupp c hmem)
  have hev := (mem_vanishingIdeal_range_iff ξ p).1 hp ⟨0, hμ⟩
  rw [hpC, MvPolynomial.eval_C] at hev; exact hp0 (by rw [hpC, hev, map_zero])

private theorem monic_monomial_sub_aux (m : MonomialOrder (Fin d))
    {t : Fin d →₀ ℕ} {r : MvPolynomial (Fin d) F} (htr : t ∉ r.support)
    (hdeg_of : MvPolynomial.monomial t (1 : F) - r ≠ 0 →
      t ∈ (MvPolynomial.monomial t (1 : F) - r).support →
      m.degree (MvPolynomial.monomial t (1 : F) - r) = t) :
    m.degree (MvPolynomial.monomial t (1 : F) - r) = t ∧
      m.Monic (MvPolynomial.monomial t (1 : F) - r) := by
  have hcoeff : (MvPolynomial.monomial t (1 : F) - r).coeff t = 1 := by
    simp [MvPolynomial.notMem_support_iff.1 htr]
  have hne : MvPolynomial.monomial t (1 : F) - r ≠ 0 := fun h0 ↦ by simp [h0] at hcoeff
  have hdeg := hdeg_of hne (MvPolynomial.mem_support_iff.2 (by rw [hcoeff]; exact one_ne_zero))
  exact ⟨hdeg, by rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, hdeg, hcoeff]⟩

private theorem monic_monomial_sub_of_support_lt (m : MonomialOrder (Fin d))
    {t : Fin d →₀ ℕ} {r : MvPolynomial (Fin d) F} (hr : ∀ c ∈ r.support, c ≺[m] t) :
    m.degree (MvPolynomial.monomial t (1 : F) - r) = t ∧
      m.Monic (MvPolynomial.monomial t (1 : F) - r) := by
  classical
  refine monic_monomial_sub_aux m (fun hc ↦ lt_irrefl _ (hr t hc)) fun _ ht_mem ↦
    m.toSyn.injective (le_antisymm (m.degree_le_iff.2 fun c hc ↦ ?_) (m.le_degree ht_mem))
  rcases Finset.mem_union.1 (MvPolynomial.support_sub _ _ _ hc) with hc' | hc'
  · rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hc')]
  · exact (hr c hc').le

private theorem monic_monomial_sub_of_notMem_standardMonomials (m : MonomialOrder (Fin d))
    {I : Ideal (MvPolynomial (Fin d) F)} {t : Fin d →₀ ℕ} {r : MvPolynomial (Fin d) F}
    (ht : t ∉ m.standardMonomials I)
    (hr : r ∈ MvPolynomial.restrictSupport F (m.standardMonomials I))
    (hmem : MvPolynomial.monomial t 1 - r ∈ I) :
    m.degree (MvPolynomial.monomial t 1 - r) = t ∧ m.Monic (MvPolynomial.monomial t 1 - r) := by
  classical
  refine monic_monomial_sub_aux m (fun hc ↦ ht ((MvPolynomial.mem_restrictSupport_iff F).1 hr hc))
    fun hne _ ↦ ?_
  rcases Finset.mem_union.1 (MvPolynomial.support_sub _ _ _ (m.degree_mem_support hne)) with hc | hc
  · exact Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hc)
  · exact absurd le_rfl (MonomialOrder.mem_standardMonomials_iff.1
      ((MvPolynomial.mem_restrictSupport_iff F).1 hr hc) _ hmem hne)

private theorem restrictSupport_le_span_of_forall_monomial_mem
    {S : Set (Fin d →₀ ℕ)} {T : Set (MvPolynomial (Fin d) F)}
    (h : ∀ s ∈ S, MvPolynomial.monomial s (1 : F) ∈ Submodule.span F T) :
    MvPolynomial.restrictSupport F S ≤ Submodule.span F T := fun p hp ↦ by
  rw [p.as_sum]; refine Submodule.sum_mem _ fun c hc ↦ ?_
  have hsmul : MvPolynomial.monomial c (p.coeff c) = p.coeff c • MvPolynomial.monomial c 1 := by
    simp [MvPolynomial.smul_monomial]
  rw [hsmul]; exact Submodule.smul_mem _ _ (h c ((MvPolynomial.mem_restrictSupport_iff F).1 hp hc))

private theorem forall₂_mem_left {α β : Type*} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => cases hx
  | cons hr _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, hry⟩ := ih hx'; exact ⟨y, List.mem_cons_of_mem _ hy, hry⟩

private theorem forall₂_append {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) :
    List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hr _ ih => exact List.Forall₂.cons hr ih

private theorem list_eq_of_perm_of_pairwise_lt {α : Type*} [LinearOrder α]
    {l₁ l₂ : List α} (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hp : l₁.Perm l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact absurd hp.symm (by simp)
    | cons b t₂ =>
      obtain ⟨ha_lt, ht₁⟩ := List.pairwise_cons.1 h₁
      obtain ⟨hb_lt, ht₂⟩ := List.pairwise_cons.1 h₂
      have hab : a = b := by
        rcases List.mem_cons.1 (hp.subset List.mem_cons_self) with rfl | hat₂
        · rfl
        · rcases List.mem_cons.1 (hp.symm.subset List.mem_cons_self) with rfl | hbt₁
          · rfl
          · exact absurd ((hb_lt a hat₂).trans (ha_lt b hbt₁)) (lt_irrefl b)
      subst hab; rw [ih ht₁ ht₂ (List.Perm.cons_inv hp)]

private theorem isReducedGroebnerBasis_of_bmList (m : MonomialOrder (Fin d))
    {I : Ideal (MvPolynomial (Fin d) F)} {G : List (MvPolynomial (Fin d) F)}
    (hpw : G.Pairwise fun g₁ g₂ ↦ m.degree g₁ ≺[m] m.degree g₂ ∧ ¬ m.degree g₁ ≤ m.degree g₂)
    (hG : ∀ g ∈ G, g ∈ I ∧ m.Monic g ∧
      g - MvPolynomial.monomial (m.degree g) 1 ∈
        MvPolynomial.restrictSupport F (m.standardMonomials I))
    (hcov : ∀ α : Fin d →₀ ℕ, α ∉ m.standardMonomials I → ∃ g ∈ G, m.degree g ≤ α) :
    m.IsReducedGroebnerBasis {g | g ∈ G} I where
  isGroebnerBasis := (MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree fun g hg _ ↦
    by rw [(hG g hg).2.1.leadingCoeff_eq_one]; exact isUnit_one).2
    ⟨fun g hg ↦ (hG g hg).1, fun p hp hp0 ↦
      let ⟨g, hg, hle⟩ := hcov (m.degree p) fun hstd ↦
        MonomialOrder.mem_standardMonomials_iff.1 hstd p hp hp0 le_rfl
      ⟨g, hg, (hG g hg).2.1.ne_zero, hle⟩⟩
  ne_zero g hg := (hG g hg).2.1.ne_zero
  monic g hg := (hG g hg).2.1
  not_degree_le g hg c hc h hh hne hle := by
    rcases eq_or_ne c (m.degree g) with rfl | hc_ne
    · have hget := List.pairwise_iff_getElem.1 hpw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hh
      rcases lt_or_gt_of_ne (fun heq : i = j ↦ hne (by subst heq; rfl)) with hlt | hgt
      · exact not_lt_of_ge (m.toSyn_monotone hle) (hget i j hi hj hlt).1
      · exact (hget j i hj hi hgt).2 hle
    · have hc_diff : c ∈ (g - MvPolynomial.monomial (m.degree g) 1).support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial]
        split_ifs with h0
        · exact absurd h0.symm hc_ne
        · simpa using MvPolynomial.mem_support_iff.1 hc
      exact MonomialOrder.mem_standardMonomials_iff.1
        ((MvPolynomial.mem_restrictSupport_iff F).1 (hG g hg).2.2 hc_diff)
        h (hG h hh).1 (hG h hh).2.1.ne_zero hle

end Helpers

/-! ### Buchberger–Möller State, Row Reduction, and Well-Founded Execution -/

/-- State of the Buchberger–Möller algorithm on `μ` evaluation points in `F^d`, recording the
accumulated Gröbner basis `G`, Gröbner escalier exponents `N`, Newton-like basis polynomials `Q`,
candidate exponent queue `L`, and echelon row matrix `B` indexed by pivot columns. -/
structure BMState (d μ : ℕ) (F : Type*) [Field F] where
  /-- Accumulated monic Gröbner basis elements. -/
  G : List (MvPolynomial (Fin d) F)
  /-- Accumulated Gröbner escalier exponents. -/
  N : List (Fin d →₀ ℕ)
  /-- Accumulated monic Newton-like basis polynomials. -/
  Q : List (MvPolynomial (Fin d) F)
  /-- Active candidate exponent queue. -/
  L : List (Fin d →₀ ℕ)
  /-- Accumulated row-echelon evaluation vectors paired with their nonzero pivot columns. -/
  B : List (Fin μ × (Fin μ → F))

/-- Initial state of the Buchberger–Möller algorithm with empty `G`, `N`, `Q`, `B` and `L = [0]`. -/
def bmInit (d μ : ℕ) (F : Type*) [Field F] : BMState d μ F := ⟨[], [], [], [0], []⟩

/-- Unfolding lemma for `bmInit`. -/
theorem bmInit_def (d μ : ℕ) (F : Type*) [Field F] :
    bmInit d μ F = ⟨[], [], [], [0], []⟩ := by rfl

section Execution

variable {F : Type*} [Field F] {d μ : ℕ}

/-- Echelon invariant on `BMState`: each stored row in `B` is nonzero at its recorded pivot column
and vanishes at all earlier pivot columns. -/
def BMState.IsEchelon (st : BMState d μ F) : Prop :=
  (∀ pr ∈ st.B, pr.2 pr.1 ≠ 0) ∧ st.B.Pairwise fun pr₁ pr₂ ↦ pr₂.2 pr₁.1 = 0

private theorem bmInit_isEchelon : (bmInit d μ F).IsEchelon := ⟨by simp [bmInit], by simp [bmInit]⟩

private theorem BMState.IsEchelon.nodup_pivots {st : BMState d μ F} (h : st.IsEchelon) :
    (st.B.map Prod.fst).Nodup :=
  List.pairwise_map.2 (h.2.imp_of_mem fun {_ pr₂} _ hpr₂ hzero heq ↦ h.1 pr₂ hpr₂ (heq ▸ hzero))

private theorem BMState.IsEchelon.length_B_le {st : BMState d μ F} (h : st.IsEchelon) :
    st.B.length ≤ μ := by
  classical
  calc st.B.length = (st.B.map Prod.fst).toFinset.card := by
        rw [List.toFinset_card_of_nodup h.nodup_pivots, List.length_map]
    _ ≤ (Finset.univ : Finset (Fin μ)).card := Finset.card_le_univ _
    _ = μ := Finset.card_fin μ

/-- Minimum exponent of a nonempty candidate list `L` with respect to the monomial order `m`. -/
noncomputable def bmMinExp (m : MonomialOrder (Fin d)) :
    (L : List (Fin d →₀ ℕ)) → L ≠ [] → (Fin d →₀ ℕ)
  | [x], _ => x
  | x :: y :: rest, _ =>
    let b := bmMinExp m (y :: rest) (List.cons_ne_nil y rest); if x ≼[m] b then x else b

private theorem bmMinExp_mem (m : MonomialOrder (Fin d)) :
    ∀ (L : List (Fin d →₀ ℕ)) (hL : L ≠ []), bmMinExp m L hL ∈ L
  | [x], _ => by simp [bmMinExp]
  | x :: y :: rest, _ => by
    simp only [bmMinExp]; split_ifs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (bmMinExp_mem m (y :: rest) _)

private theorem bmMinExp_le (m : MonomialOrder (Fin d)) :
    ∀ (L : List (Fin d →₀ ℕ)) (hL : L ≠ []), ∀ a ∈ L, bmMinExp m L hL ≼[m] a
  | [x], _, a, ha => by rw [List.mem_singleton.1 ha]; simp [bmMinExp]
  | x :: y :: rest, _, a, ha => by
    simp only [bmMinExp]; have ih := bmMinExp_le m (y :: rest) (List.cons_ne_nil y rest)
    rcases List.mem_cons.1 ha with rfl | ha' <;> split_ifs with h
    · exact le_rfl
    · exact le_of_not_ge h
    · exact h.trans (ih a ha')
    · exact ih a ha'

private theorem bmMinExp_lt_of_mem_erase (m : MonomialOrder (Fin d))
    {L : List (Fin d →₀ ℕ)} (hnd : L.Nodup) (hL : L ≠ []) {a : Fin d →₀ ℕ}
    (ha : a ∈ L.erase (bmMinExp m L hL)) : bmMinExp m L hL ≺[m] a :=
  lt_of_le_of_ne (bmMinExp_le m L hL a (List.mem_of_mem_erase ha))
    (m.toSyn.injective.ne fun h ↦ hnd.not_mem_erase (h ▸ ha))

/-- Sequential row reduction of an evaluation vector `cur` against the pivot-indexed rows `B`,
returning the reduced vector `v` and the list of elimination multipliers `a`. -/
noncomputable def bmReduceVec :
    List (Fin μ × (Fin μ → F)) → (Fin μ → F) → (Fin μ → F) × List F
  | [], cur => (cur, [])
  | (piv, row) :: rest, cur =>
    let a := cur piv / row piv; let res := bmReduceVec rest (cur - a • row); (res.1, a :: res.2)

private theorem bmReduceVec_snd_length (B : List (Fin μ × (Fin μ → F))) (cur : Fin μ → F) :
    (bmReduceVec B cur).2.length = B.length := by
  induction B generalizing cur with
  | nil => rfl
  | cons _ _ ih => simp [bmReduceVec, ih]

private theorem bmReduceVec_fst_eq (B : List (Fin μ × (Fin μ → F))) (cur : Fin μ → F) :
    (bmReduceVec B cur).1 =
      cur - (List.zipWith (fun a pr ↦ a • pr.2) (bmReduceVec B cur).2 B).sum := by
  induction B generalizing cur with
  | nil => simp [bmReduceVec]
  | cons hd _ ih =>
    rcases hd with ⟨piv, row⟩
    simp only [bmReduceVec, List.zipWith_cons_cons, List.sum_cons]; rw [ih]; abel

private theorem bmReduceVec_apply_eq_of_forall_zero {B : List (Fin μ × (Fin μ → F))}
    (cur : Fin μ → F) {k : Fin μ} (hk : ∀ pr ∈ B, pr.2 k = 0) :
    (bmReduceVec B cur).1 k = cur k := by
  induction B generalizing cur with
  | nil => rfl
  | cons hd _ ih =>
    rcases hd with ⟨piv, row⟩; simp only [bmReduceVec]
    have hrk : row k = 0 := hk (piv, row) List.mem_cons_self
    rw [ih _ (fun pr hpr ↦ hk pr (List.mem_cons_of_mem _ hpr)), Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, hrk, mul_zero, sub_zero]

private theorem bmReduceVec_apply_piv_eq_zero {B : List (Fin μ × (Fin μ → F))}
    (hpiv : ∀ pr ∈ B, pr.2 pr.1 ≠ 0) (hpw : B.Pairwise fun pr₁ pr₂ ↦ pr₂.2 pr₁.1 = 0)
    (cur : Fin μ → F) {pr : Fin μ × (Fin μ → F)} (hpr : pr ∈ B) :
    (bmReduceVec B cur).1 pr.1 = 0 := by
  induction B generalizing cur with
  | nil => cases hpr
  | cons hd tl ih =>
    rcases hd with ⟨piv, row⟩; obtain ⟨hhead, htl_pw⟩ := List.pairwise_cons.1 hpw
    rcases List.mem_cons.1 hpr with rfl | hpr_tl
    · simp only [bmReduceVec]; rw [bmReduceVec_apply_eq_of_forall_zero _ hhead]
      simp [div_mul_cancel₀ _ (hpiv (piv, row) List.mem_cons_self)]
    · exact ih (fun p hp ↦ hpiv p (List.mem_cons_of_mem _ hp)) htl_pw _ hpr_tl

/-- Linear combination `∑_i C(a_i) * q_i` of basis polynomials `Q` with scalar multipliers `as`. -/
noncomputable def bmLinCombPoly (as : List F) (Q : List (MvPolynomial (Fin d) F)) :
    MvPolynomial (Fin d) F :=
  (List.zipWith (fun a q ↦ MvPolynomial.C a * q) as Q).sum

private theorem eval_bmLinCombPoly (ξ : Fin μ ↪ (Fin d → F)) (as : List F)
    {Q : List (MvPolynomial (Fin d) F)} {B : List (Fin μ × (Fin μ → F))}
    (hQB : List.Forall₂ (fun q pr ↦ ∀ k : Fin μ, MvPolynomial.eval (ξ k) q = pr.2 k) Q B)
    (k : Fin μ) :
    MvPolynomial.eval (ξ k) (bmLinCombPoly as Q) =
      (List.zipWith (fun a pr ↦ a • pr.2) as B).sum k := by
  induction hQB generalizing as with
  | nil => simp [bmLinCombPoly]
  | cons hhead _ ih =>
    cases as with
    | nil => simp [bmLinCombPoly]
    | cons a as' =>
      simp only [bmLinCombPoly, List.zipWith_cons_cons, List.sum_cons, map_add, map_mul,
        MvPolynomial.eval_C, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hhead k]
      exact congrArg (a * _ + ·) (ih as')

private theorem bmLinCombPoly_mem_span (as : List F) (Q : List (MvPolynomial (Fin d) F)) :
    bmLinCombPoly as Q ∈ Submodule.span F {q | q ∈ Q} := by
  induction Q generalizing as with
  | nil => simp [bmLinCombPoly]
  | cons q Q' ih =>
    cases as with
    | nil => simp [bmLinCombPoly]
    | cons a as' =>
      change MvPolynomial.C a * q + bmLinCombPoly as' Q' ∈ Submodule.span F {x | x ∈ q :: Q'}
      rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span List.mem_cons_self))
        (Submodule.span_mono (fun _ h ↦ List.mem_cons_of_mem _ h) (ih as'))

private theorem bmLinCombPoly_mem_restrictSupport (as : List F)
    {Q : List (MvPolynomial (Fin d) F)} {S : Set (Fin d →₀ ℕ)}
    (hQ : ∀ q ∈ Q, q ∈ MvPolynomial.restrictSupport F S) :
    bmLinCombPoly as Q ∈ MvPolynomial.restrictSupport F S :=
  Submodule.span_le.2 (fun q hq ↦ hQ q hq) (bmLinCombPoly_mem_span as Q)

/-- Nonzero pivot index of a nonzero evaluation vector `v : Fin μ → F`. -/
noncomputable def bmFindPivot (v : Fin μ → F) (hv : v ≠ 0) : Fin μ :=
  Classical.choose (Function.ne_iff.1 hv)

/-- Candidate multiples `{x_1 * t, ..., x_d * t}` that are neither multiples of an element of `L₁`
nor multiples of any leading exponent in `G`. -/
noncomputable def bmCandidates (m : MonomialOrder (Fin d))
    (G : List (MvPolynomial (Fin d) F)) (L₁ : List (Fin d →₀ ℕ)) (t : Fin d →₀ ℕ) :
    List (Fin d →₀ ℕ) :=
  (List.ofFn fun r : Fin d ↦ t + Finsupp.single r 1).filter fun cand ↦
    decide ((∀ s ∈ L₁, ¬ s ≤ cand) ∧ (∀ g ∈ G, ¬ m.degree g ≤ cand))

private theorem mem_bmCandidates_iff (m : MonomialOrder (Fin d))
    (G : List (MvPolynomial (Fin d) F)) (L₁ : List (Fin d →₀ ℕ)) (t cand : Fin d →₀ ℕ) :
    cand ∈ bmCandidates m G L₁ t ↔ (∃ r : Fin d, t + Finsupp.single r 1 = cand) ∧
      (∀ s ∈ L₁, ¬ s ≤ cand) ∧ (∀ g ∈ G, ¬ m.degree g ≤ cand) := by
  simp [bmCandidates, List.mem_ofFn]

private theorem bmCandidates_nodup (m : MonomialOrder (Fin d))
    (G : List (MvPolynomial (Fin d) F)) (L₁ : List (Fin d →₀ ℕ)) (t : Fin d →₀ ℕ) :
    (bmCandidates m G L₁ t).Nodup :=
  List.Nodup.filter _ (List.nodup_ofFn.2 fun r₁ _ h ↦ by
    by_contra hne; have := DFunLike.congr_fun (add_left_cancel h) r₁; simp [hne] at this)

private theorem lt_of_mem_bmCandidates (m : MonomialOrder (Fin d))
    {G : List (MvPolynomial (Fin d) F)} {L₁ : List (Fin d →₀ ℕ)} {t cand : Fin d →₀ ℕ}
    (hc : cand ∈ bmCandidates m G L₁ t) : t ≺[m] cand := by
  obtain ⟨⟨r, rfl⟩, -, -⟩ := (mem_bmCandidates_iff m G L₁ t cand).1 hc
  refine m.toSyn_strictMono (lt_of_le_of_ne le_self_add fun heq ↦ ?_)
  have h0 : Finsupp.single r (1 : ℕ) = 0 := by simpa using heq.symm
  have := DFunLike.congr_fun h0 r; simp at this

/-- One step of the Buchberger–Möller loop on a state with nonempty candidate queue `L`. -/
noncomputable def bmStep (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F))
    (st : BMState d μ F) (hL : st.L ≠ []) : BMState d μ F :=
  let t := bmMinExp m st.L hL; let L₁ := st.L.erase t
  let red := bmReduceVec st.B (fun k ↦ MvPolynomial.eval (ξ k) (MvPolynomial.monomial t 1))
  let v := red.1; let poly := MvPolynomial.monomial t (1 : F) - bmLinCombPoly red.2 st.Q
  have _ := Classical.propDecidable (v = 0)
  if hv : v = 0 then
    { G := st.G ++ [poly], N := st.N, Q := st.Q, L := L₁.filter fun s ↦ decide (¬ t ≤ s),
      B := st.B }
  else
    { G := st.G, N := st.N ++ [t], Q := st.Q ++ [poly],
      L := L₁ ++ bmCandidates m st.G L₁ t, B := st.B ++ [(bmFindPivot v hv, v)] }

private theorem BMState.IsEchelon.bmStep {st : BMState d μ F} (h : st.IsEchelon)
    (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F)) (hL : st.L ≠ []) :
    (bmStep m ξ st hL).IsEchelon := by
  dsimp only [Papers.arxiv_1003_2493.bmStep]; split_ifs with hv
  · exact h
  · refine ⟨fun pr hpr ↦ ?_, List.pairwise_append.2 ⟨h.2, List.pairwise_singleton _ _, ?_⟩⟩
    · rcases List.mem_append.1 hpr with hprB | hprNew
      · exact h.1 pr hprB
      · rw [List.mem_singleton.1 hprNew]; exact Classical.choose_spec (Function.ne_iff.1 hv)
    · intro pr₁ hpr₁ pr₂ hpr₂
      rw [List.mem_singleton.1 hpr₂]; exact bmReduceVec_apply_piv_eq_zero h.1 h.2 _ hpr₁

private theorem BMState.IsEchelon.measure_bmStep_lt {st : BMState d μ F} (h : st.IsEchelon)
    (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F)) (hL : st.L ≠ []) :
    Prod.Lex (· < ·) (· < ·)
      (μ - (Papers.arxiv_1003_2493.bmStep m ξ st hL).B.length,
        (Papers.arxiv_1003_2493.bmStep m ξ st hL).L.length)
      (μ - st.B.length, st.L.length) := by
  have ht := bmMinExp_mem m st.L hL
  have hpos := List.length_pos_of_mem ht; have herase := List.length_erase_of_mem ht
  have hBle' := (h.bmStep m ξ hL).length_B_le
  dsimp only [Papers.arxiv_1003_2493.bmStep] at hBle' ⊢; split_ifs with hv
  · refine Prod.Lex.right _ ?_; dsimp only
    have hflt := List.length_filter_le (fun s ↦ decide (¬ bmMinExp m st.L hL ≤ s))
      (st.L.erase (bmMinExp m st.L hL)); omega
  · simp only [hv, ↓reduceDIte, List.length_append, List.length_singleton] at hBle'
    exact Prod.Lex.left _ _ (by simp; omega)

private noncomputable def bmLoopAux (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F))
    (st : BMState d μ F) (h : st.IsEchelon) : BMState d μ F :=
  if hL : st.L = [] then st else bmLoopAux m ξ (bmStep m ξ st hL) (h.bmStep m ξ hL)
termination_by (μ - st.B.length, st.L.length)
decreasing_by exact h.measure_bmStep_lt m ξ hL

/-- Tail-recursive Buchberger–Möller loop running `bmStep` until `L = []`. -/
noncomputable def bmLoop (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F))
    (st : BMState d μ F) : BMState d μ F :=
  let _ := Classical.propDecidable st.IsEchelon; if h : st.IsEchelon then bmLoopAux m ξ st h else st

theorem bmLoop_eq_of_isEchelon (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F))
    {st : BMState d μ F} (h : st.IsEchelon) :
    bmLoop m ξ st = if hL : st.L = [] then st else bmLoop m ξ (bmStep m ξ st hL) := by
  classical
  have h1 : bmLoop m ξ st = bmLoopAux m ξ st h := by unfold bmLoop; split_ifs; rfl
  rw [h1, bmLoopAux]; split_ifs with hL
  · rfl
  · have _ : (bmStep m ξ st hL).IsEchelon := h.bmStep m ξ hL; unfold bmLoop; split_ifs; rfl

private theorem bmLoop_preserves (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F))
    {Inv : BMState d μ F → Prop} (hEch : ∀ st, Inv st → st.IsEchelon)
    (hStep : ∀ st, Inv st → ∀ hL : st.L ≠ [], Inv (bmStep m ξ st hL))
    {st : BMState d μ F} (h0 : Inv st) : Inv (bmLoop m ξ st) ∧ (bmLoop m ξ st).L = [] := by
  let wf := (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  have key : ∀ n : ℕ × ℕ, ∀ st : BMState d μ F, Inv st →
      (μ - st.B.length, st.L.length) = n → Inv (bmLoop m ξ st) ∧ (bmLoop m ξ st).L = [] :=
    fun n ↦ wf.induction n (C := fun n ↦ ∀ st : BMState d μ F, Inv st →
      (μ - st.B.length, st.L.length) = n → Inv (bmLoop m ξ st) ∧ (bmLoop m ξ st).L = [])
      fun _ ih st hInv hn ↦ by
        rw [bmLoop_eq_of_isEchelon m ξ (hEch st hInv)]; split_ifs with hL
        · exact ⟨hInv, hL⟩
        · exact ih _ (hn ▸ (hEch st hInv).measure_bmStep_lt m ξ hL) _ (hStep st hInv hL) rfl
  exact key _ st h0 rfl

/-- Classical Buchberger–Möller algorithm returning `(G, N, Q)` from `bmInit`. -/
noncomputable def bmAlgorithm (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F)) :
    List (MvPolynomial (Fin d) F) × List (Fin d →₀ ℕ) × List (MvPolynomial (Fin d) F) :=
  let st := bmLoop m ξ (bmInit d μ F); (st.G, st.N, st.Q)

/-- Unfolding lemma for `bmAlgorithm`. -/
theorem bmAlgorithm_def (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F)) :
    bmAlgorithm m ξ = ((bmLoop m ξ (bmInit d μ F)).G, (bmLoop m ξ (bmInit d μ F)).N,
      (bmLoop m ξ (bmInit d μ F)).Q) := by rfl

end Execution

/-! ### Shared Queue Invariant and Classical Buchberger–Möller Correctness -/

section ClassicalCorrectness

variable {F : Type*} [Field F] {d μ : ℕ}

private structure BMQueueInv (m : MonomialOrder (Fin d))
    (I : Ideal (MvPolynomial (Fin d) F)) (S : Set (Fin d →₀ ℕ))
    (G : List (MvPolynomial (Fin d) F)) (L : List (Fin d →₀ ℕ)) : Prop where
  nodup_L : L.Nodup
  lt_G_L : ∀ g ∈ G, ∀ l ∈ L, m.degree g ≺[m] l
  not_deg_le_L : ∀ g ∈ G, ∀ l ∈ L, ¬ m.degree g ≤ l
  order_G : G.Pairwise fun g₁ g₂ ↦ m.degree g₁ ≺[m] m.degree g₂ ∧ ¬ m.degree g₁ ≤ m.degree g₂
  G_props : ∀ g ∈ G, g ∈ I ∧ m.Monic g ∧
    g - MvPolynomial.monomial (m.degree g) 1 ∈ MvPolynomial.restrictSupport F S
  frontier : ∀ α : Fin d →₀ ℕ, α ∈ S ∨ (∃ g ∈ G, m.degree g ≤ α) ∨ (∃ l ∈ L, l ≤ α)

private theorem BMQueueInv.step_bm4 {m : MonomialOrder (Fin d)}
    {I : Ideal (MvPolynomial (Fin d) F)} {S : Set (Fin d →₀ ℕ)}
    {G : List (MvPolynomial (Fin d) F)} {L : List (Fin d →₀ ℕ)}
    (qInv : BMQueueInv m I S G L) (hL : L ≠ []) {r : MvPolynomial (Fin d) F}
    (hr : r ∈ MvPolynomial.restrictSupport F S)
    (hI : MvPolynomial.monomial (bmMinExp m L hL) 1 - r ∈ I)
    (hdeg : m.degree (MvPolynomial.monomial (bmMinExp m L hL) 1 - r) = bmMinExp m L hL)
    (hmon : m.Monic (MvPolynomial.monomial (bmMinExp m L hL) 1 - r)) :
    let t := bmMinExp m L hL
    BMQueueInv m I S (G ++ [MvPolynomial.monomial t 1 - r])
      ((L.erase t).filter fun s ↦ decide (¬ t ≤ s)) := by
  dsimp only; set t := bmMinExp m L hL; have htL := bmMinExp_mem m L hL
  set poly := MvPolynomial.monomial t (1 : F) - r
  refine
    { nodup_L := (qInv.nodup_L.erase t).filter _
      lt_G_L := fun g hg l hl ↦ by
        rcases List.mem_append.1 hg with hgG | hgP
        · exact qInv.lt_G_L g hgG l (List.mem_of_mem_erase (List.mem_filter.1 hl).1)
        · rw [List.mem_singleton.1 hgP, hdeg]
          exact bmMinExp_lt_of_mem_erase m qInv.nodup_L hL (List.mem_filter.1 hl).1
      not_deg_le_L := fun g hg l hl ↦ by
        rcases List.mem_append.1 hg with hgG | hgP
        · exact qInv.not_deg_le_L g hgG l (List.mem_of_mem_erase (List.mem_filter.1 hl).1)
        · rw [List.mem_singleton.1 hgP, hdeg]; simpa using (List.mem_filter.1 hl).2
      order_G := List.pairwise_append.2 ⟨qInv.order_G, List.pairwise_singleton _ _,
        fun g₁ hg₁ _ hg₂ ↦ by
          rw [List.mem_singleton.1 hg₂, hdeg]
          exact ⟨qInv.lt_G_L g₁ hg₁ t htL, qInv.not_deg_le_L g₁ hg₁ t htL⟩⟩
      G_props := fun g hg ↦ by
        rcases List.mem_append.1 hg with hgG | hgP
        · exact qInv.G_props g hgG
        · rw [List.mem_singleton.1 hgP]; refine ⟨hI, hmon, ?_⟩
          rw [hdeg]; have hsub : poly - MvPolynomial.monomial t (1 : F) = -r := by simp [poly]
          rw [hsub]; exact Submodule.neg_mem _ hr
      frontier := fun α ↦ by
        rcases qInv.frontier α with hS | ⟨g, hg, hle⟩ | ⟨l, hl, hle⟩
        · exact Or.inl hS
        · exact Or.inr (Or.inl ⟨g, List.mem_append_left _ hg, hle⟩)
        · rcases eq_or_ne l t with rfl | hne
          · exact Or.inr (Or.inl ⟨poly, List.mem_append_right _ (by simp), hdeg ▸ hle⟩)
          · by_cases htl : t ≤ l
            · exact Or.inr (Or.inl ⟨poly, List.mem_append_right _ (by simp), hdeg ▸ htl.trans hle⟩)
            · exact Or.inr (Or.inr ⟨l, List.mem_filter.2
                ⟨(List.mem_erase_of_ne hne).2 hl, by simpa using htl⟩, hle⟩) }

private theorem eq_zero_of_mem_span_of_eval_piv_eq_zero (ξ : Fin μ ↪ (Fin d → F))
    {Q : List (MvPolynomial (Fin d) F)} {B : List (Fin μ × (Fin μ → F))}
    (hQB : List.Forall₂ (fun q pr ↦ ∀ k : Fin μ, MvPolynomial.eval (ξ k) q = pr.2 k) Q B)
    (hpiv : ∀ pr ∈ B, pr.2 pr.1 ≠ 0) (hpw : B.Pairwise fun pr₁ pr₂ ↦ pr₂.2 pr₁.1 = 0)
    {p : MvPolynomial (Fin d) F} (hp : p ∈ Submodule.span F {q | q ∈ Q})
    (hev : ∀ pr ∈ B, MvPolynomial.eval (ξ pr.1) p = 0) : p = 0 := by
  induction hQB generalizing p with
  | nil =>
    have hset : {q : MvPolynomial (Fin d) F | q ∈ ([] : List _)} = ∅ := by ext; simp
    rw [hset, Submodule.span_empty, Submodule.mem_bot] at hp; exact hp
  | @cons q pr Q' B' hhead htail ih =>
    rcases pr with ⟨piv, row⟩; obtain ⟨hrow0, hpw'⟩ := List.pairwise_cons.1 hpw
    have hset : {x : MvPolynomial (Fin d) F | x ∈ q :: Q'} = insert q {x | x ∈ Q'} := by ext; simp
    rw [hset, Submodule.mem_span_insert] at hp; obtain ⟨c, p', hp', rfl⟩ := hp
    have hev_p' : MvPolynomial.eval (ξ piv) p' = 0 :=
      Submodule.span_induction (fun q' hq' ↦ by
        obtain ⟨pr', hpr', hqpr'⟩ := forall₂_mem_left htail hq'; rw [hqpr' piv, hrow0 pr' hpr'])
        (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy])
        (fun _ _ _ hx ↦ by simp [MvPolynomial.smul_eq_C_mul, hx]) hp'
    have hev_piv := hev (piv, row) List.mem_cons_self
    rw [map_add, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, hhead piv, hev_p',
      add_zero] at hev_piv
    have hc0 : c = 0 := (mul_eq_zero.1 hev_piv).resolve_right (hpiv (piv, row) List.mem_cons_self)
    subst hc0; rw [zero_smul, zero_add] at hev ⊢
    exact ih (fun pr' hpr' ↦ hpiv pr' (List.mem_cons_of_mem _ hpr')) hpw' hp'
      fun pr' hpr' ↦ hev pr' (List.mem_cons_of_mem _ hpr')

private structure BMClassicalInv (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F))
    (st : BMState d μ F) : Prop where
  isEchelon : st.IsEchelon
  qInv : BMQueueInv m (MvPolynomial.vanishingIdeal F (Set.range ξ)) {s | s ∈ st.N} st.G st.L
  lt_N_L : ∀ s ∈ st.N, ∀ l ∈ st.L, s ≺[m] l
  pairwise_N : st.N.Pairwise fun a b ↦ a ≺[m] b
  QN_props : List.Forall₂
    (fun q s ↦ m.Monic q ∧ m.degree q = s ∧ q ∈ MvPolynomial.restrictSupport F {u | u ∈ st.N})
    st.Q st.N
  QB_eval : List.Forall₂ (fun q pr ↦ ∀ k : Fin μ, MvPolynomial.eval (ξ k) q = pr.2 k) st.Q st.B
  span_Q : ∀ s ∈ st.N, MvPolynomial.monomial s (1 : F) ∈ Submodule.span F {q | q ∈ st.Q}

private theorem bmClassicalInv_init (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F)) :
    BMClassicalInv m ξ (bmInit d μ F) :=
  { isEchelon := bmInit_isEchelon
    qInv := { nodup_L := List.nodup_singleton 0, lt_G_L := by simp [bmInit],
              not_deg_le_L := by simp [bmInit], order_G := by simp [bmInit],
              G_props := by simp [bmInit],
              frontier := fun _ ↦ Or.inr (Or.inr ⟨0, by simp [bmInit], bot_le⟩) }
    lt_N_L := by simp [bmInit], pairwise_N := by simp [bmInit],
    QN_props := by simp [bmInit], QB_eval := by simp [bmInit], span_Q := by simp [bmInit] }

private theorem BMClassicalInv.step {m : MonomialOrder (Fin d)} {ξ : Fin μ ↪ (Fin d → F)}
    {st : BMState d μ F} (inv : BMClassicalInv m ξ st) (hL : st.L ≠ []) :
    BMClassicalInv m ξ (bmStep m ξ st hL) := by
  have hech' : (bmStep m ξ st hL).IsEchelon := inv.isEchelon.bmStep m ξ hL
  unfold bmStep at hech' ⊢; dsimp only at hech' ⊢
  set t := bmMinExp m st.L hL; have htL := bmMinExp_mem m st.L hL; set L₁ := st.L.erase t
  set evalT : Fin μ → F := fun k ↦ MvPolynomial.eval (ξ k) (MvPolynomial.monomial t 1)
  set red := bmReduceVec st.B evalT; set r := bmLinCombPoly red.2 st.Q
  set poly := MvPolynomial.monomial t (1 : F) - r
  have hr_supp : r ∈ MvPolynomial.restrictSupport F {s | s ∈ st.N} :=
    bmLinCombPoly_mem_restrictSupport red.2 fun q hq ↦
      (forall₂_mem_left inv.QN_props hq).choose_spec.2.2.2
  obtain ⟨hpoly_deg, hpoly_monic⟩ := monic_monomial_sub_of_support_lt m fun c hc ↦
    inv.lt_N_L c ((MvPolynomial.mem_restrictSupport_iff F).1 hr_supp hc) t htL
  have hpoly_eval : ∀ k : Fin μ, MvPolynomial.eval (ξ k) poly = red.1 k := fun k ↦ by
    change MvPolynomial.eval (ξ k) (MvPolynomial.monomial t 1 - bmLinCombPoly red.2 st.Q) = red.1 k
    rw [map_sub, eval_bmLinCombPoly ξ red.2 inv.QB_eval k]
    simpa [red, evalT] using (congr_fun (bmReduceVec_fst_eq st.B evalT) k).symm
  split_ifs with hv
  · exact
      { isEchelon := inv.isEchelon
        qInv := inv.qInv.step_bm4 hL hr_supp
          ((mem_vanishingIdeal_range_iff ξ poly).2 fun k ↦ (hpoly_eval k).trans (congr_fun hv k))
          hpoly_deg hpoly_monic
        lt_N_L := fun s hs l hl ↦
          inv.lt_N_L s hs l (List.mem_of_mem_erase (List.mem_filter.1 hl).1)
        pairwise_N := inv.pairwise_N, QN_props := inv.QN_props,
        QB_eval := inv.QB_eval, span_Q := inv.span_Q }
  · simp only [hv, ↓reduceDIte] at hech'
    have ht_lt_L' : ∀ l' ∈ L₁ ++ bmCandidates m st.G L₁ t, t ≺[m] l' := fun l' hl' ↦
      (List.mem_append.1 hl').elim (bmMinExp_lt_of_mem_erase m inv.qInv.nodup_L hL)
        (lt_of_mem_bmCandidates m)
    have hmono_N : MvPolynomial.restrictSupport F {u | u ∈ st.N} ≤
        MvPolynomial.restrictSupport F {u | u ∈ st.N ++ [t]} := fun _ hp ↦
      (MvPolynomial.mem_restrictSupport_iff F).2
        (((MvPolynomial.mem_restrictSupport_iff F).1 hp).trans fun _ ↦ List.mem_append_left _)
    refine
      { isEchelon := hech'
        qInv :=
          { nodup_L := List.nodup_append.2 ⟨inv.qInv.nodup_L.erase t,
              bmCandidates_nodup m st.G L₁ t, fun x hx₁ _ hy₂ hxy ↦
                ((mem_bmCandidates_iff m st.G L₁ t x).1 (hxy ▸ hy₂)).2.1 x hx₁ le_rfl⟩
            lt_G_L := fun g hg l' hl' ↦ (inv.qInv.lt_G_L g hg t htL).trans (ht_lt_L' l' hl')
            not_deg_le_L := fun g hg l' hl' ↦ (List.mem_append.1 hl').elim
              (fun hl₁ ↦ inv.qInv.not_deg_le_L g hg l' (List.mem_of_mem_erase hl₁))
              (fun hcand ↦ ((mem_bmCandidates_iff m st.G L₁ t l').1 hcand).2.2 g hg)
            order_G := inv.qInv.order_G
            G_props := fun g hg ↦
              let ⟨hgI, hgM, hgS⟩ := inv.qInv.G_props g hg; ⟨hgI, hgM, hmono_N hgS⟩
            frontier := fun α ↦ by
              rcases inv.qInv.frontier α with hN | ⟨g, hg, hle⟩ | ⟨l, hl, hle⟩
              · exact Or.inl (List.mem_append_left _ hN)
              · exact Or.inr (Or.inl ⟨g, hg, hle⟩)
              · rcases eq_or_ne l t with rfl | hne
                · rcases eq_or_ne α t with rfl | hαt
                  · exact Or.inl (List.mem_append_right _ (by simp))
                  · obtain ⟨r₀, hr₀⟩ := DFunLike.ne_iff.1 hαt.symm
                    have hlt_r₀ := lt_of_le_of_ne (hle r₀) hr₀
                    let cand := t + Finsupp.single r₀ 1
                    have hcand_le : cand ≤ α := fun i ↦ by
                      rcases eq_or_ne i r₀ with rfl | hir₀
                      · simp [cand]; omega
                      · have h0 : (Finsupp.single r₀ (1 : ℕ)) i = 0 := by simp [hir₀.symm]
                        simpa [cand, h0] using hle i
                    by_cases hexL : ∃ s ∈ L₁, s ≤ cand
                    · obtain ⟨s, hs, hsc⟩ := hexL
                      exact Or.inr (Or.inr ⟨s, List.mem_append_left _ hs, hsc.trans hcand_le⟩)
                    · by_cases hexG : ∃ g ∈ st.G, m.degree g ≤ cand
                      · obtain ⟨g, hg, hgc⟩ := hexG
                        exact Or.inr (Or.inl ⟨g, hg, hgc.trans hcand_le⟩)
                      · push Not at hexL hexG
                        exact Or.inr (Or.inr ⟨cand, List.mem_append_right _
                          ((mem_bmCandidates_iff m st.G L₁ t cand).2 ⟨⟨r₀, rfl⟩, hexL, hexG⟩),
                          hcand_le⟩)
                · exact Or.inr (Or.inr
                    ⟨l, List.mem_append_left _ ((List.mem_erase_of_ne hne).2 hl), hle⟩) }
        lt_N_L := fun s hs l' hl' ↦ (List.mem_append.1 hs).elim
          (fun hsN ↦ (inv.lt_N_L s hsN t htL).trans (ht_lt_L' l' hl'))
          (fun hst ↦ List.mem_singleton.1 hst ▸ ht_lt_L' l' hl')
        pairwise_N := List.pairwise_append.2 ⟨inv.pairwise_N, List.pairwise_singleton _ _,
          fun s hs _ hb ↦ List.mem_singleton.1 hb ▸ inv.lt_N_L s hs t htL⟩
        QN_props := forall₂_append
          (inv.QN_props.imp fun _ _ hq ↦ ⟨hq.1, hq.2.1, hmono_N hq.2.2⟩)
          (List.Forall₂.cons ⟨hpoly_monic, hpoly_deg, Submodule.sub_mem _ (by
            classical
            refine (MvPolynomial.mem_restrictSupport_iff F).2 fun c hc ↦ ?_
            rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hc)]
            exact List.mem_append_right _ (by simp)) (hmono_N hr_supp)⟩ List.Forall₂.nil)
        QB_eval := forall₂_append inv.QB_eval (List.Forall₂.cons hpoly_eval List.Forall₂.nil)
        span_Q := fun s hs ↦ by
          have hsubQ : {q : MvPolynomial (Fin d) F | q ∈ st.Q} ⊆ {q | q ∈ st.Q ++ [poly]} :=
            fun _ ↦ List.mem_append_left _
          rcases List.mem_append.1 hs with hsN | hst
          · exact Submodule.span_mono hsubQ (inv.span_Q s hsN)
          · rw [List.mem_singleton.1 hst, show MvPolynomial.monomial t (1 : F) = poly + r by
              simp [poly]]
            exact Submodule.add_mem _ (Submodule.subset_span (List.mem_append_right _ (by simp)))
              (Submodule.span_mono hsubQ (bmLinCombPoly_mem_span red.2 st.Q)) }

private theorem bmClassicalInv_final (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F)) :
    BMClassicalInv m ξ (bmLoop m ξ (bmInit d μ F)) ∧ (bmLoop m ξ (bmInit d μ F)).L = [] :=
  bmLoop_preserves m ξ (fun _ h ↦ h.isEchelon) (fun _ h hL ↦ h.step hL) (bmClassicalInv_init m ξ)

/-- The second output `N` of `bmAlgorithm` equals `m.standardMonomials` of the vanishing ideal of
`Set.range ξ`. -/
theorem bmAlgorithm_standardMonomials (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F)) :
    {t | t ∈ (bmAlgorithm m ξ).2.1} =
      m.standardMonomials (MvPolynomial.vanishingIdeal F (Set.range ξ)) := by
  obtain ⟨inv, hLnil⟩ := bmClassicalInv_final m ξ
  let st := bmLoop m ξ (bmInit d μ F)
  have hStd_sub : m.standardMonomials (MvPolynomial.vanishingIdeal F (Set.range ξ)) ⊆
      {t | t ∈ st.N} := fun α hα ↦ by
    rcases inv.qInv.frontier α with hN | ⟨g, hg, hle⟩ | ⟨l, hl, _⟩
    · exact hN
    · exact absurd hle (MonomialOrder.mem_standardMonomials_iff.1 hα g
        (inv.qInv.G_props g hg).1 (inv.qInv.G_props g hg).2.1.ne_zero)
    · simp [hLnil] at hl
  refine Set.Subset.antisymm (fun t ht ↦ ?_) hStd_sub
  let nf := bmVanishingNF m ξ (MvPolynomial.monomial t 1)
  have hnf_std : nf ∈ MvPolynomial.restrictSupport F
      (m.standardMonomials (MvPolynomial.vanishingIdeal F (Set.range ξ))) :=
    bmVanishingNF_mem_restrictSupport m ξ _
  have hnf_N : nf ∈ MvPolynomial.restrictSupport F {s | s ∈ st.N} :=
    (MvPolynomial.mem_restrictSupport_iff F).2 fun _ hc ↦
      hStd_sub ((MvPolynomial.mem_restrictSupport_iff F).1 hnf_std hc)
  have hmon_N : MvPolynomial.monomial t (1 : F) ∈ MvPolynomial.restrictSupport F {s | s ∈ st.N} :=
    (MvPolynomial.mem_restrictSupport_iff F).2 fun c hc ↦ by
      rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hc)]; exact ht
  have hdiff0 : MvPolynomial.monomial t (1 : F) - nf = 0 :=
    eq_zero_of_mem_span_of_eval_piv_eq_zero ξ inv.QB_eval inv.isEchelon.1 inv.isEchelon.2
      (restrictSupport_le_span_of_forall_monomial_mem inv.span_Q (Submodule.sub_mem _ hmon_N hnf_N))
      fun pr _ ↦ (mem_vanishingIdeal_range_iff ξ _).1 (sub_bmVanishingNF_mem m ξ _) pr.1
  exact (MvPolynomial.mem_restrictSupport_iff F).1 ((sub_eq_zero.1 hdiff0).symm ▸ hnf_std) (by simp)

/-- The first output `G` of `bmAlgorithm` forms the reduced monic Gröbner basis of the vanishing
ideal of `Set.range ξ`. -/
theorem bmAlgorithm_isReducedGroebnerBasis (m : MonomialOrder (Fin d))
    (ξ : Fin μ ↪ (Fin d → F)) :
    m.IsReducedGroebnerBasis {g | g ∈ (bmAlgorithm m ξ).1}
      (MvPolynomial.vanishingIdeal F (Set.range ξ)) := by
  obtain ⟨inv, hLnil⟩ := bmClassicalInv_final m ξ; have hN_eq := bmAlgorithm_standardMonomials m ξ
  refine isReducedGroebnerBasis_of_bmList m inv.qInv.order_G
    (fun g hg ↦ let ⟨hgI, hgM, hgS⟩ := inv.qInv.G_props g hg; ⟨hgI, hgM, hN_eq ▸ hgS⟩)
    fun α hα ↦ ?_
  rcases inv.qInv.frontier α with hN | ⟨g, hg, hle⟩ | ⟨l, hl, _⟩
  · exact absurd (hN_eq ▸ hN) hα
  · exact ⟨g, hg, hle⟩
  · simp [hLnil] at hl

/-- The reduced Gröbner basis list `G` returned by `bmAlgorithm` has strictly increasing leading
exponents with respect to `m`. -/
theorem bmAlgorithm_pairwise_degree_fst (m : MonomialOrder (Fin d))
    (ξ : Fin μ ↪ (Fin d → F)) :
    ((bmAlgorithm m ξ).1.map m.degree).Pairwise fun a b ↦ a ≺[m] b :=
  List.pairwise_map.2 ((bmClassicalInv_final m ξ).1.qInv.order_G.imp fun h ↦ h.1)

/-- The reduced Gröbner basis list `G` returned by `bmAlgorithm` is duplicate-free. -/
theorem bmAlgorithm_nodup_fst (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F)) :
    (bmAlgorithm m ξ).1.Nodup :=
  List.Nodup.of_map m.degree
    ((bmAlgorithm_pairwise_degree_fst m ξ).imp fun hab hEq ↦ hab.ne (congrArg m.toSyn hEq))

/-- The Gröbner escalier list `N` returned by `bmAlgorithm` is sorted in strictly increasing order
with respect to `m`. -/
theorem bmAlgorithm_escalier_pairwise (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F)) :
    (bmAlgorithm m ξ).2.1.Pairwise fun a b ↦ a ≺[m] b :=
  (bmClassicalInv_final m ξ).1.pairwise_N

/-- The Gröbner escalier list `N` returned by `bmAlgorithm` is duplicate-free. -/
theorem bmAlgorithm_escalier_nodup (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F)) :
    (bmAlgorithm m ξ).2.1.Nodup :=
  (bmAlgorithm_escalier_pairwise m ξ).imp fun hab hEq ↦ hab.ne (congrArg m.toSyn hEq)

private theorem bmLoop_init_B_length (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F)) :
    (bmLoop m ξ (bmInit d μ F)).B.length = μ := by
  classical
  obtain ⟨inv, _⟩ := bmClassicalInv_final m ξ; let st := bmLoop m ξ (bmInit d μ F); by_contra hne
  have hcard : (st.B.map Prod.fst).toFinset.card < (Finset.univ : Finset (Fin μ)).card := by
    rw [List.toFinset_card_of_nodup inv.isEchelon.nodup_pivots, List.length_map, Finset.card_fin]
    exact lt_of_le_of_ne inv.isEchelon.length_B_le hne
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  let L₀ := bmIndicatorPoly ξ k₀; let nf := bmVanishingNF m ξ L₀
  have hnf_span : nf ∈ Submodule.span F {q | q ∈ st.Q} :=
    restrictSupport_le_span_of_forall_monomial_mem inv.span_Q
      ((bmAlgorithm_standardMonomials m ξ).symm ▸ bmVanishingNF_mem_restrictSupport m ξ L₀)
  have hev_eq : ∀ k : Fin μ, MvPolynomial.eval (ξ k) nf = MvPolynomial.eval (ξ k) L₀ := fun k ↦ by
    have h0 := (mem_vanishingIdeal_range_iff ξ _).1 (sub_bmVanishingNF_mem m ξ L₀) k
    rw [map_sub, sub_eq_zero] at h0; exact h0.symm
  have hnf0 : nf = 0 :=
    eq_zero_of_mem_span_of_eval_piv_eq_zero ξ inv.QB_eval inv.isEchelon.1 inv.isEchelon.2 hnf_span
      fun pr hpr ↦ by
        have hne_piv : pr.1 ≠ k₀ := fun heq ↦
          hk₀ (List.mem_toFinset.2 (heq ▸ List.mem_map_of_mem hpr))
        rw [hev_eq pr.1, eval_bmIndicatorPoly]; split_ifs with h0
        · exact absurd h0 hne_piv
        · rfl
  have hk₀_ev : MvPolynomial.eval (ξ k₀) nf = 1 := by rw [hev_eq k₀, eval_bmIndicatorPoly]; simp
  rw [hnf0, map_zero] at hk₀_ev; exact zero_ne_one hk₀_ev

/-- The Newton-like basis list `Q` returned by `bmAlgorithm` has length `μ`. -/
theorem bmAlgorithm_newton_length (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F)) :
    (bmAlgorithm m ξ).2.2.length = μ :=
  (bmClassicalInv_final m ξ).1.QB_eval.length_eq.trans (bmLoop_init_B_length m ξ)

/-- The Gröbner escalier list `N` returned by `bmAlgorithm` has length `μ`. -/
theorem bmAlgorithm_escalier_length (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F)) :
    (bmAlgorithm m ξ).2.1.length = μ :=
  (bmClassicalInv_final m ξ).1.QN_props.length_eq.symm.trans (bmAlgorithm_newton_length m ξ)

/-- Every polynomial `Q[j]` returned by `bmAlgorithm` is monic with leading exponent `N[j]` and
support contained in `{t | t ∈ N}`. -/
theorem bmAlgorithm_newton_monic_degree_support (m : MonomialOrder (Fin d))
    (ξ : Fin μ ↪ (Fin d → F)) (j : ℕ) (hj : j < μ) :
    let out := bmAlgorithm m ξ
    have hjQ : j < out.2.2.length := (bmAlgorithm_newton_length m ξ).symm ▸ hj
    have hjN : j < out.2.1.length := (bmAlgorithm_escalier_length m ξ).symm ▸ hj
    m.Monic (out.2.2[j]'hjQ) ∧ m.degree (out.2.2[j]'hjQ) = (out.2.1[j]'hjN) ∧
      (out.2.2[j]'hjQ) ∈ MvPolynomial.restrictSupport F {t | t ∈ out.2.1} :=
  (List.forall₂_iff_get.1 (bmClassicalInv_final m ξ).1.QN_props).2 j _ _

end ClassicalCorrectness

/-! ### Pivot-Normalized Degree-Reducing Interpolation Newton Basis -/

section NormalizedBasis

variable {F : Type*} [Field F] {d μ : ℕ}

private noncomputable def bmPivotFun (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F))
    (i : Fin μ) : Fin μ :=
  ((bmLoop m ξ (bmInit d μ F)).B[i.1]'(by rw [bmLoop_init_B_length]; exact i.2)).1

private theorem bmPivotFun_injective (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F)) :
    Function.Injective (bmPivotFun m ξ) := fun i j hij ↦ by
  have hpw := List.pairwise_iff_getElem.1 (bmClassicalInv_final m ξ).1.isEchelon.nodup_pivots
  by_contra hne; have hlen := bmLoop_init_B_length m ξ
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have h1 := hpw i.1 j.1 (by simp [hlen]) (by simp [hlen]) hlt
    simp only [List.getElem_map] at h1; exact h1 hij
  · have h1 := hpw j.1 i.1 (by simp [hlen]) (by simp [hlen]) hgt
    simp only [List.getElem_map] at h1; exact h1 hij.symm

/-- Permutation of `Fin μ` ordering the evaluation points by the pivot columns extracted during
`bmAlgorithm`. -/
noncomputable def bmPivotPerm (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F)) :
    Equiv.Perm (Fin μ) :=
  Equiv.ofBijective (bmPivotFun m ξ)
    ((Fintype.bijective_iff_injective_and_card (bmPivotFun m ξ)).2 ⟨bmPivotFun_injective m ξ, rfl⟩)

@[simp, grind =]
theorem bmPivotPerm_apply (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F)) (i : Fin μ) :
    bmPivotPerm m ξ i =
      ((bmLoop m ξ (bmInit d μ F)).B[i.1]'(by rw [bmLoop_init_B_length]; exact i.2)).1 := by rfl

/-- Pivot-normalized Newton basis obtained by dividing each `Q[j]` of `bmAlgorithm` by its nonzero
pivot evaluation entry in `B[j]`. -/
noncomputable def bmNormalizedBasis (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F))
    (j : Fin μ) : MvPolynomial (Fin d) F :=
  let pr := (bmLoop m ξ (bmInit d μ F)).B[j.1]'(by rw [bmLoop_init_B_length]; exact j.2)
  MvPolynomial.C (pr.2 pr.1)⁻¹ *
    ((bmAlgorithm m ξ).2.2[j.1]'(by rw [bmAlgorithm_newton_length]; exact j.2))

/-- Unfolding lemma for `bmNormalizedBasis`. -/
theorem bmNormalizedBasis_def (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F)) (j : Fin μ) :
    bmNormalizedBasis m ξ j =
      let pr := (bmLoop m ξ (bmInit d μ F)).B[j.1]'(by rw [bmLoop_init_B_length]; exact j.2)
      MvPolynomial.C (pr.2 pr.1)⁻¹ *
        ((bmAlgorithm m ξ).2.2[j.1]'(by rw [bmAlgorithm_newton_length]; exact j.2)) := by rfl

theorem bmNormalizedBasis_degree (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F))
    (j : Fin μ) :
    m.degree (bmNormalizedBasis m ξ j) =
      (bmAlgorithm m ξ).2.1[j.1]'(by rw [bmAlgorithm_escalier_length]; exact j.2) := by
  classical
  obtain ⟨inv, _⟩ := bmClassicalInv_final m ξ
  have hjB : j.1 < (bmLoop m ξ (bmInit d μ F)).B.length := by rw [bmLoop_init_B_length]; exact j.2
  have hjQ : j.1 < (bmAlgorithm m ξ).2.2.length := by rw [bmAlgorithm_newton_length]; exact j.2
  have hjN : j.1 < (bmAlgorithm m ξ).2.1.length := by rw [bmAlgorithm_escalier_length]; exact j.2
  let pr := (bmLoop m ξ (bmInit d μ F)).B[j.1]'hjB; let q := (bmAlgorithm m ξ).2.2[j.1]'hjQ
  have hinv_nz : (pr.2 pr.1)⁻¹ ≠ 0 := inv_ne_zero (inv.isEchelon.1 pr (List.getElem_mem _))
  obtain ⟨hqM, hqDeg, _⟩ := (List.forall₂_iff_get.1 inv.QN_props).2 j.1 hjQ hjN
  have hsupp : (MvPolynomial.C (pr.2 pr.1)⁻¹ * q).support = q.support := by
    ext c; simp [MvPolynomial.mem_support_iff, hinv_nz]
  exact (m.toSyn.injective (le_antisymm
    (m.degree_le_iff.2 fun c hc ↦ m.le_degree (hsupp ▸ hc))
    (m.le_degree (hsupp.symm ▸ m.degree_mem_support hqM.ne_zero)))).trans hqDeg

/-- The leading exponents of `bmNormalizedBasis` are strictly increasing with respect to `m`. -/
theorem bmNormalizedBasis_strictMono (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F)) :
    StrictMono (m.toSyn ∘ m.degree ∘ bmNormalizedBasis m ξ) := fun i j hij ↦ by
  simp only [Function.comp_apply, bmNormalizedBasis_degree]
  exact List.pairwise_iff_getElem.1 (bmAlgorithm_escalier_pairwise m ξ) i.1 j.1 _ _ hij

/-- Upper-unitriangular evaluation property of `bmNormalizedBasis` at the pivot-ordered points:
for `i ≤ j`, `eval (ξ (bmPivotPerm m ξ i)) (bmNormalizedBasis m ξ j) = if i = j then 1 else 0`. -/
theorem bmNormalizedBasis_eval_le (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F))
    {i j : Fin μ} (hij : i ≤ j) :
    MvPolynomial.eval (ξ (bmPivotPerm m ξ i)) (bmNormalizedBasis m ξ j) =
      if i = j then 1 else 0 := by
  obtain ⟨inv, _⟩ := bmClassicalInv_final m ξ; let st := bmLoop m ξ (bmInit d μ F)
  have hiB : i.1 < st.B.length := by rw [bmLoop_init_B_length]; exact i.2
  have hjB : j.1 < st.B.length := by rw [bmLoop_init_B_length]; exact j.2
  have hjQ : j.1 < (bmAlgorithm m ξ).2.2.length := by rw [bmAlgorithm_newton_length]; exact j.2
  have hev : MvPolynomial.eval (ξ (bmPivotPerm m ξ i)) (st.Q[j.1]'hjQ) =
      (st.B[j.1]'hjB).2 (st.B[i.1]'hiB).1 :=
    (List.forall₂_iff_get.1 inv.QB_eval).2 j.1 hjQ hjB (bmPivotPerm m ξ i)
  change MvPolynomial.eval (ξ (bmPivotPerm m ξ i))
    (MvPolynomial.C ((st.B[j.1]'hjB).2 (st.B[j.1]'hjB).1)⁻¹ * (st.Q[j.1]'hjQ)) = _
  rw [map_mul, MvPolynomial.eval_C, hev]; split_ifs with heq
  · subst heq; exact inv_mul_cancel₀ (inv.isEchelon.1 _ (List.getElem_mem _))
  · rw [List.pairwise_iff_getElem.1 inv.isEchelon.2 i.1 j.1 hiB hjB
      (lt_of_le_of_ne hij (Fin.val_ne_of_ne heq)), mul_zero]

/-- Every element of `bmNormalizedBasis` is supported on the standard monomials of the vanishing
ideal. -/
theorem bmNormalizedBasis_mem_restrictSupport (m : MonomialOrder (Fin d))
    (ξ : Fin μ ↪ (Fin d → F)) (j : Fin μ) :
    bmNormalizedBasis m ξ j ∈ MvPolynomial.restrictSupport F
      (m.standardMonomials (MvPolynomial.vanishingIdeal F (Set.range ξ))) := by
  rw [← bmAlgorithm_standardMonomials m ξ]
  change MvPolynomial.C _ * _ ∈ _; rw [← MvPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (bmAlgorithm_newton_monic_degree_support m ξ j.1 j.2).2.2

/-- The `F`-span of `bmNormalizedBasis` equals the standard-monomial subspace of the vanishing
ideal. -/
theorem span_bmNormalizedBasis (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F)) :
    Submodule.span F (Set.range (bmNormalizedBasis m ξ)) =
      MvPolynomial.restrictSupport F
        (m.standardMonomials (MvPolynomial.vanishingIdeal F (Set.range ξ))) := by
  refine le_antisymm (Submodule.span_le.2 fun _ ⟨j, hj⟩ ↦
    hj ▸ bmNormalizedBasis_mem_restrictSupport m ξ j) ?_
  obtain ⟨inv, _⟩ := bmClassicalInv_final m ξ; let st := bmLoop m ξ (bmInit d μ F)
  rw [← bmAlgorithm_standardMonomials m ξ]
  refine (restrictSupport_le_span_of_forall_monomial_mem inv.span_Q).trans
    (Submodule.span_le.2 fun q hq ↦ ?_)
  obtain ⟨j, hjQ, rfl⟩ := List.getElem_of_mem hq
  have hjμ : j < μ := by
    have hlen : st.Q.length = μ := bmAlgorithm_newton_length m ξ; rwa [hlen] at hjQ
  have hjB : j < st.B.length := by rw [bmLoop_init_B_length]; exact hjμ
  let pr := st.B[j]'hjB
  have hmul : st.Q[j] = pr.2 pr.1 • bmNormalizedBasis m ξ ⟨j, hjμ⟩ := by
    change st.Q[j] = pr.2 pr.1 • (MvPolynomial.C (pr.2 pr.1)⁻¹ * st.Q[j])
    rw [MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← MvPolynomial.C_mul,
      mul_inv_cancel₀ (inv.isEchelon.1 pr (List.getElem_mem _)), map_one, one_mul]
  rw [hmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hjμ⟩, rfl⟩)

end NormalizedBasis

/-! ### Warm-Start Border Reduction -/

section WarmStart

variable {F : Type*} [Field F] {d μ : ℕ}

/-- Border exponent finset `(⋃_{t ∈ N} {t + e_r | r ∈ Fin d}) \ N` of a finite exponent set `N`. -/
noncomputable def borderExp (N : Finset (Fin d →₀ ℕ)) : Finset (Fin d →₀ ℕ) :=
  (N.biUnion fun t ↦ Finset.univ.image fun r : Fin d ↦ t + Finsupp.single r 1) \ N

/-- Unfolding lemma for `borderExp`. -/
theorem borderExp_def (N : Finset (Fin d →₀ ℕ)) :
    borderExp N =
      (N.biUnion fun t ↦ Finset.univ.image fun r : Fin d ↦ t + Finsupp.single r 1) \ N := by rfl

@[simp, grind =]
theorem mem_borderExp_iff {N : Finset (Fin d →₀ ℕ)} {α : Fin d →₀ ℕ} :
    α ∈ borderExp N ↔ (∃ t ∈ N, ∃ r : Fin d, t + Finsupp.single r 1 = α) ∧ α ∉ N := by
  simp [borderExp]

private theorem exists_mem_borderExp_le {N : Finset (Fin d →₀ ℕ)} (h0 : (0 : Fin d →₀ ℕ) ∈ N) :
    ∀ α : Fin d →₀ ℕ, α ∉ N → ∃ b ∈ borderExp N, b ≤ α := by
  have key : ∀ n : ℕ, ∀ α : Fin d →₀ ℕ, (∑ i : Fin d, α i) = n → α ∉ N →
      ∃ b ∈ borderExp N, b ≤ α := fun n ↦
    Nat.strongRecOn n fun n ih α hsum hα ↦ by
      obtain ⟨r, hr⟩ := DFunLike.ne_iff.1 (fun heq : α = 0 ↦ hα (heq ▸ h0))
      have hsing_le : Finsupp.single r 1 ≤ α := fun i ↦ by
        rcases eq_or_ne i r with rfl | hir
        · simp only [Finsupp.single_eq_same]; exact Nat.one_le_iff_ne_zero.2 hr
        · simp [hir.symm]
      let α' := α - Finsupp.single r 1
      have hadd : α' + Finsupp.single r 1 = α := tsub_add_cancel_of_le hsing_le
      by_cases hα' : α' ∈ N
      · exact ⟨α, mem_borderExp_iff.2 ⟨⟨α', hα', r, hadd⟩, hα⟩, le_rfl⟩
      · have hsum_lt : (∑ i : Fin d, α' i) < n := by
          have hsum_eq : (∑ i : Fin d, α' i) + ∑ i : Fin d, (Finsupp.single r (1 : ℕ)) i = n := by
            rw [← Finset.sum_add_distrib]
            simpa [← hsum] using Finset.sum_congr rfl fun i _ ↦ DFunLike.congr_fun hadd i
          have hsing_sum : (∑ i : Fin d, (Finsupp.single r (1 : ℕ)) i) = 1 := by simp
          omega
        obtain ⟨b, hb, hb_le⟩ := ih _ hsum_lt α' rfl hα'
        exact ⟨b, hb, hb_le.trans tsub_le_self⟩
  exact fun α hα ↦ key _ α rfl hα

/-- Sorts a finite set of exponents in increasing order with respect to `m`. -/
noncomputable def bmSortExp (m : MonomialOrder (Fin d))
    (S : Finset (Fin d →₀ ℕ)) : List (Fin d →₀ ℕ) :=
  ((S.map m.toSyn.toEmbedding).sort (· ≤ ·)).map m.toSyn.symm

theorem bmSortExp_nodup (m : MonomialOrder (Fin d)) (S : Finset (Fin d →₀ ℕ)) :
    (bmSortExp m S).Nodup :=
  ((S.map m.toSyn.toEmbedding).sort_nodup (· ≤ ·)).map m.toSyn.symm.injective

@[simp, grind =]
theorem mem_bmSortExp_iff (m : MonomialOrder (Fin d)) {S : Finset (Fin d →₀ ℕ)}
    {α : Fin d →₀ ℕ} : α ∈ bmSortExp m S ↔ α ∈ S := by
  simp only [bmSortExp, List.mem_map, Finset.mem_sort, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; change m.toSyn.symm (m.toSyn b) ∈ S; simpa using hb
  · exact fun hα ↦ ⟨m.toSyn α, ⟨α, hα, rfl⟩, m.toSyn.symm_apply_apply α⟩

/-- Evaluation matrix `C_{h, k} = eval (ξ k) (Q h)` of a family `Q : Fin μ → MvPolynomial (Fin d) F`
at points `ξ : Fin μ ↪ (Fin d → F)`. -/
noncomputable def bmEvalMatrix (ξ : Fin μ ↪ (Fin d → F))
    (Q : Fin μ → MvPolynomial (Fin d) F) : Matrix (Fin μ) (Fin μ) F :=
  Matrix.of fun h k ↦ MvPolynomial.eval (ξ k) (Q h)

/-- Unfolding lemma for `bmEvalMatrix`. -/
theorem bmEvalMatrix_def (ξ : Fin μ ↪ (Fin d → F)) (Q : Fin μ → MvPolynomial (Fin d) F) :
    bmEvalMatrix ξ Q = Matrix.of fun h k ↦ MvPolynomial.eval (ξ k) (Q h) := by rfl

@[simp, grind =]
theorem bmEvalMatrix_apply (ξ : Fin μ ↪ (Fin d → F)) (Q : Fin μ → MvPolynomial (Fin d) F)
    (h k : Fin μ) : bmEvalMatrix ξ Q h k = MvPolynomial.eval (ξ k) (Q h) := by rfl

/-- Initial state for warm-start Buchberger–Möller border reduction from a known Gröbner escalier
`N`, Newton basis `Q`, border queue `borderExp N`, and upper-unitriangular evaluation matrix `C`. -/
noncomputable def bmWarmStartState (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F))
    (N : Finset (Fin d →₀ ℕ)) (Q : Fin μ → MvPolynomial (Fin d) F) : BMState d μ F :=
  ⟨[], bmSortExp m N, List.ofFn Q, bmSortExp m (borderExp N),
    List.ofFn fun h : Fin μ ↦ (h, bmEvalMatrix ξ Q h)⟩

/-- Warm-start Buchberger–Möller border reduction returning the reduced Gröbner basis list `G`. -/
noncomputable def bmWarmStartReduce (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F))
    (N : Finset (Fin d →₀ ℕ)) (Q : Fin μ → MvPolynomial (Fin d) F) :
    List (MvPolynomial (Fin d) F) :=
  (bmLoop m ξ (bmWarmStartState m ξ N Q)).G

/-- Unfolding lemma for `bmWarmStartReduce`. -/
theorem bmWarmStartReduce_def (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F))
    (N : Finset (Fin d →₀ ℕ)) (Q : Fin μ → MvPolynomial (Fin d) F) :
    bmWarmStartReduce m ξ N Q = (bmLoop m ξ (bmWarmStartState m ξ N Q)).G := by rfl

private theorem bmWarmStartRows_isEchelon {ξ : Fin μ ↪ (Fin d → F)}
    {Q : Fin μ → MvPolynomial (Fin d) F}
    (hC_diag : ∀ h : Fin μ, bmEvalMatrix ξ Q h h = 1)
    (hC_sub : ∀ h k : Fin μ, k < h → bmEvalMatrix ξ Q h k = 0) :
    (∀ pr ∈ List.ofFn (fun h : Fin μ ↦ (h, bmEvalMatrix ξ Q h)), pr.2 pr.1 ≠ 0) ∧
      (List.ofFn fun h : Fin μ ↦ (h, bmEvalMatrix ξ Q h)).Pairwise
        fun pr₁ pr₂ ↦ pr₂.2 pr₁.1 = 0 := by
  refine ⟨fun pr hpr ↦ ?_, List.pairwise_ofFn.2 fun i j hij ↦ hC_sub j i hij⟩
  obtain ⟨h, rfl⟩ := List.mem_ofFn.1 hpr; dsimp only; rw [hC_diag h]; exact one_ne_zero

/-- Row reduction against an upper-unitriangular `μ × μ` evaluation matrix always reduces every
vector in `Fin μ → F` to `0`. -/
theorem bmReduceVec_warmStart_eq_zero {ξ : Fin μ ↪ (Fin d → F)}
    {Q : Fin μ → MvPolynomial (Fin d) F}
    (hC_diag : ∀ h : Fin μ, bmEvalMatrix ξ Q h h = 1)
    (hC_sub : ∀ h k : Fin μ, k < h → bmEvalMatrix ξ Q h k = 0) (cur : Fin μ → F) :
    (bmReduceVec (List.ofFn fun h : Fin μ ↦ (h, bmEvalMatrix ξ Q h)) cur).1 = 0 := by
  obtain ⟨hpiv, hpw⟩ := bmWarmStartRows_isEchelon hC_diag hC_sub
  ext k; exact bmReduceVec_apply_piv_eq_zero hpiv hpw cur (List.mem_ofFn.2 ⟨k, rfl⟩)

private theorem bmLinCombPoly_ofFn (as : List F) (Q : Fin μ → MvPolynomial (Fin d) F)
    (hlen : as.length = μ) :
    bmLinCombPoly as (List.ofFn Q) = ∑ h : Fin μ, MvPolynomial.C (as[h.1]'(hlen ▸ h.2)) * Q h := by
  unfold bmLinCombPoly
  rw [List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp
    (l₁ := List.zipWith (fun a q ↦ MvPolynomial.C a * q) as (List.ofFn Q))
    (l₂ := List.ofFn fun h : Fin μ ↦ MvPolynomial.C (as[h.1]'(hlen ▸ h.2)) * Q h), Fin.sum_ofFn]

private structure BMWarmInv (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F))
    (N : Finset (Fin d →₀ ℕ)) (Q : Fin μ → MvPolynomial (Fin d) F)
    (st : BMState d μ F) : Prop where
  eq_N : st.N = bmSortExp m N
  eq_Q : st.Q = List.ofFn Q
  eq_B : st.B = List.ofFn fun h : Fin μ ↦ (h, bmEvalMatrix ξ Q h)
  qInv : BMQueueInv m (MvPolynomial.vanishingIdeal F (Set.range ξ)) (N : Set _) st.G st.L
  L_sub : ∀ l ∈ st.L, l ∈ borderExp N
  G_extra : ∀ g ∈ st.G, m.degree g ∈ borderExp N ∧
    ∃ a : Fin μ → F,
      g = MvPolynomial.monomial (m.degree g) 1 - ∑ h : Fin μ, MvPolynomial.C (a h) * Q h

section WarmTheorems

variable (m : MonomialOrder (Fin d)) (ξ : Fin μ ↪ (Fin d → F)) (hμ : 0 < μ)
  {N : Finset (Fin d →₀ ℕ)}
  (hN : (N : Set (Fin d →₀ ℕ)) =
    m.standardMonomials (MvPolynomial.vanishingIdeal F (Set.range ξ)))
  {Q : Fin μ → MvPolynomial (Fin d) F}
  (hQsupp : ∀ h : Fin μ, (↑(Q h).support : Set (Fin d →₀ ℕ)) ⊆ (N : Set (Fin d →₀ ℕ)))
  (hC_diag : ∀ h : Fin μ, bmEvalMatrix ξ Q h h = 1)
  (hC_sub : ∀ h k : Fin μ, k < h → bmEvalMatrix ξ Q h k = 0)
include hμ hN hQsupp hC_diag hC_sub

private theorem bmWarmInv_final_aux :
    BMWarmInv m ξ N Q (bmLoop m ξ (bmWarmStartState m ξ N Q)) ∧
      (bmLoop m ξ (bmWarmStartState m ξ N Q)).L = [] := by
  have h0N : (0 : Fin d →₀ ℕ) ∈ N := by
    rw [← Finset.mem_coe, hN]; exact zero_mem_standardMonomials_vanishingIdeal m ξ hμ
  refine bmLoop_preserves m ξ
    (fun _ inv ↦ let ⟨hpiv, hpw⟩ := bmWarmStartRows_isEchelon hC_diag hC_sub
      ⟨inv.eq_B ▸ hpiv, inv.eq_B ▸ hpw⟩)
    (fun st inv hL ↦ ?_)
    { eq_N := rfl, eq_Q := rfl, eq_B := rfl
      qInv := { nodup_L := bmSortExp_nodup m (borderExp N), lt_G_L := by simp [bmWarmStartState],
                not_deg_le_L := by simp [bmWarmStartState], order_G := by simp [bmWarmStartState],
                G_props := by simp [bmWarmStartState],
                frontier := fun α ↦ (em (α ∈ N)).elim Or.inl fun hα ↦
                  let ⟨b, hb, hle⟩ := exists_mem_borderExp_le h0N α hα
                  Or.inr (Or.inr ⟨b, (mem_bmSortExp_iff m).2 hb, hle⟩) }
      L_sub := fun _ hl ↦ (mem_bmSortExp_iff m).1 hl, G_extra := by simp [bmWarmStartState] }
  unfold bmStep; dsimp only; set t := bmMinExp m st.L hL
  have ht_border : t ∈ borderExp N := inv.L_sub t (bmMinExp_mem m st.L hL)
  have ht_notStd : t ∉ m.standardMonomials (MvPolynomial.vanishingIdeal F (Set.range ξ)) := by
    rw [← hN, Finset.mem_coe]; exact (mem_borderExp_iff.1 ht_border).2
  set evalT : Fin μ → F := fun k ↦ MvPolynomial.eval (ξ k) (MvPolynomial.monomial t 1)
  set red := bmReduceVec st.B evalT
  have hred0 : red.1 = 0 := by
    change (bmReduceVec st.B evalT).1 = 0
    rw [inv.eq_B]; exact bmReduceVec_warmStart_eq_zero hC_diag hC_sub evalT
  set r := bmLinCombPoly red.2 st.Q; set poly := MvPolynomial.monomial t (1 : F) - r
  have hQB :
      List.Forall₂ (fun q pr ↦ ∀ k : Fin μ, MvPolynomial.eval (ξ k) q = pr.2 k) st.Q st.B := by
    rw [inv.eq_Q, inv.eq_B, List.forall₂_iff_get]; exact ⟨by simp, fun _ _ _ _ ↦ by simp⟩
  have hpoly_I : poly ∈ MvPolynomial.vanishingIdeal F (Set.range ξ) :=
    (mem_vanishingIdeal_range_iff ξ poly).2 fun k ↦ by
      change MvPolynomial.eval (ξ k) (MvPolynomial.monomial t 1 - bmLinCombPoly red.2 st.Q) = 0
      rw [map_sub, eval_bmLinCombPoly ξ red.2 hQB k]
      simpa [red, evalT, congr_fun hred0 k] using (congr_fun (bmReduceVec_fst_eq st.B evalT) k).symm
  have hr_supp : r ∈ MvPolynomial.restrictSupport F (N : Set (Fin d →₀ ℕ)) :=
    bmLinCombPoly_mem_restrictSupport red.2 fun q hq ↦ by
      rw [inv.eq_Q] at hq; obtain ⟨h, rfl⟩ := List.mem_ofFn.1 hq
      exact (MvPolynomial.mem_restrictSupport_iff F).2 (hQsupp h)
  obtain ⟨hpoly_deg, hpoly_monic⟩ :=
    monic_monomial_sub_of_notMem_standardMonomials m ht_notStd (hN ▸ hr_supp) hpoly_I
  have has_len : red.2.length = μ := by
    change (bmReduceVec st.B evalT).2.length = μ
    rw [bmReduceVec_snd_length, inv.eq_B, List.length_ofFn]
  have hpoly_sum : ∃ a : Fin μ → F,
      poly = MvPolynomial.monomial t 1 - ∑ h : Fin μ, MvPolynomial.C (a h) * Q h :=
    ⟨fun h ↦ red.2[h.1]'(by rw [has_len]; exact h.2), by
      change MvPolynomial.monomial t 1 - bmLinCombPoly red.2 st.Q = _
      rw [inv.eq_Q, bmLinCombPoly_ofFn red.2 Q has_len]⟩
  simp only [hred0, ↓reduceDIte]
  exact
    { eq_N := inv.eq_N, eq_Q := inv.eq_Q, eq_B := inv.eq_B
      qInv := inv.qInv.step_bm4 hL hr_supp hpoly_I hpoly_deg hpoly_monic
      L_sub := fun l hl ↦ inv.L_sub l (List.mem_of_mem_erase (List.mem_filter.1 hl).1)
      G_extra := fun g hg ↦ (List.mem_append.1 hg).elim (inv.G_extra g) fun hgP ↦ by
        rw [List.mem_singleton.1 hgP]
        exact ⟨hpoly_deg.symm ▸ ht_border, by rw [hpoly_deg]; exact hpoly_sum⟩ }

/-- Warm-start border reduction never enters the escalier-extension branch: `N`, `Q`, and `B`
remain identical to their initial warm-start values upon termination. -/
theorem bmLoop_warmStart_preserves_NQB :
    let st := bmLoop m ξ (bmWarmStartState m ξ N Q)
    st.N = bmSortExp m N ∧ st.Q = List.ofFn Q ∧
      st.B = List.ofFn fun h : Fin μ ↦ (h, bmEvalMatrix ξ Q h) :=
  let ⟨inv, _⟩ := bmWarmInv_final_aux m ξ hμ hN hQsupp hC_diag hC_sub
  ⟨inv.eq_N, inv.eq_Q, inv.eq_B⟩

/-- Every polynomial `g` produced by `bmWarmStartReduce` is monic in the vanishing ideal, has
leading exponent in `borderExp N`, non-leading support in `N`, and representation
`monomial (m.degree g) 1 - ∑ h, C (a h) * Q h`. -/
theorem bmWarmStartReduce_mem_props {g : MvPolynomial (Fin d) F}
    (hg : g ∈ bmWarmStartReduce m ξ N Q) :
    g ∈ MvPolynomial.vanishingIdeal F (Set.range ξ) ∧ m.Monic g ∧ m.degree g ∈ borderExp N ∧
      (↑(g - MvPolynomial.monomial (m.degree g) 1).support : Set (Fin d →₀ ℕ)) ⊆
        (N : Set (Fin d →₀ ℕ)) ∧
      ∃ a : Fin μ → F,
        g = MvPolynomial.monomial (m.degree g) 1 - ∑ h : Fin μ, MvPolynomial.C (a h) * Q h :=
  let ⟨inv, _⟩ := bmWarmInv_final_aux m ξ hμ hN hQsupp hC_diag hC_sub
  let ⟨hgI, hgM, hgS⟩ := inv.qInv.G_props g hg
  let ⟨hgB, hsum⟩ := inv.G_extra g hg
  ⟨hgI, hgM, hgB, (MvPolynomial.mem_restrictSupport_iff F).1 hgS, hsum⟩

/-- The list `bmWarmStartReduce m ξ N Q` has strictly increasing leading exponents with respect to
`m`. -/
theorem bmWarmStartReduce_pairwise_degree :
    ((bmWarmStartReduce m ξ N Q).map m.degree).Pairwise fun a b ↦ a ≺[m] b :=
  List.pairwise_map.2
    ((bmWarmInv_final_aux m ξ hμ hN hQsupp hC_diag hC_sub).1.qInv.order_G.imp fun h ↦ h.1)

/-- The list `bmWarmStartReduce m ξ N Q` is duplicate-free. -/
theorem bmWarmStartReduce_nodup : (bmWarmStartReduce m ξ N Q).Nodup :=
  List.Nodup.of_map m.degree
    ((bmWarmStartReduce_pairwise_degree m ξ hμ hN hQsupp hC_diag hC_sub).imp
      fun hab hEq ↦ hab.ne (congrArg m.toSyn hEq))

/-- Warm-start Buchberger–Möller border reduction outputs the reduced monic Gröbner basis of the
vanishing ideal `MvPolynomial.vanishingIdeal F (Set.range ξ)`. -/
theorem bmWarmStartReduce_isReducedGroebnerBasis :
    m.IsReducedGroebnerBasis {g | g ∈ bmWarmStartReduce m ξ N Q}
      (MvPolynomial.vanishingIdeal F (Set.range ξ)) := by
  obtain ⟨inv, hLnil⟩ := bmWarmInv_final_aux m ξ hμ hN hQsupp hC_diag hC_sub
  refine isReducedGroebnerBasis_of_bmList m inv.qInv.order_G
    (fun g hg ↦ let ⟨hgI, hgM, hgS⟩ := inv.qInv.G_props g hg; ⟨hgI, hgM, hN ▸ hgS⟩)
    fun α hα ↦ ?_
  rcases inv.qInv.frontier α with hS | ⟨g, hg, hle⟩ | ⟨l, hl, _⟩
  · exact absurd (hN ▸ hS) hα
  · exact ⟨g, hg, hle⟩
  · simp [hLnil] at hl

/-- Warm-start border reduction returns the exact same sorted list of reduced Gröbner basis
polynomials as classical `bmAlgorithm`. -/
theorem bmWarmStartReduce_eq_bmAlgorithm_fst :
    bmWarmStartReduce m ξ N Q = (bmAlgorithm m ξ).1 := by
  have hRed₁ := bmWarmStartReduce_isReducedGroebnerBasis m ξ hμ hN hQsupp hC_diag hC_sub
  have hRed₂ := bmAlgorithm_isReducedGroebnerBasis m ξ
  have hSetEq := hRed₁.eq hRed₂
  have hPerm : (bmWarmStartReduce m ξ N Q).Perm (bmAlgorithm m ξ).1 :=
    (List.perm_ext_iff_of_nodup (bmWarmStartReduce_nodup m ξ hμ hN hQsupp hC_diag hC_sub)
      (bmAlgorithm_nodup_fst m ξ)).2 fun g ↦ Set.ext_iff.1 hSetEq g
  have hPw₁ : ((bmWarmStartReduce m ξ N Q).map (m.toSyn ∘ m.degree)).Pairwise (· < ·) := by
    rw [← List.map_map, List.pairwise_map]
    exact bmWarmStartReduce_pairwise_degree m ξ hμ hN hQsupp hC_diag hC_sub
  have hPw₂ : ((bmAlgorithm m ξ).1.map (m.toSyn ∘ m.degree)).Pairwise (· < ·) := by
    rw [← List.map_map, List.pairwise_map]; exact bmAlgorithm_pairwise_degree_fst m ξ
  have hMapEq := list_eq_of_perm_of_pairwise_lt hPw₁ hPw₂ (hPerm.map (m.toSyn ∘ m.degree))
  refine List.ext_getElem (by simpa using congrArg List.length hMapEq) fun i hi₁ hi₂ ↦ ?_
  have hOpt := congrArg (·[i]?) hMapEq
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
    Option.map_some, Option.some.injEq, Function.comp_apply] at hOpt
  exact hRed₁.eq_of_degree_eq hRed₂ (List.getElem_mem _) (List.getElem_mem _)
    (m.toSyn.injective hOpt)

end WarmTheorems

/-- Canonical instantiation of `bmWarmStartReduce` from `bmNormalizedBasis` on any nonempty finite
point tuple `ξ` reordered by `bmPivotPerm`. -/
theorem bmWarmStartReduce_bmNormalizedBasis (m : MonomialOrder (Fin d))
    (ξ : Fin μ ↪ (Fin d → F)) (hμ : 0 < μ) :
    let ξ' : Fin μ ↪ (Fin d → F) := (bmPivotPerm m ξ).toEmbedding.trans ξ
    let N : Finset (Fin d →₀ ℕ) := (bmAlgorithm m ξ).2.1.toFinset
    m.IsReducedGroebnerBasis
      {g | g ∈ bmWarmStartReduce m ξ' N (bmNormalizedBasis m ξ)}
      (MvPolynomial.vanishingIdeal F (Set.range ξ)) := by
  let ξ' : Fin μ ↪ (Fin d → F) := (bmPivotPerm m ξ).toEmbedding.trans ξ
  have hrange : Set.range ξ' = Set.range ξ := by
    ext x; simp only [ξ', Set.mem_range, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨bmPivotPerm m ξ k, hk⟩,
      fun ⟨k, hk⟩ ↦ ⟨(bmPivotPerm m ξ).symm k, by simpa using hk⟩⟩
  let N : Finset (Fin d →₀ ℕ) := (bmAlgorithm m ξ).2.1.toFinset
  have hN : (N : Set (Fin d →₀ ℕ)) =
      m.standardMonomials (MvPolynomial.vanishingIdeal F (Set.range ξ')) := by
    rw [hrange, ← bmAlgorithm_standardMonomials m ξ]; ext α; simp [N]
  have hQsupp : ∀ h : Fin μ,
      (↑(bmNormalizedBasis m ξ h).support : Set (Fin d →₀ ℕ)) ⊆ (N : Set (Fin d →₀ ℕ)) := fun h ↦ by
    rw [hN, hrange]
    exact (MvPolynomial.mem_restrictSupport_iff F).1 (bmNormalizedBasis_mem_restrictSupport m ξ h)
  have hC_diag : ∀ h : Fin μ, bmEvalMatrix ξ' (bmNormalizedBasis m ξ) h h = 1 := fun h ↦ by
    rw [bmEvalMatrix_apply]; simpa [ξ'] using bmNormalizedBasis_eval_le m ξ (le_refl h)
  have hC_sub : ∀ h k : Fin μ, k < h → bmEvalMatrix ξ' (bmNormalizedBasis m ξ) h k = 0 :=
    fun h k hkh ↦ by
      rw [bmEvalMatrix_apply]; simpa [ξ', hkh.ne] using bmNormalizedBasis_eval_le m ξ hkh.le
  simpa [hrange] using
    bmWarmStartReduce_isReducedGroebnerBasis m ξ' hμ hN hQsupp hC_diag hC_sub

end WarmStart

end Papers.arxiv_1003_2493
