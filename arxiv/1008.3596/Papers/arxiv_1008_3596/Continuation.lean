module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Feng, Wenyuan Wu, Jingzhong Zhang,
   "Exact Bivariate Polynomial Factorization in Q by Approximation of Roots", arXiv:1008.3596,
   https://arxiv.org/abs/1008.3596v1. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Papers.arxiv_1008_3596.Defs

import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Connected.Basic

/-!
# Homotopy Continuation, Degree Detection, and Root-to-Polynomial Recovery

Formalization of Section 4 (`Finding More Polynomials by Continuation`) of *Exact Bivariate
Polynomial Factorization in Q by Approximation of Roots* (`arXiv:1008.3596v1`): continuation
homotopy (Eq. (7)), degree-detection homotopy (Eq. (10)), irreducible-component path invariance
along curves avoiding pairwise factor intersections, Proposition 1 (Eq. (9)) bounding
the coefficient perturbation when reconstructing a monic polynomial from approximate roots,
leading-coefficient divisibility (Eq. (8)) for primitive parts in `ℤ[X]`, and exact polynomial
recovery by nearest-integer coefficient rounding.

## Main declarations

- **Continuation & degree-detection homotopies**: `contHomotopy`, `contHomotopy_zero`,
  `contHomotopy_one`, `contHomotopy_zero_eq_zero_iff`, `contHomotopy_one_eq_zero_iff`,
  `degDetectHomotopy`, `degDetectHomotopy_zero`, `degDetectHomotopy_one`,
  `degDetectHomotopy_zero_eq_zero_iff`, `degDetectHomotopy_one_eq_zero_iff`,
  `degDetect_same_factor`.
- **Root-to-polynomial perturbation bounds (Proposition 1)**: `polyFromRoots`,
  `polySupNorm`, `root2PolyCoeffBound`, `norm_coeff_polyFromRoots_le`,
  `polySupNorm_polyFromRoots_sub_le`, `prop_root2poly`.
- **Leading-coefficient divisibility & nearest-integer rounding**:
  `leadingCoeff_primPart_dvd_of_dvd`, `roundPoly`, `roundPoly_eq_of_norm_sub_lt_half`,
  `roundPoly_scaled_polyFromRoots_eq`.

## Source correspondence

Corresponds to Section 4 (lines 438–567) of
`main.tex`:
- Subsection 4.1 (Eq. (7)): `contHomotopy`, `contHomotopy_zero`, `contHomotopy_one`.
- Subsection 4.2 (Eq. (8), Proposition 1, Eq. (9), and scaling/rounding): `polyFromRoots`,
  `polySupNorm`, `root2PolyCoeffBound`, `norm_coeff_polyFromRoots_le`,
  `polySupNorm_polyFromRoots_sub_le`, `prop_root2poly`, `leadingCoeff_primPart_dvd_of_dvd`,
  `roundPoly`, `roundPoly_eq_of_norm_sub_lt_half`, `roundPoly_scaled_polyFromRoots_eq`.
- Subsection 4.3 (Eq. (10)): `degDetectHomotopy`, `degDetectHomotopy_zero`,
  `degDetectHomotopy_one`, `degDetect_same_factor`.
-/

@[expose] public section

namespace Papers.arxiv_1008_3596

open Polynomial

/-! ## Section 4.1 & 4.3: Continuation and Degree-Detection Homotopies -/

section HomotopyContinuation

/-- Continuation homotopy `H(x, y, t) = (f(x, y), (1 - t)(y - y₀) + t(y - y₁)γ)`
(Eq. (7)). -/
noncomputable def contHomotopy (f : Polynomial ℂ[X]) (y₀ y₁ γ x y : ℂ) (t : ℝ) : ℂ × ℂ :=
  ((evalY y f).eval x, (1 - (t : ℂ)) * (y - y₀) + (t : ℂ) * (y - y₁) * γ)

theorem contHomotopy_def (f : Polynomial ℂ[X]) (y₀ y₁ γ x y : ℂ) (t : ℝ) :
    contHomotopy f y₀ y₁ γ x y t =
      ((evalY y f).eval x, (1 - (t : ℂ)) * (y - y₀) + (t : ℂ) * (y - y₁) * γ) :=
  rfl

@[simp, grind =]
theorem contHomotopy_zero (f : Polynomial ℂ[X]) (y₀ y₁ γ x y : ℂ) :
    contHomotopy f y₀ y₁ γ x y 0 = ((evalY y f).eval x, y - y₀) := by
  simp [contHomotopy_def]

@[simp, grind =]
theorem contHomotopy_one (f : Polynomial ℂ[X]) (y₀ y₁ γ x y : ℂ) :
    contHomotopy f y₀ y₁ γ x y 1 = ((evalY y f).eval x, (y - y₁) * γ) := by
  simp [contHomotopy_def]

/-- At `t = 0`, the zeros of `contHomotopy` are precisely `(x, y₀)` with `f(x, y₀) = 0`. -/
theorem contHomotopy_zero_eq_zero_iff (f : Polynomial ℂ[X]) (y₀ y₁ γ x y : ℂ) :
    contHomotopy f y₀ y₁ γ x y 0 = 0 ↔ (evalY y₀ f).eval x = 0 ∧ y = y₀ := by
  simp only [contHomotopy_zero, Prod.mk_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨hf, rfl⟩
    exact ⟨hf, rfl⟩
  · rintro ⟨hf, rfl⟩
    exact ⟨hf, rfl⟩

/-- For `γ ≠ 0`, at `t = 1` the zeros of `contHomotopy` are precisely `(x, y₁)` with
`f(x, y₁) = 0`. -/
theorem contHomotopy_one_eq_zero_iff (f : Polynomial ℂ[X]) (y₀ y₁ : ℂ) {γ : ℂ}
    (hγ : γ ≠ 0) (x y : ℂ) :
    contHomotopy f y₀ y₁ γ x y 1 = 0 ↔ (evalY y₁ f).eval x = 0 ∧ y = y₁ := by
  simp only [contHomotopy_one, Prod.mk_eq_zero, mul_eq_zero, hγ, or_false, sub_eq_zero]
  constructor
  · rintro ⟨hf, rfl⟩
    exact ⟨hf, rfl⟩
  · rintro ⟨hf, rfl⟩
    exact ⟨hf, rfl⟩

/-- Degree-detection homotopy `H(x, y, t) = (f(x, y), (1 - t)(y - y₀) + t(x - x₀)γ)`
(Eq. (10)). -/
noncomputable def degDetectHomotopy (f : Polynomial ℂ[X]) (x₀ y₀ γ x y : ℂ) (t : ℝ) : ℂ × ℂ :=
  ((evalY y f).eval x, (1 - (t : ℂ)) * (y - y₀) + (t : ℂ) * (x - x₀) * γ)

theorem degDetectHomotopy_def (f : Polynomial ℂ[X]) (x₀ y₀ γ x y : ℂ) (t : ℝ) :
    degDetectHomotopy f x₀ y₀ γ x y t =
      ((evalY y f).eval x, (1 - (t : ℂ)) * (y - y₀) + (t : ℂ) * (x - x₀) * γ) :=
  rfl

@[simp, grind =]
theorem degDetectHomotopy_zero (f : Polynomial ℂ[X]) (x₀ y₀ γ x y : ℂ) :
    degDetectHomotopy f x₀ y₀ γ x y 0 = ((evalY y f).eval x, y - y₀) := by
  simp [degDetectHomotopy_def]

@[simp, grind =]
theorem degDetectHomotopy_one (f : Polynomial ℂ[X]) (x₀ y₀ γ x y : ℂ) :
    degDetectHomotopy f x₀ y₀ γ x y 1 = ((evalY y f).eval x, (x - x₀) * γ) := by
  simp [degDetectHomotopy_def]

/-- At `t = 0`, the zeros of `degDetectHomotopy` are precisely the slice `f(x, y₀) = 0`. -/
theorem degDetectHomotopy_zero_eq_zero_iff (f : Polynomial ℂ[X]) (x₀ y₀ γ x y : ℂ) :
    degDetectHomotopy f x₀ y₀ γ x y 0 = 0 ↔ (evalY y₀ f).eval x = 0 ∧ y = y₀ := by
  simp only [degDetectHomotopy_zero, Prod.mk_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨hf, rfl⟩
    exact ⟨hf, rfl⟩
  · rintro ⟨hf, rfl⟩
    exact ⟨hf, rfl⟩

/-- For `γ ≠ 0`, at `t = 1` the zeros of `degDetectHomotopy` are precisely the slice
`f(x₀, y) = 0` (`evalY_eval_comm`). -/
theorem degDetectHomotopy_one_eq_zero_iff (f : Polynomial ℂ[X]) (x₀ y₀ : ℂ) {γ : ℂ}
    (hγ : γ ≠ 0) (x y : ℂ) :
    degDetectHomotopy f x₀ y₀ γ x y 1 = 0 ↔ (evalX x₀ f).eval y = 0 ∧ x = x₀ := by
  simp only [degDetectHomotopy_one, Prod.mk_eq_zero, mul_eq_zero, hγ, or_false, sub_eq_zero]
  constructor
  · rintro ⟨hf, rfl⟩
    rw [evalY_eval_comm] at hf
    exact ⟨hf, rfl⟩
  · rintro ⟨hf, rfl⟩
    rw [evalY_eval_comm]
    exact ⟨hf, rfl⟩

private lemma continuous_poly_eval (q : ℂ[X]) :
    Continuous (fun x : ℂ ↦ q.eval x) := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add]
    exact ihp.add ihq
  | monomial d c =>
    simp only [Polynomial.eval_monomial]
    exact continuous_const.mul (continuous_id.pow d)

private lemma continuous_evalY_eval (p : Polynomial ℂ[X]) :
    Continuous (fun z : ℂ × ℂ ↦ (evalY z.2 p).eval z.1) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [evalY_add, Polynomial.eval_add]
    exact ihp.add ihq
  | monomial d q =>
    simp only [evalY_monomial, Polynomial.eval_mul, Polynomial.eval_C]
    exact ((continuous_poly_eval q).comp continuous_fst).mul (continuous_snd.pow d)

private lemma evalY_eval_prod {ι : Type*} (s : Finset ι) (fac : ι → Polynomial ℂ[X])
    (x y : ℂ) :
    (evalY y (∏ i ∈ s, fac i)).eval x = ∏ i ∈ s, (evalY y (fac i)).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalY_def]
  | insert a s ha ih =>
    simp [Finset.prod_insert ha, evalY_mul, Polynomial.eval_mul, ih]

/-- **Irreducible-component path invariance**: if `f = ∏ i ∈ s, fac i` in `Polynomial ℂ[X]` and a
continuous path `c : ℝ → ℂ × ℂ` on `[0, 1]` lies on `f(x, y) = 0` while avoiding all pairwise
intersections `fac i = 0 ∧ fac j = 0` (`i ≠ j`), then `c 0` and `c 1` vanish on the exact same
factors `fac i`. -/
theorem degDetect_same_factor {ι : Type*} (s : Finset ι) (fac : ι → Polynomial ℂ[X])
    {f : Polynomial ℂ[X]} (hf : f = ∏ i ∈ s, fac i) {c : ℝ → ℂ × ℂ}
    (hc_cont : ContinuousOn c (Set.Icc (0 : ℝ) 1))
    (hc_root : ∀ t ∈ Set.Icc (0 : ℝ) 1, (evalY (c t).2 f).eval (c t).1 = 0)
    (hc_disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ¬ ((evalY (c t).2 (fac i)).eval (c t).1 = 0 ∧
         (evalY (c t).2 (fac j)).eval (c t).1 = 0)) :
    ∀ i ∈ s, (evalY (c 0).2 (fac i)).eval (c 0).1 = 0 ↔
      (evalY (c 1).2 (fac i)).eval (c 1).1 = 0 := by
  classical
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  have hU_closed : ∀ i : ι,
      IsClosed {t : I | (evalY (c t).2 (fac i)).eval (c t).1 = 0} := by
    intro i
    have hcomp : Continuous (fun t : I ↦ (evalY (c t).2 (fac i)).eval (c t).1) :=
      ((continuous_evalY_eval (fac i)).comp_continuousOn hc_cont).comp_continuous
        continuous_subtype_val fun t ↦ t.2
    exact isClosed_singleton.preimage hcomp
  have hcover : ∀ t : I, ∃ i ∈ s, (evalY (c t).2 (fac i)).eval (c t).1 = 0 := by
    intro t
    have h0 := hc_root t t.2
    rw [hf, evalY_eval_prod, Finset.prod_eq_zero_iff] at h0
    exact h0
  have h0_mem : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have : PreconnectedSpace I :=
    Subtype.preconnectedSpace (isConnected_Icc (zero_le_one' ℝ)).isPreconnected
  have hconn : IsPreconnected (Set.univ : Set I) := isPreconnected_univ
  intro i his
  let A : Set I := {t : I | (evalY (c t).2 (fac i)).eval (c t).1 = 0}
  let B : Set I := ⋃ j ∈ s.erase i, {t : I | (evalY (c t).2 (fac j)).eval (c t).1 = 0}
  have hA_closed : IsClosed A := hU_closed i
  have hB_closed : IsClosed B := isClosed_biUnion_finset fun j _ ↦ hU_closed j
  have hAB_univ : A ∪ B = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨j, hjs, htj⟩ := hcover t
    by_cases hji : j = i
    · subst hji
      exact Or.inl htj
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, hjs⟩, htj⟩)
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro t htA htB
    rcases Set.mem_iUnion₂.mp htB with ⟨j, hj_er, htj⟩
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj_er
    exact hc_disj i his j hjs hji.symm t t.2 ⟨htA, htj⟩
  have hB_eq : B = Aᶜ := by
    ext t
    constructor
    · intro htB htA
      exact Set.disjoint_left.mp hAB_disj htA htB
    · intro htA
      have huniv : t ∈ A ∪ B := by rw [hAB_univ]; exact Set.mem_univ t
      exact huniv.resolve_left htA
  have hA_open : IsOpen A := isClosed_compl_iff.mp (hB_eq ▸ hB_closed)
  by_cases hA_ne : (Set.univ ∩ A).Nonempty
  · by_cases hAc_ne : (Set.univ ∩ Aᶜ).Nonempty
    · obtain ⟨t, _, htA, htAc⟩ :=
        hconn A Aᶜ hA_open hA_closed.isOpen_compl (fun x _ ↦ em (x ∈ A)) hA_ne hAc_ne
      exact absurd htA htAc
    · have h0A : (⟨0, h0_mem⟩ : I) ∈ A := by
        by_contra h0
        exact hAc_ne ⟨⟨0, h0_mem⟩, Set.mem_univ _, h0⟩
      have h1A : (⟨1, h1_mem⟩ : I) ∈ A := by
        by_contra h1
        exact hAc_ne ⟨⟨1, h1_mem⟩, Set.mem_univ _, h1⟩
      exact ⟨fun _ ↦ h1A, fun _ ↦ h0A⟩
  · have h0n : (⟨0, h0_mem⟩ : I) ∉ A := fun h0 ↦ hA_ne ⟨⟨0, h0_mem⟩, Set.mem_univ _, h0⟩
    have h1n : (⟨1, h1_mem⟩ : I) ∉ A := fun h1 ↦ hA_ne ⟨⟨1, h1_mem⟩, Set.mem_univ _, h1⟩
    exact ⟨fun h0 ↦ absurd h0 h0n, fun h1 ↦ absurd h1 h1n⟩

end HomotopyContinuation

/-! ## Section 4.2: Root-to-Polynomial Perturbation Bounds (Proposition 1) -/

section RootToPoly

/-- Monic univariate polynomial `∏ i : Fin m, (X - C (r i))` determined by roots `r`. -/
noncomputable def polyFromRoots {m : ℕ} (r : Fin m → ℂ) : ℂ[X] :=
  ∏ i : Fin m, (Polynomial.X - Polynomial.C (r i))

theorem polyFromRoots_def {m : ℕ} (r : Fin m → ℂ) :
    polyFromRoots r = ∏ i : Fin m, (Polynomial.X - Polynomial.C (r i)) :=
  rfl

theorem polyFromRoots_monic {m : ℕ} (r : Fin m → ℂ) : (polyFromRoots r).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (r i)

theorem polyFromRoots_natDegree {m : ℕ} (r : Fin m → ℂ) :
    (polyFromRoots r).natDegree = m := by
  rw [polyFromRoots_def,
    Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ Polynomial.monic_X_sub_C _)]
  simp

/-- Coefficient supremum norm `‖p‖_∞ = max_k ‖p.coeff k‖` of a complex polynomial `p : ℂ[X]`. -/
noncomputable def polySupNorm (p : ℂ[X]) : ℝ :=
  (Finset.range (p.natDegree + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ fun k ↦ ‖p.coeff k‖

theorem polySupNorm_def (p : ℂ[X]) :
    polySupNorm p = (Finset.range (p.natDegree + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ fun k ↦ ‖p.coeff k‖ :=
  rfl

theorem polySupNorm_nonneg (p : ℂ[X]) : 0 ≤ polySupNorm p :=
  (norm_nonneg (p.coeff 0)).trans
    (Finset.le_sup' (fun k ↦ ‖p.coeff k‖) (Finset.mem_range.mpr (Nat.zero_lt_succ _)))

@[simp]
theorem polySupNorm_zero : polySupNorm 0 = 0 := by
  simp [polySupNorm_def]

theorem norm_coeff_le_polySupNorm (p : ℂ[X]) (k : ℕ) : ‖p.coeff k‖ ≤ polySupNorm p := by
  by_cases hk : k < p.natDegree + 1
  · exact Finset.le_sup' (fun j ↦ ‖p.coeff j‖) (Finset.mem_range.mpr hk)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
    exact polySupNorm_nonneg p

theorem polySupNorm_le_iff (p : ℂ[X]) {B : ℝ} :
    polySupNorm p ≤ B ↔ ∀ k, ‖p.coeff k‖ ≤ B := by
  refine ⟨fun h k ↦ (norm_coeff_le_polySupNorm p k).trans h, fun h ↦ ?_⟩
  exact Finset.sup'_le _ _ fun k _ ↦ h k

theorem polySupNorm_add_le (p q : ℂ[X]) :
    polySupNorm (p + q) ≤ polySupNorm p + polySupNorm q := by
  rw [polySupNorm_le_iff]
  intro k
  rw [Polynomial.coeff_add]
  exact (norm_add_le _ _).trans (add_le_add (norm_coeff_le_polySupNorm p k)
    (norm_coeff_le_polySupNorm q k))

private lemma polySupNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    polySupNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polySupNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polySupNorm_add_le _ _).trans (add_le_add le_rfl ih)

theorem polySupNorm_C_mul (c : ℂ) (p : ℂ[X]) :
    polySupNorm (Polynomial.C c * p) = ‖c‖ * polySupNorm p := by
  apply le_antisymm
  · rw [polySupNorm_le_iff]
    intro k
    rw [Polynomial.coeff_C_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_coeff_le_polySupNorm p k) (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [mul_comm, ← le_div_iff₀ hc_pos, polySupNorm_le_iff]
      intro k
      rw [le_div_iff₀ hc_pos, mul_comm, ← norm_mul, ← Polynomial.coeff_C_mul]
      exact norm_coeff_le_polySupNorm (Polynomial.C c * p) k

/-- Coefficient bound factor `max_{i=1,...,m} r^{i-1} C(m-1, i-1)` from Proposition 1
(Eq. (9)). -/
noncomputable def root2PolyCoeffBound (m : ℕ) (r : ℝ) : ℝ :=
  if hm : 1 ≤ m then
    (Finset.Icc 1 m).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩ fun i ↦
      r ^ (i - 1) * (Nat.choose (m - 1) (i - 1) : ℝ)
  else 0

theorem root2PolyCoeffBound_nonneg (m : ℕ) (r : ℝ) :
    0 ≤ root2PolyCoeffBound m r := by
  unfold root2PolyCoeffBound
  split_ifs with hm
  · have h1 : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
    refine le_trans ?_
      (Finset.le_sup' (fun i ↦ r ^ (i - 1) * (Nat.choose (m - 1) (i - 1) : ℝ)) h1)
    simp
  · exact le_rfl

private lemma le_root2PolyCoeffBound {m i : ℕ} (hi : i ∈ Finset.Icc 1 m) (r : ℝ) :
    r ^ (i - 1) * (Nat.choose (m - 1) (i - 1) : ℝ) ≤ root2PolyCoeffBound m r := by
  have hm : 1 ≤ m := le_trans (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  unfold root2PolyCoeffBound
  split_ifs
  exact Finset.le_sup' (fun j ↦ r ^ (j - 1) * (Nat.choose (m - 1) (j - 1) : ℝ)) hi

private lemma continuous_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun r ↦ s.sup' hs fun i ↦ f i r) := by
  classical
  revert hs
  induction s using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert a s _ ih =>
    intro _
    by_cases hs' : s.Nonempty
    · simp_rw [Finset.sup'_insert hs']
      exact (hf a (Finset.mem_insert_self _ _)).sup
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hs')
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      simp [Finset.sup'_singleton, hf a (Finset.mem_singleton_self _)]

private lemma continuous_root2PolyCoeffBound (m : ℕ) :
    Continuous (fun r : ℝ ↦ root2PolyCoeffBound m r) := by
  unfold root2PolyCoeffBound
  split_ifs with hm
  · exact continuous_finset_sup' _ _ _ fun i _ ↦
      (continuous_id.pow (i - 1)).mul continuous_const
  · exact continuous_const

/-- Elementary symmetric coefficient bound: if every root `w i` satisfies `‖w i‖ ≤ R` (`0 ≤ R`),
then the `x^{m-k}` coefficient of `∏_{i=1}^m (x - w_i)` has norm at most `C(m, k) R^k`. -/
theorem norm_coeff_polyFromRoots_le {m : ℕ} (w : Fin m → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hw : ∀ i, ‖w i‖ ≤ R) {k : ℕ} (hk : k ≤ m) :
    ‖(polyFromRoots w).coeff (m - k)‖ ≤ (Nat.choose m k : ℝ) * R ^ k := by
  induction m generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [polyFromRoots_def]
  | succ m ih =>
    let w' : Fin m → ℂ := Fin.tail w
    have hw' : ∀ j, ‖w' j‖ ≤ R := fun j ↦ hw j.succ
    have hprod : polyFromRoots w = (Polynomial.X - Polynomial.C (w 0)) * polyFromRoots w' := by
      rw [polyFromRoots_def, polyFromRoots_def, Fin.prod_univ_succ]
      rfl
    rw [hprod]
    by_cases hkm : k = m + 1
    · subst hkm
      rw [Nat.sub_self, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, zero_sub,
        Polynomial.coeff_C_mul, norm_neg, norm_mul, Nat.choose_self, Nat.cast_one, one_mul,
        pow_succ']
      have h0 : ‖(polyFromRoots w').coeff 0‖ ≤ R ^ m := by
        simpa using ih w' hw' (le_rfl : m ≤ m)
      exact mul_le_mul (hw 0) h0 (norm_nonneg _) hR
    · have hk_le : k ≤ m := by omega
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      rw [hsub, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      rcases k with _ | k'
      · have hgt : (polyFromRoots w').natDegree < m - 0 + 1 := by
          rw [polyFromRoots_natDegree]
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, sub_zero]
        simpa using ih w' hw' hk_le
      · have hk'_le : k' ≤ m := by omega
        have h_eq : m - k' = m - (k' + 1) + 1 := by omega
        rw [← h_eq]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        have h1 := ih w' hw' hk_le
        have h2 := ih w' hw' hk'_le
        have h2' : ‖w 0‖ * ‖(polyFromRoots w').coeff (m - k')‖ ≤
            (Nat.choose m k' : ℝ) * R ^ (k' + 1) := by
          calc ‖w 0‖ * ‖(polyFromRoots w').coeff (m - k')‖
              ≤ R * ((Nat.choose m k' : ℝ) * R ^ k') :=
                mul_le_mul (hw 0) h2 (norm_nonneg _) hR
            _ = (Nat.choose m k' : ℝ) * R ^ (k' + 1) := by rw [pow_succ']; ring
        calc ‖(polyFromRoots w').coeff (m - (k' + 1))‖ +
              ‖w 0‖ * ‖(polyFromRoots w').coeff (m - k')‖
            ≤ (Nat.choose m (k' + 1) : ℝ) * R ^ (k' + 1) +
                (Nat.choose m k' : ℝ) * R ^ (k' + 1) :=
              add_le_add h1 h2'
          _ = ((Nat.choose m (k' + 1) + Nat.choose m k' : ℕ) : ℝ) * R ^ (k' + 1) := by
              push_cast; ring
          _ = (Nat.choose (m + 1) (k' + 1) : ℝ) * R ^ (k' + 1) := by
              rw [Nat.choose_succ_succ, add_comm (Nat.choose m k')]

/-- Explicit non-asymptotic telescoping perturbation bound for `polyFromRoots`: if
`‖x i - xTilde i‖ ≤ δ` and `‖xTilde i‖ ≤ r` for all `i`, then
`‖polyFromRoots xTilde - polyFromRoots x‖_∞ ≤ (root2PolyCoeffBound m (r + δ) * m) * δ`. -/
theorem polySupNorm_polyFromRoots_sub_le {m : ℕ} {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    {x xTilde : Fin m → ℂ} (hxδ : ∀ i, ‖x i - xTilde i‖ ≤ δ) (hxr : ∀ i, ‖xTilde i‖ ≤ r) :
    polySupNorm (polyFromRoots xTilde - polyFromRoots x) ≤
      (root2PolyCoeffBound m (r + δ) * m) * δ := by
  let z : ℕ → Fin m → ℂ := fun j i ↦ if i.1 < j then x i else xTilde i
  have hz0 : polyFromRoots (z 0) = polyFromRoots xTilde :=
    congrArg polyFromRoots (funext fun i ↦ by simp [z])
  have hzm : polyFromRoots (z m) = polyFromRoots x :=
    congrArg polyFromRoots (funext fun i ↦ by simp [z])
  have htel : polyFromRoots xTilde - polyFromRoots x =
      ∑ j ∈ Finset.range m, (polyFromRoots (z j) - polyFromRoots (z (j + 1))) := by
    rw [← hz0, ← hzm, Finset.sum_range_sub' (fun j ↦ polyFromRoots (z j)) m]
  rw [htel]
  refine (polySupNorm_sum_le (Finset.range m) _).trans ?_
  have hstep : ∀ j ∈ Finset.range m,
      polySupNorm (polyFromRoots (z j) - polyFromRoots (z (j + 1))) ≤
        root2PolyCoeffBound m (r + δ) * δ := by
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    let j₀ : Fin m := ⟨j, hjm⟩
    have hzj : z j j₀ = xTilde j₀ := by simp [z, j₀]
    have hzj1 : z (j + 1) j₀ = x j₀ := by simp [z, j₀]
    have hrest :
        ∏ i ∈ Finset.univ.erase j₀, (Polynomial.X - Polynomial.C (z j i)) =
          ∏ i ∈ Finset.univ.erase j₀, (Polynomial.X - Polynomial.C (z (j + 1) i)) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j₀ := (Finset.mem_erase.mp hi).1
      have hne : i.1 ≠ j := fun h ↦ hij (Fin.ext h)
      have hiff : i.1 < j ↔ i.1 < j + 1 := by omega
      simp [z, hiff]
    let Q : ℂ[X] := ∏ i ∈ Finset.univ.erase j₀, (Polynomial.X - Polynomial.C (z j i))
    have hdiff : polyFromRoots (z j) - polyFromRoots (z (j + 1)) =
        Polynomial.C (x j₀ - xTilde j₀) * Q := by
      rw [polyFromRoots_def, polyFromRoots_def,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
        hzj, hzj1, ← hrest, ← sub_mul]
      rw [sub_sub_sub_cancel_left, ← map_sub]
    have hm1 : m = (m - 1) + 1 := by omega
    let j₀' : Fin ((m - 1) + 1) := j₀.cast hm1
    let e : Fin (m - 1) ↪ Fin m :=
      ⟨fun k ↦ (j₀'.succAbove k).cast hm1.symm, fun a b hab ↦
        j₀'.succAbove_right_injective (Fin.cast_injective _ hab)⟩
    have he_val : ∀ k : Fin (m - 1), (e k).1 = (j₀'.succAbove k).1 := fun _ ↦ rfl
    have he_map : (Finset.univ : Finset (Fin (m - 1))).map e = Finset.univ.erase j₀ := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨fun heq ↦ ?_, trivial⟩
        have heq' : j₀'.succAbove k = j₀' := by
          ext
          rw [← he_val k, congrArg Fin.val heq]
          rfl
        exact j₀'.succAbove_ne k heq'
      · rintro ⟨hij, _⟩
        have hij' : i.cast hm1 ≠ j₀' := fun h ↦
          hij (by ext; simpa [j₀'] using congrArg Fin.val h)
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij'
        refine ⟨k, ?_⟩
        ext
        rw [he_val k, congrArg Fin.val hk]
        rfl
    let w : Fin (m - 1) → ℂ := fun k ↦ z j (e k)
    have hQw : Q = polyFromRoots w := by
      dsimp only [Q]
      rw [polyFromRoots_def, ← he_map, Finset.prod_map]
    have hw_bound : ∀ k, ‖w k‖ ≤ r + δ := by
      intro k
      dsimp only [w, z]
      split_ifs
      · calc ‖x (e k)‖ = ‖(x (e k) - xTilde (e k)) + xTilde (e k)‖ := by ring_nf
          _ ≤ ‖x (e k) - xTilde (e k)‖ + ‖xTilde (e k)‖ := norm_add_le _ _
          _ ≤ δ + r := add_le_add (hxδ (e k)) (hxr (e k))
          _ = r + δ := add_comm _ _
      · exact (hxr (e k)).trans (le_add_of_nonneg_right hδ)
    have hQ_norm : polySupNorm Q ≤ root2PolyCoeffBound m (r + δ) := by
      rw [polySupNorm_le_iff]
      intro d
      by_cases hd : d ≤ m - 1
      · let i : ℕ := (m - 1) - d + 1
        have hi_mem : i ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hik : i - 1 ≤ m - 1 := by omega
        have hd_eq : (m - 1) - (i - 1) = d := by omega
        rw [hQw, ← hd_eq]
        refine (norm_coeff_polyFromRoots_le w (add_nonneg hr hδ) hw_bound hik).trans ?_
        rw [mul_comm]
        exact le_root2PolyCoeffBound hi_mem (r + δ)
      · rw [hQw, Polynomial.coeff_eq_zero_of_natDegree_lt, norm_zero]
        · exact root2PolyCoeffBound_nonneg m (r + δ)
        · rw [polyFromRoots_natDegree]
          omega
    rw [hdiff, polySupNorm_C_mul, mul_comm]
    exact mul_le_mul hQ_norm (hxδ j₀) (norm_nonneg _) (root2PolyCoeffBound_nonneg m (r + δ))
  calc ∑ j ∈ Finset.range m, polySupNorm (polyFromRoots (z j) - polyFromRoots (z (j + 1)))
      ≤ ∑ _j ∈ Finset.range m, root2PolyCoeffBound m (r + δ) * δ := Finset.sum_le_sum hstep
    _ = (root2PolyCoeffBound m (r + δ) * m) * δ := by
        simp [mul_left_comm, mul_comm]

/-- **Proposition 1 (Eq. (9))**: for any root radius bound `r ≥ 0` and degree `m`,
there exists `δ₀ > 0` such that whenever `0 ≤ δ < δ₀`, `‖x i - xTilde i‖ ≤ δ`, and
`‖xTilde i‖ ≤ r` for all `i`,
`‖∏_{i=1}^m (x - xTilde_i) - ∏_{i=1}^m (x - x_i)‖_∞ ≤`
`(max_{i=1,...,m} r^{i-1} C(m-1, i-1) · m + 1) δ`. -/
theorem prop_root2poly (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ δ₀ > 0, ∀ {δ : ℝ} {x xTilde : Fin m → ℂ},
      0 ≤ δ → δ < δ₀ → (∀ i, ‖x i - xTilde i‖ ≤ δ) → (∀ i, ‖xTilde i‖ ≤ r) →
        polySupNorm (polyFromRoots xTilde - polyFromRoots x) ≤
          (root2PolyCoeffBound m r * m + 1) * δ := by
  have hcont : ContinuousAt (fun t : ℝ ↦ root2PolyCoeffBound m t * m) r :=
    ((continuous_root2PolyCoeffBound m).mul continuous_const).continuousAt
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  refine ⟨δ₀, hδ₀_pos, fun {δ x xTilde} hδ0 hδ_lt hxδ hxr ↦ ?_⟩
  have hdist : dist (r + δ) r < δ₀ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hδ0]
    exact hδ_lt
  have hbound_le : root2PolyCoeffBound m (r + δ) * m ≤ root2PolyCoeffBound m r * m + 1 := by
    have habs := hδ₀ hdist
    rw [Real.dist_eq, abs_lt] at habs
    linarith
  exact (polySupNorm_polyFromRoots_sub_le hr hδ0 hxδ hxr).trans
    (mul_le_mul_of_nonneg_right hbound_le hδ0)

end RootToPoly

/-! ## Section 4.2 (cont.): Leading-Coefficient Divisibility and Coefficient Rounding -/

section LeadingCoeffAndRounding

/-- If `g, F ∈ ℤ[X]` are nonzero with `g ∣ F`, then the leading coefficient of `g.primPart`
divides `α := F.primPart.leadingCoeff`, and there exists `pZ ∈ ℤ[X]` equal in `ℚ[X]` to
`α · (g.primPart / lc(g.primPart))` whose primitive part has the same normalization as `g.primPart`.
-/
theorem leadingCoeff_primPart_dvd_of_dvd {g F : ℤ[X]} (hg : g ≠ 0) (hF : F ≠ 0) (hdvd : g ∣ F) :
    g.primPart.leadingCoeff ∣ F.primPart.leadingCoeff ∧
      let α := F.primPart.leadingCoeff
      ∃ pZ : ℤ[X],
        pZ.map (Int.castRingHom ℚ) =
          Polynomial.C (α : ℚ) *
            (g.primPart.map (Int.castRingHom ℚ) *
              Polynomial.C ((g.primPart.leadingCoeff : ℚ)⁻¹)) ∧
        normalize pZ.primPart = normalize g.primPart := by
  have hprim_dvd : g.primPart ∣ F.primPart :=
    ((Polynomial.dvd_iff_content_dvd_content_and_primPart_dvd_primPart hF).mp hdvd).2
  obtain ⟨q, hq⟩ := hprim_dvd
  have hlc_eq : F.primPart.leadingCoeff = g.primPart.leadingCoeff * q.leadingCoeff := by
    rw [hq, Polynomial.leadingCoeff_mul]
  refine ⟨⟨q.leadingCoeff, hlc_eq⟩, ?_⟩
  dsimp only
  set α := F.primPart.leadingCoeff
  have hα_ne : α ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr F.primPart_ne_zero
  have hg_prim_ne : g.primPart ≠ 0 :=
    fun h0 ↦ hg (by rw [g.eq_C_content_mul_primPart, h0, mul_zero])
  have hglc_ne : g.primPart.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hg_prim_ne
  have hk_ne : q.leadingCoeff ≠ 0 := by
    intro hk0
    rw [hk0, mul_zero] at hlc_eq
    exact hα_ne hlc_eq
  refine ⟨Polynomial.C q.leadingCoeff * g.primPart, ?_, ?_⟩
  · simp only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom]
    rw [← mul_assoc, mul_comm (Polynomial.C (α : ℚ)), mul_assoc, ← Polynomial.C_mul, mul_comm]
    congr 1
    have hglc_q : (g.primPart.leadingCoeff : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hglc_ne
    have hlc_q : (α : ℚ) = (g.primPart.leadingCoeff : ℚ) * (q.leadingCoeff : ℚ) := by
      exact_mod_cast hlc_eq
    rw [hlc_q]
    field_simp [hglc_q]
  · have hne0 : Polynomial.C q.leadingCoeff * g.primPart ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr hk_ne) g.primPart_ne_zero
    rw [Polynomial.primPart_mul hne0, g.isPrimitive_primPart.primPart_eq]
    exact normalize_eq_normalize_iff_associated.mpr
      (associated_unit_mul_left _ _ (Polynomial.isUnit_primPart_C q.leadingCoeff))

/-- Round each coefficient of a complex polynomial `p : ℂ[X]` to the nearest integer
(using the real part of each coefficient). -/
noncomputable def roundPoly (p : ℂ[X]) : ℤ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.monomial k (round (p.coeff k).re)

theorem roundPoly_def (p : ℂ[X]) :
    roundPoly p =
      ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.monomial k (round (p.coeff k).re) :=
  rfl

private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma coeff_roundPoly (p : ℂ[X]) (n : ℕ) :
    (roundPoly p).coeff n = round (p.coeff n).re := by
  rw [roundPoly_def, coeff_finset_sum]
  by_cases hn : n ∈ Finset.range (p.natDegree + 1)
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn
      simp [Polynomial.coeff_monomial, hkn]
    · intro h
      exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · have hlt : p.natDegree < n := by
        rw [Finset.mem_range] at hn
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      simp
    · intro k hk
      have hkn : k ≠ n := fun h ↦ hn (h ▸ hk)
      simp [Polynomial.coeff_monomial, hkn]

/-- If every coefficient of `pTilde : ℂ[X]` is within Euclidean distance `< 1 / 2` of the
corresponding integer coefficient of `pZ : ℤ[X]`, then `roundPoly pTilde = pZ`. -/
theorem roundPoly_eq_of_norm_sub_lt_half {pZ : ℤ[X]} {pTilde : ℂ[X]}
    (h : ∀ k, ‖pTilde.coeff k - (pZ.coeff k : ℂ)‖ < 1 / 2) :
    roundPoly pTilde = pZ := by
  ext n
  rw [coeff_roundPoly, round_eq_iff, Set.mem_Ico]
  have habs : |(pTilde.coeff n).re - (pZ.coeff n : ℝ)| < 1 / 2 := by
    have hre : |(pTilde.coeff n - (pZ.coeff n : ℂ)).re| ≤
        ‖pTilde.coeff n - (pZ.coeff n : ℂ)‖ :=
      Complex.abs_re_le_norm _
    simpa using lt_of_le_of_lt hre (h n)
  rw [abs_sub_lt_iff] at habs
  exact ⟨by linarith, by linarith⟩

/-- Exact integer-polynomial recovery from approximate roots: combining Proposition 1
(`prop_root2poly`) with nearest-integer coefficient rounding (`roundPoly_eq_of_norm_sub_lt_half`),
for any `r ≥ 0` and degree `m`, there exists `δ₀ > 0` such that whenever `α : ℤ` satisfies
`0 < |α|`, `pZ : ℤ[X]` satisfies `pZ.map (Int.castRingHom ℂ) = C (α : ℂ) * polyFromRoots x`,
`0 ≤ δ < δ₀`, `δ < 1 / (2 * |(α : ℝ)| * (root2PolyCoeffBound m r * m + 1))`, and
`‖x i - xTilde i‖ ≤ δ`, `‖xTilde i‖ ≤ r`, rounding `C (α : ℂ) * polyFromRoots xTilde` recovers
`pZ` identically. -/
theorem roundPoly_scaled_polyFromRoots_eq (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ δ₀ > 0, ∀ {α : ℤ} {pZ : ℤ[X]} {x xTilde : Fin m → ℂ} {δ : ℝ},
      0 < |α| →
      pZ.map (Int.castRingHom ℂ) = Polynomial.C (α : ℂ) * polyFromRoots x →
      0 ≤ δ →
      δ < δ₀ →
      δ < 1 / (2 * |(α : ℝ)| * (root2PolyCoeffBound m r * m + 1)) →
      (∀ i, ‖x i - xTilde i‖ ≤ δ) →
      (∀ i, ‖xTilde i‖ ≤ r) →
      roundPoly (Polynomial.C (α : ℂ) * polyFromRoots xTilde) = pZ := by
  obtain ⟨δ₀, hδ₀_pos, hprop⟩ := prop_root2poly m hr
  refine ⟨δ₀, hδ₀_pos, fun {α pZ x xTilde δ} hα hpZ hδ0 hδ_lt hδ_half hxδ hxr ↦ ?_⟩
  apply roundPoly_eq_of_norm_sub_lt_half
  intro k
  set M := root2PolyCoeffBound m r * m + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ root2PolyCoeffBound m r * m :=
      mul_nonneg (root2PolyCoeffBound_nonneg m r) (Nat.cast_nonneg m)
    linarith
  have hα_pos : 0 < |(α : ℝ)| := by exact_mod_cast hα
  have hcoeff_eq :
      (Polynomial.C (α : ℂ) * polyFromRoots xTilde).coeff k - (pZ.coeff k : ℂ) =
        (α : ℂ) * (polyFromRoots xTilde - polyFromRoots x).coeff k := by
    have hpZk : (pZ.coeff k : ℂ) = (Polynomial.C (α : ℂ) * polyFromRoots x).coeff k := by
      have hmap := congrArg (fun q : ℂ[X] ↦ q.coeff k) hpZ
      simpa using hmap
    rw [hpZk, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_sub, mul_sub]
  rw [hcoeff_eq, norm_mul, Complex.norm_intCast]
  have hnorm_le :
      |(α : ℝ)| * ‖(polyFromRoots xTilde - polyFromRoots x).coeff k‖ ≤
        |(α : ℝ)| * (M * δ) := by
    refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
    exact (norm_coeff_le_polySupNorm _ k).trans (hprop hδ0 hδ_lt hxδ hxr)
  refine lt_of_le_of_lt hnorm_le ?_
  have hden_pos : 0 < 2 * |(α : ℝ)| * M := by positivity
  have hlt : |(α : ℝ)| * (M * δ) <
      |(α : ℝ)| * (M * (1 / (2 * |(α : ℝ)| * M))) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hδ_half hM_pos) hα_pos
  refine lt_of_lt_of_eq hlt ?_
  field_simp [hα_pos.ne', hM_pos.ne']

end LeadingCoeffAndRounding

end Papers.arxiv_1008_3596
