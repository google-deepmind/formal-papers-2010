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

public import Papers.arxiv_1008_3596.Defs
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Bivariate Interpolation with Indeterminate Scaling Constants

Formalization of Section 5 (`Interpolation`) of *Exact Bivariate Polynomial Factorization in
Q by Approximation of Roots* (`arXiv:1008.3596v1`): linear independence of at least two
`x`-coefficient polynomials for any irreducible bivariate polynomial of positive bidegree, the
Vandermonde linear system `V · C = Λ · A` (Eq. (12)) and homogeneous scaling system
(Eq. (13)), Lagrange bivariate interpolation (Algorithm 2), the minimal node bound
`μ = ⌈rn / (r - 1)⌉` (Eq. (14)), Proposition 2 (unique determination up to a nonzero scalar
from `n + 2` nodes when `n + 1` coefficients are linearly independent), and Examples 5.1 and 5.2
(Eq. (11)).

## Main declarations

- **Irreducibility coefficient rank**: `two_le_finrank_span_coeffXPoly_of_irreducible`.
- **Vandermonde & scaling system**: `coeffYMatrix`, `interpCoeffMatrix`, `vandermondeNodeMatrix`,
  `vandermonde_mul_coeffYMatrix_eq_iff`, `degY_le_iff_high_rows_zero`, `minExtraNodes`,
  `le_sub_mul_iff_minExtraNodes_le`.
- **Lagrange bivariate interpolation**: `lagrangeBivariateInterp`, `evalY_lagrangeBivariateInterp`,
  `degY_lagrangeBivariateInterp_le_k`, `degY_lagrangeBivariateInterp_le_of_scaling`.
- **Uniqueness theorem**: `prop_two_unique_up_to_scalar`.
- **Illustrative examples**: `example_five_one`, `example_five_two_two_nodes`,
  `example_five_two_three_nodes`.

## Source correspondence

Corresponds to Section 5 (`Interpolation`) of `main.tex`:
- Lines 672–680: `two_le_finrank_span_coeffXPoly_of_irreducible`.
- Eqs. (12)–(14): `vandermonde_mul_coeffYMatrix_eq_iff`,
  `degY_le_iff_high_rows_zero`, `minExtraNodes`, `le_sub_mul_iff_minExtraNodes_le`.
- Proposition 2 (lines 753–797): `prop_two_unique_up_to_scalar`.
- Example 5.1 and Example 5.2 (Eq. (11)): `example_five_one`,
  `example_five_two_two_nodes`, `example_five_two_three_nodes`.

## Formalization notes

In the proof of Proposition 2 on line 797 of `main.tex`, the summation upper index is printed as
`n` instead of `n + 1` for the `n + 2` nodes indexed `0, ..., n + 1`; we state and prove the exact
`n + 2`-node sum.
-/

@[expose] public section

namespace Papers.arxiv_1008_3596

open Polynomial

/-! ## Irreducible Bivariate Polynomials Have `r ≥ 2` Independent Coefficients -/

section IrreducibleRank
variable {F : Type*} [Field F]

/-- If `f ∈ Polynomial F[X]` is irreducible with `1 ≤ degX f` and `1 ≤ degY f`, then its
`x`-coefficient polynomials `c_0(y), ..., c_m(y) ∈ F[X]` span an `F`-subspace of dimension
`r ≥ 2` (Section 5.2, lines 672–680). -/
theorem two_le_finrank_span_coeffXPoly_of_irreducible {f : Polynomial F[X]}
    (hirr : Irreducible f) (hx : 1 ≤ degX f) (hy : 1 ≤ degY f) :
    2 ≤ Module.finrank F
      (Submodule.span F (Set.range fun j : Fin (degX f + 1) ↦ coeffXPoly f j.1)) := by
  by_contra hlt
  have hle1 : Module.finrank F
      (Submodule.span F (Set.range fun j : Fin (degX f + 1) ↦ coeffXPoly f j.1)) ≤ 1 := by
    omega
  set S := Submodule.span F (Set.range fun j : Fin (degX f + 1) ↦ coeffXPoly f j.1)
  have hfg : S.FG := Submodule.fg_span (Set.finite_range _)
  have : FiniteDimensional F S := Module.Finite.iff_fg.mpr hfg
  have hf0 : f ≠ 0 := hirr.ne_zero
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hbot : S = ⊥ := Submodule.finrank_eq_zero.mp h0
    apply hf0
    rw [eq_sum_coeffXPoly f le_rfl]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < degX f + 1 := Finset.mem_range.mp hj
    have hmem : coeffXPoly f j ∈ S := Submodule.subset_span ⟨⟨j, hj_lt⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    simp [hmem]
  · let b : Module.Basis (Fin 1) F S := Module.finBasisOfFinrankEq F S h1
    let g : F[X] := (b 0).1
    have hcoeff_eq : ∀ j : Fin (degX f + 1), ∃ a : F, coeffXPoly f j.1 = a • g := by
      intro j
      have hmem : coeffXPoly f j.1 ∈ S := Submodule.subset_span ⟨j, rfl⟩
      let v : S := ⟨coeffXPoly f j.1, hmem⟩
      refine ⟨b.repr v 0, ?_⟩
      have hv : v = b.repr v 0 • b 0 := by
        simpa [Finset.univ_unique] using (b.sum_repr v).symm
      exact congrArg Subtype.val hv
    choose a ha using hcoeff_eq
    let pX : F[X] := ∑ j : Fin (degX f + 1), Polynomial.monomial j.1 (a j)
    have hfac : f = liftX pX * liftY g := by
      rw [eq_sum_coeffXPoly f le_rfl, ← Fin.sum_univ_eq_sum_range]
      simp only [pX, liftX_def, liftY_def, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ext d k
      rw [ha j, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, Polynomial.coeff_map,
        Polynomial.coeff_map, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_mul_C,
        Polynomial.coeff_monomial]
      split_ifs with h1
      · subst h1; simp
      · simp [Ne.symm h1]
    rcases hirr.isUnit_or_isUnit hfac with huX | huY
    · have hdeg_pX : pX.natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit (Polynomial.isUnit_C.mp huX)
      have hdegX_le : degX f ≤ 0 := by
        rw [degX_def]
        refine Finset.sup_le fun d _ ↦ ?_
        have hcd : f.coeff d = pX * Polynomial.C (g.coeff d) := by
          rw [hfac]
          ext k
          simp [liftX_def, liftY_def, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C]
        rw [hcd]
        exact (Polynomial.natDegree_mul_le).trans (by simp [hdeg_pX])
      omega
    · have h1 : (liftY g).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huY
      have hdegY_le : degY f ≤ 0 := by
        rw [degY_def, hfac]
        exact (Polynomial.natDegree_mul_le).trans (by simp [liftX_def, h1])
      omega

end IrreducibleRank

/-! ## Vandermonde Matrix System and Lagrange Bivariate Interpolation -/

section VandermondeSystem
variable {F : Type*} [Field F]

/-- Coefficient matrix `C ∈ F^{(k+1)×(m+1)}` of `f ∈ Polynomial F[X]` with entries
`C_{d, j} = coeff_{x^j y^d}(f)` (Eq. (12)). -/
noncomputable def coeffYMatrix (f : Polynomial F[X]) (k m : ℕ) :
    Matrix (Fin (k + 1)) (Fin (m + 1)) F :=
  Matrix.of fun d j ↦ (f.coeff d.1).coeff j.1

theorem coeffYMatrix_apply (f : Polynomial F[X]) (k m : ℕ)
    (d : Fin (k + 1)) (j : Fin (m + 1)) :
    coeffYMatrix f k m d j = (f.coeff d.1).coeff j.1 := rfl

/-- Coefficient matrix `A ∈ F^{(k+1)×(m+1)}` of the univariate interpolating polynomials
`g_0, ..., g_k ∈ F[X]` with entries `A_{i, j} = coeff_{x^j}(g_i)` (Eq. (12)). -/
noncomputable def interpCoeffMatrix {k : ℕ} (g : Fin (k + 1) → F[X]) (m : ℕ) :
    Matrix (Fin (k + 1)) (Fin (m + 1)) F :=
  Matrix.of fun i j ↦ (g i).coeff j.1

theorem interpCoeffMatrix_apply {k : ℕ} (g : Fin (k + 1) → F[X]) (m : ℕ)
    (i : Fin (k + 1)) (j : Fin (m + 1)) :
    interpCoeffMatrix g m i j = (g i).coeff j.1 := rfl

/-- Vandermonde matrix `V ∈ F^{(k+1)×(k+1)}` at nodes `y_0, ..., y_k` (`V_{i, d} = y_i^d`). -/
def vandermondeNodeMatrix {k : ℕ} (y : Fin (k + 1) → F) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
  Matrix.vandermonde y

theorem vandermondeNodeMatrix_apply {k : ℕ} (y : Fin (k + 1) → F) (i d : Fin (k + 1)) :
    vandermondeNodeMatrix y i d = y i ^ d.1 :=
  Matrix.vandermonde_apply y i d

/-- Evaluation identity: for `degY f ≤ k`, the `(i, j)` entry of `V · C` equals the `x^j`
coefficient of `evalY (y i) f`. -/
theorem vandermonde_mul_coeffYMatrix_apply {f : Polynomial F[X]} {k m : ℕ}
    (hdegY : degY f ≤ k) (y : Fin (k + 1) → F) (i : Fin (k + 1)) (j : Fin (m + 1)) :
    (vandermondeNodeMatrix y * coeffYMatrix f k m) i j = ((evalY (y i) f).coeff j.1) := by
  rw [Matrix.mul_apply, evalY_def, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdegY),
    ← Fin.sum_univ_eq_sum_range]
  have hcoeff : ∀ (s : Finset (Fin (k + 1))) (h : Fin (k + 1) → F[X]),
      (∑ d ∈ s, h d).coeff j.1 = ∑ d ∈ s, (h d).coeff j.1 := by
    intro s h
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  rw [hcoeff]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [vandermondeNodeMatrix_apply, coeffYMatrix_apply, ← Polynomial.C_pow,
    Polynomial.coeff_mul_C, mul_comm]

/-- **Eq. (12)**: for `degY f ≤ k`, `degX f ≤ m`, and `deg g_i ≤ m`,
`evalY (y i) f = C (lam i) * g i` for all `i` if and only if `V · C = Λ · A`. -/
theorem vandermonde_mul_coeffYMatrix_eq_iff {f : Polynomial F[X]} {k m : ℕ}
    (hdegY : degY f ≤ k) (hdegX : degX f ≤ m) {g : Fin (k + 1) → F[X]}
    (hdegg : ∀ i, (g i).natDegree ≤ m) (y : Fin (k + 1) → F) (lam : Fin (k + 1) → F) :
    (∀ i : Fin (k + 1), evalY (y i) f = Polynomial.C (lam i) * g i) ↔
      vandermondeNodeMatrix y * coeffYMatrix f k m =
        Matrix.diagonal lam * interpCoeffMatrix g m := by
  constructor
  · intro heval
    ext i j
    rw [vandermonde_mul_coeffYMatrix_apply hdegY y i j, heval i, Polynomial.coeff_C_mul,
      Matrix.diagonal_mul, interpCoeffMatrix_apply]
  · intro hmat i
    ext j
    by_cases hj : j ≤ m
    · let jf : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
      have hij := congrFun (congrFun hmat i) jf
      rw [Polynomial.coeff_C_mul]
      rw [vandermonde_mul_coeffYMatrix_apply hdegY y i jf, Matrix.diagonal_mul,
        interpCoeffMatrix_apply] at hij
      exact hij
    · have hj_gt : m < j := not_le.mp hj
      have hleft : (evalY (y i) f).coeff j = 0 := by
        rw [evalY_def, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdegY)]
        induction (Finset.range (k + 1)) using Finset.induction_on with
        | empty => simp
        | insert d s ha ih =>
          rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, add_zero, ← Polynomial.C_pow,
            Polynomial.coeff_mul_C]
          have hd_deg : (f.coeff d).natDegree < j := by
            by_cases hds : d ∈ f.support
            · exact lt_of_le_of_lt ((Finset.le_sup hds).trans hdegX) hj_gt
            · rw [Polynomial.notMem_support_iff.mp hds, Polynomial.natDegree_zero]; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd_deg, zero_mul]
      have hright : (Polynomial.C (lam i) * g i).coeff j = 0 := by
        rw [Polynomial.coeff_C_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdegg i) hj_gt), mul_zero]
      rw [hleft, hright]

/-- Invertibility of `vandermondeNodeMatrix y` for pairwise distinct nodes `y`. -/
theorem isUnit_vandermondeNodeMatrix {k : ℕ} {y : Fin (k + 1) → F}
    (hy : Function.Injective y) : IsUnit (vandermondeNodeMatrix y) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact (Matrix.det_vandermonde_ne_zero_iff).mpr hy

/-- Degree bound `degY f ≤ n` characterized by vanishing of rows `d > n` of `coeffYMatrix f k m`
(Eq. (13)). -/
theorem degY_le_iff_high_rows_zero {f : Polynomial F[X]} {k m n : ℕ}
    (hdegY : degY f ≤ k) (hdegX : degX f ≤ m) :
    degY f ≤ n ↔ ∀ (d : Fin (k + 1)) (j : Fin (m + 1)), n < d.1 → coeffYMatrix f k m d j = 0 := by
  constructor
  · intro hn d j hd
    rw [coeffYMatrix_apply, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hn hd),
      Polynomial.coeff_zero]
  · intro hzero
    rw [degY_def, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro d hd
    by_cases hdk : d ≤ k
    · ext j
      by_cases hjm : j ≤ m
      · exact hzero ⟨d, Nat.lt_succ_of_le hdk⟩ ⟨j, Nat.lt_succ_of_le hjm⟩ hd
      · by_cases hds : d ∈ f.support
        · have hlt : (f.coeff d).natDegree < j :=
            lt_of_le_of_lt ((Finset.le_sup hds).trans hdegX) (not_le.mp hjm)
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        · simp [Polynomial.notMem_support_iff.mp hds]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegY (not_le.mp hdk))

/-- Minimal number of extra interpolation nodes `μ = ⌈r n / (r - 1)⌉` (Eq. (14)). -/
noncomputable def minExtraNodes (r n : ℕ) : ℕ :=
  Nat.ceil ((r * n : ℚ) / (r - 1 : ℚ))

theorem minExtraNodes_def (r n : ℕ) :
    minExtraNodes r n = Nat.ceil ((r * n : ℚ) / (r - 1 : ℚ)) := rfl

/-- Overdetermined system inequality `(k - n) r ≥ k ↔ k ≥ ⌈r n / (r - 1)⌉` for `r ≥ 2`
(Eq. (14)). -/
theorem le_sub_mul_iff_minExtraNodes_le {r n k : ℕ} (hr : 2 ≤ r) (hn : n ≤ k) :
    k ≤ (k - n) * r ↔ minExtraNodes r n ≤ k := by
  rw [minExtraNodes_def, Nat.ceil_le]
  have hr1_pos : (0 : ℚ) < (r : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
    linarith
  rw [div_le_iff₀ hr1_pos]
  have hcast : ((k - n : ℕ) : ℚ) = (k : ℚ) - (n : ℚ) := Nat.cast_sub hn
  constructor
  · intro h
    have hq : (k : ℚ) ≤ ((k : ℚ) - (n : ℚ)) * (r : ℚ) := by
      rw [← hcast]
      exact_mod_cast h
    linarith
  · intro h
    have hq : (k : ℚ) ≤ ((k - n : ℕ) : ℚ) * (r : ℚ) := by
      rw [hcast]
      linarith
    exact_mod_cast hq

/-- Bivariate polynomial constructed by Lagrange interpolation in `y` with scaled univariate
polynomials `λ_i g_i(x)` at nodes `y_0, ..., y_k` (Section 5.2, line 797 / Algorithm 2 Step 5). -/
noncomputable def lagrangeBivariateInterp {k : ℕ} (y : Fin (k + 1) → F)
    (g : Fin (k + 1) → F[X]) (lam : Fin (k + 1) → F) : Polynomial F[X] :=
  ∑ i : Fin (k + 1), liftY (Lagrange.basis Finset.univ y i) * liftX (Polynomial.C (lam i) * g i)

theorem lagrangeBivariateInterp_def {k : ℕ} (y : Fin (k + 1) → F)
    (g : Fin (k + 1) → F[X]) (lam : Fin (k + 1) → F) :
    lagrangeBivariateInterp y g lam =
      ∑ i : Fin (k + 1),
        liftY (Lagrange.basis Finset.univ y i) * liftX (Polynomial.C (lam i) * g i) := rfl

/-- Evaluating `lagrangeBivariateInterp y g lam` at node `y i` recovers `C (lam i) * g i`. -/
theorem evalY_lagrangeBivariateInterp {k : ℕ} {y : Fin (k + 1) → F}
    (hy : Function.Injective y) (g : Fin (k + 1) → F[X]) (lam : Fin (k + 1) → F)
    (i : Fin (k + 1)) :
    evalY (y i) (lagrangeBivariateInterp y g lam) = Polynomial.C (lam i) * g i := by
  rw [lagrangeBivariateInterp_def]
  have heval_sum : ∀ (s : Finset (Fin (k + 1))) (h : Fin (k + 1) → Polynomial F[X]),
      evalY (y i) (∑ j ∈ s, h j) = ∑ j ∈ s, evalY (y i) (h j) := by
    intro s h
    classical
    induction s using Finset.induction_on with
    | empty => simp [evalY_def]
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [heval_sum, Finset.sum_eq_single i]
  · simp [liftX_def, Lagrange.eval_basis_self hy.injOn (Finset.mem_univ i)]
  · intro j _ hji
    simp [liftX_def, Lagrange.eval_basis_of_ne hji (Finset.mem_univ i)]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Degree bound `degY (lagrangeBivariateInterp y g lam) ≤ k`. -/
theorem degY_lagrangeBivariateInterp_le_k {k : ℕ} {y : Fin (k + 1) → F}
    (hy : Function.Injective y) (g : Fin (k + 1) → F[X]) (lam : Fin (k + 1) → F) :
    degY (lagrangeBivariateInterp y g lam) ≤ k := by
  rw [degY_def, lagrangeBivariateInterp_def]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le k, fun i _ ↦ ?_⟩
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : (liftY (Lagrange.basis Finset.univ y i)).natDegree ≤ k := by
    rw [liftY_def, Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective]
    have hdeg' := Lagrange.degree_basis hy.injOn (Finset.mem_univ i)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hdeg'
    exact Polynomial.natDegree_le_of_degree_le (le_of_eq hdeg')
  have h2 : (liftX (Polynomial.C (lam i) * g i)).natDegree = 0 := by
    rw [liftX_def, Polynomial.natDegree_C]
  omega

/-- If `lam` satisfies the homogeneous scaling equations (Eq. (13)), then
`lagrangeBivariateInterp y g lam` has `y`-degree `≤ n`. -/
theorem degY_lagrangeBivariateInterp_le_of_scaling {k m n : ℕ} {y : Fin (k + 1) → F}
    (hy : Function.Injective y) {g : Fin (k + 1) → F[X]} (hdegg : ∀ i, (g i).natDegree ≤ m)
    (lam : Fin (k + 1) → F)
    (hscale : ∀ (d : Fin (k + 1)) (j : Fin (m + 1)), n < d.1 →
      ((vandermondeNodeMatrix y)⁻¹ * (Matrix.diagonal lam * interpCoeffMatrix g m)) d j = 0) :
    degY (lagrangeBivariateInterp y g lam) ≤ n := by
  set fHat := lagrangeBivariateInterp y g lam
  have hdegY : degY fHat ≤ k := degY_lagrangeBivariateInterp_le_k hy g lam
  have hdegX : degX fHat ≤ m := by
    rw [degX_def]
    refine Finset.sup_le fun d _ ↦ ?_
    dsimp only [fHat]
    rw [lagrangeBivariateInterp_def]
    have hcoeff : ∀ (s : Finset (Fin (k + 1))) (h : Fin (k + 1) → Polynomial F[X]),
        (∑ i ∈ s, h i).coeff d = ∑ i ∈ s, (h i).coeff d := by
      intro s h
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    rw [hcoeff]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le m, fun i _ ↦ ?_⟩
    simp only [liftY_def, liftX_def, Polynomial.coeff_mul_C, Polynomial.coeff_map]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_C_mul_le _ _).trans (hdegg i))
  have hmat := (vandermonde_mul_coeffYMatrix_eq_iff hdegY hdegX hdegg y lam).mp
    (evalY_lagrangeBivariateInterp hy g lam)
  have hdet : IsUnit (vandermondeNodeMatrix y).det :=
    isUnit_iff_ne_zero.mpr ((Matrix.det_vandermonde_ne_zero_iff).mpr hy)
  have hC : coeffYMatrix fHat k m =
      (vandermondeNodeMatrix y)⁻¹ * (Matrix.diagonal lam * interpCoeffMatrix g m) := by
    rw [← hmat, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [degY_le_iff_high_rows_zero hdegY hdegX, hC]
  exact hscale

end VandermondeSystem

/-! ## Proposition 2: Uniqueness up to a Scalar Constant from `n + 2` Nodes -/

section PropositionTwo
variable {F : Type*} [Field F]

/-- Evaluating the `x^j`-coefficient polynomial `coeffXPoly f j` at `y₀` equals the `x^j`
coefficient of `evalY y₀ f`. -/
theorem eval_coeffXPoly (f : Polynomial F[X]) (j : ℕ) (y₀ : F) :
    (coeffXPoly f j).eval y₀ = (evalY y₀ f).coeff j := by
  rw [evalY_def]
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hcoeff : coeffXPoly (p + q) j = coeffXPoly p j + coeffXPoly q j := by
      ext d; simp
    rw [hcoeff, Polynomial.eval_add, Polynomial.eval_add, Polynomial.coeff_add, ihp, ihq]
  | monomial d p =>
    have hcoeff : coeffXPoly (Polynomial.monomial d p) j =
        Polynomial.monomial d (p.coeff j) := by
      ext e
      rw [coeff_coeffXPoly, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      by_cases hde : d = e <;> simp [hde]
    rw [hcoeff, Polynomial.eval_monomial, Polynomial.eval_monomial, ← Polynomial.C_pow,
      Polynomial.coeff_mul_C, mul_comm]

/-- Degree of `coeffXPoly f j` is bounded by `degY f`. -/
theorem natDegree_coeffXPoly_le_degY (f : Polynomial F[X]) (j : ℕ) :
    (coeffXPoly f j).natDegree ≤ degY f := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro d hd
  rw [coeff_coeffXPoly, Polynomial.coeff_eq_zero_of_natDegree_lt hd, Polynomial.coeff_zero]

private lemma degree_lt_succ_of_natDegree_le {P : F[X]} {k : ℕ} (hdeg : P.natDegree ≤ k) :
    P.degree < (k + 1 : ℕ) :=
  Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hdeg))

/-- Any univariate polynomial of degree `≤ k` vanishing at `k + 1` injective nodes is zero. -/
private lemma eq_zero_of_natDegree_le_of_eval_eq_zero {k : ℕ} {y : Fin (k + 1) → F}
    (hy : Function.Injective y) {P : F[X]} (hdeg : P.natDegree ≤ k)
    (heval : ∀ i : Fin (k + 1), P.eval (y i) = 0) : P = 0 := by
  have hinterp : Lagrange.interpolate Finset.univ y (fun i ↦ P.eval (y i)) = P := by
    refine (Lagrange.eq_interpolate hy.injOn ?_).symm
    rw [Finset.card_univ, Fintype.card_fin]
    exact degree_lt_succ_of_natDegree_le hdeg
  rw [← hinterp]
  have hfn : (fun i : Fin (k + 1) ↦ P.eval (y i)) = 0 := funext heval
  rw [hfn, map_zero]

/-- Two bivariate polynomials of `y`-degree `≤ k` whose evaluations `evalY (y i)` agree at
`k + 1` distinct nodes `y_0, ..., y_k` are identical. -/
theorem eq_of_evalY_eq_on_nodes {k : ℕ} {y : Fin (k + 1) → F} (hy : Function.Injective y)
    {f₁ f₂ : Polynomial F[X]} (hd₁ : degY f₁ ≤ k) (hd₂ : degY f₂ ≤ k)
    (heq : ∀ i : Fin (k + 1), evalY (y i) f₁ = evalY (y i) f₂) : f₁ = f₂ := by
  ext d j
  rw [← coeff_coeffXPoly f₁ j d, ← coeff_coeffXPoly f₂ j d]
  have hsub0 : coeffXPoly f₁ j - coeffXPoly f₂ j = 0 := by
    refine eq_zero_of_natDegree_le_of_eval_eq_zero hy ?_ fun i ↦ ?_
    · refine (Polynomial.natDegree_sub_le _ _).trans ?_
      exact max_le ((natDegree_coeffXPoly_le_degY f₁ j).trans hd₁)
        ((natDegree_coeffXPoly_le_degY f₂ j).trans hd₂)
    · simp [Polynomial.eval_sub, eval_coeffXPoly, heq i]
  exact congrArg (fun p : F[X] ↦ p.coeff d) (sub_eq_zero.mp hsub0)

/-- Leading coefficient of `Lagrange.basis Finset.univ y i` at degree `n + 1` for injective nodes
`y : Fin (n + 2) → F` is `(∏ j ∈ Finset.univ.erase i, (y i - y j))⁻¹`, which is nonzero. -/
private lemma coeff_top_lagrange_basis_ne_zero {n : ℕ} {y : Fin (n + 2) → F}
    (hy : Function.Injective y) (i : Fin (n + 2)) :
    (Lagrange.basis Finset.univ y i).coeff (n + 1) ≠ 0 := by
  simp only [Lagrange.basis, Lagrange.basisDivisor]
  have hprod_eq : (∏ j ∈ Finset.univ.erase i, Polynomial.C (y i - y j)⁻¹ *
      (Polynomial.X - Polynomial.C (y j))) =
      Polynomial.C (∏ j ∈ Finset.univ.erase i, (y i - y j)⁻¹) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (y j)) := by
    rw [Finset.prod_mul_distrib, map_prod]
  rw [hprod_eq, Polynomial.coeff_C_mul]
  have hmonic : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (y j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (y j)
  have hdeg : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (y j))).natDegree =
      n + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (y j)]
    simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  rw [← hdeg, hmonic.coeff_natDegree, mul_one]
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  exact inv_ne_zero (sub_ne_zero.mpr (fun h ↦ hji (hy h).symm))

/-- **Proposition 2 (Section 5.2, lines 753–797)**: let `f ∈ Polynomial F[X]` have `degY f ≤ n`
and `n + 1` linearly independent `x`-coefficient polynomials `c_{j_0}(y), ..., c_{j_n}(y)`. Given
`n + 2` distinct nodes `y_0, ..., y_{n+1}` with `evalY (y i) f = C (lamStar i) * g i`
(`lamStar i ≠ 0`), any scaling vector `lam` whose Lagrange interpolant
`fHat = lagrangeBivariateInterp y g lam` has `degY fHat ≤ n` (equivalently, solving the
homogeneous scaling system Eq. (13)) satisfies `lam = c • lamStar` and
`fHat = C (C c) * f` for a scalar `c ∈ F`. -/
theorem prop_two_unique_up_to_scalar {m n : ℕ} {f : Polynomial F[X]}
    (hdegY : degY f ≤ n) (colIdx : Fin (n + 1) → Fin (m + 1))
    (hlin : LinearIndependent F (fun s : Fin (n + 1) ↦ coeffXPoly f (colIdx s).1))
    {y : Fin (n + 2) → F} (hy : Function.Injective y)
    {g : Fin (n + 2) → F[X]} {lamStar : Fin (n + 2) → F}
    (hlamStar : ∀ i, lamStar i ≠ 0)
    (hevalStar : ∀ i : Fin (n + 2), evalY (y i) f = Polynomial.C (lamStar i) * g i)
    (lam : Fin (n + 2) → F)
    (hdegHat : degY (lagrangeBivariateInterp y g lam) ≤ n) :
    ∃ c : F, lam = c • lamStar ∧
      lagrangeBivariateInterp y g lam = Polynomial.C (Polynomial.C c) * f := by
  let evalMap : (Fin (n + 1) → F) →ₗ[F] (Fin (n + 2) → F) :=
    { toFun := fun w i ↦ ∑ s : Fin (n + 1), w s * (coeffXPoly f (colIdx s).1).eval (y i)
      map_add' := fun u w ↦ by
        ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r w ↦ by
        ext i; simp [mul_assoc, Finset.mul_sum] }
  have heval_inj : Function.Injective evalMap := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    let P : F[X] := ∑ s : Fin (n + 1), w s • coeffXPoly f (colIdx s).1
    have hP0 : P = 0 := by
      refine eq_zero_of_natDegree_le_of_eval_eq_zero hy ?_ fun i ↦ ?_
      · refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun s _ ↦ ?_⟩
        exact (Polynomial.natDegree_smul_le _ _).trans
          ((natDegree_coeffXPoly_le_degY f (colIdx s).1).trans (hdegY.trans (Nat.le_succ n)))
      · have heval_lin : ∀ (s : Finset (Fin (n + 1))),
            (∑ x ∈ s, w x • coeffXPoly f (colIdx x).1).eval (y i) =
              ∑ x ∈ s, w x * (coeffXPoly f (colIdx x).1).eval (y i) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add,
              Polynomial.eval_smul, smul_eq_mul, ih]
        dsimp only [P]
        rw [heval_lin]
        exact congrFun hw i
    exact funext (Fintype.linearIndependent_iff.mp hlin w hP0)
  let v : Fin (n + 2) → F := fun i ↦ (Lagrange.basis Finset.univ y i).coeff (n + 1)
  have hv_ne : ∀ i, v i ≠ 0 := coeff_top_lagrange_basis_ne_zero hy
  let L : (Fin (n + 2) → F) →ₗ[F] (Fin (n + 1) → F) :=
    { toFun := fun u s ↦
        (Lagrange.interpolate Finset.univ y
          (fun i ↦ u i * (coeffXPoly f (colIdx s).1).eval (y i))).coeff (n + 1)
      map_add' := fun u₁ u₂ ↦ by
        ext s
        have hfn : (fun i ↦ (u₁ + u₂) i * (coeffXPoly f (colIdx s).1).eval (y i)) =
            (fun i ↦ u₁ i * (coeffXPoly f (colIdx s).1).eval (y i)) +
              (fun i ↦ u₂ i * (coeffXPoly f (colIdx s).1).eval (y i)) := by
          ext i; simp [add_mul]
        rw [hfn, LinearMap.map_add]
        exact Polynomial.coeff_add _ _ (n + 1)
      map_smul' := fun r u ↦ by
        ext s
        have hfn : (fun i ↦ (r • u) i * (coeffXPoly f (colIdx s).1).eval (y i)) =
            r • (fun i ↦ u i * (coeffXPoly f (colIdx s).1).eval (y i)) := by
          ext i; simp [mul_assoc]
        rw [hfn, LinearMap.map_smul]
        exact AddMonoidAlgebra.coeff_smul_apply r _ (n + 1) }
  have hL_surj : Function.Surjective L := by
    intro b
    have hdual_surj : Function.Surjective (LinearMap.dualMap evalMap) :=
      LinearMap.dualMap_surjective_iff.mpr heval_inj
    let φ : Module.Dual F (Fin (n + 1) → F) :=
      { toFun := fun w ↦ ∑ s : Fin (n + 1), w s * b s
        map_add' := fun u w ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r w ↦ by simp [mul_assoc, Finset.mul_sum] }
    obtain ⟨ψ, hψ⟩ := hdual_surj φ
    refine ⟨fun i ↦ (v i)⁻¹ * ψ (Pi.single i 1), ?_⟩
    ext s
    have hsingle : ψ (evalMap (Pi.single s 1)) = b s := by
      have h := LinearMap.congr_fun hψ (Pi.single s 1)
      simpa [φ, Pi.single_apply] using h
    have heval_single : evalMap (Pi.single s 1) =
        ∑ i : Fin (n + 2), (coeffXPoly f (colIdx s).1).eval (y i) • Pi.single i (1 : F) := by
      ext i
      simp [evalMap, Pi.single_apply]
    rw [heval_single, map_sum] at hsingle
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Lagrange.interpolate_apply]
    have hcoeff_sum : ∀ (t : Finset (Fin (n + 2))) (h : Fin (n + 2) → F[X]),
        (∑ i ∈ t, h i).coeff (n + 1) = ∑ i ∈ t, (h i).coeff (n + 1) := by
      intro t h
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha _ => simp [Finset.sum_insert ha]
    rw [hcoeff_sum, ← hsingle]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.coeff_C_mul, map_smul, smul_eq_mul]
    have hv_eq : (Lagrange.basis Finset.univ y i).coeff (n + 1) = v i := rfl
    rw [hv_eq]
    calc ((v i)⁻¹ * ψ (Pi.single i 1)) * (coeffXPoly f (colIdx s).1).eval (y i) * v i
        = ψ (Pi.single i 1) * (coeffXPoly f (colIdx s).1).eval (y i) * ((v i)⁻¹ * v i) := by ring
      _ = (coeffXPoly f (colIdx s).1).eval (y i) * ψ (Pi.single i 1) := by
          rw [inv_mul_cancel₀ (hv_ne i), mul_one, mul_comm]
  have hker_dim : Module.finrank F (LinearMap.ker L) = 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top] at hrk
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
    omega
  have hmem_ker_of_deg : ∀ {h : Polynomial F[X]} (hd : degY h ≤ n) (u : Fin (n + 2) → F),
      (∀ (i : Fin (n + 2)) (s : Fin (n + 1)),
        u i * (coeffXPoly f (colIdx s).1).eval (y i) =
          (coeffXPoly h (colIdx s).1).eval (y i)) → u ∈ LinearMap.ker L := by
    intro h hd u hu
    rw [LinearMap.mem_ker]
    ext s
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    have hfn : (fun i ↦ u i * (coeffXPoly f (colIdx s).1).eval (y i)) =
        (fun i ↦ (coeffXPoly h (colIdx s).1).eval (y i)) := funext fun i ↦ hu i s
    rw [hfn]
    have hinterp_eq : Lagrange.interpolate Finset.univ y
        (fun i ↦ (coeffXPoly h (colIdx s).1).eval (y i)) = coeffXPoly h (colIdx s).1 := by
      refine (Lagrange.eq_interpolate hy.injOn ?_).symm
      rw [Finset.card_univ, Fintype.card_fin]
      exact degree_lt_succ_of_natDegree_le
        ((natDegree_coeffXPoly_le_degY h (colIdx s).1).trans (hd.trans (Nat.le_succ n)))
    rw [hinterp_eq]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (Nat.lt_succ_of_le ((natDegree_coeffXPoly_le_degY h (colIdx s).1).trans hd))
  have hone_mem : (1 : Fin (n + 2) → F) ∈ LinearMap.ker L :=
    hmem_ker_of_deg hdegY 1 (fun i s ↦ by simp)
  let μ : Fin (n + 2) → F := fun i ↦ lam i / lamStar i
  have hμ_mem : μ ∈ LinearMap.ker L := by
    refine hmem_ker_of_deg hdegHat μ fun i s ↦ ?_
    rw [eval_coeffXPoly, eval_coeffXPoly, hevalStar i,
      evalY_lagrangeBivariateInterp hy g lam i, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    simp only [μ]
    rw [← mul_assoc, div_mul_cancel₀ _ (hlamStar i)]
  have : FiniteDimensional F (LinearMap.ker L) := Module.finite_of_finrank_eq_succ hker_dim
  let bKer : Module.Basis (Fin 1) F (LinearMap.ker L) :=
    Module.finBasisOfFinrankEq F (LinearMap.ker L) hker_dim
  let v₁ : LinearMap.ker L := ⟨1, hone_mem⟩
  let v₂ : LinearMap.ker L := ⟨μ, hμ_mem⟩
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0
    have h00 := congrFun (congrArg Subtype.val h0) 0
    simp [v₁] at h00
  have hb0_ne : bKer.repr v₁ 0 ≠ 0 := by
    intro h0
    apply hv₁_ne
    have hv := bKer.sum_repr v₁
    simp [Finset.univ_unique, h0] at hv
    exact hv.symm
  let c : F := bKer.repr v₂ 0 / bKer.repr v₁ 0
  have hμ_eq : μ = c • (1 : Fin (n + 2) → F) := by
    have hv1 : v₁ = bKer.repr v₁ 0 • bKer 0 := by
      simpa [Finset.univ_unique] using (bKer.sum_repr v₁).symm
    have hv2 : v₂ = bKer.repr v₂ 0 • bKer 0 := by
      simpa [Finset.univ_unique] using (bKer.sum_repr v₂).symm
    have hsub : v₂ = c • v₁ := by
      rw [hv2, hv1, smul_smul, div_mul_cancel₀ _ hb0_ne]
    exact congrArg Subtype.val hsub
  have hlam_eq : lam = c • lamStar := by
    ext i
    have hi := congrFun hμ_eq i
    simp only [μ, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hi
    rw [div_eq_iff (hlamStar i)] at hi
    exact hi
  refine ⟨c, hlam_eq, ?_⟩
  refine eq_of_evalY_eq_on_nodes hy (hdegHat.trans (Nat.le_succ n)) ?_ fun i ↦ ?_
  · rw [degY_def]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hdegY.trans (Nat.le_succ n))
  · rw [evalY_lagrangeBivariateInterp hy g lam i, evalY_mul, evalY_C, hevalStar i, hlam_eq]
    ext k
    simp [Pi.smul_apply, smul_eq_mul, Polynomial.coeff_C_mul, mul_assoc]

end PropositionTwo

/-! ## Illustrative Examples (Section 5.1) -/

section IllustrativeExamples

private lemma coeff_C_sq {R : Type*} [Semiring R] (a : R) (k : ℕ) :
    (Polynomial.C a ^ 2).coeff k = if k = 0 then a ^ 2 else 0 := by
  rw [sq, ← Polynomial.C_mul, Polynomial.coeff_C, ← sq]

/-- **Example 5.1 (Section 5.1, lines 616–627)**: for `f(x, y) = x^2 + y^2 - 1` over `ℚ` and
nodes `y = -1/2, 0, 1/2` with univariate polynomials `f_0 = x^2 - 3/4`, `f_1 = x^2 - 1`,
`f_2 = x^2 - 3/4` and unit scaling constants `λ = (1, 1, 1)`, Lagrange interpolation recovers
`x^2 + y^2 - 1` identically. -/
theorem example_five_one :
    let y : Fin 3 → ℚ := ![-1 / 2, 0, 1 / 2]
    let g : Fin 3 → ℚ[X] := ![X ^ 2 - C (3 / 4), X ^ 2 - 1, X ^ 2 - C (3 / 4)]
    lagrangeBivariateInterp y g (fun _ ↦ 1) =
      liftX (X ^ 2 - 1) + liftY (X ^ 2) := by
  intro y g
  have hy : Function.Injective y := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [y] at h ⊢ <;> norm_num at h
  refine eq_of_evalY_eq_on_nodes hy (degY_lagrangeBivariateInterp_le_k hy g _) ?_ fun i ↦ ?_
  · rw [degY_def, liftX_def, liftY_def]
    compute_degree!
  · rw [evalY_lagrangeBivariateInterp hy g _ i]
    fin_cases i
    · ext k
      rcases k with _ | _ | k <;>
        simp [y, g, liftX_def, liftY_def, evalY_def, Polynomial.coeff_one, coeff_C_sq]
      norm_num
    · ext k
      rcases k with _ | _ | k <;>
        simp [y, g, liftX_def, liftY_def, evalY_def, Polynomial.coeff_one]
    · ext k
      rcases k with _ | _ | k <;>
        simp [y, g, liftX_def, liftY_def, evalY_def, Polynomial.coeff_one, coeff_C_sq]
      norm_num

/-- **Example 5.2 (two-node failure, Section 5.1, lines 636–643)**: for `f(x, y) = x y - 1`,
naive Lagrange interpolation at two nodes `y = 2, 3` with monic specializations `x - 1/2, x - 1/3`
produces `x + (1/6) y - 5/6 ≠ x y - 1`. -/
theorem example_five_two_two_nodes :
    let y : Fin 2 → ℚ := ![2, 3]
    let g : Fin 2 → ℚ[X] := ![X - C (1 / 2), X - C (1 / 3)]
    lagrangeBivariateInterp y g (fun _ ↦ 1) ≠
      liftX X * liftY X - 1 := by
  intro y g heq
  have hy : Function.Injective y := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [y] at h ⊢
  have h0 := congrArg (fun p : Polynomial ℚ[X] ↦ (evalY (y 0) p).eval 0) heq
  rw [evalY_lagrangeBivariateInterp hy g (fun _ ↦ 1) 0] at h0
  simp [y, g, liftX_def, liftY_def, evalY_def] at h0

/-- **Example 5.2 (three-node scaling recovery, Section 5.1, lines 648–664)**: adding the third
node `y = 4` with monic specialization `x - 1/4` and solving for the scaling constants
`λ = (1/2, 3/4, 1)` yields `lagrangeBivariateInterp = (1/4)(x y - 1)`. -/
theorem example_five_two_three_nodes :
    let y : Fin 3 → ℚ := ![2, 3, 4]
    let g : Fin 3 → ℚ[X] := ![X - C (1 / 2), X - C (1 / 3), X - C (1 / 4)]
    let lam : Fin 3 → ℚ := ![1 / 2, 3 / 4, 1]
    lagrangeBivariateInterp y g lam =
      Polynomial.C (Polynomial.C (1 / 4)) * (liftX X * liftY X - 1) := by
  intro y g lam
  have hy : Function.Injective y := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [y] at h ⊢
  refine eq_of_evalY_eq_on_nodes hy (degY_lagrangeBivariateInterp_le_k hy g _) ?_ fun i ↦ ?_
  · rw [degY_def, liftX_def, liftY_def]
    compute_degree!
  · rw [evalY_lagrangeBivariateInterp hy g lam i]
    fin_cases i <;>
      · ext k
        rcases k with _ | _ | k <;>
          simp [y, g, lam, liftX_def, liftY_def, evalY_def, Polynomial.coeff_one,
            Polynomial.coeff_C, Polynomial.coeff_X] <;>
          norm_num

end IllustrativeExamples

end Papers.arxiv_1008_3596
