/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Calegari, Kim Morrison, Noah Snyder,
   "Cyclotomic integers, fusion categories, and subfactors", arXiv:1004.0665 (v2),
   https://arxiv.org/abs/1004.0665, DOI: https://doi.org/10.1007/s00220-010-1136-2. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1004_0665.Graph.TraceMann

/-!
# Galois groups of graphs: a simple eigenvalue with `ℚ(λ ^ 2)` not abelian

This file proves Theorem 10.0.1 of Calegari, Morrison and Snyder, *Cyclotomic integers, fusion
categories, and subfactors* (arXiv:1004.0665v2). Let `Γ` be a finite connected graph with a
vertex `v`, and let `extendGraph Γ v m` be `Γ` with a path of `m` vertices attached at `v`. For
all large `m`, either `extendGraph Γ v m` is a Dynkin diagram `A_n` or `D_n`, or it has an
eigenvalue `λ` of multiplicity one such that `ℚ(λ ^ 2)` is not an abelian extension of `ℚ`.

## Main results

* `isDynkinAD_or_exists_simple_eigenvalue_sq_not_abelian`: Theorem 10.0.1.

## Implementation notes

The proof follows the paper. If every `extendGraph Γ v m` has spectral radius at most `2` we are
in the Dynkin case. Otherwise suppose that `λ ^ 2` is a cyclotomic integer for every simple
eigenvalue `λ` of `extendGraph Γ v m`. The eigenvalues are divided into three exceptional classes,
each of size bounded independently of `m`:

* repeated eigenvalues, bounded using Lemma 10.1.3 (`exists_unitCircle_rootMultiplicity_le`) and
  Lemma 10.1.2(2) (`card_eigenvalues_abs_gt_two_le`);
* eigenvalues of the form `ζ + ζ⁻¹` with `ζ` a root of unity, bounded using
  `mann_cyclotomic_root_order_bound`;
* the remaining eigenvalues `λ` with `normTrace (λ ^ 2 - 2) < 9 / 4`. By a weak form of
  Corollary 9.0.3 (`nine_fourths_le_normTrace_or_card_conjFinset_le_of_real`) such a `λ ^ 2 - 2` has
  at most `48` conjugates, one of which is `μ ^ 2 - 2` for an eigenvalue `μ` with `|μ| > 2`, so
  there are at most `192 * |V|` of them. This counting argument takes the place of Lemma 10.1.5,
  which bounds the number of times two explicit polynomials can divide `P_n`; that lemma is not
  formalized as a separate statement.

The other eigenvalues `λ` form a union of Galois orbits and satisfy
`normTrace (λ ^ 2 - 2) ≥ 9 / 4`, so by Lemma 10.1.4
(`sum_extendGraph_eigenvalues_sq_sub_two_sq`) their number `g` satisfies
`(9 / 4) * g ≤ 2 * (|V| + m) + graphK Γ v`, which fails for large `m`.

The paper describes the threshold `N` as effective. The statement here is a plain existence
statement; the proof takes `N` to be the maximum of `1`, the threshold of Lemma 10.1.3 (obtained
by compactness, not computed) and `4 * |graphK Γ v| + 9 * C + 1`, where `C` is the total bound on
the three exceptional classes.

## References

* F. Calegari, S. Morrison, N. Snyder, *Cyclotomic integers, fusion categories, and subfactors*,
  Comm. Math. Phys. 303 (2011), Section 10.
-/

public section

open scoped BigOperators ComplexConjugate Matrix Polynomial Real
open Complex Matrix Polynomial SimpleGraph

namespace Papers.arxiv_1004_0665

/-! ### Multiplicities of eigenvalues as roots of `P_n` and `F_n` -/

/-- Over `ℂ`, `extendCharpoly Γ v m` is the product of `X - λ_i` over the eigenvalues. -/
private lemma charpoly_map_complex_eq_prod {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) :
    (extendCharpoly Γ v m).map (Int.castRingHom ℂ) =
      ∏ i : Fin (Fintype.card (V ⊕ Fin m)),
        (Polynomial.X - Polynomial.C (((extendGraph Γ v m).adjEigenvalues i : ℂ))) := by
  have hR := extendCharpoly_map_real Γ v m
  rw [SimpleGraph.charpoly_adjMatrix_real_eq_prod] at hR
  have hcomp : Int.castRingHom ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) :=
    RingHom.ext_int _ _
  rw [hcomp, ← Polynomial.map_map, hR, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ => by simp

private lemma rootMultiplicity_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℂ[X]) (a : ℂ) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).rootMultiplicity a = ∑ i ∈ s, (f i).rootMultiplicity a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (hf x (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- The multiplicity of a real number `x` as a root of `extendCharpoly Γ v m` is the number of
indices `i` with `λ_i = x`. -/
private lemma rootMultiplicity_extendCharpoly_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) (x : ℝ) :
    ((extendCharpoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity (x : ℂ) =
      (Finset.univ.filter (fun i : Fin (Fintype.card (V ⊕ Fin m)) =>
        (extendGraph Γ v m).adjEigenvalues i = x)).card := by
  rw [charpoly_map_complex_eq_prod, rootMultiplicity_finset_prod]
  · rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (extendGraph Γ v m).adjEigenvalues i = x
    · rw [h, ite_eq_left rfl, Polynomial.rootMultiplicity_X_sub_C_self]
    · rw [ite_eq_right h, Polynomial.rootMultiplicity_eq_zero_iff]
      intro hroot; exfalso
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_eq_zero] at hroot
      exact h (Complex.ofReal_injective hroot).symm
  · exact fun i _ => Polynomial.X_sub_C_ne_zero _

private lemma quadratic_factor_ne_zero (c : ℂ) :
    (Polynomial.X ^ 2 - Polynomial.C c * Polynomial.X + 1 : ℂ[X]) ≠ 0 := by
  intro h
  have := congrArg (fun p : ℂ[X] => p.eval 0) h
  simp at this

/-- For `ρ ∉ {0, 1, -1}`, the multiplicity of `ρ` as a root of `extendRecipPoly Γ v m` is the
number of indices `i` with `λ_i = ρ + ρ⁻¹`. -/
private lemma rootMultiplicity_extendRecipPoly_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) {ρ : ℂ}
    (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) (hρm1 : ρ ≠ -1) :
    ((extendRecipPoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity ρ =
      (Finset.univ.filter (fun i : Fin (Fintype.card (V ⊕ Fin m)) =>
        ((extendGraph Γ v m).adjEigenvalues i : ℂ) = ρ + ρ⁻¹)).card := by
  rw [extendRecipPoly_map_complex, rootMultiplicity_finset_prod]
  · rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : ((extendGraph Γ v m).adjEigenvalues i : ℂ) = ρ + ρ⁻¹
    · rw [ite_eq_left h, h]
      have hfac : Polynomial.X ^ 2 - Polynomial.C (ρ + ρ⁻¹) * Polynomial.X + 1 =
          (Polynomial.X - Polynomial.C ρ) * (Polynomial.X - Polynomial.C ρ⁻¹) := by
        rw [sub_mul, mul_sub, mul_sub, ← sq, ← Polynomial.C_mul, mul_inv_cancel₀ hρ0, map_one,
          Polynomial.C_add]
        ring
      rw [hfac, Polynomial.rootMultiplicity_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.rootMultiplicity_X_sub_C_self]
      have hne_inv : ρ ≠ ρ⁻¹ := by
        intro heq
        have hsq : ρ ^ 2 = 1 := by
          rw [sq, ← mul_inv_cancel₀ hρ0]; exact congrArg (ρ * ·) heq
        rcases sq_eq_one_iff.mp hsq with rfl | rfl
        · exact hρ1 rfl
        · exact hρm1 rfl
      have h0 : (Polynomial.X - Polynomial.C ρ⁻¹).rootMultiplicity ρ = 0 := by
        rw [Polynomial.rootMultiplicity_eq_zero_iff]
        intro hroot; exfalso
        simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_eq_zero] at hroot
        exact hne_inv hroot
      rw [h0, add_zero]
    · rw [ite_eq_right h, Polynomial.rootMultiplicity_eq_zero_iff]
      intro heval; exfalso
      simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one] at heval
      apply h
      have h1 : ρ * (ρ + ρ⁻¹ - ((extendGraph Γ v m).adjEigenvalues i : ℂ)) = 0 := by
        have h2 : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ0
        linear_combination heval + h2
      have h2 := (mul_eq_zero.mp h1).resolve_left hρ0
      linear_combination -h2
  · exact fun i _ => quadratic_factor_ne_zero _

/-- For `s = ± 1`, the multiplicity of `s` as a root of `extendRecipPoly Γ v m` is at least twice
the number of indices `i` with `λ_i = 2 * s`. -/
private lemma two_mul_card_eq_pm_two_le_rootMultiplicity {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    2 * (Finset.univ.filter (fun i : Fin (Fintype.card (V ⊕ Fin m)) =>
        (extendGraph Γ v m).adjEigenvalues i = 2 * s)).card ≤
      ((extendRecipPoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity (s : ℂ) := by
  rw [extendRecipPoly_map_complex, rootMultiplicity_finset_prod]
  · rw [Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : (extendGraph Γ v m).adjEigenvalues i = 2 * s
    · rw [ite_eq_left h, mul_one, h]
      have hs2 : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> simp
      have hfac : Polynomial.X ^ 2 - Polynomial.C ((2 * s : ℝ) : ℂ) * Polynomial.X + 1 =
          (Polynomial.X - Polynomial.C (s : ℂ)) * (Polynomial.X - Polynomial.C (s : ℂ)) := by
        have h2s : ((2 * s : ℝ) : ℂ) = (s : ℂ) + (s : ℂ) := by push_cast; ring
        rw [sub_mul, mul_sub, mul_sub, ← sq, ← Polynomial.C_mul, ← sq, hs2, map_one,
          h2s, Polynomial.C_add]
        ring
      rw [hfac, Polynomial.rootMultiplicity_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.rootMultiplicity_X_sub_C_self]
    · rw [ite_eq_right h, mul_zero]; exact Nat.zero_le _
  · exact fun i _ => quadratic_factor_ne_zero _

/-- The point `x / 2 + i * √(1 - (x / 2) ^ 2)` of the upper unit semicircle, which for `|x| < 2`
satisfies `liftCircle x + (liftCircle x)⁻¹ = x`. -/
private noncomputable def liftCircle (x : ℝ) : ℂ :=
  ⟨x / 2, Real.sqrt (1 - (x / 2) ^ 2)⟩

private lemma liftCircle_props {x : ℝ} (hx : |x| < 2) :
    ‖liftCircle x‖ = 1 ∧ liftCircle x + (liftCircle x)⁻¹ = (x : ℂ) ∧
    liftCircle x ≠ 0 ∧ liftCircle x ≠ 1 ∧ liftCircle x ≠ -1 := by
  have hsq_lt : (x / 2) ^ 2 < 1 := by
    have h1 : -2 < x ∧ x < 2 := abs_lt.mp hx
    nlinarith
  have hpos : 0 < 1 - (x / 2) ^ 2 := by linarith
  have him_pos : 0 < (liftCircle x).im := Real.sqrt_pos.mpr hpos
  have hnormSq : Complex.normSq (liftCircle x) = 1 := by
    simp only [liftCircle, Complex.normSq_apply, ← sq, Real.sq_sqrt hpos.le]
    ring
  have hnorm : ‖liftCircle x‖ = 1 := by
    rw [Complex.norm_def, hnormSq, Real.sqrt_one]
  have hinv : (liftCircle x)⁻¹ = star (liftCircle x) := by
    rw [Complex.inv_def, hnormSq]; simp
  have hsum : liftCircle x + (liftCircle x)⁻¹ = (x : ℂ) := by
    rw [hinv, Complex.star_def, Complex.add_conj]
    simp only [liftCircle]
    push_cast; ring
  refine ⟨hnorm, hsum, ?_, ?_, ?_⟩
  · intro h0; rw [h0, Complex.zero_im] at him_pos; exact lt_irrefl 0 him_pos
  · intro h1; rw [h1, Complex.one_im] at him_pos; exact lt_irrefl 0 him_pos
  · intro hm1; rw [hm1, Complex.neg_im, Complex.one_im, neg_zero] at him_pos
    exact lt_irrefl 0 him_pos

private lemma liftCircle_inj {x y : ℝ} (h : liftCircle x = liftCircle y) : x = y := by
  have := congrArg Complex.re h
  simp only [liftCircle] at this
  linarith

/-- Lemma 10.1.3 applied to `A = graphPolyA Γ v`: for `m` large, the multiplicity of any point
`ρ` of the unit circle as a root of `extendRecipPoly Γ v m` is at most one more than its
multiplicity as a root of `B = gcd(A, polyRev (2 * |V|) A)`. -/
private lemma rootMultiplicity_extendRecipPoly_le_of_ge {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) :
    let D := 2 * Fintype.card V
    let A := graphPolyA Γ v
    let B : ℚ[X] := EuclideanDomain.gcd (A.map (Int.castRingHom ℚ))
      ((polyRev D A).map (Int.castRingHom ℚ))
    ∃ N_rep : ℕ, ∀ m ≥ N_rep, ∀ ρ : ℂ, ‖ρ‖ = 1 →
      ((extendRecipPoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity ρ ≤
        (B.map (algebraMap ℚ ℂ)).rootMultiplicity ρ + 1 := by
  intro D A B
  have hAne : A ≠ 0 := by
    intro h0
    have := graphPolyA_coeff_two_mul_card Γ v
    rw [show graphPolyA Γ v = A from rfl, h0, Polynomial.coeff_zero] at this
    exact zero_ne_one this
  obtain ⟨N_rep, hN_rep⟩ := exists_unitCircle_rootMultiplicity_le hAne (natDegree_graphPolyA_le Γ v)
  refine ⟨N_rep, fun m hm ρ hρ => ?_⟩
  have hform : (Polynomial.X ^ 2 - 1 : ℂ[X]) *
      ((extendRecipPoly Γ v m).map (Int.castRingHom ℂ)) =
      ((Polynomial.X ^ (2 * m + 2) * A - polyRev D A).map (Int.castRingHom ℂ)) := by
    have h := congrArg (Polynomial.map (Int.castRingHom ℂ)) (extendRecipPoly_formula Γ v m)
    simpa [A, D] using h
  have hdiv_eq : (Polynomial.X ^ 2 - 1 : ℂ[X]) *
      (((Polynomial.X ^ (2 * m + 2) * A - polyRev D A).map (Int.castRingHom ℂ)) /
        (Polynomial.X ^ 2 - 1 : ℂ[X])) =
      ((Polynomial.X ^ (2 * m + 2) * A - polyRev D A).map (Int.castRingHom ℂ)) := by
    rw [← hform]
    have hne : (Polynomial.X ^ 2 - 1 : ℂ[X]) ≠ 0 := by
      intro h0; have := congrArg (fun p : ℂ[X] => p.eval 0) h0; simp at this
    exact EuclideanDomain.mul_div_cancel' hne ⟨_, rfl⟩
  have hbound := hN_rep m hm ρ hρ hdiv_eq
  have hFm_ne : (extendRecipPoly Γ v m).map (Int.castRingHom ℂ) ≠ 0 := by
    rw [extendRecipPoly_map_complex]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => quadratic_factor_ne_zero _
  have hX2_ne : (Polynomial.X ^ 2 - 1 : ℂ[X]) ≠ 0 := by
    intro h0; have := congrArg (fun p : ℂ[X] => p.eval 0) h0; simp at this
  have hle : ((extendRecipPoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity ρ ≤
      ((Polynomial.X ^ (2 * m + 2) * A - polyRev D A).map
        (Int.castRingHom ℂ)).rootMultiplicity ρ := by
    rw [← hform, Polynomial.rootMultiplicity_mul (mul_ne_zero hX2_ne hFm_ne)]
    exact Nat.le_add_left _ _
  exact hle.trans hbound

/-! ### Conjugates of `λ ^ 2 - 2` -/

/-- If `x ^ 2 - 2 = ω + ω⁻¹` for a root of unity `ω`, then `x = ζ + ζ⁻¹` for a root of unity
`ζ`. -/
private lemma isRootOfUnity_of_sq_sub_two_eq {x ω : ℂ} (hω : IsRootOfUnity ω)
    (heq : x ^ 2 - 2 = ω + ω⁻¹) :
    ∃ ζ : ℂ, IsRootOfUnity ζ ∧ x = ζ + ζ⁻¹ := by
  obtain ⟨k, hk_pos, hωk⟩ := isRootOfUnity_iff.mp hω
  -- Choose a square root `ζ₀` of `ω` in `ℂ`
  have hsurj : ∃ ζ₀ : ℂ, ζ₀ ^ 2 = ω := by
    refine ⟨Complex.exp ((ω.arg / 2 : ℝ) * Complex.I), ?_⟩
    rw [← Complex.exp_nat_mul]
    have h1 := Complex.norm_mul_exp_arg_mul_I ω
    rw [hω.norm_eq_one, Complex.ofReal_one, one_mul] at h1
    conv_rhs => rw [← h1]
    congr 1
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Nat.cast_ofNat]
    ring
  obtain ⟨ζ₀, hζ₀⟩ := hsurj
  have hζ₀_rou : IsRootOfUnity ζ₀ := isRootOfUnity_iff.mpr
    ⟨2 * k, by omega, by rw [pow_mul, hζ₀, hωk]⟩
  have hsq_eq : x ^ 2 = (ζ₀ + ζ₀⁻¹) ^ 2 := by
    have hinv : (ζ₀⁻¹) ^ 2 = ω⁻¹ := by rw [inv_pow, hζ₀]
    have hmul : ζ₀ * ζ₀⁻¹ = 1 := mul_inv_cancel₀ hζ₀_rou.ne_zero
    calc x ^ 2 = ω + ω⁻¹ + 2 := by linear_combination heq
      _ = ζ₀ ^ 2 + (ζ₀⁻¹) ^ 2 + 2 * (ζ₀ * ζ₀⁻¹) := by rw [hζ₀, hinv, hmul]; ring
      _ = (ζ₀ + ζ₀⁻¹) ^ 2 := by ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
  · exact ⟨ζ₀, hζ₀_rou, hpos⟩
  · exact ⟨-ζ₀, hζ₀_rou.neg, by rw [hneg, inv_neg]; ring⟩

/-- The conjugates of `λ ^ 2 - 2` are the numbers `z ^ 2 - 2` for `z` a conjugate of `λ`. -/
private lemma conjFinset_sq_sub_two_eq_image {lam : ℂ} (hlam_int : IsIntegral ℤ lam)
    (hβ_cyc : IsCyclotomicInt (lam ^ 2 - 2)) :
    conjFinset (lam ^ 2 - 2) = (conjFinset lam).image (fun z => z ^ 2 - 2) := by
  classical
  have hlam_alg : IsAlgebraic ℚ lam := hlam_int.tower_top.isAlgebraic
  have hβ_int : IsIntegral ℚ (lam ^ 2 - 2) := hβ_cyc.isIntegral.tower_top
  have hβ_alg : IsAlgebraic ℚ (lam ^ 2 - 2) := hβ_cyc.isAlgebraic
  ext w
  constructor
  · intro hw
    obtain ⟨n, hn, hβ_mem⟩ := hβ_cyc.exists_mem_cyclotomic
    have : NeZero n := ⟨hn.ne'⟩
    rw [← image_cyclotomicRingHom_eq_conjFinset hβ_mem, Finset.mem_image] at hw
    obtain ⟨u, _, rfl⟩ := hw
    refine Finset.mem_image.mpr ⟨Complex.cyclotomicRingHom n u lam, ?_, ?_⟩
    · rw [mem_conjFinset_iff hlam_alg]
      exact cyclotomicRingHom_mem_rootSet u hlam_alg
    · simp only [map_sub, map_pow, map_ofNat]
  · intro hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    rw [mem_conjFinset_iff hβ_alg, Polynomial.mem_rootSet]
    rw [mem_conjFinset_iff hlam_alg, Polynomial.mem_rootSet] at hz
    refine ⟨minpoly.ne_zero hβ_int, ?_⟩
    let Q : ℚ[X] := (minpoly ℚ (lam ^ 2 - 2)).comp (Polynomial.X ^ 2 - 2)
    have hQ_lam : Polynomial.aeval lam Q = 0 := by
      simp [Q, Polynomial.aeval_comp, map_ofNat, minpoly.aeval]
    obtain ⟨R, hR⟩ := minpoly.dvd ℚ lam hQ_lam
    have hQz : Polynomial.aeval z Q = 0 := by rw [hR, map_mul, hz.right, zero_mul]
    simpa [Q, Polynomial.aeval_comp, map_ofNat] using hQz

private lemma gg_neg_mem_conjFinset_iff {lam : ℂ} (hlam_int : IsIntegral ℤ lam)
    (hlam_ne0 : lam ≠ 0) :
    (0 : ℂ) ∉ conjFinset lam ∧
      ∀ z ∈ conjFinset lam, (-z ∈ conjFinset lam ↔ -lam ∈ conjFinset lam) := by
  classical
  have hlam_alg : IsAlgebraic ℚ lam := hlam_int.tower_top.isAlgebraic
  have h0_notMem : (0 : ℂ) ∉ conjFinset lam := by
    intro h0
    rw [mem_conjFinset_iff hlam_alg, Polynomial.mem_rootSet] at h0
    have hdvd : Polynomial.X ∣ minpoly ℚ lam := by
      rw [Polynomial.X_dvd_iff]
      simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using h0.right
    have hmin_eq : minpoly ℚ lam = Polynomial.X := by
      have hirr := minpoly.irreducible (hlam_int.tower_top : IsIntegral ℚ lam)
      obtain ⟨u, hu⟩ := hdvd
      have hu_unit : IsUnit u :=
        (hirr.isUnit_or_isUnit hu).resolve_left Polynomial.irreducible_X.not_isUnit
      have hcoeff : (minpoly ℚ lam).leadingCoeff = 1 :=
        (minpoly.monic hlam_int.tower_top).leadingCoeff
      have hu1 : u = 1 := by
        obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hu_unit
        have hlc : (Polynomial.X * u).leadingCoeff = c := by
          rw [← hc, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul,
            Polynomial.leadingCoeff_C]
        rw [← hu, hcoeff] at hlc
        rw [← hc, ← hlc, map_one]
      rw [hu, hu1, mul_one]
    have := minpoly.aeval ℚ lam
    rw [hmin_eq, Polynomial.aeval_X] at this
    exact hlam_ne0 this
  refine ⟨h0_notMem, fun z hz => ?_⟩
  have hcomp_iff : ∀ a ∈ conjFinset lam,
      -a ∈ conjFinset lam ↔ (minpoly ℚ lam).comp (-Polynomial.X) = minpoly ℚ lam := by
    intro a ha
    rw [mem_conjFinset_iff hlam_alg, Polynomial.mem_rootSet] at ha ⊢
    constructor
    · intro hna
      have hmin_a : minpoly ℚ a = minpoly ℚ lam :=
        (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hlam_int.tower_top) ha.right
          (minpoly.monic hlam_int.tower_top)).symm
      let P := (minpoly ℚ lam).comp (-Polynomial.X)
      have hPa : Polynomial.aeval a P = 0 := by simp [P, Polynomial.aeval_comp, hna.right]
      have hdvd : minpoly ℚ lam ∣ P := by rw [← hmin_a]; exact minpoly.dvd ℚ a hPa
      have hdegP : P.natDegree = (minpoly ℚ lam).natDegree := by simp [P, Polynomial.natDegree_comp]
      obtain ⟨u, hu⟩ := hdvd
      have hu0 : u ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hu
        have := congrArg Polynomial.natDegree hu
        rw [hdegP, Polynomial.natDegree_zero] at this
        have hpos : 0 < (minpoly ℚ lam).natDegree := minpoly.natDegree_pos hlam_int.tower_top
        omega
      have hdeg_u : u.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hu
        rw [hdegP, Polynomial.natDegree_mul (minpoly.ne_zero hlam_int.tower_top) hu0] at this
        omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_u] at hu
      have hP_pm : P.leadingCoeff = (-1 : ℚ) ^ (minpoly ℚ lam).natDegree := by
        dsimp only [P]
        rw [Polynomial.leadingCoeff_comp (by simp),
          (minpoly.monic hlam_int.tower_top).leadingCoeff,
          one_mul, show (-Polynomial.X : ℚ[X]).leadingCoeff = -1 by simp]
      have huc : u.coeff 0 = (-1 : ℚ) ^ (minpoly ℚ lam).natDegree := by
        have hlc := congrArg Polynomial.leadingCoeff hu
        rw [hP_pm, Polynomial.leadingCoeff_mul, (minpoly.monic hlam_int.tower_top).leadingCoeff,
          one_mul, Polynomial.leadingCoeff_C] at hlc
        exact hlc.symm
      have heven : (-1 : ℚ) ^ (minpoly ℚ lam).natDegree = 1 := by
        by_contra hne1
        have hodd : (-1 : ℚ) ^ (minpoly ℚ lam).natDegree = -1 := by
          rcases Nat.even_or_odd (minpoly ℚ lam).natDegree with he | ho
          · exact absurd he.neg_one_pow hne1
          · exact ho.neg_one_pow
        have hev0 := congrArg (fun p : ℚ[X] => p.eval 0) hu
        rw [huc, hodd] at hev0
        simp only [P, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_zero,
          Polynomial.eval_mul, Polynomial.eval_C] at hev0
        have h0root : (minpoly ℚ lam).eval 0 = 0 := by linarith
        apply h0_notMem
        rw [mem_conjFinset_iff hlam_alg, Polynomial.mem_rootSet]
        exact ⟨minpoly.ne_zero hlam_int.tower_top, by
          rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
            h0root, map_zero]⟩
      dsimp only [P] at hu
      rw [hu, huc, heven, map_one, mul_one]
    · intro hcomp
      refine ⟨minpoly.ne_zero hlam_int.tower_top, ?_⟩
      have h1 : Polynomial.aeval a ((minpoly ℚ lam).comp (-Polynomial.X)) = 0 := by
        rw [hcomp]; exact ha.right
      simpa [Polynomial.aeval_comp] using h1
  rw [hcomp_iff z hz, hcomp_iff lam (self_mem_conjFinset hlam_alg)]

/-- If `λ ≠ 0` is an algebraic integer and `λ ^ 2 - 2` is a cyclotomic integer, then the sum of
`‖z ^ 2 - 2‖ ^ 2` over the conjugates `z` of `λ` is the number of conjugates of `λ` times
`normTrace (λ ^ 2 - 2)`. -/
private lemma sum_sq_sub_two_over_conjFinset_eq {lam : ℂ} (hlam_int : IsIntegral ℤ lam)
    (hlam_ne0 : lam ≠ 0)
    (hβ_cyc : IsCyclotomicInt (lam ^ 2 - 2)) :
    ∑ z ∈ conjFinset lam, ‖z ^ 2 - 2‖ ^ 2 =
      ((conjFinset lam).card : ℝ) * normTrace (lam ^ 2 - 2) := by
  classical
  have hβ_alg : IsAlgebraic ℚ (lam ^ 2 - 2) := hβ_cyc.isAlgebraic
  have him : conjFinset (lam ^ 2 - 2) = (conjFinset lam).image (fun z => z ^ 2 - 2) :=
    conjFinset_sq_sub_two_eq_image hlam_int hβ_cyc
  obtain ⟨h0_notMem, hneg_equiv⟩ := gg_neg_mem_conjFinset_iff hlam_int hlam_ne0
  let k : ℕ := if -lam ∈ conjFinset lam then 2 else 1
  have hfiber_card : ∀ w ∈ conjFinset (lam ^ 2 - 2),
      ((conjFinset lam).filter (fun z => z ^ 2 - 2 = w)).card = k := by
    intro w hw
    rw [him, Finset.mem_image] at hw
    obtain ⟨z₀, hz₀, rfl⟩ := hw
    have hz₀_ne0 : z₀ ≠ 0 := fun h => h0_notMem (h ▸ hz₀)
    have hz₀_ne_neg : z₀ ≠ -z₀ := fun h => by
      have h2 : (2 : ℂ) * z₀ = 0 := by linear_combination h
      exact hz₀_ne0 ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
    by_cases hneg : -lam ∈ conjFinset lam
    · rw [show k = 2 from ite_eq_left hneg]
      have hnz₀ : -z₀ ∈ conjFinset lam := (hneg_equiv z₀ hz₀).mpr hneg
      have hset : (conjFinset lam).filter (fun z => z ^ 2 - 2 = z₀ ^ 2 - 2) = {z₀, -z₀} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨_, heq⟩
          exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination heq : z ^ 2 = z₀ ^ 2)
        · rintro (rfl | rfl)
          · exact ⟨hz₀, rfl⟩
          · exact ⟨hnz₀, by ring⟩
      rw [hset, Finset.card_pair hz₀_ne_neg]
    · rw [show k = 1 from ite_eq_right hneg]
      have hnz₀ : -z₀ ∉ conjFinset lam := mt (hneg_equiv z₀ hz₀).mp hneg
      have hset : (conjFinset lam).filter (fun z => z ^ 2 - 2 = z₀ ^ 2 - 2) = {z₀} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro ⟨hz, heq⟩
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination heq : z ^ 2 = z₀ ^ 2) with
            rfl | rfl
          · rfl
          · exact absurd hz hnz₀
        · rintro rfl; exact ⟨hz₀, rfl⟩
      rw [hset, Finset.card_singleton]
  have hpart : conjFinset lam = (conjFinset (lam ^ 2 - 2)).biUnion
      (fun w => (conjFinset lam).filter (fun z => z ^ 2 - 2 = w)) := by
    ext z; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hz => ⟨z ^ 2 - 2, him ▸ Finset.mem_image_of_mem _ hz, hz, rfl⟩,
      fun ⟨_, _, hz, _⟩ => hz⟩
  have hdisj : Set.PairwiseDisjoint (conjFinset (lam ^ 2 - 2) : Set ℂ)
      (fun w => (conjFinset lam).filter (fun z => z ^ 2 - 2 = w)) := by
    intro w₁ _ w₂ _ hne
    -- Unfold `PairwiseDisjoint` into `Disjoint` on fibers.
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro z h1 h2
    exact hne ((Finset.mem_filter.mp h1).right.symm.trans (Finset.mem_filter.mp h2).right)
  have hcard_rel : (conjFinset lam).card = k * (conjFinset (lam ^ 2 - 2)).card := by
    conv_lhs => rw [hpart]
    rw [Finset.card_biUnion hdisj]
    simp_rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_rel : ∑ z ∈ conjFinset lam, ‖z ^ 2 - 2‖ ^ 2 =
      (k : ℝ) * ∑ w ∈ conjFinset (lam ^ 2 - 2), ‖w‖ ^ 2 := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hconst : ∑ z ∈ (conjFinset lam).filter (fun z => z ^ 2 - 2 = w), ‖z ^ 2 - 2‖ ^ 2 =
        ∑ _z ∈ (conjFinset lam).filter (fun z => z ^ 2 - 2 = w), ‖w‖ ^ 2 :=
      Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).right]
    rw [hconst, Finset.sum_const, hfiber_card w hw, nsmul_eq_mul]
  have hβ_card_pos : (0 : ℝ) < ((conjFinset (lam ^ 2 - 2)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨lam ^ 2 - 2, self_mem_conjFinset hβ_alg⟩
  rw [hsum_rel, hcard_rel, Nat.cast_mul, normTrace_of_isAlgebraic hβ_alg, mul_assoc,
    mul_div_cancel₀ _ hβ_card_pos.ne']

/-! ### Bounds on the three exceptional classes of eigenvalues -/

/-- The eigenvalues of `extendGraph Γ v m` are algebraic integers, and every conjugate of an
eigenvalue is again an eigenvalue. -/
private lemma gg_eig_int_and_conj_mem {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) :
    (∀ i : Fin (Fintype.card (V ⊕ Fin m)),
      IsIntegral ℤ ((extendGraph Γ v m).adjEigenvalues i : ℂ)) ∧
    (∀ i : Fin (Fintype.card (V ⊕ Fin m)),
      ∀ z ∈ conjFinset ((extendGraph Γ v m).adjEigenvalues i : ℂ),
        ∃ j : Fin (Fintype.card (V ⊕ Fin m)),
          z = ((extendGraph Γ v m).adjEigenvalues j : ℂ)) := by
  classical
  let eigs := (extendGraph Γ v m).adjEigenvalues
  let Pm : ℤ[X] := extendCharpoly Γ v m
  let Pmℂ : ℂ[X] := Pm.map (Int.castRingHom ℂ)
  have hPmℂ_ne : Pmℂ ≠ 0 := ((extendCharpoly_monic Γ v m).map (Int.castRingHom ℂ)).ne_zero
  have heig_int : ∀ i, IsIntegral ℤ (eigs i : ℂ) := fun i => by
    refine ⟨Pm, extendCharpoly_monic Γ v m, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, show algebraMap ℤ ℂ = Int.castRingHom ℂ from rfl]
    have hpos : 0 < Pmℂ.rootMultiplicity (eigs i : ℂ) := by
      rw [rootMultiplicity_extendCharpoly_eq_card]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    exact (Polynomial.rootMultiplicity_pos hPmℂ_ne).mp hpos
  refine ⟨heig_int, fun i z hz => ?_⟩
  have hint : IsIntegral ℚ (eigs i : ℂ) := (heig_int i).tower_top
  rw [mem_conjFinset_iff hint.isAlgebraic, Polynomial.mem_rootSet] at hz
  have hPmQ : Polynomial.aeval (eigs i : ℂ) (Pm.map (Int.castRingHom ℚ)) = 0 := by
    have h0 : Polynomial.aeval (eigs i : ℂ) Pm = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        show algebraMap ℤ ℂ = Int.castRingHom ℂ from rfl]
      have hpos : 0 < Pmℂ.rootMultiplicity (eigs i : ℂ) := by
        rw [rootMultiplicity_extendCharpoly_eq_card]
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      exact (Polynomial.rootMultiplicity_pos hPmℂ_ne).mp hpos
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.aeval_map_algebraMap]
    exact h0
  obtain ⟨Q, hQ⟩ := minpoly.dvd ℚ (eigs i : ℂ) hPmQ
  have hPm_z : Pmℂ.eval z = 0 := by
    have h1 : Polynomial.aeval z (Pm.map (Int.castRingHom ℚ)) = 0 := by
      rw [hQ, map_mul, hz.right, zero_mul]
    have h2 : Polynomial.aeval z Pm = 0 := by
      rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.aeval_map_algebraMap] at h1
      exact h1
    simpa [Pmℂ, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h2
  dsimp only [Pmℂ, Pm] at hPm_z
  rw [charpoly_map_complex_eq_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hPm_z
  obtain ⟨j, _, hj⟩ := hPm_z
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
  exact ⟨j, hj⟩

/-- A bound on the number of eigenvalues equal to `± 2`. -/
private lemma gg_card_pm2_le {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m D : ℕ)
    (hmult_le_D : ∀ ρ : ℂ, ‖ρ‖ = 1 →
      ((extendRecipPoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity ρ ≤ D + 1) :
    (Finset.univ.filter (fun i : Fin (Fintype.card (V ⊕ Fin m)) =>
      |(extendGraph Γ v m).adjEigenvalues i| = 2)).card ≤ D + 1 := by
  classical
  let eigs := (extendGraph Γ v m).adjEigenvalues
  let S2 := Finset.univ.filter (fun i => eigs i = 2)
  let Sm2 := Finset.univ.filter (fun i => eigs i = -2)
  have hsub : Finset.univ.filter (fun i => |eigs i| = 2) ⊆ S2 ∪ Sm2 := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).right
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.mp h with h1 | h1
    · exact Or.inl ⟨Finset.mem_univ _, h1⟩
    · exact Or.inr ⟨Finset.mem_univ _, h1⟩
  have h1 : 2 * S2.card ≤ D + 1 := by
    have := two_mul_card_eq_pm_two_le_rootMultiplicity Γ v m 1 (Or.inl rfl)
    simp only [mul_one, Complex.ofReal_one] at this
    exact this.trans (hmult_le_D 1 (by simp))
  have h2 : 2 * Sm2.card ≤ D + 1 := by
    have := two_mul_card_eq_pm_two_le_rootMultiplicity Γ v m (-1) (Or.inr rfl)
    simp only [mul_neg, mul_one, Complex.ofReal_neg, Complex.ofReal_one] at this
    exact this.trans (hmult_le_D (-1) (by simp))
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le S2 Sm2)
  dsimp only [eigs] at hle; omega

/-- A bound, independent of `m`, on the number of indices `i` such that `λ_i` is a repeated
eigenvalue. -/
private lemma gg_badRep_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m D : ℕ) (Bℂ : ℂ[X])
    (hBℂ_deg : Bℂ.natDegree ≤ D)
    (hmult_le : ∀ ρ : ℂ, ‖ρ‖ = 1 →
      ((extendRecipPoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity ρ ≤
        Bℂ.rootMultiplicity ρ + 1)
    (hcard_pm2 : (Finset.univ.filter (fun i : Fin (Fintype.card (V ⊕ Fin m)) =>
      |(extendGraph Γ v m).adjEigenvalues i| = 2)).card ≤ D + 1) :
    (Finset.univ.filter (fun i : Fin (Fintype.card (V ⊕ Fin m)) =>
      2 ≤ ((extendCharpoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity
        ((extendGraph Γ v m).adjEigenvalues i : ℂ))).card ≤
      2 * Fintype.card V + (D + 1) + 2 * D := by
  classical
  let eigs := (extendGraph Γ v m).adjEigenvalues
  let Pmℂ : ℂ[X] := (extendCharpoly Γ v m).map (Int.castRingHom ℂ)
  let Fmℂ : ℂ[X] := (extendRecipPoly Γ v m).map (Int.castRingHom ℂ)
  let Bad_rep := Finset.univ.filter (fun i => 2 ≤ Pmℂ.rootMultiplicity (eigs i : ℂ))
  let R_gt := Bad_rep.filter (fun i => 2 < |eigs i|)
  let R_eq := Bad_rep.filter (fun i => |eigs i| = 2)
  let R_lt := Bad_rep.filter (fun i => |eigs i| < 2)
  have hsub : Bad_rep ⊆ R_gt ∪ (R_eq ∪ R_lt) := by
    intro i hi; simp only [R_gt, R_eq, R_lt, Finset.mem_union, Finset.mem_filter]
    rcases lt_trichotomy |eigs i| 2 with h | h | h
    · exact Or.inr (Or.inr ⟨hi, h⟩)
    · exact Or.inr (Or.inl ⟨hi, h⟩)
    · exact Or.inl ⟨hi, h⟩
  have hgt_le : R_gt.card ≤ 2 * Fintype.card V :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
      (card_eigenvalues_abs_gt_two_le Γ v m)
  have heq_le : R_eq.card ≤ D + 1 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans hcard_pm2
  have hlt_le : R_lt.card ≤ 2 * D := by
    let vals := R_lt.image eigs
    have hpart : R_lt.card = ∑ x ∈ vals, (R_lt.filter (fun i => eigs i = x)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_filter, vals, Finset.mem_image]
        exact ⟨fun hi => ⟨eigs i, ⟨i, hi, rfl⟩, hi, rfl⟩, fun ⟨_, _, hi, _⟩ => hi⟩
      · intro x _ y _ hxy
        -- Unfold `PairwiseDisjoint` into `Disjoint` on value fibers.
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro i h1 h2
        exact hxy ((Finset.mem_filter.mp h1).right.symm.trans (Finset.mem_filter.mp h2).right)
    have hterm : ∀ x ∈ vals,
        (R_lt.filter (fun i => eigs i = x)).card ≤ 2 * Bℂ.rootMultiplicity (liftCircle x) := by
      intro x hx; obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hx
      have hlt2 : |eigs i₀| < 2 := (Finset.mem_filter.mp hi₀).right
      have hge2 : 2 ≤ Pmℂ.rootMultiplicity (eigs i₀ : ℂ) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hi₀).left).right
      obtain ⟨hnorm, hsum, h0, h1, hm1⟩ := liftCircle_props hlt2
      have hF_eq : Fmℂ.rootMultiplicity (liftCircle (eigs i₀)) =
          Pmℂ.rootMultiplicity (eigs i₀ : ℂ) := by
        rw [rootMultiplicity_extendRecipPoly_eq_card Γ v m h0 h1 hm1,
          rootMultiplicity_extendCharpoly_eq_card]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsum, Complex.ofReal_inj]
      have hB_ge : Pmℂ.rootMultiplicity (eigs i₀ : ℂ) ≤
          Bℂ.rootMultiplicity (liftCircle (eigs i₀)) + 1 := by
        rw [← hF_eq]; exact hmult_le _ hnorm
      have hfib_le : (R_lt.filter (fun i => eigs i = eigs i₀)).card ≤
          Pmℂ.rootMultiplicity (eigs i₀ : ℂ) := by
        rw [rootMultiplicity_extendCharpoly_eq_card]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      omega
    have hsum_B : ∑ x ∈ vals, Bℂ.rootMultiplicity (liftCircle x) ≤ Bℂ.natDegree := by
      calc ∑ x ∈ vals, Bℂ.rootMultiplicity (liftCircle x)
          = ∑ ρ ∈ vals.image liftCircle, Bℂ.rootMultiplicity ρ := by
            rw [Finset.sum_image (fun x _ y _ h => liftCircle_inj h)]
        _ = ∑ ρ ∈ vals.image liftCircle, Bℂ.roots.count ρ :=
            Finset.sum_congr rfl fun ρ _ => (Polynomial.count_roots Bℂ).symm
        _ ≤ Bℂ.roots.card := by
            have h1 : ∑ ρ ∈ vals.image liftCircle, Bℂ.roots.count ρ =
                (Bℂ.roots.filter (fun ρ => ρ ∈ vals.image liftCircle)).card := by
              clear hpart hterm
              induction (vals.image liftCircle) using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.sum_insert ha, ih]
                have hsplit : Bℂ.roots.filter (fun ρ => ρ ∈ insert a s) =
                    Bℂ.roots.filter (fun ρ => ρ = a) + Bℂ.roots.filter (fun ρ => ρ ∈ s) := by
                  ext x; simp only [Multiset.count_filter, Multiset.count_add, Finset.mem_insert]
                  by_cases hxa : x = a
                  · subst hxa; simp [ha]
                  · by_cases hxs : x ∈ s <;> simp [hxa, hxs]
                rw [hsplit, Multiset.card_add, Multiset.count_eq_card_filter_eq]
                simp only [eq_comm]
            rw [h1]; exact Multiset.card_le_card (Multiset.filter_le _ _)
        _ ≤ Bℂ.natDegree := Polynomial.card_roots' Bℂ
    calc R_lt.card = ∑ x ∈ vals, (R_lt.filter (fun i => eigs i = x)).card := hpart
      _ ≤ ∑ x ∈ vals, 2 * Bℂ.rootMultiplicity (liftCircle x) := Finset.sum_le_sum hterm
      _ = 2 * ∑ x ∈ vals, Bℂ.rootMultiplicity (liftCircle x) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * Bℂ.natDegree := Nat.mul_le_mul_left 2 hsum_B
      _ ≤ 2 * D := Nat.mul_le_mul_left 2 hBℂ_deg
  have hle := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  dsimp only [Bad_rep, Pmℂ, eigs] at hle; omega

/-- If `A = graphPolyA Γ v` is not reciprocal up to sign and a power of `X`, and `λ_i = ζ + ζ⁻¹`
for a root of unity `ζ` with `|λ_i| ≠ 2`, then `liftCircle λ_i` is a root of `A` or of
`X ^ M - 1`, where `M = (2 * D)! * primorial (2 * polyL1Norm A)` and `D = 2 * |V|`. -/
private lemma gg_badCyc_mem_roots {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ)
    (hnotrec : ¬ ∃ (ε : ℤ) (r : ℕ), (ε = 1 ∨ ε = -1) ∧
      graphPolyA Γ v = Polynomial.C ε * Polynomial.X ^ r *
        polyRev (2 * Fintype.card V) (graphPolyA Γ v))
    (i : Fin (Fintype.card (V ⊕ Fin m)))
    (hζ_ex : ∃ ζ : ℂ, IsRootOfUnity ζ ∧
      ((extendGraph Γ v m).adjEigenvalues i : ℂ) = ζ + ζ⁻¹)
    (hne2 : |(extendGraph Γ v m).adjEigenvalues i| ≠ 2) :
    let D := 2 * Fintype.card V
    let A := graphPolyA Γ v
    let M_ord := (2 * D).factorial * primorial (2 * polyL1Norm A)
    liftCircle ((extendGraph Γ v m).adjEigenvalues i) ∈
      (A.map (Int.castRingHom ℂ)).roots.toFinset ∪
        (Polynomial.X ^ M_ord - 1 : ℂ[X]).roots.toFinset := by
  classical
  set D := 2 * Fintype.card V
  set A := graphPolyA Γ v
  set L := polyL1Norm A
  set M_ord := (2 * D).factorial * primorial (2 * L)
  have hAdeg : A.natDegree ≤ D := natDegree_graphPolyA_le Γ v
  have hAlead : A.coeff D ≠ 0 := by rw [graphPolyA_coeff_two_mul_card]; exact one_ne_zero
  have hAne : A ≠ 0 := fun h0 => hAlead (by rw [h0, Polynomial.coeff_zero])
  have hAℂ_ne : A.map (Int.castRingHom ℂ) ≠ 0 := by
    intro h0; apply hAne; ext k
    have := congrArg (fun p : ℂ[X] => p.coeff k) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at this; exact_mod_cast this
  have hL_pos : 1 ≤ L := by
    -- Unfold `L` as `polyL1Norm A`.
    change 1 ≤ polyL1Norm A; rw [polyL1Norm_def]
    have h1 : 1 ≤ (A.coeff D).natAbs := Int.natAbs_pos.mpr hAlead
    exact h1.trans (Finset.single_le_sum (f := fun j => (A.coeff j).natAbs)
      (fun _ _ => Nat.zero_le _) (Polynomial.mem_support_iff.mpr hAlead))
  have hM_ord_pos : 0 < M_ord := Nat.mul_pos (Nat.factorial_pos _) (by
    unfold primorial; exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).right.pos)
  let eigs := (extendGraph Γ v m).adjEigenvalues
  let Fmℂ : ℂ[X] := (extendRecipPoly Γ v m).map (Int.castRingHom ℂ)
  have hFmℂ_ne : Fmℂ ≠ 0 := by
    dsimp only [Fmℂ]; rw [extendRecipPoly_map_complex]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => quadratic_factor_ne_zero _
  obtain ⟨ζ, hζ, hζ_eq⟩ := hζ_ex
  have hle2 : |eigs i| ≤ 2 := by
    have h1 : ‖(eigs i : ℂ)‖ ≤ 2 := by
      rw [hζ_eq]; calc ‖ζ + ζ⁻¹‖ ≤ ‖ζ‖ + ‖ζ⁻¹‖ := norm_add_le _ _
        _ = 1 + 1 := by rw [hζ.norm_eq_one, norm_inv, hζ.norm_eq_one, inv_one]
        _ = 2 := by norm_num
    simpa [Complex.norm_real] using h1
  obtain ⟨_, hsum, h0, h1, hm1⟩ := liftCircle_props (lt_of_le_of_ne hle2 hne2)
  set ρ := liftCircle (eigs i)
  have hρ_rou : IsRootOfUnity ρ := by
    have hprod : (ρ - ζ) * (ρ - ζ⁻¹) = 0 := by
      have h2' : ρ * (ρ + ρ⁻¹) = ρ * (ζ + ζ⁻¹) := congrArg (ρ * ·) (hsum.trans hζ_eq)
      linear_combination h2' - mul_inv_cancel₀ h0 + mul_inv_cancel₀ hζ.ne_zero
    rcases mul_eq_zero.mp hprod with h | h
    · rw [sub_eq_zero.mp h]; exact hζ
    · rw [sub_eq_zero.mp h]; exact hζ.inv
  have hFm0 : Fmℂ.eval ρ = 0 := by
    have hpos : 0 < Fmℂ.rootMultiplicity ρ := by
      rw [rootMultiplicity_extendRecipPoly_eq_card Γ v m h0 h1 hm1]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum.symm⟩⟩
    exact (Polynomial.rootMultiplicity_pos hFmℂ_ne).mp hpos
  have hAeq : ρ ^ (2 * m + 2) * Polynomial.aeval ρ A = Polynomial.aeval ρ (polyRev D A) := by
    have hform := congrArg (Polynomial.aeval ρ) (extendRecipPoly_formula Γ v m)
    have hFm_aeval : Polynomial.aeval ρ (extendRecipPoly Γ v m) = 0 := by
      simpa [Fmℂ, Polynomial.aeval_def, Polynomial.eval_map] using hFm0
    simp only [map_mul, map_sub, map_pow, Polynomial.aeval_X, hFm_aeval, mul_zero] at hform
    exact sub_eq_zero.mp hform.symm
  by_cases hA0 : Polynomial.aeval ρ A = 0
  · refine Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ?_)
    rw [Polynomial.mem_roots hAℂ_ne]
    simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hA0
  · refine Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ?_)
    have hXne : (Polynomial.X ^ M_ord - 1 : ℂ[X]) ≠ 0 := by
      intro h0; have := congrArg (fun p : ℂ[X] => p.eval 0) h0
      simp [zero_pow hM_ord_pos.ne'] at this
    rw [Polynomial.mem_roots hXne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
    rcases mann_cyclotomic_root_order_bound hAdeg hAlead hnotrec hρ_rou hAeq with
      ⟨d, hd1, hd2, hpow⟩ | ⟨d, hd1, hd2, hpow⟩
    · have hdvd : d * primorial (2 * L) ∣ M_ord :=
        Nat.mul_dvd_mul_right (Nat.dvd_factorial hd1 (by omega : d ≤ 2 * D)) _
      obtain ⟨q, hq⟩ := hdvd; rw [hq, pow_mul, hpow, one_pow]
    · have h2dvd : 2 ∣ primorial (2 * L) := Finset.dvd_prod_of_mem id
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩)
      have hdvd : 2 * d ∣ M_ord := by
        rw [mul_comm]; exact Nat.mul_dvd_mul (Nat.dvd_factorial hd1 hd2) h2dvd
      obtain ⟨q, hq⟩ := hdvd; rw [hq, pow_mul, hpow, one_pow]

open Classical in
/-- A bound, independent of `m`, on the number of indices `i` such that `λ_i = ζ + ζ⁻¹` for a
root of unity `ζ`. -/
private lemma gg_badCyc_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ)
    (hnotrec : ¬ ∃ (ε : ℤ) (r : ℕ), (ε = 1 ∨ ε = -1) ∧
      graphPolyA Γ v = Polynomial.C ε * Polynomial.X ^ r *
        polyRev (2 * Fintype.card V) (graphPolyA Γ v))
    (hmult_le_D : ∀ ρ : ℂ, ‖ρ‖ = 1 →
      ((extendRecipPoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity ρ ≤
        2 * Fintype.card V + 1)
    (hcard_pm2 : (Finset.univ.filter (fun i : Fin (Fintype.card (V ⊕ Fin m)) =>
      |(extendGraph Γ v m).adjEigenvalues i| = 2)).card ≤ 2 * Fintype.card V + 1) :
    let D := 2 * Fintype.card V
    let M_ord := (2 * D).factorial * primorial (2 * polyL1Norm (graphPolyA Γ v))
    (Finset.univ.filter (fun i : Fin (Fintype.card (V ⊕ Fin m)) =>
      ∃ ζ : ℂ, IsRootOfUnity ζ ∧ ((extendGraph Γ v m).adjEigenvalues i : ℂ) = ζ + ζ⁻¹)).card ≤
      (D + 1) + (D + M_ord) * (D + 1) := by
  set D := 2 * Fintype.card V
  set A := graphPolyA Γ v
  set M_ord := (2 * D).factorial * primorial (2 * polyL1Norm A)
  let eigs := (extendGraph Γ v m).adjEigenvalues
  let Fmℂ : ℂ[X] := (extendRecipPoly Γ v m).map (Int.castRingHom ℂ)
  let Bad_cyc := Finset.univ.filter (fun i => ∃ ζ : ℂ, IsRootOfUnity ζ ∧ (eigs i : ℂ) = ζ + ζ⁻¹)
  let C_pm2 := Bad_cyc.filter (fun i => |eigs i| = 2)
  let C_in := Bad_cyc.filter (fun i => |eigs i| ≠ 2)
  have hsub : Bad_cyc ⊆ C_pm2 ∪ C_in := by
    intro i hi; simp only [C_pm2, C_in, Finset.mem_union, Finset.mem_filter]
    exact (eq_or_ne |eigs i| 2).imp (fun h => ⟨hi, h⟩) (fun h => ⟨hi, h⟩)
  have hpm2_le : C_pm2.card ≤ D + 1 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans hcard_pm2
  let U_roots : Finset ℂ :=
    (A.map (Int.castRingHom ℂ)).roots.toFinset ∪ (Polynomial.X ^ M_ord - 1 : ℂ[X]).roots.toFinset
  have hU_card : U_roots.card ≤ D + M_ord := by
    have h1 : (A.map (Int.castRingHom ℂ)).roots.toFinset.card ≤ D :=
      (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans
          (Polynomial.natDegree_map_le.trans (natDegree_graphPolyA_le Γ v)))
    have h2 : (Polynomial.X ^ M_ord - 1 : ℂ[X]).roots.toFinset.card ≤ M_ord :=
      (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans ((Polynomial.natDegree_sub_le _ _).trans (by simp)))
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  have hCin_in_U : ∀ i ∈ C_in, liftCircle (eigs i) ∈ U_roots := fun i hi => by
    obtain ⟨hi_cyc, hne2⟩ := Finset.mem_filter.mp hi
    exact gg_badCyc_mem_roots Γ v m hnotrec i (Finset.mem_filter.mp hi_cyc).right hne2
  have hCin_le : C_in.card ≤ U_roots.card * (D + 1) := by
    have hpart : C_in.card =
        ∑ ρ ∈ U_roots, (C_in.filter (fun i => liftCircle (eigs i) = ρ)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hi => ⟨liftCircle (eigs i), hCin_in_U i hi, hi, rfl⟩, fun ⟨_, _, hi, _⟩ => hi⟩
      · intro x _ y _ hxy
        -- Unfold `PairwiseDisjoint` into `Disjoint` on liftCircle fibers.
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro i h1 h2
        exact hxy ((Finset.mem_filter.mp h1).right.symm.trans (Finset.mem_filter.mp h2).right)
    rw [hpart]
    calc ∑ ρ ∈ U_roots, (C_in.filter (fun i => liftCircle (eigs i) = ρ)).card
        ≤ ∑ _ρ ∈ U_roots, (D + 1) := by
          refine Finset.sum_le_sum fun ρ _ => ?_
          by_cases hne : (C_in.filter (fun i => liftCircle (eigs i) = ρ)).Nonempty
          · obtain ⟨i₀, hi₀⟩ := hne
            have hlt2 : |eigs i₀| < 2 := by
              have hci := (Finset.mem_filter.mp hi₀).left
              have hne2 := (Finset.mem_filter.mp hci).right
              obtain ⟨ζ, hζ, hζ_eq⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hci).left).right
              have hle2 : |eigs i₀| ≤ 2 := by
                have h1 : ‖(eigs i₀ : ℂ)‖ ≤ 2 := by
                  rw [hζ_eq]; calc ‖ζ + ζ⁻¹‖ ≤ ‖ζ‖ + ‖ζ⁻¹‖ := norm_add_le _ _
                    _ = 2 := by rw [hζ.norm_eq_one, norm_inv, hζ.norm_eq_one, inv_one]; norm_num
                simpa [Complex.norm_real] using h1
              exact lt_of_le_of_ne hle2 hne2
            have hρ_eq : liftCircle (eigs i₀) = ρ := (Finset.mem_filter.mp hi₀).right
            obtain ⟨hnorm, hsum, h0, h1, hm1⟩ := liftCircle_props hlt2
            rw [hρ_eq] at hnorm hsum h0 h1 hm1
            have hsub_f : C_in.filter (fun i => liftCircle (eigs i) = ρ) ⊆
                Finset.univ.filter (fun i => (eigs i : ℂ) = ρ + ρ⁻¹) := fun j hj => by
              have hj0 : eigs j = eigs i₀ :=
                liftCircle_inj ((Finset.mem_filter.mp hj).right.trans hρ_eq.symm)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hj0, ← hsum]⟩
            calc (C_in.filter (fun i => liftCircle (eigs i) = ρ)).card
                ≤ (Finset.univ.filter (fun i => (eigs i : ℂ) = ρ + ρ⁻¹)).card :=
                  Finset.card_le_card hsub_f
              _ = Fmℂ.rootMultiplicity ρ :=
                  (rootMultiplicity_extendRecipPoly_eq_card Γ v m h0 h1 hm1).symm
              _ ≤ D + 1 := hmult_le_D ρ hnorm
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      _ = U_roots.card * (D + 1) := by simp
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hmul_le : U_roots.card * (D + 1) ≤ (D + M_ord) * (D + 1) := Nat.mul_le_mul_right _ hU_card
  dsimp only [Bad_cyc, eigs, M_ord] at hle hmul_le ⊢; omega

/-- Assume `λ ^ 2` is a cyclotomic integer for every simple eigenvalue `λ`. Suppose `λ_i` is a
simple eigenvalue, not of the form `ζ + ζ⁻¹`, with `normTrace (λ_i ^ 2 - 2) < 9 / 4`. Then, by
`nine_fourths_le_normTrace_or_card_conjFinset_le_of_real` (a weak form of Corollary 9.0.3),
`λ_i ^ 2 - 2` has at most `48` conjugates, and one of them is `λ_j ^ 2 - 2` for an eigenvalue
with `|λ_j| > 2`. -/
private lemma gg_badLow_exists_big {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ)
    (heig_int : ∀ i : Fin (Fintype.card (V ⊕ Fin m)),
      IsIntegral ℤ ((extendGraph Γ v m).adjEigenvalues i : ℂ))
    (heig_conj_mem : ∀ i : Fin (Fintype.card (V ⊕ Fin m)),
      ∀ z ∈ conjFinset ((extendGraph Γ v m).adjEigenvalues i : ℂ),
        ∃ j : Fin (Fintype.card (V ⊕ Fin m)), z = ((extendGraph Γ v m).adjEigenvalues j : ℂ))
    (hall_cyc : ∀ i : Fin (Fintype.card (V ⊕ Fin m)),
      ((extendCharpoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity
        ((extendGraph Γ v m).adjEigenvalues i : ℂ) = 1 →
      IsCyclotomicInt (((extendGraph Γ v m).adjEigenvalues i : ℂ) ^ 2))
    {i : Fin (Fintype.card (V ⊕ Fin m))}
    (hnot_rep : ¬ 2 ≤ ((extendCharpoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity
      ((extendGraph Γ v m).adjEigenvalues i : ℂ))
    (hnot_cyc : ¬ ∃ ζ : ℂ, IsRootOfUnity ζ ∧ ((extendGraph Γ v m).adjEigenvalues i : ℂ) = ζ + ζ⁻¹)
    (hM_lt : normTrace (((extendGraph Γ v m).adjEigenvalues i : ℂ) ^ 2 - 2) < 9 / 4) :
    ∃ j : Fin (Fintype.card (V ⊕ Fin m)),
      2 < |(extendGraph Γ v m).adjEigenvalues j| ∧
      (((extendGraph Γ v m).adjEigenvalues j : ℂ) ^ 2 - 2) ∈
        conjFinset (((extendGraph Γ v m).adjEigenvalues i : ℂ) ^ 2 - 2) ∧
      (conjFinset (((extendGraph Γ v m).adjEigenvalues i : ℂ) ^ 2 - 2)).card ≤ 48 := by
  classical
  let eigs := (extendGraph Γ v m).adjEigenvalues
  let Pmℂ : ℂ[X] := (extendCharpoly Γ v m).map (Int.castRingHom ℂ)
  have hcyc2 : IsCyclotomicInt (2 : ℂ) := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num]; exact IsCyclotomicInt.one.add IsCyclotomicInt.one
  have hmult1 : Pmℂ.rootMultiplicity (eigs i : ℂ) = 1 := by
    have hpos : 1 ≤ Pmℂ.rootMultiplicity (eigs i : ℂ) := by
      rw [rootMultiplicity_extendCharpoly_eq_card]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    dsimp only [Pmℂ, eigs] at hpos ⊢; omega
  have hβ_cyc : IsCyclotomicInt ((eigs i : ℂ) ^ 2 - 2) := (hall_cyc i hmult1).sub hcyc2
  have hβ_real : (((eigs i : ℂ) ^ 2 - 2)).im = 0 := by
    rw [show ((eigs i : ℂ) ^ 2 - 2) = (((eigs i ^ 2 - 2 : ℝ) : ℂ)) by push_cast; rfl]
    exact Complex.ofReal_im _
  rcases nine_fourths_le_normTrace_or_card_conjFinset_le_of_real hβ_cyc hβ_real with
    ⟨ω, hω, hω_eq⟩ | hge94 | ⟨hdeg48, hhouse⟩
  · exact absurd (isRootOfUnity_of_sq_sub_two_eq hω hω_eq) hnot_cyc
  · linarith
  · obtain ⟨w, hw_root, hw_norm⟩ := exists_conjugate_norm_eq_house hβ_cyc.isAlgebraic
    have hw : w ∈ conjFinset ((eigs i : ℂ) ^ 2 - 2) :=
      (mem_conjFinset_iff hβ_cyc.isAlgebraic).mpr hw_root
    have h2w : 2 < ‖w‖ := by linarith
    rw [conjFinset_sq_sub_two_eq_image (heig_int i) hβ_cyc, Finset.mem_image] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    obtain ⟨j, rfl⟩ := heig_conj_mem i z hz
    have hj_big : 2 < |eigs j| := by
      have hnorm_eq : ‖((eigs j : ℂ) ^ 2 - 2)‖ = |eigs j ^ 2 - 2| := by
        rw [show ((eigs j : ℂ) ^ 2 - 2) = (((eigs j ^ 2 - 2 : ℝ) : ℂ)) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm_eq] at h2w
      have hge_neg2 : -2 ≤ eigs j ^ 2 - 2 := by nlinarith
      have hgt2 : 2 < eigs j ^ 2 - 2 := by
        rcases abs_cases (eigs j ^ 2 - 2) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have hsq4 : 4 < |eigs j| ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (eigs j)]
    exact ⟨j, hj_big,
      (conjFinset_sq_sub_two_eq_image (heig_int i) hβ_cyc).symm ▸ Finset.mem_image_of_mem _ hz,
      hdeg48⟩

private lemma gg_conjFinset_eq_of_mem {x y : ℂ} (hx : IsIntegral ℚ x) (hy : IsIntegral ℚ y)
    (hmem : y ∈ conjFinset x) :
    minpoly ℚ y = minpoly ℚ x ∧ conjFinset y = conjFinset x := by
  classical
  rw [mem_conjFinset_iff hx.isAlgebraic, Polynomial.mem_rootSet] at hmem
  have hmin : minpoly ℚ y = minpoly ℚ x :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx) hmem.right (minpoly.monic hx)).symm
  refine ⟨hmin, ?_⟩
  ext z; rw [mem_conjFinset_iff hy.isAlgebraic, mem_conjFinset_iff hx.isAlgebraic, hmin]

open Classical in
/-- Assume `λ ^ 2` is a cyclotomic integer for every simple eigenvalue `λ`. Then at most
`192 * |V|` indices `i` give a simple eigenvalue `λ_i`, not of the form `ζ + ζ⁻¹`, with
`normTrace (λ_i ^ 2 - 2) < 9 / 4`. This takes the place of Lemma 10.1.5. -/
private lemma gg_badLow_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ)
    (heig_int : ∀ i : Fin (Fintype.card (V ⊕ Fin m)),
      IsIntegral ℤ ((extendGraph Γ v m).adjEigenvalues i : ℂ))
    (heig_conj_mem : ∀ i : Fin (Fintype.card (V ⊕ Fin m)),
      ∀ z ∈ conjFinset ((extendGraph Γ v m).adjEigenvalues i : ℂ),
        ∃ j : Fin (Fintype.card (V ⊕ Fin m)), z = ((extendGraph Γ v m).adjEigenvalues j : ℂ))
    (hall_cyc : ∀ i : Fin (Fintype.card (V ⊕ Fin m)),
      ((extendCharpoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity
        ((extendGraph Γ v m).adjEigenvalues i : ℂ) = 1 →
      IsCyclotomicInt (((extendGraph Γ v m).adjEigenvalues i : ℂ) ^ 2)) :
    let eigs := (extendGraph Γ v m).adjEigenvalues
    let Pmℂ := (extendCharpoly Γ v m).map (Int.castRingHom ℂ)
    let Bad_rep := Finset.univ.filter (fun i => 2 ≤ Pmℂ.rootMultiplicity (eigs i : ℂ))
    let Bad_cyc := Finset.univ.filter (fun i => ∃ ζ : ℂ, IsRootOfUnity ζ ∧ (eigs i : ℂ) = ζ + ζ⁻¹)
    (Finset.univ.filter (fun i =>
      i ∉ Bad_rep ∧ i ∉ Bad_cyc ∧ normTrace ((eigs i : ℂ) ^ 2 - 2) < 9 / 4)).card ≤
      192 * Fintype.card V := by
  let eigs := (extendGraph Γ v m).adjEigenvalues
  let Pmℂ := (extendCharpoly Γ v m).map (Int.castRingHom ℂ)
  let Bad_rep := Finset.univ.filter (fun i => 2 ≤ Pmℂ.rootMultiplicity (eigs i : ℂ))
  let Bad_cyc := Finset.univ.filter (fun i => ∃ ζ : ℂ, IsRootOfUnity ζ ∧ (eigs i : ℂ) = ζ + ζ⁻¹)
  let Bad_low := Finset.univ.filter (fun i =>
    i ∉ Bad_rep ∧ i ∉ Bad_cyc ∧ normTrace ((eigs i : ℂ) ^ 2 - 2) < 9 / 4)
  let BigIdx := Finset.univ.filter (fun j => 2 < |eigs j|)
  have hex_big : ∀ i ∈ Bad_low, ∃ j ∈ BigIdx,
      ((eigs j : ℂ) ^ 2 - 2) ∈ conjFinset ((eigs i : ℂ) ^ 2 - 2) ∧
      (conjFinset ((eigs i : ℂ) ^ 2 - 2)).card ≤ 48 := fun i hi => by
    obtain ⟨hnot_rep, hnot_cyc, hM_lt⟩ := (Finset.mem_filter.mp hi).right
    obtain ⟨j, hj_big, hj_mem, hdeg⟩ := gg_badLow_exists_big Γ v m heig_int heig_conj_mem hall_cyc
      (by simpa [Bad_rep] using hnot_rep) (by simpa [Bad_cyc] using hnot_cyc) hM_lt
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_big⟩, hj_mem, hdeg⟩
  let fBig := fun i => if h : i ∈ Bad_low then (hex_big i h).choose else i
  have hcard_part : Bad_low.card =
      ∑ j ∈ BigIdx, (Bad_low.filter (fun i => fBig i = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hi => ⟨fBig i,
        by simp only [fBig, dite_eq_left hi]; exact (hex_big i hi).choose_spec.left, hi, rfl⟩,
        fun ⟨_, _, hi, _⟩ => hi⟩
    · intro j₁ _ j₂ _ hne
      -- Unfold `PairwiseDisjoint` into `Disjoint` on `fBig` fibers.
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro i h1 h2
      exact hne ((Finset.mem_filter.mp h1).right.symm.trans (Finset.mem_filter.mp h2).right)
  have hfib_le96 : ∀ j ∈ BigIdx, (Bad_low.filter (fun i => fBig i = j)).card ≤ 96 := by
    intro j _
    by_cases hne : (Bad_low.filter (fun i => fBig i = j)).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have hi₀_low : i₀ ∈ Bad_low := (Finset.mem_filter.mp hi₀).left
      have hspec₀ := (hex_big i₀ hi₀_low).choose_spec
      have hfj₀ : (hex_big i₀ hi₀_low).choose = j := by
        simpa [fBig, dite_eq_left hi₀_low] using (Finset.mem_filter.mp hi₀).right
      have hβ_int : ∀ r, IsIntegral ℚ ((eigs r : ℂ) ^ 2 - 2) := fun r =>
        ((heig_int r).pow 2 |>.sub (isIntegral_intCast 2)).tower_top
      have hcard_j : (conjFinset ((eigs j : ℂ) ^ 2 - 2)).card ≤ 48 := by
        rw [(gg_conjFinset_eq_of_mem (hβ_int i₀) (hβ_int j) (hfj₀ ▸ hspec₀.right.left)).right]
        exact hspec₀.right.right
      set F := Bad_low.filter (fun i => fBig i = j)
      have hmap_in : ∀ i ∈ F, ((eigs i : ℂ) ^ 2 - 2) ∈ conjFinset ((eigs j : ℂ) ^ 2 - 2) := by
        intro i hi; have hi_low : i ∈ Bad_low := (Finset.mem_filter.mp hi).left
        have hspec := (hex_big i hi_low).choose_spec
        have hfj : (hex_big i hi_low).choose = j := by
          simpa [fBig, dite_eq_left hi_low] using (Finset.mem_filter.mp hi).right
        rw [(gg_conjFinset_eq_of_mem (hβ_int i) (hβ_int j) (hfj ▸ hspec.right.left)).right]
        exact self_mem_conjFinset (hβ_int i).isAlgebraic
      calc F.card
          = ∑ w ∈ conjFinset ((eigs j : ℂ) ^ 2 - 2),
              (F.filter (fun i => (eigs i : ℂ) ^ 2 - 2 = w)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_filter]
              exact ⟨fun hi => ⟨(eigs i : ℂ) ^ 2 - 2, hmap_in i hi, hi, rfl⟩,
                fun ⟨_, _, hi, _⟩ => hi⟩
            · intro w₁ _ w₂ _ hne
              -- Unfold `PairwiseDisjoint` into `Disjoint` on conjugate fibers.
              change Disjoint _ _
              rw [Finset.disjoint_left]; intro i h1 h2
              exact hne ((Finset.mem_filter.mp h1).right.symm.trans (Finset.mem_filter.mp h2).right)
        _ ≤ ∑ _w ∈ conjFinset ((eigs j : ℂ) ^ 2 - 2), 2 := by
            refine Finset.sum_le_sum fun w _ => ?_
            by_cases hne_w : (F.filter (fun i => (eigs i : ℂ) ^ 2 - 2 = w)).Nonempty
            · obtain ⟨a, ha⟩ := hne_w
              have ha_eq : (eigs a : ℂ) ^ 2 - 2 = w := (Finset.mem_filter.mp ha).right
              have hcard2 : (F.filter (fun i => (eigs i : ℂ) ^ 2 - 2 = w)).card ≤
                  ({(eigs a : ℂ), -(eigs a : ℂ)} : Finset ℂ).card := by
                refine Finset.card_le_card_of_injOn (fun i => (eigs i : ℂ)) ?_ ?_
                · intro i hi
                  have hi_eq := (Finset.mem_filter.mp hi).right.trans ha_eq.symm
                  have hsq : (eigs i : ℂ) ^ 2 = (eigs a : ℂ) ^ 2 := by linear_combination hi_eq
                  simpa only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using
                    sq_eq_sq_iff_eq_or_eq_neg.mp hsq
                · intro i₁ hi₁ i₂ hi₂ heq
                  have hi₁_low := (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).left).left
                  have hlt2 : ¬ 2 ≤ Pmℂ.rootMultiplicity (eigs i₁ : ℂ) := by
                    simpa [Bad_rep] using (Finset.mem_filter.mp hi₁_low).right.left
                  rw [rootMultiplicity_extendCharpoly_eq_card] at hlt2
                  have hle1 : (Finset.univ.filter (fun r => eigs r = eigs i₁)).card ≤ 1 := by
                    dsimp only [eigs] at hlt2 ⊢; omega
                  exact Finset.card_le_one.mp hle1 i₁
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) i₂
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      (Complex.ofReal_injective heq).symm⟩)
              exact hcard2.trans Finset.card_le_two
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne_w]; simp
        _ = 2 * (conjFinset ((eigs j : ℂ) ^ 2 - 2)).card := by simp [mul_comm]
        _ ≤ 96 := by omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  calc Bad_low.card = ∑ j ∈ BigIdx, (Bad_low.filter (fun i => fBig i = j)).card := hcard_part
    _ ≤ ∑ _j ∈ BigIdx, 96 := Finset.sum_le_sum hfib_le96
    _ = 96 * BigIdx.card := by simp [mul_comm]
    _ ≤ 96 * (2 * Fintype.card V) := Nat.mul_le_mul_left 96 (card_eigenvalues_abs_gt_two_le Γ v m)
    _ = 192 * Fintype.card V := by ring

/-! ### The remaining eigenvalues and the proof of Theorem 10.0.1 -/

/-- A conjugate of a simple eigenvalue is a simple eigenvalue. -/
private lemma gg_not_mult_ge_two_of_conj {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) (hm1 : 1 ≤ m)
    {i j : Fin (Fintype.card (V ⊕ Fin m))}
    (hi_int : IsIntegral ℤ ((extendGraph Γ v m).adjEigenvalues i : ℂ))
    (hmin_eq : minpoly ℚ ((extendGraph Γ v m).adjEigenvalues j : ℂ) =
      minpoly ℚ ((extendGraph Γ v m).adjEigenvalues i : ℂ))
    (hmult_i : ((extendCharpoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity
      ((extendGraph Γ v m).adjEigenvalues i : ℂ) = 1) :
    ¬ 2 ≤ ((extendCharpoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity
      ((extendGraph Γ v m).adjEigenvalues j : ℂ) := by
  let eigs := (extendGraph Γ v m).adjEigenvalues
  let Pm : ℤ[X] := extendCharpoly Γ v m
  let Pmℂ : ℂ[X] := Pm.map (Int.castRingHom ℂ)
  have hPmℂ_ne : Pmℂ ≠ 0 := ((extendCharpoly_monic Γ v m).map (Int.castRingHom ℂ)).ne_zero
  intro hge2
  have hge2' : 2 ≤ Pmℂ.rootMultiplicity (eigs j : ℂ) := hge2
  have hdvd2 : (minpoly ℚ (eigs i : ℂ)) ^ 2 ∣ Pm.map (Int.castRingHom ℚ) := by
    have hderiv0 : Polynomial.aeval (eigs j : ℂ)
        (Polynomial.derivative (Pm.map (Int.castRingHom ℚ))) = 0 := by
      have hroot_d : (Polynomial.derivative Pmℂ).IsRoot (eigs j : ℂ) := by
        have hle :=
          Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity Pmℂ (eigs j : ℂ)
        have hne_d : Polynomial.derivative Pmℂ ≠ 0 := fun hd0 => by
          have hdeg0 : Pmℂ.natDegree = 0 := Polynomial.derivative_eq_zero.mp hd0
          have hdeg_pos : 0 < Pmℂ.natDegree := by
            rw [show Pmℂ = Pm.map (Int.castRingHom ℂ) from rfl,
              (extendCharpoly_monic Γ v m).natDegree_map, extendCharpoly_natDegree]; omega
          omega
        exact (Polynomial.rootMultiplicity_pos hne_d).mp (by omega)
      have hmap_d : Polynomial.derivative Pmℂ =
          (Polynomial.derivative (Pm.map (Int.castRingHom ℚ))).map (algebraMap ℚ ℂ) := by
        rw [← Polynomial.derivative_map, Polynomial.map_map]; congr 2
      rwa [hmap_d, Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hroot_d
    have hPm0 : Polynomial.aeval (eigs j : ℂ) (Pm.map (Int.castRingHom ℚ)) = 0 := by
      have h0 := (Polynomial.rootMultiplicity_pos hPmℂ_ne).mp
        (by omega : 0 < Pmℂ.rootMultiplicity (eigs j : ℂ))
      have hmap : Pmℂ = (Pm.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
        rw [Polynomial.map_map]; congr 1
      rwa [hmap, Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at h0
    obtain ⟨Q, hQ⟩ : minpoly ℚ (eigs i : ℂ) ∣ Pm.map (Int.castRingHom ℚ) := by
      rw [← hmin_eq]; exact minpoly.dvd ℚ _ hPm0
    have hderivQ : Polynomial.aeval (eigs j : ℂ)
        (Polynomial.derivative (minpoly ℚ (eigs i : ℂ)) * Q +
          minpoly ℚ (eigs i : ℂ) * Polynomial.derivative Q) = 0 := by
      rw [← Polynomial.derivative_mul, ← hQ]; exact hderiv0
    have hmin_j0 : Polynomial.aeval (eigs j : ℂ) (minpoly ℚ (eigs i : ℂ)) = 0 := by
      rw [← hmin_eq]; exact minpoly.aeval ℚ _
    rw [map_add, map_mul, map_mul, hmin_j0, zero_mul, add_zero] at hderivQ
    have hderiv_ne : Polynomial.aeval (eigs j : ℂ)
        (Polynomial.derivative (minpoly ℚ (eigs i : ℂ))) ≠ 0 := by
      have hsep : (minpoly ℚ (eigs i : ℂ)).Separable :=
        (minpoly.irreducible hi_int.tower_top).separable
      intro hd0
      have hdvd_d : minpoly ℚ (eigs i : ℂ) ∣ Polynomial.derivative (minpoly ℚ (eigs i : ℂ)) := by
        conv_lhs => rw [← hmin_eq]
        exact minpoly.dvd ℚ _ hd0
      obtain ⟨u, w, huw⟩ := hsep; obtain ⟨q, hq⟩ := hdvd_d
      exact (minpoly.irreducible hi_int.tower_top).not_isUnit
        (isUnit_iff_exists_inv.mpr ⟨u + w * q, by linear_combination huw - w * hq⟩)
    obtain ⟨R, hR⟩ : minpoly ℚ (eigs i : ℂ) ∣ Q := by
      rw [← hmin_eq]; exact minpoly.dvd ℚ _ ((mul_eq_zero.mp hderivQ).resolve_left hderiv_ne)
    exact ⟨R, by rw [hQ, hR, sq, mul_assoc]⟩
  obtain ⟨R, hR⟩ := hdvd2
  have hPmC_eq : Pmℂ =
      ((minpoly ℚ (eigs i : ℂ)).map (algebraMap ℚ ℂ)) ^ 2 * R.map (algebraMap ℚ ℂ) := by
    have hmap := congrArg (Polynomial.map (algebraMap ℚ ℂ)) hR
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_map] at hmap
    have hc : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := RingHom.ext_int _ _
    rwa [hc] at hmap
  have hminC_ne : (minpoly ℚ (eigs i : ℂ)).map (algebraMap ℚ ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hi_int.tower_top)
  have hmult_ge2 : 2 ≤ Pmℂ.rootMultiplicity (eigs i : ℂ) := by
    rw [hPmC_eq, Polynomial.rootMultiplicity_mul (hPmC_eq ▸ hPmℂ_ne),
      sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hminC_ne hminC_ne)]
    have hpos : 1 ≤ ((minpoly ℚ (eigs i : ℂ)).map (algebraMap ℚ ℂ)).rootMultiplicity
        (eigs i : ℂ) := (Polynomial.rootMultiplicity_pos hminC_ne).mpr
      (by rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]; exact minpoly.aeval ℚ _)
    omega
  dsimp only [Pmℂ, Pm, eigs] at hmult_ge2; omega

open Classical in
/-- The set of indices outside the three exceptional classes is closed under Galois
conjugation of the corresponding eigenvalues. -/
private lemma gg_good_galois_closed {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) (hm1 : 1 ≤ m)
    (heig_int : ∀ i : Fin (Fintype.card (V ⊕ Fin m)),
      IsIntegral ℤ ((extendGraph Γ v m).adjEigenvalues i : ℂ))
    (heig_conj_mem : ∀ i : Fin (Fintype.card (V ⊕ Fin m)),
      ∀ z ∈ conjFinset ((extendGraph Γ v m).adjEigenvalues i : ℂ),
        ∃ j : Fin (Fintype.card (V ⊕ Fin m)), z = ((extendGraph Γ v m).adjEigenvalues j : ℂ))
    (hall_cyc : ∀ i : Fin (Fintype.card (V ⊕ Fin m)),
      ((extendCharpoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity
        ((extendGraph Γ v m).adjEigenvalues i : ℂ) = 1 →
      IsCyclotomicInt (((extendGraph Γ v m).adjEigenvalues i : ℂ) ^ 2)) :
    let eigs := (extendGraph Γ v m).adjEigenvalues
    let Pmℂ := (extendCharpoly Γ v m).map (Int.castRingHom ℂ)
    let Bad_rep := Finset.univ.filter (fun i => 2 ≤ Pmℂ.rootMultiplicity (eigs i : ℂ))
    let Bad_cyc := Finset.univ.filter (fun i => ∃ ζ : ℂ, IsRootOfUnity ζ ∧ (eigs i : ℂ) = ζ + ζ⁻¹)
    let Bad_low := Finset.univ.filter (fun i =>
      i ∉ Bad_rep ∧ i ∉ Bad_cyc ∧ normTrace ((eigs i : ℂ) ^ 2 - 2) < 9 / 4)
    let Good := Finset.univ \ (Bad_rep ∪ (Bad_cyc ∪ Bad_low))
    ∀ i ∈ Good, ∀ j, (eigs j : ℂ) ∈ conjFinset (eigs i : ℂ) → j ∈ Good := by
  intro eigs Pmℂ Bad_rep Bad_cyc Bad_low Good i hi j hj_conj
  let Bad := Bad_rep ∪ (Bad_cyc ∪ Bad_low)
  have hcyc2 : IsCyclotomicInt (2 : ℂ) := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num]; exact IsCyclotomicInt.one.add IsCyclotomicInt.one
  have hi_nBad : i ∉ Bad := (Finset.mem_sdiff.mp hi).right
  have hi_nrep : i ∉ Bad_rep := fun h => hi_nBad (Finset.mem_union_left _ h)
  have hi_ncyc : i ∉ Bad_cyc := fun h =>
    hi_nBad (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hi_nlow : i ∉ Bad_low := fun h =>
    hi_nBad (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have hmult_i : Pmℂ.rootMultiplicity (eigs i : ℂ) = 1 := by
    have hpos : 1 ≤ Pmℂ.rootMultiplicity (eigs i : ℂ) := by
      rw [rootMultiplicity_extendCharpoly_eq_card]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hlt2 : ¬ 2 ≤ Pmℂ.rootMultiplicity (eigs i : ℂ) := by simpa [Bad_rep] using hi_nrep
    omega
  have hmin_eq : minpoly ℚ (eigs j : ℂ) = minpoly ℚ (eigs i : ℂ) :=
    (gg_conjFinset_eq_of_mem (heig_int i).tower_top (heig_int j).tower_top hj_conj).left
  have hj_nrep : j ∉ Bad_rep := fun hj_rep =>
    gg_not_mult_ge_two_of_conj Γ v m hm1 (heig_int i) hmin_eq hmult_i
      (Finset.mem_filter.mp hj_rep).right
  have hj_ncyc : j ∉ Bad_cyc := fun hj_cyc => by
    obtain ⟨ζ, hζ, hζ_eq⟩ := (Finset.mem_filter.mp hj_cyc).right
    have hj_cyc_int : IsCyclotomicInt (eigs j : ℂ) := hζ_eq ▸
      (IsCyclotomicInt.of_isRootOfUnity hζ).add (IsCyclotomicInt.of_isRootOfUnity hζ.inv)
    have hj_house : house (eigs j : ℂ) ≤ 2 := by
      rw [hζ_eq]
      have hle : numRoots (ζ + ζ⁻¹) ≤ 2 := numRoots_le_of_eq_sum (k := 2)
        (fun t => if t = 0 then ζ else ζ⁻¹) (fun t => by fin_cases t <;> [exact hζ; exact hζ.inv])
        (by rw [Fin.sum_univ_two]; rfl)
      exact (house_le_numRoots (hζ_eq ▸ hj_cyc_int)).trans (by exact_mod_cast hle)
    have hi_house : house (eigs i : ℂ) ≤ 2 := by
      have hconj : IsGaloisConjugate (eigs i : ℂ) (eigs j : ℂ) :=
        (isGaloisConjugate_iff_mem_rootSet (heig_int i).tower_top.isAlgebraic).mpr
          ((mem_conjFinset_iff (heig_int i).tower_top.isAlgebraic).mp hj_conj)
      rw [house_eq_of_isGaloisConjugate hconj]; exact hj_house
    have hi_tr : IsTotallyReal (eigs i : ℂ) := isTotallyReal_iff.mpr
      ⟨(heig_int i).tower_top.isAlgebraic, fun z hz => by
        obtain ⟨r, rfl⟩ := heig_conj_mem i z
          ((mem_conjFinset_iff (heig_int i).tower_top.isAlgebraic).mpr hz)
        exact Complex.ofReal_im _⟩
    exact hi_ncyc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      exists_rootOfUnity_add_inv_of_house_le_two (heig_int i) hi_tr hi_house⟩)
  have hj_nlow : j ∉ Bad_low := fun hj_low => by
    have hlt_j : normTrace ((eigs j : ℂ) ^ 2 - 2) < 9 / 4 :=
      (Finset.mem_filter.mp hj_low).right.right.right
    have hβi_cyc : IsCyclotomicInt ((eigs i : ℂ) ^ 2 - 2) := (hall_cyc i hmult_i).sub hcyc2
    have hβj_in : ((eigs j : ℂ) ^ 2 - 2) ∈ conjFinset ((eigs i : ℂ) ^ 2 - 2) :=
      conjFinset_sq_sub_two_eq_image (heig_int i) hβi_cyc ▸ Finset.mem_image_of_mem _ hj_conj
    have hconj_β : IsGaloisConjugate ((eigs i : ℂ) ^ 2 - 2) ((eigs j : ℂ) ^ 2 - 2) :=
      (isGaloisConjugate_iff_mem_rootSet hβi_cyc.isAlgebraic).mpr
        ((mem_conjFinset_iff hβi_cyc.isAlgebraic).mp hβj_in)
    rw [← normTrace_eq_of_isGaloisConjugate hconj_β] at hlt_j
    exact hi_nlow (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_nrep, hi_ncyc, hlt_j⟩)
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
    simp only [Finset.mem_union] at h
    rcases h with h | h | h
    · exact hj_nrep h
    · exact hj_ncyc h
    · exact hj_nlow h⟩

open Classical in
/-- The sum of `(λ_i ^ 2 - 2) ^ 2` over the indices outside the three exceptional classes is at
least `9 / 4` times their number. -/
private lemma gg_good_orbit_sum_ge {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V) (m : ℕ) (hm1 : 1 ≤ m)
    (heig_int : ∀ i : Fin (Fintype.card (V ⊕ Fin m)),
      IsIntegral ℤ ((extendGraph Γ v m).adjEigenvalues i : ℂ))
    (heig_conj_mem : ∀ i : Fin (Fintype.card (V ⊕ Fin m)),
      ∀ z ∈ conjFinset ((extendGraph Γ v m).adjEigenvalues i : ℂ),
        ∃ j : Fin (Fintype.card (V ⊕ Fin m)), z = ((extendGraph Γ v m).adjEigenvalues j : ℂ))
    (hall_cyc : ∀ i : Fin (Fintype.card (V ⊕ Fin m)),
      ((extendCharpoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity
        ((extendGraph Γ v m).adjEigenvalues i : ℂ) = 1 →
      IsCyclotomicInt (((extendGraph Γ v m).adjEigenvalues i : ℂ) ^ 2)) :
    let eigs := (extendGraph Γ v m).adjEigenvalues
    let Pmℂ := (extendCharpoly Γ v m).map (Int.castRingHom ℂ)
    let Bad_rep := Finset.univ.filter (fun i => 2 ≤ Pmℂ.rootMultiplicity (eigs i : ℂ))
    let Bad_cyc := Finset.univ.filter (fun i => ∃ ζ : ℂ, IsRootOfUnity ζ ∧ (eigs i : ℂ) = ζ + ζ⁻¹)
    let Bad_low := Finset.univ.filter (fun i =>
      i ∉ Bad_rep ∧ i ∉ Bad_cyc ∧ normTrace ((eigs i : ℂ) ^ 2 - 2) < 9 / 4)
    let Good := Finset.univ \ (Bad_rep ∪ (Bad_cyc ∪ Bad_low))
    (9 / 4 : ℝ) * (Good.card : ℝ) ≤ ∑ i ∈ Good, (eigs i ^ 2 - 2) ^ 2 := by
  intro eigs Pmℂ Bad_rep Bad_cyc Bad_low Good
  let Bad := Bad_rep ∪ (Bad_cyc ∪ Bad_low)
  have hcyc2 : IsCyclotomicInt (2 : ℂ) := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num]; exact IsCyclotomicInt.one.add IsCyclotomicInt.one
  have hGood_galois := gg_good_galois_closed Γ v m hm1 heig_int heig_conj_mem hall_cyc
  let polys : Finset ℚ[X] := Good.image (fun i => minpoly ℚ (eigs i : ℂ))
  have hpart_G : Good =
      polys.biUnion (fun q => Good.filter (fun i => minpoly ℚ (eigs i : ℂ) = q)) := by
    ext i; simp only [Finset.mem_biUnion, Finset.mem_filter, polys, Finset.mem_image]
    exact ⟨fun hi => ⟨minpoly ℚ (eigs i : ℂ), ⟨i, hi, rfl⟩, hi, rfl⟩, fun ⟨_, _, hi, _⟩ => hi⟩
  have hdisj_G : Set.PairwiseDisjoint (polys : Set ℚ[X])
      (fun q => Good.filter (fun i => minpoly ℚ (eigs i : ℂ) = q)) := by
    intro q₁ _ q₂ _ hne
    -- Unfold `PairwiseDisjoint` into `Disjoint` on minimal-polynomial fibers.
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro i h1 h2
    exact hne ((Finset.mem_filter.mp h1).right.symm.trans (Finset.mem_filter.mp h2).right)
  have hcard_sum : (Good.card : ℝ) =
      ∑ q ∈ polys, ((Good.filter (fun i => minpoly ℚ (eigs i : ℂ) = q)).card : ℝ) := by
    conv_lhs => rw [hpart_G]; rw [Finset.card_biUnion hdisj_G, Nat.cast_sum]
  have hval_sum : ∑ i ∈ Good, (eigs i ^ 2 - 2) ^ 2 =
      ∑ q ∈ polys, ∑ i ∈ Good.filter (fun i => minpoly ℚ (eigs i : ℂ) = q),
        (eigs i ^ 2 - 2) ^ 2 := by
    conv_lhs => rw [hpart_G]; exact Finset.sum_biUnion hdisj_G
  rw [hcard_sum, Finset.mul_sum, hval_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hq
  set Fq := Good.filter (fun i => minpoly ℚ (eigs i : ℂ) = minpoly ℚ (eigs i₀ : ℂ))
  have hi₀_nBad := (Finset.mem_sdiff.mp hi₀).right
  have hi₀_nrep : i₀ ∉ Bad_rep := fun h => hi₀_nBad (Finset.mem_union_left _ h)
  have hi₀_ncyc : i₀ ∉ Bad_cyc := fun h =>
    hi₀_nBad (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hi₀_nlow : i₀ ∉ Bad_low := fun h =>
    hi₀_nBad (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have hM_ge : (9 / 4 : ℝ) ≤ normTrace ((eigs i₀ : ℂ) ^ 2 - 2) := by
    by_contra hlt
    exact hi₀_nlow (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_nrep, hi₀_ncyc, not_le.mp hlt⟩)
  have hmult₀ : Pmℂ.rootMultiplicity (eigs i₀ : ℂ) = 1 := by
    have hpos : 1 ≤ Pmℂ.rootMultiplicity (eigs i₀ : ℂ) := by
      rw [rootMultiplicity_extendCharpoly_eq_card]
      exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hlt2 : ¬ 2 ≤ Pmℂ.rootMultiplicity (eigs i₀ : ℂ) := by simpa [Bad_rep] using hi₀_nrep
    omega
  have hlam_ne0 : (eigs i₀ : ℂ) ≠ 0 := fun h0 => hi₀_ncyc (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Complex.I, isRootOfUnity_iff.mpr ⟨4, by norm_num, by norm_num⟩,
      by rw [h0, Complex.inv_I]; ring⟩)
  have hto : ∀ i ∈ Fq, (eigs i : ℂ) ∈ conjFinset (eigs i₀ : ℂ) := fun i hi => by
    rw [mem_conjFinset_iff (heig_int i₀).tower_top.isAlgebraic, ← (Finset.mem_filter.mp hi).right,
      Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero (heig_int i).tower_top, minpoly.aeval ℚ _⟩
  have hinj : ∀ i₁ ∈ Fq, ∀ i₂ ∈ Fq, (eigs i₁ : ℂ) = (eigs i₂ : ℂ) → i₁ = i₂ :=
    fun i₁ hi₁ i₂ hi₂ heq => by
      have hi₁_nrep : i₁ ∉ Bad_rep := fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi₁).left).right (Finset.mem_union_left _ h)
      have hlt2 : ¬ 2 ≤ Pmℂ.rootMultiplicity (eigs i₁ : ℂ) := by simpa [Bad_rep] using hi₁_nrep
      rw [rootMultiplicity_extendCharpoly_eq_card] at hlt2
      have hle1 : (Finset.univ.filter (fun r => eigs r = eigs i₁)).card ≤ 1 := by
        dsimp only [eigs] at hlt2 ⊢; omega
      exact Finset.card_le_one.mp hle1 i₁
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) i₂
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Complex.ofReal_injective heq).symm⟩)
  have hsurj : ∀ z ∈ conjFinset (eigs i₀ : ℂ), ∃ i, ∃ (_ : i ∈ Fq), (eigs i : ℂ) = z := by
    intro z hz
    obtain ⟨j, rfl⟩ := heig_conj_mem i₀ z hz
    have hmin_j := (gg_conjFinset_eq_of_mem (heig_int i₀).tower_top (heig_int j).tower_top hz).left
    exact ⟨j, Finset.mem_filter.mpr ⟨hGood_galois i₀ hi₀ j hz, hmin_j⟩, rfl⟩
  have hbij_sum : ∑ i ∈ Fq, (eigs i ^ 2 - 2) ^ 2 =
      ∑ z ∈ conjFinset (eigs i₀ : ℂ), ‖z ^ 2 - 2‖ ^ 2 :=
    Finset.sum_bij (fun i _ => (eigs i : ℂ)) hto hinj hsurj fun i _ => by
      rw [show ((eigs i : ℂ) ^ 2 - 2) = (((eigs i ^ 2 - 2 : ℝ) : ℂ)) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hbij_card : Fq.card = (conjFinset (eigs i₀ : ℂ)).card :=
    Finset.card_bij (fun i _ => (eigs i : ℂ)) hto hinj hsurj
  rw [hbij_sum, sum_sq_sub_two_over_conjFinset_eq (heig_int i₀) hlam_ne0
    ((hall_cyc i₀ hmult₀).sub hcyc2), ← hbij_card]
  have hc_nn : (0 : ℝ) ≤ (Fq.card : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **Theorem 10.0.1.** For any finite connected simple graph `Γ` with a vertex `v`, there exists
`N` such that for all `m ≥ N`, either:
1. `extendGraph Γ v m` is a Dynkin diagram `A_n` or `D_n` and every eigenvalue of
   `extendGraph Γ v m` has the form `ζ + ζ⁻¹` for a root of unity `ζ`, or
2. `extendGraph Γ v m` has an eigenvalue `λ` of multiplicity `1` such that `ℚ(λ ^ 2)/ℚ` is not an
   abelian Galois extension.

In alternative 2 the statement also records that `λ ^ 2` is not a cyclotomic integer, which is
how the non-abelian conclusion is obtained. The paper calls `N` effective; here only its
existence is asserted. -/
theorem isDynkinAD_or_exists_simple_eigenvalue_sq_not_abelian {V : Type*} [Fintype V]
    [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (hΓ : Γ.Connected) (v : V) :
    ∃ N : ℕ, ∀ m ≥ N,
      (IsDynkinAD (extendGraph Γ v m) ∧
        ∀ i : Fin (Fintype.card (V ⊕ Fin m)),
          ∃ ζ : ℂ, IsRootOfUnity ζ ∧
            ((extendGraph Γ v m).adjEigenvalues i : ℂ) = ζ + ζ⁻¹) ∨
      (∃ i : Fin (Fintype.card (V ⊕ Fin m)),
        ((extendCharpoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity
          ((extendGraph Γ v m).adjEigenvalues i : ℂ) = 1 ∧
        ¬ IsCyclotomicInt (((extendGraph Γ v m).adjEigenvalues i : ℂ) ^ 2) ∧
        ¬ IsAbelianGalois ℚ
          (IntermediateField.adjoin ℚ
            ({(((extendGraph Γ v m).adjEigenvalues i : ℂ) ^ 2)} : Set ℂ))) := by
  classical
  by_cases hall : ∀ m : ℕ, (extendGraph Γ v m).adjSpectralRadius ≤ 2
  · refine ⟨0, fun m _ => Or.inl ⟨?_, ?_⟩⟩
    · exact isDynkinAD_of_forall_adjSpectralRadius_le_two hΓ v hall m
    · exact eigenvalues_eq_rootOfUnity_add_inv_of_adjSpectralRadius_le_two Γ v m (hall m)
  push Not at hall
  have hnotrec := not_reciprocal_graphPolyA_of_exists_two_lt hΓ v hall
  set D : ℕ := 2 * Fintype.card V
  set A : ℤ[X] := graphPolyA Γ v
  have hAdeg : A.natDegree ≤ D := natDegree_graphPolyA_le Γ v
  have hAlead : A.coeff D ≠ 0 := by rw [graphPolyA_coeff_two_mul_card]; exact one_ne_zero
  have hAne : A ≠ 0 := fun h0 => hAlead (by rw [h0, Polynomial.coeff_zero])
  set B : ℚ[X] := EuclideanDomain.gcd (A.map (Int.castRingHom ℚ))
    ((polyRev D A).map (Int.castRingHom ℚ))
  have hBdeg : B.natDegree ≤ D := by
    have hAℚ_ne : A.map (Int.castRingHom ℚ) ≠ 0 := fun h0 => by
      apply hAne; ext k
      have := congrArg (fun p : ℚ[X] => p.coeff k) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at this; exact_mod_cast this
    exact (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) hAℚ_ne).trans
      (Polynomial.natDegree_map_le.trans hAdeg)
  obtain ⟨N_rep, hN_rep⟩ := rootMultiplicity_extendRecipPoly_le_of_ge Γ v
  set M_ord : ℕ := (2 * D).factorial * primorial (2 * polyL1Norm A)
  set C_rep : ℕ := 2 * Fintype.card V + (D + 1) + 2 * D
  set C_cyc : ℕ := (D + 1) + (D + M_ord) * (D + 1)
  set C_low : ℕ := 192 * Fintype.card V
  set C_bad : ℕ := C_rep + C_cyc + C_low
  set N_bound : ℕ := max 1 (max N_rep (4 * (graphK Γ v).natAbs + 9 * C_bad + 1))
  refine ⟨N_bound, fun m hm => Or.inr ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hm_rep : N_rep ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm_big : 4 * (graphK Γ v).natAbs + 9 * C_bad + 1 ≤ m :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  let eigs := (extendGraph Γ v m).adjEigenvalues
  let Pmℂ : ℂ[X] := (extendCharpoly Γ v m).map (Int.castRingHom ℂ)
  let Bℂ : ℂ[X] := B.map (algebraMap ℚ ℂ)
  have hBℂ_deg : Bℂ.natDegree ≤ D := Polynomial.natDegree_map_le.trans hBdeg
  have hmult_le : ∀ ρ : ℂ, ‖ρ‖ = 1 →
      ((extendRecipPoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity ρ ≤
        Bℂ.rootMultiplicity ρ + 1 := hN_rep m hm_rep
  have hmult_le_D : ∀ ρ : ℂ, ‖ρ‖ = 1 →
      ((extendRecipPoly Γ v m).map (Int.castRingHom ℂ)).rootMultiplicity ρ ≤ D + 1 := fun ρ hρ =>
    (hmult_le ρ hρ).trans (Nat.add_le_add_right
      (((Polynomial.count_roots Bℂ).symm.trans_le (Multiset.count_le_card _ _)).trans
        ((Polynomial.card_roots' Bℂ).trans hBℂ_deg)) 1)
  by_contra hno_wit; push Not at hno_wit
  obtain ⟨heig_int, heig_conj_mem⟩ := gg_eig_int_and_conj_mem Γ v m
  have hall_cyc : ∀ i, Pmℂ.rootMultiplicity (eigs i : ℂ) = 1 →
      IsCyclotomicInt ((eigs i : ℂ) ^ 2) := fun i h1 => by
    by_contra hnc
    exact not_isAbelianGalois_of_not_isCyclotomicInt ((heig_int i).pow 2) hnc (hno_wit i h1 hnc)
  let Bad_rep := Finset.univ.filter (fun i => 2 ≤ Pmℂ.rootMultiplicity (eigs i : ℂ))
  let Bad_cyc := Finset.univ.filter (fun i => ∃ ζ : ℂ, IsRootOfUnity ζ ∧ (eigs i : ℂ) = ζ + ζ⁻¹)
  let Bad_low := Finset.univ.filter (fun i =>
    i ∉ Bad_rep ∧ i ∉ Bad_cyc ∧ normTrace ((eigs i : ℂ) ^ 2 - 2) < 9 / 4)
  let Bad := Bad_rep ∪ (Bad_cyc ∪ Bad_low)
  let Good := Finset.univ \ Bad
  have hcard_pm2 := gg_card_pm2_le Γ v m D hmult_le_D
  have hBad_rep_le : Bad_rep.card ≤ C_rep := gg_badRep_card_le Γ v m D Bℂ hBℂ_deg hmult_le hcard_pm2
  have hBad_cyc_le : Bad_cyc.card ≤ C_cyc := gg_badCyc_card_le Γ v m hnotrec hmult_le_D hcard_pm2
  have hBad_low_le : Bad_low.card ≤ C_low :=
    gg_badLow_card_le Γ v m heig_int heig_conj_mem hall_cyc
  have hBad_card : Bad.card ≤ C_bad := by
    have h1 : Bad.card ≤ Bad_rep.card + (Bad_cyc ∪ Bad_low).card :=
      Finset.card_union_le Bad_rep (Bad_cyc ∪ Bad_low)
    have h2 : (Bad_cyc ∪ Bad_low).card ≤ Bad_cyc.card + Bad_low.card :=
      Finset.card_union_le Bad_cyc Bad_low
    omega
  have hGood_sum_ge : (9 / 4 : ℝ) * (Good.card : ℝ) ≤ ∑ i ∈ Good, (eigs i ^ 2 - 2) ^ 2 :=
    gg_good_orbit_sum_ge Γ v m hm1 heig_int heig_conj_mem hall_cyc
  have htrace := sum_extendGraph_eigenvalues_sq_sub_two_sq Γ v hm1
  have hsum_le : ∑ i ∈ Good, (eigs i ^ 2 - 2) ^ 2 ≤ ∑ i, (eigs i ^ 2 - 2) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg _)
  have hGood_card : Good.card + Bad.card = Fintype.card V + m := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset _) Bad
    simpa [Good] using h1
  have hK_le : (graphK Γ v : ℝ) ≤ ((graphK Γ v).natAbs : ℝ) := by
    have hR : ((graphK Γ v : ℤ) : ℝ) ≤ (((graphK Γ v).natAbs : ℤ) : ℝ) :=
      Int.cast_le.mpr Int.le_natAbs
    simpa using hR
  have hGood_R : (Good.card : ℝ) = (Fintype.card V : ℝ) + (m : ℝ) - (Bad.card : ℝ) := by
    have h1 : (Good.card : ℝ) + (Bad.card : ℝ) = (Fintype.card V : ℝ) + (m : ℝ) := by
      exact_mod_cast hGood_card
    linarith
  have hBad_R : (Bad.card : ℝ) ≤ (C_bad : ℝ) := by exact_mod_cast hBad_card
  have hbig_R : 4 * ((graphK Γ v).natAbs : ℝ) + 9 * (C_bad : ℝ) + 1 ≤ (m : ℝ) := by
    exact_mod_cast hm_big
  have hV_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  push_cast at htrace
  have htrace' : ∑ i, (eigs i ^ 2 - 2) ^ 2 =
      2 * ((Fintype.card V : ℝ) + (m : ℝ)) + (graphK Γ v : ℝ) := htrace
  linarith

end Papers.arxiv_1004_0665
