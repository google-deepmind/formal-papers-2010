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

public import Papers.arxiv_1004_0665.GraphTraceMann

/-!
# Section 10: Galois Groups of Graphs (Lemma 10.1.5 and Theorem 10.0.1)

This module completes the proof of Theorem 10.0.1 (`theorem_galois`) of
Calegari–Morrison–Snyder (arXiv:1004.0665v2): for any finite connected simple graph `Γ` with
base vertex `v`, there exists an effective `N` such that for every `m ≥ N`, either
`extendGraph Γ v m` is a Dynkin diagram `A_n` or `D_n` (with all eigenvalues of the form
`ζ + ζ⁻¹` for roots of unity `ζ`), or `extendGraph Γ v m` has a simple eigenvalue `λ` such
that `λ^2` is not a cyclotomic integer and `ℚ(λ^2)/ℚ` is not an abelian Galois extension.
-/

public section

open scoped BigOperators ComplexConjugate Matrix Polynomial Real
open Complex Matrix Polynomial SimpleGraph

namespace Papers.arxiv_1004_0665

/-! ### 8. Eigenvalue Multiplicities, Bad-Set Bounds, Orbit Averaging, and Theorem 10.0.1 -/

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
        rw [sub_mul, mul_sub, mul_sub, ← sq, ← Polynomial.C_mul, ← sq, hs2, map_one,
          show ((2 * s : ℝ) : ℂ) = (s : ℂ) + (s : ℂ) by push_cast; ring, Polynomial.C_add]
        ring
      rw [hfac, Polynomial.rootMultiplicity_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.rootMultiplicity_X_sub_C_self]
    · rw [ite_eq_right h, mul_zero]; exact Nat.zero_le _
  · exact fun i _ => quadratic_factor_ne_zero _

/-- Upper-semicircle lift `x ↦ x/2 + i√(1 - (x/2)^2)` for `|x| < 2`. -/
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
    have := graphPolyA_coeff_top Γ v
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
    have hQz : Polynomial.aeval z Q = 0 := by rw [hR, map_mul, hz.2, zero_mul]
    simpa [Q, Polynomial.aeval_comp, map_ofNat] using hQz

private lemma sum_sq_sub_two_over_conjFinset_eq {lam : ℂ} (hlam_int : IsIntegral ℤ lam)
    (hlam_ne0 : lam ≠ 0)
    (hβ_cyc : IsCyclotomicInt (lam ^ 2 - 2)) :
    ∑ z ∈ conjFinset lam, ‖z ^ 2 - 2‖ ^ 2 =
      ((conjFinset lam).card : ℝ) * normTrace (lam ^ 2 - 2) := by
  classical
  have hlam_alg : IsAlgebraic ℚ lam := hlam_int.tower_top.isAlgebraic
  have hβ_alg : IsAlgebraic ℚ (lam ^ 2 - 2) := hβ_cyc.isAlgebraic
  have him : conjFinset (lam ^ 2 - 2) = (conjFinset lam).image (fun z => z ^ 2 - 2) :=
    conjFinset_sq_sub_two_eq_image hlam_int hβ_cyc
  have h0_notMem : (0 : ℂ) ∉ conjFinset lam := by
    intro h0
    rw [mem_conjFinset_iff hlam_alg, Polynomial.mem_rootSet] at h0
    have hdvd : Polynomial.X ∣ minpoly ℚ lam := by
      rw [Polynomial.X_dvd_iff]
      simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using h0.2
    have hmin_eq : minpoly ℚ lam = Polynomial.X := by
      have hirr := minpoly.irreducible (hlam_int.tower_top : IsIntegral ℚ lam)
      have hX_irr : Irreducible (Polynomial.X : ℚ[X]) := Polynomial.irreducible_X
      obtain ⟨u, hu⟩ := hdvd
      have hu_unit : IsUnit u := (hirr.isUnit_or_isUnit hu).resolve_left hX_irr.not_isUnit
      have hdeg : (minpoly ℚ lam).natDegree = 1 := by
        rw [hu, Polynomial.natDegree_mul Polynomial.X_ne_zero hu_unit.ne_zero,
          Polynomial.natDegree_X, Polynomial.natDegree_eq_zero_of_isUnit hu_unit]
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
  -- Every fiber `{z ∈ conjFinset lam | z^2 - 2 = w}` has size `k` (`2` if `-lam` is conjugate)
  have hneg_equiv : ∀ z ∈ conjFinset lam, (-z ∈ conjFinset lam ↔ -lam ∈ conjFinset lam) := by
    intro z hz
    have hcomp_iff : ∀ a ∈ conjFinset lam,
        -a ∈ conjFinset lam ↔ (minpoly ℚ lam).comp (-Polynomial.X) = minpoly ℚ lam := by
      intro a ha
      rw [mem_conjFinset_iff hlam_alg, Polynomial.mem_rootSet] at ha ⊢
      constructor
      · intro hna
        have hmin_a : minpoly ℚ a = minpoly ℚ lam :=
          (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hlam_int.tower_top) ha.2
            (minpoly.monic hlam_int.tower_top)).symm
        let P := (minpoly ℚ lam).comp (-Polynomial.X)
        have hPa : Polynomial.aeval a P = 0 := by
          simp [P, Polynomial.aeval_comp, hna.2]
        have hdvd : minpoly ℚ lam ∣ P := by rw [← hmin_a]; exact minpoly.dvd ℚ a hPa
        have hdegP : P.natDegree = (minpoly ℚ lam).natDegree := by
          simp [P, Polynomial.natDegree_comp]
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
        -- If `P = (-1)^d * minpoly` with `d` odd, then `0` is a root of `minpoly`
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
          rw [hcomp]; exact ha.2
        simpa [Polynomial.aeval_comp] using h1
    rw [hcomp_iff z hz, hcomp_iff lam (self_mem_conjFinset hlam_alg)]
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
    · have hk : k = 2 := ite_eq_left hneg
      rw [hk]
      have hnz₀ : -z₀ ∈ conjFinset lam := (hneg_equiv z₀ hz₀).mpr hneg
      have hset : (conjFinset lam).filter (fun z => z ^ 2 - 2 = z₀ ^ 2 - 2) = {z₀, -z₀} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨_, heq⟩
          have hsq : z ^ 2 = z₀ ^ 2 := by linear_combination heq
          exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
        · rintro (rfl | rfl)
          · exact ⟨hz₀, rfl⟩
          · exact ⟨hnz₀, by ring⟩
      rw [hset, Finset.card_pair hz₀_ne_neg]
    · have hk : k = 1 := ite_eq_right hneg
      rw [hk]
      have hnz₀ : -z₀ ∉ conjFinset lam := mt (hneg_equiv z₀ hz₀).mp hneg
      have hset : (conjFinset lam).filter (fun z => z ^ 2 - 2 = z₀ ^ 2 - 2) = {z₀} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro ⟨hz, heq⟩
          have hsq : z ^ 2 = z₀ ^ 2 := by linear_combination heq
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
          · rfl
          · exact absurd hz hnz₀
        · rintro rfl; exact ⟨hz₀, rfl⟩
      rw [hset, Finset.card_singleton]
  have hpart : conjFinset lam = (conjFinset (lam ^ 2 - 2)).biUnion
      (fun w => (conjFinset lam).filter (fun z => z ^ 2 - 2 = w)) := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hz
      exact ⟨z ^ 2 - 2, him ▸ Finset.mem_image_of_mem _ hz, hz, rfl⟩
    · rintro ⟨_, _, hz, _⟩; exact hz
  have hdisj : Set.PairwiseDisjoint (conjFinset (lam ^ 2 - 2) : Set ℂ)
      (fun w => (conjFinset lam).filter (fun z => z ^ 2 - 2 = w)) := by
    intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro z h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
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
      Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
    rw [hconst, Finset.sum_const, hfiber_card w hw, nsmul_eq_mul]
  have hβ_card_pos : (0 : ℝ) < ((conjFinset (lam ^ 2 - 2)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨lam ^ 2 - 2, self_mem_conjFinset hβ_alg⟩
  rw [hsum_rel, hcard_rel, Nat.cast_mul, normTrace_of_isAlgebraic hβ_alg, mul_assoc,
    mul_div_cancel₀ _ hβ_card_pos.ne']

/-- **Theorem 10.0.1 (`theorem_galois`)** (Calegari–Morrison–Snyder, Section 10):
For any finite connected simple graph `Γ` with fixed vertex `v`, there exists `N : ℕ` such that
for all `m ≥ N`, either:
1. `extendGraph Γ v m` is isomorphic to a Dynkin diagram `A_n` or `D_n` and every eigenvalue of
   `extendGraph Γ v m` has the form `ζ + ζ⁻¹` for a root of unity `ζ`, or
2. `extendGraph Γ v m` has an eigenvalue `λ` of multiplicity `1` such that `λ^2` is not a
   cyclotomic integer and `ℚ(λ^2)/ℚ` is not an abelian Galois extension. -/
theorem theorem_galois {V : Type*} [Fintype V] [DecidableEq V]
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
  -- Dichotomy: either ρ(extendGraph Γ v m) ≤ 2 for all m, or ∃ m₀ with ρ > 2!
  by_cases hall : ∀ m : ℕ, (extendGraph Γ v m).adjSpectralRadius ≤ 2
  · refine ⟨0, fun m _ => Or.inl ⟨?_, ?_⟩⟩
    · exact isDynkinAD_of_forall_adjSpectralRadius_le_two hΓ v hall m
    · exact eigenvalues_eq_rootOfUnity_add_inv_of_adjSpectralRadius_le_two Γ v m (hall m)
  push Not at hall
  -- Non-Dynkin branch: `graphPolyA Γ v` is not reciprocal/anti-reciprocal!
  have hnotrec := not_reciprocal_graphPolyA_of_exists_two_lt hΓ v hall
  set D : ℕ := 2 * Fintype.card V
  set A : ℤ[X] := graphPolyA Γ v
  have hAdeg : A.natDegree ≤ D := natDegree_graphPolyA_le Γ v
  have hAlead : A.coeff D ≠ 0 := by rw [graphPolyA_coeff_top]; exact one_ne_zero
  have hAne : A ≠ 0 := fun h0 => hAlead (by rw [h0, Polynomial.coeff_zero])
  set B : ℚ[X] := EuclideanDomain.gcd (A.map (Int.castRingHom ℚ))
    ((polyRev D A).map (Int.castRingHom ℚ))
  have hBne : B ≠ 0 := by
    intro h0
    have hdvd : A.map (Int.castRingHom ℚ) = 0 :=
      zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left _ _)
    apply hAne; ext k
    have := congrArg (fun p : ℚ[X] => p.coeff k) hdvd
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at this
    exact_mod_cast this
  have hBdeg : B.natDegree ≤ D := by
    have hdvd := EuclideanDomain.gcd_dvd_left (A.map (Int.castRingHom ℚ))
      ((polyRev D A).map (Int.castRingHom ℚ))
    have hAℚ_ne : A.map (Int.castRingHom ℚ) ≠ 0 := by
      intro h0; apply hAne; ext k
      have := congrArg (fun p : ℚ[X] => p.coeff k) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at this; exact_mod_cast this
    have h1 := Polynomial.natDegree_le_of_dvd hdvd hAℚ_ne
    exact h1.trans (Polynomial.natDegree_map_le.trans hAdeg)
  obtain ⟨N_rep, hN_rep⟩ := rootMultiplicity_extendRecipPoly_le_of_ge Γ v
  set L : ℕ := polyL1Norm A
  have hL_pos : 1 ≤ L := by
    change 1 ≤ polyL1Norm A; rw [polyL1Norm_def]
    have hmem : D ∈ A.support := Polynomial.mem_support_iff.mpr hAlead
    have h1 : 1 ≤ (A.coeff D).natAbs := Int.natAbs_pos.mpr hAlead
    exact h1.trans (Finset.single_le_sum (f := fun j => (A.coeff j).natAbs)
      (fun _ _ => Nat.zero_le _) hmem)
  set M_ord : ℕ := (2 * D).factorial * primorial (2 * L)
  have hM_ord_pos : 0 < M_ord := by
    refine Nat.mul_pos (Nat.factorial_pos _) ?_
    unfold primorial
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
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
  let G := extendGraph Γ v m
  let n := Fintype.card (V ⊕ Fin m)
  let eigs : Fin n → ℝ := G.adjEigenvalues
  let Pm : ℤ[X] := extendCharpoly Γ v m
  let Pmℂ : ℂ[X] := Pm.map (Int.castRingHom ℂ)
  let Fmℂ : ℂ[X] := (extendRecipPoly Γ v m).map (Int.castRingHom ℂ)
  let Bℂ : ℂ[X] := B.map (algebraMap ℚ ℂ)
  have hBℂ_ne : Bℂ ≠ 0 := Polynomial.map_ne_zero hBne
  have hBℂ_deg : Bℂ.natDegree ≤ D := Polynomial.natDegree_map_le.trans hBdeg
  have hPmℂ_ne : Pmℂ ≠ 0 := ((extendCharpoly_monic Γ v m).map (Int.castRingHom ℂ)).ne_zero
  have hFmℂ_ne : Fmℂ ≠ 0 := by
    change (extendRecipPoly Γ v m).map (Int.castRingHom ℂ) ≠ 0
    rw [extendRecipPoly_map_complex]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => quadratic_factor_ne_zero _
  have hmult_le : ∀ ρ : ℂ, ‖ρ‖ = 1 → Fmℂ.rootMultiplicity ρ ≤ Bℂ.rootMultiplicity ρ + 1 :=
    hN_rep m hm_rep
  have hmult_le_D : ∀ ρ : ℂ, ‖ρ‖ = 1 → Fmℂ.rootMultiplicity ρ ≤ D + 1 := fun ρ hρ =>
    (hmult_le ρ hρ).trans (Nat.add_le_add_right
      (calc Bℂ.rootMultiplicity ρ = Bℂ.roots.count ρ := (Polynomial.count_roots Bℂ).symm
        _ ≤ Bℂ.roots.card := Multiset.count_le_card _ _
        _ ≤ Bℂ.natDegree := Polynomial.card_roots' Bℂ
        _ ≤ D := hBℂ_deg) 1)
  have hcyc2 : IsCyclotomicInt (2 : ℂ) := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num]
    exact IsCyclotomicInt.one.add IsCyclotomicInt.one
  -- Suppose for contradiction every simple eigenvalue `λ` has `IsCyclotomicInt (λ^2)`
  by_contra hno_wit
  push Not at hno_wit
  have hall_cyc : ∀ i : Fin n, Pmℂ.rootMultiplicity (eigs i : ℂ) = 1 →
      IsCyclotomicInt ((eigs i : ℂ) ^ 2) := by
    intro i h1
    by_contra hnc
    have hint : IsIntegral ℤ ((eigs i : ℂ) ^ 2) := by
      have hlam_int : IsIntegral ℤ (eigs i : ℂ) := by
        refine ⟨Pm, extendCharpoly_monic Γ v m, ?_⟩
        rw [Polynomial.eval₂_eq_eval_map, show algebraMap ℤ ℂ = Int.castRingHom ℂ from rfl]
        exact (Polynomial.rootMultiplicity_pos hPmℂ_ne).mp (by omega)
      exact hlam_int.pow 2
    exact not_isAbelianGalois_of_not_isCyclotomicInt hint hnc (hno_wit i h1 hnc)
  -- Every eigenvalue is an algebraic integer with all conjugates real and in `eigs`
  have heig_int : ∀ i : Fin n, IsIntegral ℤ (eigs i : ℂ) := fun i => by
    refine ⟨Pm, extendCharpoly_monic Γ v m, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, show algebraMap ℤ ℂ = Int.castRingHom ℂ from rfl]
    have hpos : 0 < Pmℂ.rootMultiplicity (eigs i : ℂ) := by
      rw [rootMultiplicity_extendCharpoly_eq_card]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    exact (Polynomial.rootMultiplicity_pos hPmℂ_ne).mp hpos
  have heig_conj_mem : ∀ i : Fin n, ∀ z ∈ conjFinset (eigs i : ℂ),
      ∃ j : Fin n, z = (eigs j : ℂ) := by
    intro i z hz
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
        rw [hQ, map_mul, hz.2, zero_mul]
      have h2 : Polynomial.aeval z Pm = 0 := by
        rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.aeval_map_algebraMap] at h1
        exact h1
      simpa [Pmℂ, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h2
    dsimp only [Pmℂ, Pm] at hPm_z
    rw [charpoly_map_complex_eq_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hPm_z
    obtain ⟨j, _, hj⟩ := hPm_z
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
    exact ⟨j, hj⟩
  -- Define the three bad subsets of `Fin n`
  let Bad_rep : Finset (Fin n) :=
    Finset.univ.filter (fun i => 2 ≤ Pmℂ.rootMultiplicity (eigs i : ℂ))
  let Bad_cyc : Finset (Fin n) := Finset.univ.filter
    (fun i => ∃ ζ : ℂ, IsRootOfUnity ζ ∧ (eigs i : ℂ) = ζ + ζ⁻¹)
  let Bad_low : Finset (Fin n) := Finset.univ.filter
    (fun i => i ∉ Bad_rep ∧ i ∉ Bad_cyc ∧ normTrace ((eigs i : ℂ) ^ 2 - 2) < 9 / 4)
  -- Bound 1: `Bad_rep.card ≤ C_rep`
  have hcard_pm2 : (Finset.univ.filter (fun i : Fin n => |eigs i| = 2)).card ≤ D + 1 := by
    let S2 := Finset.univ.filter (fun i : Fin n => eigs i = 2)
    let Sm2 := Finset.univ.filter (fun i : Fin n => eigs i = -2)
    have hsub : Finset.univ.filter (fun i : Fin n => |eigs i| = 2) ⊆ S2 ∪ Sm2 := by
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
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
    omega
  have hBad_rep_le : Bad_rep.card ≤ C_rep := by
    let R_gt := Bad_rep.filter (fun i => 2 < |eigs i|)
    let R_eq := Bad_rep.filter (fun i => |eigs i| = 2)
    let R_lt := Bad_rep.filter (fun i => |eigs i| < 2)
    have hsub : Bad_rep ⊆ R_gt ∪ (R_eq ∪ R_lt) := by
      intro i hi
      simp only [R_gt, R_eq, R_lt, Finset.mem_union, Finset.mem_filter]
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
        · intro x _ y _ hxy; change Disjoint _ _; rw [Finset.disjoint_left]
          intro i h1 h2
          exact hxy ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hterm : ∀ x ∈ vals,
          (R_lt.filter (fun i => eigs i = x)).card ≤ 2 * Bℂ.rootMultiplicity (liftCircle x) := by
        intro x hx
        obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hx
        have hlt2 : |eigs i₀| < 2 := (Finset.mem_filter.mp hi₀).2
        have hge2 : 2 ≤ Pmℂ.rootMultiplicity (eigs i₀ : ℂ) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hi₀).1).2
        obtain ⟨hnorm, hsum, h0, h1, hm1⟩ := liftCircle_props hlt2
        have hF_eq : Fmℂ.rootMultiplicity (liftCircle (eigs i₀)) =
            Pmℂ.rootMultiplicity (eigs i₀ : ℂ) := by
          rw [rootMultiplicity_extendRecipPoly_eq_card Γ v m h0 h1 hm1,
            rootMultiplicity_extendCharpoly_eq_card]
          congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsum,
            Complex.ofReal_inj]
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
          _ = ∑ ρ ∈ vals.image liftCircle, Bℂ.roots.count ρ := by
              refine Finset.sum_congr rfl fun ρ _ => (Polynomial.count_roots Bℂ).symm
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
                    ext x
                    simp only [Multiset.count_filter, Multiset.count_add, Finset.mem_insert]
                    by_cases hxa : x = a
                    · subst hxa; simp [ha]
                    · by_cases hxs : x ∈ s <;> simp [hxa, hxs]
                  rw [hsplit, Multiset.card_add, Multiset.count_eq_card_filter_eq]
                  simp only [eq_comm]
              rw [h1]
              exact Multiset.card_le_card (Multiset.filter_le _ _)
          _ ≤ Bℂ.natDegree := Polynomial.card_roots' Bℂ
      calc R_lt.card = ∑ x ∈ vals, (R_lt.filter (fun i => eigs i = x)).card := hpart
        _ ≤ ∑ x ∈ vals, 2 * Bℂ.rootMultiplicity (liftCircle x) := Finset.sum_le_sum hterm
        _ = 2 * ∑ x ∈ vals, Bℂ.rootMultiplicity (liftCircle x) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * Bℂ.natDegree := Nat.mul_le_mul_left 2 hsum_B
        _ ≤ 2 * D := Nat.mul_le_mul_left 2 hBℂ_deg
    have hle := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    omega
  -- Bound 2: `Bad_cyc.card ≤ C_cyc` (from `mann_cyclotomic_root_order_bound`!)
  have hBad_cyc_le : Bad_cyc.card ≤ C_cyc := by
    let C_pm2 := Bad_cyc.filter (fun i => |eigs i| = 2)
    let C_in := Bad_cyc.filter (fun i => |eigs i| ≠ 2)
    have hsub : Bad_cyc ⊆ C_pm2 ∪ C_in := by
      intro i hi; simp only [C_pm2, C_in, Finset.mem_union, Finset.mem_filter]
      exact (eq_or_ne |eigs i| 2).imp (fun h => ⟨hi, h⟩) (fun h => ⟨hi, h⟩)
    have hpm2_le : C_pm2.card ≤ D + 1 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans hcard_pm2
    -- Every `i ∈ C_in` has `liftCircle (eigs i)` a root of `Aℂ` OR a root of `X^M_ord - 1`!
    let Aℂ : ℂ[X] := A.map (Int.castRingHom ℂ)
    let U_roots : Finset ℂ := Aℂ.roots.toFinset ∪ (Polynomial.X ^ M_ord - 1 : ℂ[X]).roots.toFinset
    have hAℂ_ne : Aℂ ≠ 0 := by
      intro h0; apply hAne; ext k
      have := congrArg (fun p : ℂ[X] => p.coeff k) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at this; exact_mod_cast this
    have hU_card : U_roots.card ≤ D + M_ord := by
      have h1 : Aℂ.roots.toFinset.card ≤ D :=
        (Multiset.toFinset_card_le _).trans
          ((Polynomial.card_roots' Aℂ).trans (Polynomial.natDegree_map_le.trans hAdeg))
      have h2 : (Polynomial.X ^ M_ord - 1 : ℂ[X]).roots.toFinset.card ≤ M_ord := by
        refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
        exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
    have hCin_in_U : ∀ i ∈ C_in, liftCircle (eigs i) ∈ U_roots := by
      intro i hi
      obtain ⟨hi_cyc, hne2⟩ := Finset.mem_filter.mp hi
      obtain ⟨ζ, hζ, hζ_eq⟩ := (Finset.mem_filter.mp hi_cyc).2
      have hle2 : |eigs i| ≤ 2 := by
        have h1 : ‖(eigs i : ℂ)‖ ≤ 2 := by
          rw [hζ_eq]
          calc ‖ζ + ζ⁻¹‖ ≤ ‖ζ‖ + ‖ζ⁻¹‖ := norm_add_le _ _
            _ = 1 + 1 := by rw [hζ.norm_eq_one, norm_inv, hζ.norm_eq_one, inv_one]
            _ = 2 := by norm_num
        simpa [Complex.norm_real] using h1
      have hlt2 : |eigs i| < 2 := lt_of_le_of_ne hle2 hne2
      obtain ⟨hnorm, hsum, h0, h1, hm1⟩ := liftCircle_props hlt2
      set ρ := liftCircle (eigs i)
      -- Since `ρ + ρ⁻¹ = ζ + ζ⁻¹`, `ρ = ζ` or `ρ = ζ⁻¹`, so `ρ` is a root of unity!
      have hρ_eq_or : ρ = ζ ∨ ρ = ζ⁻¹ := by
        have hprod : (ρ - ζ) * (ρ - ζ⁻¹) = 0 := by
          have h1' : ρ + ρ⁻¹ = ζ + ζ⁻¹ := hsum.trans hζ_eq
          have h2' : ρ * (ρ + ρ⁻¹) = ρ * (ζ + ζ⁻¹) := congrArg (ρ * ·) h1'
          have h3' : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ h0
          have h4' : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ.ne_zero
          linear_combination h2' - h3' + h4'
        rcases mul_eq_zero.mp hprod with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (sub_eq_zero.mp h)
      have hρ_rou : IsRootOfUnity ρ := by
        rcases hρ_eq_or with h | h
        · rw [h]; exact hζ
        · rw [h]; exact hζ.inv
      -- And `Fmℂ.eval ρ = 0`, so `ρ^(2*m+2) * aeval ρ A = aeval ρ (polyRev D A)`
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
        exact (sub_eq_zero.mp hform.symm)
      by_cases hA0 : Polynomial.aeval ρ A = 0
      · refine Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ?_)
        rw [Polynomial.mem_roots hAℂ_ne]
        simpa [Aℂ, Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hA0
      · refine Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ?_)
        have hXne : (Polynomial.X ^ M_ord - 1 : ℂ[X]) ≠ 0 := by
          intro h0; have := congrArg (fun p : ℂ[X] => p.eval 0) h0
          simp [zero_pow hM_ord_pos.ne'] at this
        rw [Polynomial.mem_roots hXne, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
        rcases mann_cyclotomic_root_order_bound hAdeg hAlead hnotrec hρ_rou hAeq with
          ⟨d, hd1, hd2, hpow⟩ | ⟨d, hd1, hd2, hpow⟩
        · have hdvd : d * primorial (2 * L) ∣ M_ord :=
            Nat.mul_dvd_mul_right (Nat.dvd_factorial hd1 (by omega)) _
          obtain ⟨q, hq⟩ := hdvd; rw [hq, pow_mul, hpow, one_pow]
        · have h2dvd : 2 ∣ primorial (2 * L) := by
            have h2mem : 2 ∈ (Finset.range (2 * L + 1)).filter Nat.Prime :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
            exact Finset.dvd_prod_of_mem id h2mem
          have hdvd : 2 * d ∣ M_ord := by
            rw [mul_comm]
            exact Nat.mul_dvd_mul (Nat.dvd_factorial hd1 hd2) h2dvd
          obtain ⟨q, hq⟩ := hdvd; rw [hq, pow_mul, hpow, one_pow]
    have hCin_le : C_in.card ≤ U_roots.card * (D + 1) := by
      have hpart : C_in.card =
          ∑ ρ ∈ U_roots, (C_in.filter (fun i => liftCircle (eigs i) = ρ)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun hi => ⟨liftCircle (eigs i), hCin_in_U i hi, hi, rfl⟩,
            fun ⟨_, _, hi, _⟩ => hi⟩
        · intro x _ y _ hxy; change Disjoint _ _; rw [Finset.disjoint_left]
          intro i h1 h2
          exact hxy ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hpart]
      calc ∑ ρ ∈ U_roots, (C_in.filter (fun i => liftCircle (eigs i) = ρ)).card
          ≤ ∑ _ρ ∈ U_roots, (D + 1) := by
            refine Finset.sum_le_sum fun ρ _ => ?_
            by_cases hne : (C_in.filter (fun i => liftCircle (eigs i) = ρ)).Nonempty
            · obtain ⟨i₀, hi₀⟩ := hne
              have hlt2 : |eigs i₀| < 2 := by
                have hci := (Finset.mem_filter.mp hi₀).1
                have hne2 := (Finset.mem_filter.mp hci).2
                obtain ⟨ζ, hζ, hζ_eq⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hci).1).2
                have hle2 : |eigs i₀| ≤ 2 := by
                  have h1 : ‖(eigs i₀ : ℂ)‖ ≤ 2 := by
                    rw [hζ_eq]; calc ‖ζ + ζ⁻¹‖ ≤ ‖ζ‖ + ‖ζ⁻¹‖ := norm_add_le _ _
                      _ = 2 := by rw [hζ.norm_eq_one, norm_inv, hζ.norm_eq_one, inv_one]; norm_num
                  simpa [Complex.norm_real] using h1
                exact lt_of_le_of_ne hle2 hne2
              have hρ_eq : liftCircle (eigs i₀) = ρ := (Finset.mem_filter.mp hi₀).2
              obtain ⟨hnorm, hsum, h0, h1, hm1⟩ := liftCircle_props hlt2
              rw [hρ_eq] at hnorm hsum h0 h1 hm1
              have hsub_f : C_in.filter (fun i => liftCircle (eigs i) = ρ) ⊆
                  Finset.univ.filter (fun i : Fin n => (eigs i : ℂ) = ρ + ρ⁻¹) := by
                intro j hj
                have heq_j : liftCircle (eigs j) = liftCircle (eigs i₀) :=
                  (Finset.mem_filter.mp hj).2.trans hρ_eq.symm
                have hj0 : eigs j = eigs i₀ := liftCircle_inj heq_j
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hj0, ← hsum]⟩
              calc (C_in.filter (fun i => liftCircle (eigs i) = ρ)).card
                  ≤ (Finset.univ.filter (fun i : Fin n => (eigs i : ℂ) = ρ + ρ⁻¹)).card :=
                    Finset.card_le_card hsub_f
                _ = Fmℂ.rootMultiplicity ρ :=
                    (rootMultiplicity_extendRecipPoly_eq_card Γ v m h0 h1 hm1).symm
                _ ≤ D + 1 := hmult_le_D ρ hnorm
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
        _ = U_roots.card * (D + 1) := by simp
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hmul_le : U_roots.card * (D + 1) ≤ (D + M_ord) * (D + 1) :=
      Nat.mul_le_mul_right _ hU_card
    omega
  -- Bound 3: `Bad_low.card ≤ C_low = 192 * |V|` via the `9/4` real cyclotomic dichotomy
  have hBad_low_le : Bad_low.card ≤ C_low := by
    let BigIdx : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 2 < |eigs j|)
    have hBig_card : BigIdx.card ≤ 2 * Fintype.card V := card_eigenvalues_abs_gt_two_le Γ v m
    have hex_big : ∀ i ∈ Bad_low, ∃ j ∈ BigIdx,
        ((eigs j : ℂ) ^ 2 - 2) ∈ conjFinset ((eigs i : ℂ) ^ 2 - 2) ∧
        (conjFinset ((eigs i : ℂ) ^ 2 - 2)).card ≤ 48 := by
      intro i hi
      obtain ⟨hnot_rep, hnot_cyc, hM_lt⟩ := (Finset.mem_filter.mp hi).2
      have hmult1 : Pmℂ.rootMultiplicity (eigs i : ℂ) = 1 := by
        have hpos : 1 ≤ Pmℂ.rootMultiplicity (eigs i : ℂ) := by
          rw [rootMultiplicity_extendCharpoly_eq_card]
          exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hlt2 : ¬ 2 ≤ Pmℂ.rootMultiplicity (eigs i : ℂ) := by
          simpa [Bad_rep] using hnot_rep
        omega
      have hβ_cyc : IsCyclotomicInt ((eigs i : ℂ) ^ 2 - 2) :=
        (hall_cyc i hmult1).sub hcyc2
      have hβ_real : (((eigs i : ℂ) ^ 2 - 2)).im = 0 := by
        rw [show ((eigs i : ℂ) ^ 2 - 2) = (((eigs i ^ 2 - 2 : ℝ) : ℂ)) by push_cast; rfl]
        exact Complex.ofReal_im _
      rcases real_cyclotomic_normTrace_ge_nine_fourths_or_deg_le hβ_cyc hβ_real with
        ⟨ω, hω, hω_eq⟩ | hge94 | ⟨hdeg48, hhouse⟩
      · have hi_cyc : i ∈ Bad_cyc := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, isRootOfUnity_of_sq_sub_two_eq hω hω_eq⟩
        exact absurd hi_cyc hnot_cyc
      · linarith
      · -- `2 < house β`, so some conjugate `w ∈ conjFinset β` has `2 < ‖w‖`
        obtain ⟨w, hw_root, hw_norm⟩ := exists_conjugate_norm_eq_house hβ_cyc.isAlgebraic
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
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_big⟩,
          (conjFinset_sq_sub_two_eq_image (heig_int i) hβ_cyc).symm ▸
            Finset.mem_image_of_mem _ hz, hdeg48⟩
    -- Partition `Bad_low` by the chosen `j ∈ BigIdx`
    let fBig : Fin n → Fin n := fun i =>
      if h : i ∈ Bad_low then (hex_big i h).choose else i
    have hcard_part : Bad_low.card =
        ∑ j ∈ BigIdx, (Bad_low.filter (fun i => fBig i = j)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hi => ⟨fBig i,
          by simp only [fBig, dite_eq_left hi]; exact (hex_big i hi).choose_spec.1,
          hi, rfl⟩, fun ⟨_, _, hi, _⟩ => hi⟩
      · intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro i h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hfib_le96 : ∀ j ∈ BigIdx, (Bad_low.filter (fun i => fBig i = j)).card ≤ 96 := by
      intro j _
      by_cases hne : (Bad_low.filter (fun i => fBig i = j)).Nonempty
      · obtain ⟨i₀, hi₀⟩ := hne
        have hi₀_low : i₀ ∈ Bad_low := (Finset.mem_filter.mp hi₀).1
        have hspec₀ := (hex_big i₀ hi₀_low).choose_spec
        have hfj₀ : (hex_big i₀ hi₀_low).choose = j := by
          have := (Finset.mem_filter.mp hi₀).2; simpa [fBig, dite_eq_left hi₀_low] using this
        have hj_in_i₀ : ((eigs j : ℂ) ^ 2 - 2) ∈ conjFinset ((eigs i₀ : ℂ) ^ 2 - 2) :=
          hfj₀ ▸ hspec₀.2.1
        have hβj_int : IsIntegral ℚ ((eigs j : ℂ) ^ 2 - 2) :=
          ((heig_int j).pow 2 |>.sub (isIntegral_intCast 2)).tower_top
        have hcard_j : (conjFinset ((eigs j : ℂ) ^ 2 - 2)).card ≤ 48 := by
          have hβ₀_int : IsIntegral ℚ ((eigs i₀ : ℂ) ^ 2 - 2) :=
            ((heig_int i₀).pow 2 |>.sub (isIntegral_intCast 2)).tower_top
          have hmin_eq : minpoly ℚ ((eigs j : ℂ) ^ 2 - 2) = minpoly ℚ ((eigs i₀ : ℂ) ^ 2 - 2) := by
            rw [mem_conjFinset_iff hβ₀_int.isAlgebraic, Polynomial.mem_rootSet] at hj_in_i₀
            exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hβ₀_int) hj_in_i₀.2
              (minpoly.monic hβ₀_int)).symm
          have hsame : conjFinset ((eigs j : ℂ) ^ 2 - 2) = conjFinset ((eigs i₀ : ℂ) ^ 2 - 2) := by
            ext z
            rw [mem_conjFinset_iff hβj_int.isAlgebraic, mem_conjFinset_iff hβ₀_int.isAlgebraic,
              hmin_eq]
          rw [hsame]; exact hspec₀.2.2
        have hmap_in : ∀ i ∈ Bad_low.filter (fun i => fBig i = j),
            ((eigs i : ℂ) ^ 2 - 2) ∈ conjFinset ((eigs j : ℂ) ^ 2 - 2) := by
          intro i hi
          have hi_low : i ∈ Bad_low := (Finset.mem_filter.mp hi).1
          have hspec := (hex_big i hi_low).choose_spec
          have hfj : (hex_big i hi_low).choose = j := by
            have := (Finset.mem_filter.mp hi).2; simpa [fBig, dite_eq_left hi_low] using this
          have hj_in_i : ((eigs j : ℂ) ^ 2 - 2) ∈ conjFinset ((eigs i : ℂ) ^ 2 - 2) :=
            hfj ▸ hspec.2.1
          have hβi_int : IsIntegral ℚ ((eigs i : ℂ) ^ 2 - 2) :=
            ((heig_int i).pow 2 |>.sub (isIntegral_intCast 2)).tower_top
          rw [mem_conjFinset_iff hβi_int.isAlgebraic, Polynomial.mem_rootSet] at hj_in_i
          have hmin_eq : minpoly ℚ ((eigs j : ℂ) ^ 2 - 2) = minpoly ℚ ((eigs i : ℂ) ^ 2 - 2) :=
            (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hβi_int) hj_in_i.2
              (minpoly.monic hβi_int)).symm
          rw [mem_conjFinset_iff hβj_int.isAlgebraic, hmin_eq]
          exact Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero hβi_int, minpoly.aeval ℚ _⟩
        set F := Bad_low.filter (fun i => fBig i = j)
        calc F.card
            = ∑ w ∈ conjFinset ((eigs j : ℂ) ^ 2 - 2),
                (F.filter (fun i => (eigs i : ℂ) ^ 2 - 2 = w)).card := by
              rw [← Finset.card_biUnion]
              · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_filter]
                exact ⟨fun hi => ⟨(eigs i : ℂ) ^ 2 - 2, hmap_in i hi, hi, rfl⟩,
                  fun ⟨_, _, hi, _⟩ => hi⟩
              · intro w₁ _ w₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
                intro i h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans
                  (Finset.mem_filter.mp h2).2)
          _ ≤ ∑ _w ∈ conjFinset ((eigs j : ℂ) ^ 2 - 2), 2 := by
              refine Finset.sum_le_sum fun w _ => ?_
              by_cases hne_w : (F.filter (fun i => (eigs i : ℂ) ^ 2 - 2 = w)).Nonempty
              · obtain ⟨a, ha⟩ := hne_w
                have ha_eq : (eigs a : ℂ) ^ 2 - 2 = w := (Finset.mem_filter.mp ha).2
                have hinj_eigs : ∀ i ∈ F, ∀ i' ∈ F, eigs i = eigs i' → i = i' := by
                  intro i hi i' hi' heq
                  have hi_low := (Finset.mem_filter.mp hi).1
                  have hlt2 : ¬ 2 ≤ Pmℂ.rootMultiplicity (eigs i : ℂ) := by
                    simpa [Bad_rep] using (Finset.mem_filter.mp hi_low).2.1
                  rw [rootMultiplicity_extendCharpoly_eq_card] at hlt2
                  have hle1 : (Finset.univ.filter (fun r : Fin n => eigs r = eigs i)).card ≤ 1 := by
                    change (Finset.univ.filter (fun r : Fin (Fintype.card (V ⊕ Fin m)) =>
                      (extendGraph Γ v m).adjEigenvalues r = eigs i)).card ≤ 1
                    omega
                  exact Finset.card_le_one.mp hle1 i
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) i'
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
                have hcard2 : (F.filter (fun i => (eigs i : ℂ) ^ 2 - 2 = w)).card ≤
                    ({(eigs a : ℂ), -(eigs a : ℂ)} : Finset ℂ).card := by
                  refine Finset.card_le_card_of_injOn (fun i => (eigs i : ℂ)) ?_ ?_
                  · intro i hi
                    have hi_eq : (eigs i : ℂ) ^ 2 - 2 = (eigs a : ℂ) ^ 2 - 2 :=
                      (Finset.mem_filter.mp hi).2.trans ha_eq.symm
                    have hsq : (eigs i : ℂ) ^ 2 = (eigs a : ℂ) ^ 2 := by linear_combination hi_eq
                    simpa only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using
                      sq_eq_sq_iff_eq_or_eq_neg.mp hsq
                  · intro i₁ hi₁ i₂ hi₂ heq
                    exact hinj_eigs i₁ (Finset.mem_filter.mp hi₁).1 i₂ (Finset.mem_filter.mp hi₂).1
                      (Complex.ofReal_injective heq)
                exact hcard2.trans Finset.card_le_two
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne_w]; simp
          _ = 2 * (conjFinset ((eigs j : ℂ) ^ 2 - 2)).card := by simp [mul_comm]
          _ ≤ 96 := by omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    calc Bad_low.card = ∑ j ∈ BigIdx, (Bad_low.filter (fun i => fBig i = j)).card := hcard_part
      _ ≤ ∑ _j ∈ BigIdx, 96 := Finset.sum_le_sum hfib_le96
      _ = 96 * BigIdx.card := by simp [mul_comm]
      _ ≤ 96 * (2 * Fintype.card V) := Nat.mul_le_mul_left 96 hBig_card
      _ = C_low := by dsimp only [C_low]; ring
  -- Now set `Bad = Bad_rep ∪ Bad_cyc ∪ Bad_low`, `Good = univ \ Bad`!
  let Bad : Finset (Fin n) := Bad_rep ∪ (Bad_cyc ∪ Bad_low)
  let Good : Finset (Fin n) := Finset.univ \ Bad
  have hBad_card : Bad.card ≤ C_bad := by
    have h1 : Bad.card ≤ Bad_rep.card + (Bad_cyc ∪ Bad_low).card :=
      Finset.card_union_le Bad_rep (Bad_cyc ∪ Bad_low)
    have h2 : (Bad_cyc ∪ Bad_low).card ≤ Bad_cyc.card + Bad_low.card :=
      Finset.card_union_le Bad_cyc Bad_low
    omega
  -- Galois invariance of `Good`: conjugates of eigenvalues in `Good` remain in `Good`
  have hGood_galois : ∀ i ∈ Good, ∀ j : Fin n,
      (eigs j : ℂ) ∈ conjFinset (eigs i : ℂ) → j ∈ Good := by
    intro i hi j hj_conj
    have hi_nBad : i ∉ Bad := (Finset.mem_sdiff.mp hi).2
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
    have hmin_eq : minpoly ℚ (eigs j : ℂ) = minpoly ℚ (eigs i : ℂ) := by
      rw [mem_conjFinset_iff (heig_int i).tower_top.isAlgebraic, Polynomial.mem_rootSet] at hj_conj
      exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (heig_int i).tower_top)
        hj_conj.2 (minpoly.monic (heig_int i).tower_top)).symm
    have hsame_conj : conjFinset (eigs j : ℂ) = conjFinset (eigs i : ℂ) := by
      ext z; rw [mem_conjFinset_iff (heig_int j).tower_top.isAlgebraic,
        mem_conjFinset_iff (heig_int i).tower_top.isAlgebraic, hmin_eq]
    have hj_nrep : j ∉ Bad_rep := by
      intro hj_rep
      have hge2 : 2 ≤ Pmℂ.rootMultiplicity (eigs j : ℂ) := (Finset.mem_filter.mp hj_rep).2
      -- Since `minpoly ℚ (eigs j)` is separable and divides `Pmℚ`, `(minpoly ℚ (eigs j))^2 ∣ Pmℚ`!
      have hdvd2 : (minpoly ℚ (eigs i : ℂ)) ^ 2 ∣ Pm.map (Int.castRingHom ℚ) := by
        have hPmq : Pm.map (Int.castRingHom ℚ) ≠ 0 := by
          intro h0
          have h1 : Pmℂ = 0 := by
            have hc : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) :=
              RingHom.ext_int _ _
            rw [show Pmℂ = Pm.map (Int.castRingHom ℂ) from rfl, hc, ← Polynomial.map_map, h0,
              Polynomial.map_zero]
          have hmon := (extendCharpoly_monic Γ v m).map (Int.castRingHom ℂ)
          exact hmon.ne_zero h1
        -- `eigs j` is a root of both `Pmℚ` and `derivative Pmℚ`!
        have hderiv0 : Polynomial.aeval (eigs j : ℂ)
            (Polynomial.derivative (Pm.map (Int.castRingHom ℚ))) = 0 := by
          have hroot_d : (Polynomial.derivative Pmℂ).IsRoot (eigs j : ℂ) := by
            have hle :=
              Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity Pmℂ (eigs j : ℂ)
            have hne_d : Polynomial.derivative Pmℂ ≠ 0 := by
              intro hd0
              have hdeg0 : Pmℂ.natDegree = 0 := Polynomial.derivative_eq_zero.mp hd0
              have hdeg_pos : 0 < Pmℂ.natDegree := by
                rw [show Pmℂ = Pm.map (Int.castRingHom ℂ) from rfl,
                  (extendCharpoly_monic Γ v m).natDegree_map, extendCharpoly_natDegree]
                omega
              omega
            exact (Polynomial.rootMultiplicity_pos hne_d).mp (by omega)
          have hmap_d : Polynomial.derivative Pmℂ =
              (Polynomial.derivative (Pm.map (Int.castRingHom ℚ))).map (algebraMap ℚ ℂ) := by
            rw [← Polynomial.derivative_map, Polynomial.map_map]
            congr 2
          rw [hmap_d, Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hroot_d
          exact hroot_d
        have hPm0 : Polynomial.aeval (eigs j : ℂ) (Pm.map (Int.castRingHom ℚ)) = 0 := by
          have h0 := (Polynomial.rootMultiplicity_pos hPmℂ_ne).mp
            (by omega : 0 < Pmℂ.rootMultiplicity (eigs j : ℂ))
          have hmap : Pmℂ = (Pm.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
            rw [Polynomial.map_map]; congr 1
          rw [hmap, Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at h0; exact h0
        have hd1 : minpoly ℚ (eigs i : ℂ) ∣ Pm.map (Int.castRingHom ℚ) := by
          rw [← hmin_eq]; exact minpoly.dvd ℚ _ hPm0
        obtain ⟨Q, hQ⟩ := hd1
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
            (minpoly.irreducible (heig_int i).tower_top).separable
          intro hd0
          have hdvd_d : minpoly ℚ (eigs i : ℂ) ∣
              Polynomial.derivative (minpoly ℚ (eigs i : ℂ)) := by
            conv_lhs => rw [← hmin_eq]
            exact minpoly.dvd ℚ _ hd0
          obtain ⟨u, w, huw⟩ := hsep
          obtain ⟨q, hq⟩ := hdvd_d
          have hu : IsUnit (minpoly ℚ (eigs i : ℂ)) :=
            isUnit_iff_exists_inv.mpr ⟨u + w * q, by linear_combination huw - w * hq⟩
          exact (minpoly.irreducible (heig_int i).tower_top).not_isUnit hu
        have hQ0 : Polynomial.aeval (eigs j : ℂ) Q = 0 :=
          (mul_eq_zero.mp hderivQ).resolve_left hderiv_ne
        have hd2 : minpoly ℚ (eigs i : ℂ) ∣ Q := by rw [← hmin_eq]; exact minpoly.dvd ℚ _ hQ0
        obtain ⟨R, hR⟩ := hd2
        exact ⟨R, by rw [hQ, hR, sq, mul_assoc]⟩
      obtain ⟨R, hR⟩ := hdvd2
      have hPmC_eq : Pmℂ =
          ((minpoly ℚ (eigs i : ℂ)).map (algebraMap ℚ ℂ)) ^ 2 * R.map (algebraMap ℚ ℂ) := by
        have hmap := congrArg (Polynomial.map (algebraMap ℚ ℂ)) hR
        rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_map] at hmap
        have hc : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
          RingHom.ext_int _ _
        rwa [hc] at hmap
      have hminC_ne : (minpoly ℚ (eigs i : ℂ)).map (algebraMap ℚ ℂ) ≠ 0 :=
        Polynomial.map_ne_zero (minpoly.ne_zero (heig_int i).tower_top)
      have hmult_ge2 : 2 ≤ Pmℂ.rootMultiplicity (eigs i : ℂ) := by
        rw [hPmC_eq, Polynomial.rootMultiplicity_mul (hPmC_eq ▸ hPmℂ_ne),
          sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hminC_ne hminC_ne)]
        have hpos : 1 ≤ ((minpoly ℚ (eigs i : ℂ)).map (algebraMap ℚ ℂ)).rootMultiplicity
            (eigs i : ℂ) :=
          Polynomial.rootMultiplicity_pos hminC_ne |>.mpr
            (by rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]; exact minpoly.aeval ℚ _)
        omega
      omega
    have hj_ncyc : j ∉ Bad_cyc := by
      intro hj_cyc
      obtain ⟨ζ, hζ, hζ_eq⟩ := (Finset.mem_filter.mp hj_cyc).2
      have hj_cyc_int : IsCyclotomicInt (eigs j : ℂ) := by
        rw [hζ_eq]
        exact (IsCyclotomicInt.of_isRootOfUnity hζ).add (IsCyclotomicInt.of_isRootOfUnity hζ.inv)
      have hj_house : house (eigs j : ℂ) ≤ 2 := by
        rw [hζ_eq]
        have hle : numRoots (ζ + ζ⁻¹) ≤ 2 := numRoots_le_of_eq_sum (k := 2)
          (fun t => if t = 0 then ζ else ζ⁻¹)
          (fun t => by fin_cases t <;> [exact hζ; exact hζ.inv])
          (by rw [Fin.sum_univ_two]; rfl)
        exact (house_le_numRoots (hζ_eq ▸ hj_cyc_int)).trans (by exact_mod_cast hle)
      have hi_house : house (eigs i : ℂ) ≤ 2 := by
        have hconj : IsGaloisConjugate (eigs i : ℂ) (eigs j : ℂ) :=
          (isGaloisConjugate_iff_mem_rootSet (heig_int i).tower_top.isAlgebraic).mpr
            ((mem_conjFinset_iff (heig_int i).tower_top.isAlgebraic).mp hj_conj)
        rw [house_eq_of_isGaloisConjugate hconj]
        exact hj_house
      have hi_tr : IsTotallyReal (eigs i : ℂ) := by
        rw [isTotallyReal_iff]
        refine ⟨(heig_int i).tower_top.isAlgebraic, fun z hz => ?_⟩
        obtain ⟨r, rfl⟩ := heig_conj_mem i z
          ((mem_conjFinset_iff (heig_int i).tower_top.isAlgebraic).mpr hz)
        exact Complex.ofReal_im _
      exact hi_ncyc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        exists_rootOfUnity_add_inv_of_house_le_two (heig_int i) hi_tr hi_house⟩)
    have hj_nlow : j ∉ Bad_low := by
      intro hj_low
      have hlt_j : normTrace ((eigs j : ℂ) ^ 2 - 2) < 9 / 4 := (Finset.mem_filter.mp hj_low).2.2.2
      have hβi_cyc : IsCyclotomicInt ((eigs i : ℂ) ^ 2 - 2) := (hall_cyc i hmult_i).sub hcyc2
      have hβj_in : ((eigs j : ℂ) ^ 2 - 2) ∈ conjFinset ((eigs i : ℂ) ^ 2 - 2) := by
        rw [conjFinset_sq_sub_two_eq_image (heig_int i) hβi_cyc]
        exact Finset.mem_image_of_mem _ hj_conj
      have hconj_β : IsGaloisConjugate ((eigs i : ℂ) ^ 2 - 2) ((eigs j : ℂ) ^ 2 - 2) :=
        (isGaloisConjugate_iff_mem_rootSet hβi_cyc.isAlgebraic).mpr
          ((mem_conjFinset_iff hβi_cyc.isAlgebraic).mp hβj_in)
      rw [← normTrace_eq_of_isGaloisConjugate hconj_β] at hlt_j
      exact hi_nlow (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_nrep, hi_ncyc, hlt_j⟩)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      simp only [Bad, Finset.mem_union] at h
      rcases h with h | h | h
      · exact hj_nrep h
      · exact hj_ncyc h
      · exact hj_nlow h⟩
  -- Orbit averaging on `Good`: partition `Good` by `minpoly ℚ (eigs i : ℂ)`!
  have hGood_sum_ge : (9 / 4 : ℝ) * (Good.card : ℝ) ≤
      ∑ i ∈ Good, (eigs i ^ 2 - 2) ^ 2 := by
    let polys : Finset ℚ[X] := Good.image (fun i => minpoly ℚ (eigs i : ℂ))
    have hpart_G : Good =
        polys.biUnion (fun q => Good.filter (fun i => minpoly ℚ (eigs i : ℂ) = q)) := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_filter, polys, Finset.mem_image]
      exact ⟨fun hi => ⟨minpoly ℚ (eigs i : ℂ), ⟨i, hi, rfl⟩, hi, rfl⟩, fun ⟨_, _, hi, _⟩ => hi⟩
    have hdisj_G : Set.PairwiseDisjoint (polys : Set ℚ[X])
        (fun q => Good.filter (fun i => minpoly ℚ (eigs i : ℂ) = q)) := by
      intro q₁ _ q₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro i h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcard_sum : (Good.card : ℝ) =
        ∑ q ∈ polys, ((Good.filter (fun i => minpoly ℚ (eigs i : ℂ) = q)).card : ℝ) := by
      conv_lhs => rw [hpart_G]
      rw [Finset.card_biUnion hdisj_G, Nat.cast_sum]
    have hval_sum : ∑ i ∈ Good, (eigs i ^ 2 - 2) ^ 2 =
        ∑ q ∈ polys, ∑ i ∈ Good.filter (fun i => minpoly ℚ (eigs i : ℂ) = q),
          (eigs i ^ 2 - 2) ^ 2 := by
      conv_lhs => rw [hpart_G]
      exact Finset.sum_biUnion hdisj_G
    rw [hcard_sum, Finset.mul_sum, hval_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hq
    set Fq := Good.filter (fun i => minpoly ℚ (eigs i : ℂ) = minpoly ℚ (eigs i₀ : ℂ))
    have hi₀_nBad := (Finset.mem_sdiff.mp hi₀).2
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
    have hβ₀_cyc : IsCyclotomicInt ((eigs i₀ : ℂ) ^ 2 - 2) := (hall_cyc i₀ hmult₀).sub hcyc2
    have hlam_ne0 : (eigs i₀ : ℂ) ≠ 0 := by
      intro h0
      apply hi₀_ncyc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Complex.I, ?_, ?_⟩
      · exact isRootOfUnity_iff.mpr ⟨4, by norm_num, by norm_num⟩
      · rw [h0, Complex.inv_I]; ring
    -- `i ↦ (eigs i : ℂ)` is a bijection from `Fq` onto `conjFinset (eigs i₀ : ℂ)`!
    have hinj_Fq : ∀ i₁ ∈ Fq, ∀ i₂ ∈ Fq, (eigs i₁ : ℂ) = (eigs i₂ : ℂ) → i₁ = i₂ := by
      intro i₁ hi₁ i₂ hi₂ heq
      have hi₁_good := (Finset.mem_filter.mp hi₁).1
      have hi₁_nrep : i₁ ∉ Bad_rep := fun h =>
        (Finset.mem_sdiff.mp hi₁_good).2 (Finset.mem_union_left _ h)
      have hlt2 : ¬ 2 ≤ Pmℂ.rootMultiplicity (eigs i₁ : ℂ) := by simpa [Bad_rep] using hi₁_nrep
      rw [rootMultiplicity_extendCharpoly_eq_card] at hlt2
      have hle1 : (Finset.univ.filter (fun r : Fin n => eigs r = eigs i₁)).card ≤ 1 := by
        change (Finset.univ.filter (fun r : Fin (Fintype.card (V ⊕ Fin m)) =>
          (extendGraph Γ v m).adjEigenvalues r = eigs i₁)).card ≤ 1
        omega
      exact Finset.card_le_one.mp hle1 i₁
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) i₂
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Complex.ofReal_injective heq).symm⟩)
    have hbij_sum : ∑ i ∈ Fq, (eigs i ^ 2 - 2) ^ 2 =
        ∑ z ∈ conjFinset (eigs i₀ : ℂ), ‖z ^ 2 - 2‖ ^ 2 := by
      refine Finset.sum_bij (fun i _ => (eigs i : ℂ)) ?_ hinj_Fq ?_ ?_
      · intro i hi
        have hmin := (Finset.mem_filter.mp hi).2
        rw [mem_conjFinset_iff (heig_int i₀).tower_top.isAlgebraic, ← hmin, Polynomial.mem_rootSet]
        exact ⟨minpoly.ne_zero (heig_int i).tower_top, minpoly.aeval ℚ _⟩
      · intro z hz
        obtain ⟨j, rfl⟩ := heig_conj_mem i₀ z hz
        have hj_good : j ∈ Good := hGood_galois i₀ hi₀ j hz
        have hmin_j : minpoly ℚ (eigs j : ℂ) = minpoly ℚ (eigs i₀ : ℂ) := by
          rw [mem_conjFinset_iff (heig_int i₀).tower_top.isAlgebraic, Polynomial.mem_rootSet] at hz
          exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (heig_int i₀).tower_top)
            hz.2 (minpoly.monic (heig_int i₀).tower_top)).symm
        exact ⟨j, Finset.mem_filter.mpr ⟨hj_good, hmin_j⟩, rfl⟩
      · intro i _
        have h1 : ((eigs i : ℂ) ^ 2 - 2) = (((eigs i ^ 2 - 2 : ℝ) : ℂ)) := by push_cast; rfl
        rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hbij_card : Fq.card = (conjFinset (eigs i₀ : ℂ)).card := by
      refine Finset.card_bij (fun i _ => (eigs i : ℂ)) ?_ hinj_Fq ?_
      · intro i hi
        have hmin := (Finset.mem_filter.mp hi).2
        rw [mem_conjFinset_iff (heig_int i₀).tower_top.isAlgebraic, ← hmin, Polynomial.mem_rootSet]
        exact ⟨minpoly.ne_zero (heig_int i).tower_top, minpoly.aeval ℚ _⟩
      · intro z hz
        obtain ⟨j, rfl⟩ := heig_conj_mem i₀ z hz
        have hj_good : j ∈ Good := hGood_galois i₀ hi₀ j hz
        have hmin_j : minpoly ℚ (eigs j : ℂ) = minpoly ℚ (eigs i₀ : ℂ) := by
          rw [mem_conjFinset_iff (heig_int i₀).tower_top.isAlgebraic, Polynomial.mem_rootSet] at hz
          exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (heig_int i₀).tower_top)
            hz.2 (minpoly.monic (heig_int i₀).tower_top)).symm
        exact ⟨j, Finset.mem_filter.mpr ⟨hj_good, hmin_j⟩, rfl⟩
    rw [hbij_sum,
      sum_sq_sub_two_over_conjFinset_eq (heig_int i₀) hlam_ne0 hβ₀_cyc, ← hbij_card]
    have hc_nn : (0 : ℝ) ≤ (Fq.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- Final contradiction from `sum_extendGraph_eigenvalues_sq_sub_two_sq`!
  have htrace := sum_extendGraph_eigenvalues_sq_sub_two_sq Γ v hm1
  have hsum_le : ∑ i ∈ Good, (eigs i ^ 2 - 2) ^ 2 ≤
      ∑ i : Fin n, (eigs i ^ 2 - 2) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg _)
  have hGood_card : Good.card + Bad.card = n := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) Bad
    simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hn_eq : n = Fintype.card V + m := by simp [n]
  have hK_le : (graphK Γ v : ℝ) ≤ ((graphK Γ v).natAbs : ℝ) := by
    have hZ : graphK Γ v ≤ ((graphK Γ v).natAbs : ℤ) := Int.le_natAbs
    have hR : ((graphK Γ v : ℤ) : ℝ) ≤ (((graphK Γ v).natAbs : ℤ) : ℝ) := Int.cast_le.mpr hZ
    simpa using hR
  have hGood_R : (Good.card : ℝ) = (Fintype.card V : ℝ) + (m : ℝ) - (Bad.card : ℝ) := by
    have h1 : (Good.card : ℝ) + (Bad.card : ℝ) = (n : ℝ) := by exact_mod_cast hGood_card
    have h2 : (n : ℝ) = (Fintype.card V : ℝ) + (m : ℝ) := by exact_mod_cast hn_eq
    linarith
  have hBad_R : (Bad.card : ℝ) ≤ (C_bad : ℝ) := by exact_mod_cast hBad_card
  have hbig_R : 4 * ((graphK Γ v).natAbs : ℝ) + 9 * (C_bad : ℝ) + 1 ≤ (m : ℝ) := by
    exact_mod_cast hm_big
  have hV_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  push_cast at htrace
  have htrace' : ∑ i : Fin n, (eigs i ^ 2 - 2) ^ 2 =
      2 * ((Fintype.card V : ℝ) + (m : ℝ)) + (graphK Γ v : ℝ) := htrace
  linarith

end Papers.arxiv_1004_0665
