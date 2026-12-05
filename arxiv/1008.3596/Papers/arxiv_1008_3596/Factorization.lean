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
public import Papers.arxiv_1008_3596.Continuation
public import Papers.arxiv_1008_3596.Interpolation

import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Exact Bivariate Polynomial Factorization Algorithm (`Fac`) and Worked Example

Formalization of Section 6 (`Combination of Tools`) of *Exact Bivariate Polynomial Factorization
in Q by Approximation of Roots* (`arXiv:1008.3596v1`): denominator clearing and primitive-part
extraction in `Polynomial ℤ[X]`, end-to-end exact factor reconstruction (`fac_reconstruct_factor`,
`fac_reconstruct_factorization`) combining root-to-polynomial rounding (`prop_root2poly`),
homogeneous scaling (Eq. (13)), and Lagrange bivariate interpolation
(`prop_two_unique_up_to_scalar`), together with the complete algebraic and numerical verification
of Worked Example 6.2 on `f(x, y) = (x y - 2)(x^2 + y^2 - 1)`.

## Main declarations

- **Integer-rational bivariate bridge & primitive extraction**: `liftIntBivar`,
  `clearDenomBivar`, `primPartIntBivar`, `normalize_primPartIntBivar_eq_of_eq_smul`.
- **Algorithm 3 (`Fac`)**: `fac_reconstruct_factor`,
  `fac_reconstruct_factorization`.
- **Worked Example 6.2 (`f(x, y) = (xy - 2)(x^2 + y^2 - 1)`)**:
  `exampleSixTwoHyperbola`, `exampleSixTwoCircle`, `exampleSixTwoF`,
  `exampleSixTwo_evalY_97_101`, `exampleSixTwo_irreducible_slice_factors`,
  `exampleSixTwo_circle_reconstruct`, `exampleSixTwo_hyperbola_reconstruct`.

## Source correspondence

Corresponds to Section 6 (lines 834–908) of
`main.tex`:
- Subsection 6.1 (Algorithm 3, `Fac`): `fac_reconstruct_factor`,
  `fac_reconstruct_factorization`.
- Subsection 6.2 (lines 875–908): `exampleSixTwoHyperbola`, `exampleSixTwoCircle`,
  `exampleSixTwoF`, `exampleSixTwo_evalY_97_101`, `exampleSixTwo_irreducible_slice_factors`,
  `exampleSixTwo_circle_reconstruct`, `exampleSixTwo_hyperbola_reconstruct`.
-/

@[expose] public section

namespace Papers.arxiv_1008_3596

open Polynomial

/-! ## Integer-to-Rational Bivariate Bridge and Primitive Extraction -/

section IntegerBivariateBridge

/-- Embed a bivariate integer polynomial `p ∈ Polynomial ℤ[X]` into `Polynomial ℚ[X]`. -/
noncomputable def liftIntBivar (p : Polynomial ℤ[X]) : Polynomial ℚ[X] :=
  p.map (Polynomial.mapRingHom (Int.castRingHom ℚ))

theorem liftIntBivar_def (p : Polynomial ℤ[X]) :
    liftIntBivar p = p.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) := rfl

theorem liftIntBivar_injective : Function.Injective liftIntBivar :=
  Polynomial.map_injective _ (Polynomial.map_injective _ Int.cast_injective)

@[simp]
theorem liftIntBivar_add (p q : Polynomial ℤ[X]) :
    liftIntBivar (p + q) = liftIntBivar p + liftIntBivar q :=
  Polynomial.map_add _

@[simp]
theorem liftIntBivar_sub (p q : Polynomial ℤ[X]) :
    liftIntBivar (p - q) = liftIntBivar p - liftIntBivar q :=
  Polynomial.map_sub _

@[simp]
theorem liftIntBivar_mul (p q : Polynomial ℤ[X]) :
    liftIntBivar (p * q) = liftIntBivar p * liftIntBivar q :=
  Polynomial.map_mul _

theorem liftIntBivar_C_C (a : ℤ) :
    liftIntBivar (Polynomial.C (Polynomial.C a)) = Polynomial.C (Polynomial.C (a : ℚ)) := by
  simp [liftIntBivar_def]

@[simp]
theorem liftIntBivar_liftX (p : ℤ[X]) :
    liftIntBivar (liftX p) = liftX (p.map (Int.castRingHom ℚ)) := by
  simp [liftIntBivar_def, liftX_def]

@[simp]
theorem liftIntBivar_liftY (q : ℤ[X]) :
    liftIntBivar (liftY q) = liftY (q.map (Int.castRingHom ℚ)) := by
  ext d j
  simp [liftIntBivar_def, liftY_def, Polynomial.coeff_map]

theorem degY_liftIntBivar (p : Polynomial ℤ[X]) : degY (liftIntBivar p) = degY p := by
  rw [degY_def, degY_def, liftIntBivar_def,
    Polynomial.natDegree_map_eq_of_injective
      (Polynomial.map_injective _ Int.cast_injective)]

theorem evalY_liftIntBivar (y₀ : ℚ) (p : Polynomial ℤ[X]) :
    evalY y₀ (liftIntBivar p) =
      p.eval₂ (Polynomial.mapRingHom (Int.castRingHom ℚ)) (Polynomial.C y₀) := by
  rw [evalY_def, liftIntBivar_def, Polynomial.eval_map]

/-- Common denominator product clearing all rational coefficients of `f ∈ Polynomial ℚ[X]`. -/
noncomputable def commonDenomBivar (f : Polynomial ℚ[X]) : ℕ :=
  ∏ d ∈ f.support, ∏ j ∈ (f.coeff d).support, ((f.coeff d).coeff j).den

theorem commonDenomBivar_ne_zero (f : Polynomial ℚ[X]) : commonDenomBivar f ≠ 0 := by
  unfold commonDenomBivar
  refine Finset.prod_ne_zero_iff.mpr fun d _ ↦ ?_
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Rat.den_nz _

private lemma den_dvd_commonDenomBivar {f : Polynomial ℚ[X]} {d j : ℕ}
    (hd : d ∈ f.support) (hj : j ∈ (f.coeff d).support) :
    ((f.coeff d).coeff j).den ∣ commonDenomBivar f := by
  unfold commonDenomBivar
  exact dvd_trans (Finset.dvd_prod_of_mem (fun k ↦ ((f.coeff d).coeff k).den) hj)
    (Finset.dvd_prod_of_mem (fun e ↦ ∏ k ∈ (f.coeff e).support, ((f.coeff e).coeff k).den) hd)

/-- Clear denominators of `f ∈ Polynomial ℚ[X]` to obtain an integer polynomial in
`Polynomial ℤ[X]` (Algorithm 2 Step 6 / Algorithm 3 Step 6). -/
noncomputable def clearDenomBivar (f : Polynomial ℚ[X]) : Polynomial ℤ[X] :=
  let D := commonDenomBivar f
  ∑ d ∈ f.support, Polynomial.monomial d
    (∑ j ∈ (f.coeff d).support, Polynomial.monomial j
      (((f.coeff d).coeff j).num * ((D / ((f.coeff d).coeff j).den : ℕ) : ℤ)))

private lemma sum_poly_coeff {R ι : Type*} [Semiring R] (s : Finset ι)
    (h : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, h i).coeff k = ∑ i ∈ s, (h i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

theorem liftIntBivar_clearDenomBivar (f : Polynomial ℚ[X]) :
    liftIntBivar (clearDenomBivar f) =
      Polynomial.C (Polynomial.C (commonDenomBivar f : ℚ)) * f := by
  set D := commonDenomBivar f
  ext d j
  rw [liftIntBivar_def, Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  dsimp only [clearDenomBivar]
  rw [sum_poly_coeff]
  by_cases hd : d ∈ f.support
  · rw [Finset.sum_eq_single d]
    · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same]
      rw [sum_poly_coeff]
      by_cases hj : j ∈ (f.coeff d).support
      · rw [Finset.sum_eq_single j]
        · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same, Int.coe_castRingHom,
            Int.cast_mul, Int.cast_natCast]
          have hdvd : ((f.coeff d).coeff j).den ∣ D := den_dvd_commonDenomBivar hd hj
          have hden_ne : (((f.coeff d).coeff j).den : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Rat.den_nz _)
          have hdiv : ((D / ((f.coeff d).coeff j).den : ℕ) : ℚ) *
              (((f.coeff d).coeff j).den : ℚ) = (D : ℚ) := by
            exact_mod_cast Nat.div_mul_cancel hdvd
          calc ((((f.coeff d).coeff j).num : ℚ) *
                  ((D / ((f.coeff d).coeff j).den : ℕ) : ℚ))
              = (((f.coeff d).coeff j).num : ℚ) *
                  (((D / ((f.coeff d).coeff j).den : ℕ) : ℚ) *
                    (((f.coeff d).coeff j).den : ℚ)) /
                  (((f.coeff d).coeff j).den : ℚ) := by
                field_simp [hden_ne]
            _ = (((f.coeff d).coeff j).num : ℚ) * (D : ℚ) /
                  (((f.coeff d).coeff j).den : ℚ) := by rw [hdiv]
            _ = (D : ℚ) * (((f.coeff d).coeff j).num : ℚ) /
                  (((f.coeff d).coeff j).den : ℚ) := by ring
            _ = (D : ℚ) * ((f.coeff d).coeff j) := by
                rw [mul_div_assoc, Rat.num_div_den]
        · intro k _ hkj
          simp [Polynomial.coeff_monomial, hkj]
        · intro h
          exact absurd hj h
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.notMem_support_iff.mp hj]
          simp
        · intro k hk
          have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
          simp [Polynomial.coeff_monomial, hkj]
    · intro e _ hed
      simp [Polynomial.coeff_monomial, hed]
    · intro h
      exact absurd hd h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hd]
      simp
    · intro e he
      have hed : e ≠ d := fun h ↦ hd (h ▸ he)
      simp [Polynomial.coeff_monomial, hed]

/-- Primitive integer polynomial extracted from `f ∈ Polynomial ℚ[X]` (Algorithm 2 Step 6 /
Algorithm 3 Step 6). -/
noncomputable def primPartIntBivar (f : Polynomial ℚ[X]) : Polynomial ℤ[X] :=
  (clearDenomBivar f).primPart

theorem primPartIntBivar_def (f : Polynomial ℚ[X]) :
    primPartIntBivar f = (clearDenomBivar f).primPart := rfl

private lemma assoc_intBivar_eq_or_neg {p q : Polynomial ℤ[X]}
    (hnorm : normalize p = normalize q) : p = q ∨ p = -q := by
  obtain ⟨u, hu⟩ := normalize_eq_normalize_iff_associated.mp hnorm
  have hu_c : ∃ a : ℤ, IsUnit a ∧ (u : Polynomial ℤ[X]) = Polynomial.C (Polynomial.C a) := by
    rcases Polynomial.isUnit_iff.mp u.isUnit with ⟨r, hr, hru⟩
    rcases Polynomial.isUnit_iff.mp hr with ⟨a, ha, har⟩
    refine ⟨a, ha, ?_⟩
    rw [← hru, ← har]
  obtain ⟨a, ha, hua⟩ := hu_c
  rw [hua] at hu
  rcases Int.isUnit_iff.mp ha with rfl | rfl
  · left; simpa using hu
  · right
    simp only [map_neg, map_one, mul_neg, mul_one] at hu
    exact neg_eq_iff_eq_neg.mp hu

/-- If `f₀ ∈ Polynomial ℤ[X]` is primitive and `f = C (C c) * liftIntBivar f₀` with `c ≠ 0`,
then `primPartIntBivar f` agrees with `f₀` up to `±1`. -/
theorem normalize_primPartIntBivar_eq_of_eq_smul {f₀ : Polynomial ℤ[X]}
    (hf₀ : f₀.IsPrimitive) {c : ℚ} (hc : c ≠ 0) {f : Polynomial ℚ[X]}
    (hf : f = Polynomial.C (Polynomial.C c) * liftIntBivar f₀) :
    normalize (primPartIntBivar f) = normalize f₀ ∧
      (primPartIntBivar f = f₀ ∨ primPartIntBivar f = -f₀) := by
  have hD_ne : (commonDenomBivar f : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (commonDenomBivar_ne_zero f)
  let q : ℚ := (commonDenomBivar f : ℚ) * c
  have hq_ne : q ≠ 0 := mul_ne_zero hD_ne hc
  have hqnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hq_ne
  have hqden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz q)
  have hclear : liftIntBivar (clearDenomBivar f) =
      Polynomial.C (Polynomial.C q) * liftIntBivar f₀ := by
    dsimp only [q]
    rw [liftIntBivar_clearDenomBivar f, hf, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
  have hmul_q : liftIntBivar (Polynomial.C (Polynomial.C (q.den : ℤ)) * clearDenomBivar f) =
      liftIntBivar (Polynomial.C (Polynomial.C q.num) * f₀) := by
    rw [liftIntBivar_mul, liftIntBivar_mul, liftIntBivar_C_C, liftIntBivar_C_C, hclear,
      ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
    congr 3
    calc ((q.den : ℤ) : ℚ) * q
        = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
          push_cast
          rw [Rat.num_div_den]
      _ = (q.num : ℚ) := by field_simp [hqden_ne]
  have hint_eq : Polynomial.C (Polynomial.C (q.den : ℤ)) * clearDenomBivar f =
      Polynomial.C (Polynomial.C q.num) * f₀ :=
    liftIntBivar_injective hmul_q
  have hf₀_ne : f₀ ≠ 0 := hf₀.ne_zero
  have hqden_z_ne : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Rat.den_nz q)
  have hcd_ne : clearDenomBivar f ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hint_eq
    have hrhs_ne : Polynomial.C (Polynomial.C q.num) * f₀ ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr (Polynomial.C_ne_zero.mpr hqnum_ne)) hf₀_ne
    exact hrhs_ne hint_eq.symm
  have hprim_lhs :
      Associated (Polynomial.C (Polynomial.C (q.den : ℤ)) * clearDenomBivar f).primPart
        (clearDenomBivar f).primPart := by
    rw [Polynomial.primPart_mul
      (mul_ne_zero (Polynomial.C_ne_zero.mpr (Polynomial.C_ne_zero.mpr hqden_z_ne)) hcd_ne)]
    exact associated_unit_mul_left _ _ (Polynomial.isUnit_primPart_C (Polynomial.C (q.den : ℤ)))
  have hprim_rhs :
      Associated (Polynomial.C (Polynomial.C q.num) * f₀).primPart f₀ := by
    rw [Polynomial.primPart_mul
      (mul_ne_zero (Polynomial.C_ne_zero.mpr (Polynomial.C_ne_zero.mpr hqnum_ne)) hf₀_ne),
      hf₀.primPart_eq]
    exact associated_unit_mul_left _ _ (Polynomial.isUnit_primPart_C (Polynomial.C q.num))
  have hassoc : Associated (primPartIntBivar f) f₀ := by
    rw [primPartIntBivar_def]
    exact hprim_lhs.symm.trans (hint_eq ▸ hprim_rhs)
  have hnorm : normalize (primPartIntBivar f) = normalize f₀ :=
    normalize_eq_normalize_iff_associated.mpr hassoc
  exact ⟨hnorm, assoc_intBivar_eq_or_neg hnorm⟩

end IntegerBivariateBridge

/-! ## Algorithm 3 (`Fac`): Exact Factor Reconstruction -/

section FactorizationAlgorithm

/-- **Algorithm 3 (`Fac`, Steps 4–6)**: let `f₀ ∈ Polynomial ℤ[X]` be a
primitive bivariate factor of `y`-degree `n = degY f₀` and `x`-degree `m = degX f₀` possessing
`n + 1` linearly independent `x`-coefficient polynomials. Given `n + 2` distinct rational nodes
`y_0, ..., y_{n+1}` with approximate roots `xTilde i` of `f₀(x, y_i) = 0` within the
root-to-polynomial rounding accuracy of Proposition 1 (`prop_root2poly`), Step 5 rounds
`α_i · polyFromRoots (xTilde i)` to `g_i ∈ ℤ[X]` satisfying
`(g_i : ℚ[X]) = c_i · evalY (y_i) (liftIntBivar f₀)`, and Step 6 solves the homogeneous scaling
system (Eq. (13)) and extracts `primPartIntBivar` of the Lagrange interpolant,
recovering `±f₀` identically in `Polynomial ℤ[X]`. -/
theorem fac_reconstruct_factor {f₀ : Polynomial ℤ[X]} (hf₀_prim : f₀.IsPrimitive)
    {r δ : ℝ} (hr : 0 ≤ r) (hδ0 : 0 ≤ δ)
    (colIdx : Fin (degY f₀ + 1) → Fin (degX f₀ + 1))
    (hlin : LinearIndependent ℚ
      (fun s : Fin (degY f₀ + 1) ↦ coeffXPoly (liftIntBivar f₀) (colIdx s).1))
    {y : Fin (degY f₀ + 2) → ℚ} (hy : Function.Injective y)
    (x xTilde : Fin (degY f₀ + 2) → Fin (degX f₀) → ℂ)
    (α : Fin (degY f₀ + 2) → ℤ) (cNode : Fin (degY f₀ + 2) → ℚ)
    (hcNode : ∀ i, cNode i ≠ 0)
    (hα_pos : ∀ i, 0 < |(α i)|)
    (pExact : Fin (degY f₀ + 2) → ℤ[X])
    (hpExact_roots : ∀ i,
      (pExact i).map (Int.castRingHom ℂ) = Polynomial.C (α i : ℂ) * polyFromRoots (x i))
    (hpExact_eval : ∀ i,
      (pExact i).map (Int.castRingHom ℚ) =
        Polynomial.C (cNode i) * evalY (y i) (liftIntBivar f₀))
    (hδ_lt : ∀ _i : Fin (degY f₀ + 2), δ < (prop_root2poly (degX f₀) hr).choose)
    (hδ_half : ∀ i : Fin (degY f₀ + 2),
      δ < 1 / (2 * |(α i : ℝ)| * (root2PolyCoeffBound (degX f₀) r * degX f₀ + 1)))
    (hxδ : ∀ i j, ‖x i j - xTilde i j‖ ≤ δ)
    (hxr : ∀ i j, ‖xTilde i j‖ ≤ r)
    (g : Fin (degY f₀ + 2) → ℤ[X])
    (hg_round : ∀ i, g i = roundPoly (Polynomial.C (α i : ℂ) * polyFromRoots (xTilde i)))
    (lam : Fin (degY f₀ + 2) → ℚ)
    (hscale : ∀ (d : Fin (degY f₀ + 2)) (j : Fin (degX f₀ + 1)), degY f₀ < d.1 →
      ((vandermondeNodeMatrix y)⁻¹ *
        (Matrix.diagonal lam *
          interpCoeffMatrix (fun i ↦ (g i).map (Int.castRingHom ℚ)) (degX f₀))) d j = 0)
    (hne_zero :
      lagrangeBivariateInterp y (fun i ↦ (g i).map (Int.castRingHom ℚ)) lam ≠ 0) :
    let fHat : Polynomial ℤ[X] :=
      primPartIntBivar
        (lagrangeBivariateInterp y (fun i ↦ (g i).map (Int.castRingHom ℚ)) lam)
    normalize fHat = normalize f₀ ∧ (fHat = f₀ ∨ fHat = -f₀) := by
  intro fHat
  have hg_eq : ∀ i : Fin (degY f₀ + 2), g i = pExact i := by
    intro i
    rw [hg_round i]
    obtain ⟨_, hround⟩ := (prop_root2poly (degX f₀) hr).choose_spec
    apply roundPoly_eq_of_norm_sub_lt_half
    intro k
    let M : ℝ := root2PolyCoeffBound (degX f₀) r * degX f₀ + 1
    have hM_pos : 0 < M := by
      have : 0 ≤ root2PolyCoeffBound (degX f₀) r * degX f₀ :=
        mul_nonneg (root2PolyCoeffBound_nonneg (degX f₀) r) (Nat.cast_nonneg (degX f₀))
      dsimp only [M]
      linarith
    have hαi_pos : 0 < |(α i : ℝ)| := by exact_mod_cast hα_pos i
    have hcoeff_eq :
        (Polynomial.C (α i : ℂ) * polyFromRoots (xTilde i)).coeff k -
          ((pExact i).coeff k : ℂ) =
          (α i : ℂ) * (polyFromRoots (xTilde i) - polyFromRoots (x i)).coeff k := by
      have hpZk : ((pExact i).coeff k : ℂ) =
          (Polynomial.C (α i : ℂ) * polyFromRoots (x i)).coeff k := by
        simpa using congrArg (fun q : ℂ[X] ↦ q.coeff k) (hpExact_roots i)
      rw [hpZk, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_sub, mul_sub]
    rw [hcoeff_eq, norm_mul, Complex.norm_intCast]
    have hnorm_le :
        |(α i : ℝ)| * ‖(polyFromRoots (xTilde i) - polyFromRoots (x i)).coeff k‖ ≤
          |(α i : ℝ)| * (M * δ) := by
      refine mul_le_mul_of_nonneg_left ?_ hαi_pos.le
      exact (norm_coeff_le_polySupNorm _ k).trans
        (hround hδ0 (hδ_lt i) (hxδ i) (hxr i))
    refine lt_of_le_of_lt hnorm_le ?_
    have hden_pos : 0 < 2 * |(α i : ℝ)| * M := by positivity
    have hlt : |(α i : ℝ)| * (M * δ) <
        |(α i : ℝ)| * (M * (1 / (2 * |(α i : ℝ)| * M))) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hδ_half i) hM_pos) hαi_pos
    refine lt_of_lt_of_eq hlt ?_
    field_simp [hαi_pos.ne', hM_pos.ne']
  let gQ : Fin (degY f₀ + 2) → ℚ[X] := fun i ↦ (g i).map (Int.castRingHom ℚ)
  have hdegg : ∀ i, (gQ i).natDegree ≤ degX f₀ := by
    intro i
    dsimp only [gQ]
    rw [hg_eq i, hpExact_eval i]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [evalY_def, Polynomial.eval_eq_sum_range]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun d _ ↦ ?_⟩
    refine Polynomial.natDegree_mul_le.trans ?_
    have hpow : (Polynomial.C (y i) ^ d).natDegree = 0 := by
      rw [← Polynomial.C_pow, Polynomial.natDegree_C]
    rw [hpow, add_zero]
    by_cases hd_int : d ∈ f₀.support
    · have hcoeff_eq : (liftIntBivar f₀).coeff d = (f₀.coeff d).map (Int.castRingHom ℚ) := by
        simp [liftIntBivar_def]
      rw [hcoeff_eq, Polynomial.natDegree_map_eq_of_injective Int.cast_injective, degX_def]
      exact Finset.le_sup (f := fun e ↦ (f₀.coeff e).natDegree) hd_int
    · have h0 : (liftIntBivar f₀).coeff d = 0 := by
        simp [liftIntBivar_def, Polynomial.notMem_support_iff.mp hd_int]
      simp [h0]
  have hdegHat : degY (lagrangeBivariateInterp y gQ lam) ≤ degY f₀ :=
    degY_lagrangeBivariateInterp_le_of_scaling hy hdegg lam hscale
  let lamStar : Fin (degY f₀ + 2) → ℚ := fun i ↦ (cNode i)⁻¹
  have hlamStar : ∀ i, lamStar i ≠ 0 := fun i ↦ inv_ne_zero (hcNode i)
  have hevalStar : ∀ i : Fin (degY f₀ + 2),
      evalY (y i) (liftIntBivar f₀) = Polynomial.C (lamStar i) * gQ i := by
    intro i
    dsimp only [gQ, lamStar]
    rw [hg_eq i, hpExact_eval i, ← mul_assoc, ← Polynomial.C_mul,
      inv_mul_cancel₀ (hcNode i), map_one, one_mul]
  have hdegY_lift : degY (liftIntBivar f₀) ≤ degY f₀ := by
    rw [degY_liftIntBivar]
  obtain ⟨c, _, hfHat_eq⟩ :=
    prop_two_unique_up_to_scalar hdegY_lift colIdx hlin hy hlamStar hevalStar lam hdegHat
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, map_zero, map_zero, zero_mul] at hfHat_eq
    exact hne_zero hfHat_eq
  exact normalize_primPartIntBivar_eq_of_eq_smul hf₀_prim hc_ne hfHat_eq

/-- **Algorithm 3 (`Fac`, full product reconstruction)**: if `F = u * ∏ s : Fin r, fac s` in
`Polynomial ℤ[X]` with `IsUnit u` and each `fHat s` satisfies
`normalize (fHat s) = normalize (fac s)`, then `∏ s : Fin r, fHat s` equals `±F` in
`Polynomial ℤ[X]`. -/
theorem fac_reconstruct_factorization {r : ℕ} {F : Polynomial ℤ[X]}
    {u : Polynomial ℤ[X]} (hu : IsUnit u) (fac fHat : Fin r → Polynomial ℤ[X])
    (hfac : F = u * ∏ s : Fin r, fac s)
    (hrec : ∀ s : Fin r, normalize (fHat s) = normalize (fac s)) :
    normalize (∏ s : Fin r, fHat s) = normalize F ∧
      (F = ∏ s : Fin r, fHat s ∨ F = -∏ s : Fin r, fHat s) := by
  have hassoc_prod : ∀ (t : Finset (Fin r)),
      Associated (∏ s ∈ t, fHat s) (∏ s ∈ t, fac s) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact (normalize_eq_normalize_iff_associated.mp (hrec a)).mul_mul ih
  have hassoc_F : Associated (∏ s : Fin r, fHat s) F := by
    rw [hfac]
    exact (hassoc_prod Finset.univ).trans (associated_unit_mul_left _ _ hu).symm
  have hnorm : normalize (∏ s : Fin r, fHat s) = normalize F :=
    normalize_eq_normalize_iff_associated.mpr hassoc_F
  exact ⟨hnorm, (assoc_intBivar_eq_or_neg hnorm).imp Eq.symm (fun h ↦ by rw [h, neg_neg])⟩

end FactorizationAlgorithm

/-! ## Worked Example 6.2: `f(x, y) = (x y - 2)(x^2 + y^2 - 1)` -/

section WorkedExampleSixTwo

/-- First factor `x y - 2` of Worked Example 6.2 (Section 6.2, lines 876–906). -/
noncomputable def exampleSixTwoHyperbola : Polynomial ℤ[X] :=
  liftX X * liftY X - 2

/-- Second factor `x^2 + y^2 - 1` of Worked Example 6.2 (Section 6.2, lines 876–906). -/
noncomputable def exampleSixTwoCircle : Polynomial ℤ[X] :=
  liftX (X ^ 2) + liftY (X ^ 2) - 1

/-- Bivariate polynomial `f(x, y) = (x y - 2)(x^2 + y^2 - 1)` of Worked Example 6.2. -/
noncomputable def exampleSixTwoF : Polynomial ℤ[X] :=
  exampleSixTwoHyperbola * exampleSixTwoCircle

theorem exampleSixTwoF_def :
    exampleSixTwoF = (liftX X * liftY X - 2) * (liftX (X ^ 2) + liftY (X ^ 2) - 1) :=
  rfl

private lemma coeff_C_sq {R : Type*} [Semiring R] (a : R) (k : ℕ) :
    (Polynomial.C a ^ 2).coeff k = if k = 0 then a ^ 2 else 0 := by
  rw [sq, ← Polynomial.C_mul, Polynomial.coeff_C, ← sq]

/-- Specialization at `y₀ = 97 / 101` (Section 6.2, lines 881–887):
`101^2 (x^2 + (97/101)^2 - 1) = 10201 x^2 - 792`,
`101 (x (97/101) - 2) = 97 x - 202`, and
`101^3 f(x, 97/101) = (97 x - 202)(10201 x^2 - 792)`. -/
theorem exampleSixTwo_evalY_97_101 :
    evalY (97 / 101 : ℚ) (liftIntBivar exampleSixTwoCircle) =
        Polynomial.C (1 / 101 ^ 2 : ℚ) * (10201 * X ^ 2 - 792) ∧
      evalY (97 / 101 : ℚ) (liftIntBivar exampleSixTwoHyperbola) =
        Polynomial.C (1 / 101 : ℚ) * (97 * X - 202) ∧
      evalY (97 / 101 : ℚ) (liftIntBivar exampleSixTwoF) =
        Polynomial.C (1 / 101 ^ 3 : ℚ) * ((97 * X - 202) * (10201 * X ^ 2 - 792)) := by
  have hcircle : evalY (97 / 101 : ℚ) (liftIntBivar exampleSixTwoCircle) =
      Polynomial.C (1 / 101 ^ 2 : ℚ) * (10201 * X ^ 2 - 792) := by
    ext k
    rcases k with _ | _ | _ | k <;>
      simp [exampleSixTwoCircle, liftIntBivar_def, liftX_def, liftY_def, evalY_def,
        Polynomial.coeff_one, coeff_C_sq]
    all_goals norm_num
  have hhyper : evalY (97 / 101 : ℚ) (liftIntBivar exampleSixTwoHyperbola) =
      Polynomial.C (1 / 101 : ℚ) * (97 * X - 202) := by
    ext k
    rcases k with _ | _ | k <;>
      simp [exampleSixTwoHyperbola, liftIntBivar_def, liftX_def, liftY_def, evalY_def,
        Polynomial.coeff_C, Polynomial.coeff_X]
    all_goals norm_num
  refine ⟨hcircle, hhyper, ?_⟩
  rw [exampleSixTwoF, liftIntBivar_mul, evalY_mul, hhyper, hcircle]
  calc Polynomial.C (1 / 101 : ℚ) * (97 * X - 202) *
        (Polynomial.C (1 / 101 ^ 2 : ℚ) * (10201 * X ^ 2 - 792))
      = (Polynomial.C (1 / 101 : ℚ) * Polynomial.C (1 / 101 ^ 2 : ℚ)) *
          ((97 * X - 202) * (10201 * X ^ 2 - 792)) := by ring
    _ = Polynomial.C (1 / 101 ^ 3 : ℚ) * ((97 * X - 202) * (10201 * X ^ 2 - 792)) := by
        rw [← Polynomial.C_mul]
        norm_num

/-- Both minimal polynomials `-202 + 97 x` and `-792 + 10201 x^2` returned by `miniPoly` at
`y₀ = 97 / 101` are irreducible in `ℚ[X]` (Section 6.2, lines 884–885). -/
theorem exampleSixTwo_irreducible_slice_factors :
    Irreducible (97 * X - 202 : ℚ[X]) ∧ Irreducible (10201 * X ^ 2 - 792 : ℚ[X]) := by
  refine ⟨?_, ?_⟩
  · refine Polynomial.irreducible_of_degree_eq_one ?_
    compute_degree!
  · set P : ℚ[X] := 10201 * X ^ 2 - 792
    have hP_deg : P.natDegree = 2 := by
      dsimp only [P]
      compute_degree!
    rw [irreducible_iff]
    refine ⟨?_, ?_⟩
    · intro hu
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro a b hab
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hab
        have h2 : P.coeff 2 = 10201 := by
          dsimp only [P]; simp [Polynomial.coeff_X_pow]
        rw [hab] at h2
        norm_num at h2
      have hb0 : b ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hab
        have h2 : P.coeff 2 = 10201 := by
          dsimp only [P]; simp [Polynomial.coeff_X_pow]
        rw [hab] at h2
        norm_num at h2
      have hdeg_add : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hP_deg]
      by_cases ha1 : a.natDegree = 0
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha1, Polynomial.isUnit_C]
        have hlc : a.coeff 0 ≠ 0 := by
          have h := Polynomial.leadingCoeff_ne_zero.mpr ha0
          rw [Polynomial.leadingCoeff, ha1] at h
          exact h
        exact isUnit_iff_ne_zero.mpr hlc
      · by_cases hb1 : b.natDegree = 0
        · right
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb1, Polynomial.isUnit_C]
          have hlc : b.coeff 0 ≠ 0 := by
            have h := Polynomial.leadingCoeff_ne_zero.mpr hb0
            rw [Polynomial.leadingCoeff, hb1] at h
            exact h
          exact isUnit_iff_ne_zero.mpr hlc
        · exfalso
          have ha_deg1 : a.natDegree = 1 := by omega
          let r : ℚ := -(a.coeff 0 / a.coeff 1)
          have ha_lc : a.coeff 1 ≠ 0 := by
            rw [← ha_deg1]
            exact Polynomial.leadingCoeff_ne_zero.mpr ha0
          have ha_eval : a.eval r = 0 := by
            rw [Polynomial.eval_eq_sum_range' (by omega : a.natDegree < 2),
              Finset.sum_range_succ, Finset.sum_range_one]
            simp only [pow_zero, mul_one, pow_one, r]
            field_simp [ha_lc]
            ring
          have hP_eval : P.eval r = 0 := by
            rw [hab, Polynomial.eval_mul, ha_eval, zero_mul]
          dsimp only [P] at hP_eval
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
            Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero] at hP_eval
          have hsq : (101 * r) ^ 2 = 792 := by linarith
          have hden1 : (101 * r).den = 1 := by
            have hden_sq : ((101 * r) ^ 2).den = (101 * r).den ^ 2 := by
              rw [sq, sq, Rat.mul_self_den]
            rw [hsq] at hden_sq
            norm_num at hden_sq
            nlinarith
          set m : ℤ := (101 * r).num
          have hm_eq : (101 * r) = (m : ℚ) := by
            rw [← Rat.num_div_den (101 * r), hden1]
            simp [m]
          rw [hm_eq] at hsq
          have hm_int : m ^ 2 = 792 := by exact_mod_cast hsq
          rcases le_or_gt m 28 with hm_le | hm_gt
          · rcases le_or_gt m (-29) with hm_le2 | hm_gt2
            · nlinarith
            · interval_cases m <;> norm_num at hm_int
          · nlinarith

/-- **Worked Example 6.2 (`x^2 + y^2 - 1` reconstruction, lines 892–900)**:
for bidegree `[2, 2]`, `μ = minExtraNodes 2 2 = 4` extra nodes give 5 nodes
`[97/101, 1, 104/101, 123/101, 129/101]`, specializations
`[-792 + 10201 x^2, x^2, 615 + 10201 x^2, 4928 + 10201 x^2, 6440 + 10201 x^2]`, and scaling
constants `[1, 10201, 1, 1, 1]`, recovering `10201 (x^2 + y^2 - 1)` and primitive factor
`x^2 + y^2 - 1`. -/
theorem exampleSixTwo_circle_reconstruct :
    let y : Fin 5 → ℚ := ![97 / 101, 1, 104 / 101, 123 / 101, 129 / 101]
    let g : Fin 5 → ℚ[X] :=
      ![-792 + 10201 * X ^ 2, X ^ 2, 615 + 10201 * X ^ 2,
        4928 + 10201 * X ^ 2, 6440 + 10201 * X ^ 2]
    let lam : Fin 5 → ℚ := ![1, 10201, 1, 1, 1]
    minExtraNodes 2 2 = 4 ∧
      lagrangeBivariateInterp y g lam =
        Polynomial.C (Polynomial.C 10201) * liftIntBivar exampleSixTwoCircle ∧
      normalize (primPartIntBivar (lagrangeBivariateInterp y g lam)) =
        normalize exampleSixTwoCircle := by
  intro y g lam
  have hmu : minExtraNodes 2 2 = 4 := by
    rw [minExtraNodes_def, Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have hy : Function.Injective y := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [y] at h ⊢ <;> norm_num at h
  have hinterp : lagrangeBivariateInterp y g lam =
      Polynomial.C (Polynomial.C 10201) * liftIntBivar exampleSixTwoCircle := by
    refine eq_of_evalY_eq_on_nodes hy (degY_lagrangeBivariateInterp_le_k hy g _) ?_ fun i ↦ ?_
    · rw [degY_def, Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro d hd
      have hd2 : d ≠ 2 := by omega
      ext k
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, liftIntBivar_def, Polynomial.coeff_map,
        Polynomial.coe_mapRingHom, Polynomial.coeff_map]
      simp only [exampleSixTwoCircle, liftX_def, liftY_def, Polynomial.coeff_sub,
        Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_one, Polynomial.coeff_zero]
      split_ifs <;> simp_all
    · rw [evalY_lagrangeBivariateInterp hy g lam i]
      fin_cases i
      · ext k
        rcases k with _ | _ | _ | k <;>
          simp [y, g, lam, exampleSixTwoCircle, liftIntBivar_def, liftX_def, liftY_def,
            evalY_def, Polynomial.coeff_one, coeff_C_sq]
        norm_num
      · ext k
        rcases k with _ | _ | _ | k <;>
          simp [y, g, lam, exampleSixTwoCircle, liftIntBivar_def, liftX_def, liftY_def,
            evalY_def]
      · ext k
        rcases k with _ | _ | _ | k <;>
          simp [y, g, lam, exampleSixTwoCircle, liftIntBivar_def, liftX_def, liftY_def,
            evalY_def, Polynomial.coeff_one, coeff_C_sq]
        norm_num
      · ext k
        rcases k with _ | _ | _ | k <;>
          simp [y, g, lam, exampleSixTwoCircle, liftIntBivar_def, liftX_def, liftY_def,
            evalY_def, Polynomial.coeff_one, coeff_C_sq]
        norm_num
      · ext k
        rcases k with _ | _ | _ | k <;>
          simp [y, g, lam, exampleSixTwoCircle, liftIntBivar_def, liftX_def, liftY_def,
            evalY_def, Polynomial.coeff_one, coeff_C_sq]
        norm_num
  have hprim : exampleSixTwoCircle.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_content_eq_one]
    have hcoeff2 : exampleSixTwoCircle.coeff 2 = 1 := by
      ext k
      rcases k with _ | k <;>
        simp [exampleSixTwoCircle, liftX_def, liftY_def, Polynomial.coeff_one, -map_pow]
    have hdvd : exampleSixTwoCircle.content ∣ 1 := by
      rw [← hcoeff2]
      exact Polynomial.content_dvd_coeff 2
    rw [← normalize_content]
    exact normalize_eq_one.mpr (isUnit_iff_dvd_one.mpr hdvd)
  exact ⟨hmu, hinterp,
    (normalize_primPartIntBivar_eq_of_eq_smul hprim (by norm_num) hinterp).1⟩

/-- **Worked Example 6.2 (`x y - 2` reconstruction, lines 903–906)**:
for bidegree `[1, 1]`, `μ = minExtraNodes 2 1 = 2` extra nodes give 3 nodes
`[97/101, 1, 104/101]`, specializations `[-202 + 97 x, x - 2, -101 + 52 x]`, and scaling
constants `[1/2, 101/2, 1]`, recovering `(101/2) (x y - 2)` and primitive factor `x y - 2`. -/
theorem exampleSixTwo_hyperbola_reconstruct :
    let y : Fin 3 → ℚ := ![97 / 101, 1, 104 / 101]
    let g : Fin 3 → ℚ[X] := ![-202 + 97 * X, X - 2, -101 + 52 * X]
    let lam : Fin 3 → ℚ := ![1 / 2, 101 / 2, 1]
    minExtraNodes 2 1 = 2 ∧
      lagrangeBivariateInterp y g lam =
        Polynomial.C (Polynomial.C (101 / 2)) * liftIntBivar exampleSixTwoHyperbola ∧
      normalize (primPartIntBivar (lagrangeBivariateInterp y g lam)) =
        normalize exampleSixTwoHyperbola := by
  intro y g lam
  have hmu : minExtraNodes 2 1 = 2 := by
    rw [minExtraNodes_def, Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have hy : Function.Injective y := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [y] at h ⊢ <;> norm_num at h
  have hinterp : lagrangeBivariateInterp y g lam =
      Polynomial.C (Polynomial.C (101 / 2)) * liftIntBivar exampleSixTwoHyperbola := by
    refine eq_of_evalY_eq_on_nodes hy (degY_lagrangeBivariateInterp_le_k hy g _) ?_ fun i ↦ ?_
    · rw [degY_def, Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro d hd
      have hd1 : d ≠ 1 := by omega
      have hd0 : d ≠ 0 := by omega
      ext k
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, liftIntBivar_def, Polynomial.coeff_map,
        Polynomial.coe_mapRingHom, Polynomial.coeff_map]
      simp [exampleSixTwoHyperbola, liftX_def, liftY_def, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_of_ne_one hd1, Finsupp.single_eq_of_ne hd0]
    · rw [evalY_lagrangeBivariateInterp hy g lam i]
      fin_cases i <;>
        · ext k
          rcases k with _ | _ | k <;>
            simp [y, g, lam, exampleSixTwoHyperbola, liftIntBivar_def, liftX_def, liftY_def,
              evalY_def, Polynomial.coeff_C, Polynomial.coeff_X]
          all_goals norm_num
  have hprim : exampleSixTwoHyperbola.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_content_eq_one]
    have hcoeff0 : exampleSixTwoHyperbola.coeff 0 = -2 := by
      ext k
      rcases k with _ | k <;>
        simp [exampleSixTwoHyperbola, liftX_def, liftY_def, Polynomial.coeff_C]
    have hcoeff1 : exampleSixTwoHyperbola.coeff 1 = X := by
      ext k
      rcases k with _ | _ | k <;>
        simp [exampleSixTwoHyperbola, liftX_def, liftY_def, Polynomial.coeff_X]
    have hdvd0 : exampleSixTwoHyperbola.content ∣ (-2 : ℤ[X]) := by
      rw [← hcoeff0]
      exact Polynomial.content_dvd_coeff 0
    have hdvd1 : exampleSixTwoHyperbola.content ∣ (X : ℤ[X]) := by
      rw [← hcoeff1]
      exact Polynomial.content_dvd_coeff 1
    have hdeg0 : exampleSixTwoHyperbola.content.natDegree ≤ 0 := by
      have h := Polynomial.natDegree_le_of_dvd hdvd0 (by norm_num)
      simpa using h
    rw [Polynomial.eq_C_of_natDegree_le_zero hdeg0] at hdvd1 ⊢
    obtain ⟨q, hq⟩ := hdvd1
    have h1 : exampleSixTwoHyperbola.content.coeff 0 ∣ (1 : ℤ) :=
      ⟨q.coeff 1, by simpa [Polynomial.coeff_C_mul] using congrArg (fun p : ℤ[X] ↦ p.coeff 1) hq⟩
    have hnorm1 : normalize (Polynomial.C (exampleSixTwoHyperbola.content.coeff 0)) = 1 :=
      normalize_eq_one.mpr (Polynomial.isUnit_C.mpr (isUnit_iff_dvd_one.mpr h1))
    rw [← Polynomial.eq_C_of_natDegree_le_zero hdeg0, normalize_content,
      Polynomial.eq_C_of_natDegree_le_zero hdeg0] at hnorm1
    exact hnorm1
  exact ⟨hmu, hinterp,
    (normalize_primPartIntBivar_eq_of_eq_smul hprim (by norm_num) hinterp).1⟩

end WorkedExampleSixTwo

end Papers.arxiv_1008_3596
