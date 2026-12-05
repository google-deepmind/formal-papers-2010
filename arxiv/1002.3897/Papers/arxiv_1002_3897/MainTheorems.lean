module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keomkyo Seo, "Sphere-foliated minimal and
   constant mean curvature hypersurfaces in product spaces", arXiv:1002.3897,
   https://arxiv.org/abs/1002.3897. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1002_3897.PolynomialRigidity
public import Papers.arxiv_1002_3897.ProductDivergence

import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Main Classification Theorems for Sphere-Foliated CMC Hypersurfaces in `ℍⁿ × ℝ` and `ℍⁿ ×₁ ℝ`

This module establishes the main classification theorems of Keomkyo Seo (`arXiv:1002.3897v1`):
every preconnected `n`-dimensional constant mean curvature (`H ≠ 0, n ≥ 2`) or minimal
(`H = 0, n ≥ 3`) hypersurface foliated by `(n - 1)`-dimensional hyperbolic spheres in parallel
horizontal hyperplanes is rotationally symmetric about a vertical geodesic, in both the
Riemannian product `ℍⁿ × ℝ` (Theorem 2.1) and the Lorentzian product `ℍⁿ ×₁ ℝ` (Theorem 3.1, for
spacelike hypersurfaces).

## Main declarations

* `Papers.«arxiv-1002.3897».riemannian_sphere_foliated_isRotationallySymmetric`: **Theorem 2.1**,
  rotational symmetry of sphere-foliated CMC (`H ≠ 0, n ≥ 2`) and minimal (`H = 0, n ≥ 3`)
  hypersurfaces in the Riemannian product `ℍⁿ × ℝ`.
* `Papers.«arxiv-1002.3897».no_nonrotational_minimal_sphere_foliated`: **Remark** (Section 2,
  lines 246–254), nonexistence of non-rotationally-symmetric minimal sphere-foliated hypersurfaces
  in `ℍⁿ × ℝ` for `n ≥ 3`.
* `Papers.«arxiv-1002.3897».sphereDivergencePoly_dim_two_linear_coeff_zero`: algebraic explanation
  for why the `x_n` coefficient vanishes identically at `n = 2` (matching Hauswirth's
  non-rotational Riemann-type minimal surfaces in `ℍ² × ℝ`).
* `Papers.«arxiv-1002.3897».lorentzian_normalized_divergence_sphereLevelFunction_zero_center`:
  repaired zero-center Lorentzian divergence identity corresponding to equation `(3.2)`.
* `Papers.«arxiv-1002.3897».printedLorentzianEq32Poly`: exact cubic polynomial inside `[...]^2`
  printed in equation `(3.2)` of `arXiv:1002.3897v1` (disproved on a concrete spacelike rotational
  CMC hypersurface in `Papers.«arxiv-1002.3897».LorentzianWitness`).
* `Papers.«arxiv-1002.3897».lorentzian_sphere_foliated_isRotationallySymmetric`: **Theorem 3.1**
  (Section 3, lines 349–355), rotational symmetry of spacelike sphere-foliated CMC (`H ≠ 0, n ≥ 2`)
  and minimal (`H = 0, n ≥ 3`) hypersurfaces in the Lorentzian product `ℍⁿ ×₁ ℝ`.

## Source correspondence

* `arXiv:1002.3897v1`, Section 2: Theorem 2.1 (lines 127–133) and Remark (lines 246–254).
* `arXiv:1002.3897v1`, Section 3: Equation `(3.2)` (lines 321–326) and Theorem 3.1
  (lines 349–355).

## Formalization notes

Equation `(3.2)` (Section 3 of `arXiv:1002.3897v1`) has sign and coefficient typos in the
polynomial inside `[...]^2`; see `## Formalization Notes` in `Papers/arxiv-1002.3897/README.md`
and `lorentzian_normalized_divergence_sphereLevelFunction_zero_center`. Theorem 3.1 remains true.
-/

public section

namespace Papers.arxiv_1002_3897

open Bundle CovariantDerivative FiberBundle Function Manifold Metric Module Set Topology
open TauCeti TauCeti.UpperHalfSpace
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

/-! ### 1. Shared Geometric Helper Lemmas -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- Any point `(y, xn) : E × ℝ` on the sphere `‖y‖² + (xn - k)² = r²` with `0 ≤ r < k` has
strictly positive height `0 < xn`. -/
private theorem height_pos_of_sq_add_sub_sq_eq {y : E} {k r xn : ℝ}
    (hr : 0 ≤ r) (hrk : r < k) (hsph : ‖y‖ ^ 2 + (xn - k) ^ 2 = r ^ 2) : 0 < xn := by
  have hsq : (xn - k) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg ‖y‖]
  have habs : |xn - k| ≤ r := by
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr] at h1
    exact h1
  linarith [(abs_le.mp habs).1]

omit [InnerProductSpace ℝ E] in
/-- On an open height neighborhood `J` where `horizontalSlice φ t = euclideanUpperSphere ...`,
the composition `sphereLevelFunction c k r ∘ φ` vanishes identically in a neighborhood of any
point `p : M` with `(φ p).2 ∈ J`. -/
private theorem sphereLevelFunction_comp_eventuallyEq_zero
    {M : Type*} [TopologicalSpace M]
    {φ : M → UpperHalfSpace E × ℝ} (hφ_cont : Continuous φ)
    {J : Set ℝ} {c : ℝ → E} {k r : ℝ → ℝ} (hJ : IsOpen J)
    (hslice : ∀ t ∈ J, horizontalSlice φ t = euclideanUpperSphere (c t) (k t) (r t))
    {p : M} (hp : (φ p).2 ∈ J) :
    (sphereLevelFunction c k r ∘ φ) =ᶠ[𝓝 p] 0 := by
  have hU : (Prod.snd ∘ φ) ⁻¹' J ∈ 𝓝 p :=
    (hJ.preimage (continuous_snd.comp hφ_cont)).mem_nhds hp
  filter_upwards [hU] with q hq
  change sphereLevelFunction c k r (φ q) = 0
  rw [sphereLevelFunction_eq_zero_iff, ← hslice (φ q).2 hq, mem_horizontalSlice_iff]
  exact ⟨q, rfl⟩

/-- Dimension identity `Module.finrank ℝ (WithLp 2 (E × ℝ)) = Module.finrank ℝ E + 1`. -/
private theorem finrank_upperHalfSpace_model [FiniteDimensional ℝ E] :
    Module.finrank ℝ (WithLp 2 (E × ℝ)) = Module.finrank ℝ E + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- On an open set `J`, if `f : ℝ → F` is `C^∞`, then `f` is `C^2` on `J` and differentiable at
every `t ∈ J`. -/
private theorem differentiableAt_of_contDiffOn_top {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {J : Set ℝ} (hJ : IsOpen J) (hf : ContDiffOn ℝ ∞ f J)
    {t : ℝ} (ht : t ∈ J) : DifferentiableAt ℝ f t :=
  (hf.differentiableOn (by simp)).differentiableAt (hJ.mem_nhds ht)

end Helpers

/-! ### 2. Riemannian Classification Theorem (Theorem 2.1 and Remark) -/

section RiemannianMain

/-- **Theorem 2.1** (`arXiv:1002.3897v1`, Section 2, lines 127–133).
Let `φ : M → UpperHalfSpace E × ℝ` be an `n`-dimensional preconnected constant mean curvature
hypersurface (`H ≠ 0` with `n ≥ 2`, or `H = 0` with `n ≥ 3`) in the Riemannian product
`ℍⁿ × ℝ`, foliated by `(n - 1)`-dimensional hyperbolic spheres in parallel horizontal hyperplanes.
Then `φ` is rotationally symmetric about a vertical geodesic `{p₀} × ℝ`. -/
theorem riemannian_sphere_foliated_isRotationallySymmetric
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M} [I_M.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
    [T2Space M] [PreconnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    {φ : M → UpperHalfSpace E × ℝ}
    (hφ : IsIsometricImmersion I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) ∞ φ)
    (hfol : IsHorizontallySphereFoliated I_M φ)
    {ν : Π p : M, TangentSpace (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) (φ p)}
    (hν_orth : ∀ p : M,
      ν p ∈ (LinearMap.range
        (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p).toLinearMap)ᗮ)
    (hν_unit : ∀ p : M, ‖ν p‖ = 1)
    {H : ℝ}
    (hH_eq : ∀ p : M,
      riemannianMeanCurvature I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p (ν p) = H)
    (hH : (H ≠ 0 ∧ 2 ≤ Module.finrank ℝ E_M) ∨ (H = 0 ∧ 3 ≤ Module.finrank ℝ E_M)) :
    IsRotationallySymmetric φ := by
  by_cases hM : Nonempty M
  · have : Nonempty M := hM
    let I_P := 𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)
    have hdim_M : Module.finrank ℝ E_M = Module.finrank ℝ E + 1 := by
      rw [hfol.finrank_eq, finrank_upperHalfSpace_model]
    have hE_pos : 1 ≤ Module.finrank ℝ E := by
      rcases hH with ⟨_, h2⟩ | ⟨_, h3⟩ <;> omega
    have hdim_pos : 1 ≤ Module.finrank ℝ E_M := by omega
    have hcodim : Module.finrank ℝ (WithLp 2 (E × ℝ) × ℝ) = Module.finrank ℝ E_M + 1 := by
      rw [Module.finrank_prod, Module.finrank_self, hfol.finrank_eq]
    have hH' : (H ≠ 0 ∧ 2 ≤ Module.finrank ℝ E + 1) ∨ (H = 0 ∧ 3 ≤ Module.finrank ℝ E + 1) := by
      rwa [← hdim_M]
    refine isRotationallySymmetric_of_local_const_center hfol
      fun p₀ J c k r hJ ht₀ hc hk hr hkr hslice ↦ ?_
    set t₀ := (φ p₀).2
    have hkr₀ := hkr t₀ ht₀
    have hc2 : ContDiffOn ℝ 2 c J := hc.of_le (by simp)
    have hk2 : ContDiffOn ℝ 2 k J := hk.of_le (by simp)
    have hr2 : ContDiffOn ℝ 2 r J := hr.of_le (by simp)
    have hcd : DifferentiableAt ℝ c t₀ := differentiableAt_of_contDiffOn_top hJ hc ht₀
    have hkd : DifferentiableAt ℝ k t₀ := differentiableAt_of_contDiffOn_top hJ hk ht₀
    have hrd : DifferentiableAt ℝ r t₀ := differentiableAt_of_contDiffOn_top hJ hr ht₀
    have hf2 : ContMDiffOn I_P 𝓘(ℝ) 2 (sphereLevelFunction c k r) (univ ×ˢ J) :=
      contMDiffOn_sphereLevelFunction hc2 hk2 hr2
    have hφ2 : IsIsometricImmersion I_M I_P 2 φ := hφ.of_le (by simp)
    have hφ_cont : Continuous φ := hφ.contMDiff.continuous
    have hextr := eq_zero_of_meanCurvature_poly_on_sphere hE_pos
      (c' := deriv c t₀) (c'' := deriv (deriv c) t₀)
      (k := k t₀) (r := r t₀) (k' := deriv k t₀) (r' := deriv r t₀)
      (k'' := deriv (deriv k) t₀) (r'' := deriv (deriv r) t₀)
      (H := H) (ε := 1) hkr₀.1 hkr₀.2 hH' fun y xn hsph ↦ ?_
    · exact ⟨hextr.2, hextr.1⟩
    · have hxn_pos : 0 < xn := height_pos_of_sq_add_sub_sq_eq hkr₀.1.le hkr₀.2 hsph
      let x : UpperHalfSpace E := UpperHalfSpace.mk (WithLp.toLp 2 (y + c t₀, xn)) (by
        simpa using hxn_pos)
      have hx_sph : x ∈ euclideanUpperSphere (c t₀) (k t₀) (r t₀) := by
        rw [mem_euclideanUpperSphere_iff, UpperHalfSpace.coe_mk, UpperHalfSpace.height_mk]
        simpa [add_sub_cancel_right] using hsph
      have hx_slice : x ∈ horizontalSlice φ t₀ := by rwa [hslice t₀ ht₀]
      obtain ⟨p, hp⟩ := mem_horizontalSlice_iff.mp hx_slice
      have hp_snd : (φ p).2 = t₀ := by simp [hp]
      have hlevel : (sphereLevelFunction c k r ∘ φ) =ᶠ[𝓝 p] 0 :=
        sphereLevelFunction_comp_eventuallyEq_zero hφ_cont hJ hslice (hp_snd ▸ ht₀)
      have hgrad_ne : Manifold.mgradient I_P (sphereLevelFunction c k r) (φ p) ≠ 0 := by
        rw [hp]
        exact mgradient_sphereLevelFunction_ne_zero hcd hkd hrd hx_sph hkr₀.1
      have hf_diff : MDifferentiableAt I_P 𝓘(ℝ) (sphereLevelFunction c k r) (φ p) :=
        (hf2.contMDiffAt
          ((isOpen_univ.prod hJ).mem_nhds ⟨mem_univ _, hp_snd ▸ ht₀⟩)).mdifferentiableAt
          (by norm_num)
      have hsign := eq_or_eq_neg_of_unit_normal_codim_one hφ2 hcodim hf_diff hlevel hgrad_ne
        (hν_orth p) (hν_unit p)
      have hH_pm :
          riemannianMeanCurvature I_M I_P φ p
              (-(‖Manifold.mgradient I_P (sphereLevelFunction c k r) (φ p)‖⁻¹ •
                Manifold.mgradient I_P (sphereLevelFunction c k r) (φ p))) = H ∨
            riemannianMeanCurvature I_M I_P φ p
              (-(‖Manifold.mgradient I_P (sphereLevelFunction c k r) (φ p)‖⁻¹ •
                Manifold.mgradient I_P (sphereLevelFunction c k r) (φ p))) = -H := by
        rcases hsign with h1 | h2
        · left; rw [← h1, hH_eq p]
        · right
          rw [riemannianMeanCurvature_neg, ← h2, hH_eq p]
      have hdiv_mc := mul_riemannianMeanCurvature_eq_neg_divergence hφ2 hcodim hdim_pos
        (isOpen_univ.prod hJ) ⟨mem_univ _, hp_snd ▸ ht₀⟩ hf2 hlevel hgrad_ne
      have hdiv_poly := riemannian_normalized_divergence_sphereLevelFunction hJ hc2 hk2 hr2 ht₀
        hx_sph hkr₀.1
      dsimp only at hdiv_poly
      have hy_eq : (x : WithLp 2 (E × ℝ)).fst - c t₀ = y := by
        simp [x]
      have hxn_eq : height x = xn := by simp [x]
      rw [hy_eq, hxn_eq, finrank_upperHalfSpace_model] at hdiv_poly
      set n : ℕ := Module.finrank ℝ E + 1
      set A : ℝ := inner ℝ y (deriv c t₀) + (xn - k t₀) * deriv k t₀ + r t₀ * deriv r t₀
      set S2 : ℝ := 1 * r t₀ ^ 2 * xn ^ 2 + A ^ 2
      set S : ℝ := Real.sqrt (xn ^ 2 * r t₀ ^ 2 + A ^ 2)
      set P : ℝ := sphereDivergencePoly 1 n (k t₀) (r t₀) (deriv k t₀) (deriv r t₀)
        (deriv (deriv k) t₀) (deriv (deriv r) t₀) (‖deriv c t₀‖ ^ 2)
        (inner ℝ y (deriv c t₀)) (inner ℝ y (deriv (deriv c) t₀)) xn
      have hS2_nonneg : 0 ≤ xn ^ 2 * r t₀ ^ 2 + A ^ 2 := by positivity
      have hS_sq : S ^ 2 = S2 := by
        rw [Real.sq_sqrt hS2_nonneg]; dsimp only [S2]; ring
      have hH_sq : ((n : ℝ) * H) ^ 2 =
          (Manifold.divergence I_P (fun z ↦
            ‖Manifold.mgradient I_P (sphereLevelFunction c k r) z‖⁻¹ •
              Manifold.mgradient I_P (sphereLevelFunction c k r) z) (x, t₀)) ^ 2 := by
        have hn_eq : (Module.finrank ℝ E_M : ℝ) = (n : ℝ) := by exact_mod_cast hdim_M
        rw [hn_eq] at hdiv_mc
        rcases hH_pm with hpos | hneg
        · rw [hpos, hp] at hdiv_mc; rw [hdiv_mc, neg_sq]
        · rw [hneg, hp] at hdiv_mc
          have hEq : (n : ℝ) * H =
              Manifold.divergence I_P (fun z ↦
                ‖Manifold.mgradient I_P (sphereLevelFunction c k r) z‖⁻¹ •
                  Manifold.mgradient I_P (sphereLevelFunction c k r) z) (x, t₀) := by
            linarith [hdiv_mc]
          rw [hEq]
      have hP_sq : (n : ℝ) ^ 2 * H ^ 2 * S2 ^ 3 = P ^ 2 := by
        calc
          (n : ℝ) ^ 2 * H ^ 2 * S2 ^ 3
              = ((n : ℝ) * H) ^ 2 * (S ^ 2) ^ 3 := by rw [hS_sq]; ring
          _ = (S ^ 3 * Manifold.divergence I_P (fun z ↦
                ‖Manifold.mgradient I_P (sphereLevelFunction c k r) z‖⁻¹ •
                  Manifold.mgradient I_P (sphereLevelFunction c k r) z) (x, t₀)) ^ 2 := by
              rw [hH_sq]; ring
          _ = P ^ 2 := by rw [hdiv_poly]
      dsimp only
      simpa only [P, sphereDivergencePoly_def, S2, A, n] using hP_sq
  · rw [isRotationallySymmetric_def]
    refine ⟨UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by simp), fun _ _ p ↦ ?_⟩
    exact (hM ⟨p⟩).elim

/-- **Remark** (`arXiv:1002.3897v1`, Section 2, lines 246–254).
For `n ≥ 3`, there is no non-rotationally-symmetric minimal hypersurface foliated by
`(n - 1)`-dimensional spheres lying in parallel horizontal hyperplanes in `ℍⁿ × ℝ`. -/
theorem no_nonrotational_minimal_sphere_foliated
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M} [I_M.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
    [T2Space M] [PreconnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    {φ : M → UpperHalfSpace E × ℝ}
    (hφ : IsIsometricImmersion I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) ∞ φ)
    (hfol : IsHorizontallySphereFoliated I_M φ)
    {ν : Π p : M, TangentSpace (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) (φ p)}
    (hν_orth : ∀ p : M,
      ν p ∈ (LinearMap.range
        (mfderiv I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p).toLinearMap)ᗮ)
    (hν_unit : ∀ p : M, ‖ν p‖ = 1)
    (hn : 3 ≤ Module.finrank ℝ E_M) :
    ¬ ((∀ p : M,
          riemannianMeanCurvature I_M (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) φ p (ν p) = 0) ∧
        ¬ IsRotationallySymmetric φ) := by
  rintro ⟨hmin, hnotrot⟩
  exact hnotrot (riemannian_sphere_foliated_isRotationallySymmetric hφ hfol hν_orth hν_unit
    hmin (Or.inr ⟨rfl, hn⟩))

/-- **Algebraic sharpness at `n = 2, H = 0`** (illuminating the Remark in Section 2, lines 246–254):
when `n = 2`, the `x_n`-linear coefficient `k * (n - 2) * (u + r * r' - k * k') ^ 2` of
`sphereDivergencePoly` vanishes identically, so `x_n ^ 2` divides `sphereDivergencePoly` even when
`r * r' - k * k' ≠ 0` (consistent with Hauswirth's non-rotational minimal surfaces in `ℍ² × ℝ`). -/
theorem sphereDivergencePoly_dim_two_linear_coeff_zero
    (ε k r k' r' k'' r'' s u w xn : ℝ) :
    sphereDivergencePoly ε 2 k r k' r' k'' r'' s u w xn =
      ((ε * k * r ^ 2 + 2 * k' * r * r' - r ^ 2 * k'') * xn +
        (-2 * k * k' * r * r' + (k * k'' + k' ^ 2 + r' ^ 2 + s - w) * r ^ 2 -
          r ^ 3 * r'' + 2 * r * r' * u)) * xn ^ 2 := by
  rw [sphereDivergencePoly_def]
  push_cast
  ring

end RiemannianMain

/-! ### 3. Repaired Equation `(3.2)`, Printed Polynomial, and Theorem 3.1 -/

section LorentzianMain

/-- **Repaired zero-center Lorentzian normalized divergence identity**, corresponding to equation
`(3.2)` of `arXiv:1002.3897v1` with `c = 0`. -/
theorem lorentzian_normalized_divergence_sphereLevelFunction_zero_center
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k r : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hk : ContDiffOn ℝ 2 k J) (hr : ContDiffOn ℝ 2 r J)
    {x : UpperHalfSpace E} {t : ℝ} (ht : t ∈ J)
    (hsph : x ∈ euclideanUpperSphere (0 : E) (k t) (r t))
    (htimelike : 0 < -(height x ^ 2 * r t ^ 2) +
      ((height x - k t) * deriv k t + r t * deriv r t) ^ 2) :
    let xn : ℝ := height x
    let n : ℕ := Module.finrank ℝ (WithLp 2 (E × ℝ))
    let k' : ℝ := deriv k t
    let r' : ℝ := deriv r t
    let k'' : ℝ := deriv (deriv k) t
    let r'' : ℝ := deriv (deriv r) t
    let S_L : ℝ := Real.sqrt (-(xn ^ 2 * r t ^ 2) + (k' * xn + r t * r' - k t * k') ^ 2)
    let Z : Π z : UpperHalfSpace E × ℝ,
        TangentSpace (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) z :=
      fun z ↦ (Real.sqrt (-lorentzProductMetric z
        (lorentzGradient (sphereLevelFunction (0 : ℝ → E) k r) z)
        (lorentzGradient (sphereLevelFunction (0 : ℝ → E) k r) z)))⁻¹ •
        lorentzGradient (sphereLevelFunction (0 : ℝ → E) k r) z
    S_L ^ 3 * Manifold.divVec lorentzProductMetric.leviCivitaConnection Z (x, t) =
      (2 * r t * r' * k' + ((n : ℝ) - 2) * k t * k' ^ 2 -
          ((n : ℝ) - 1) * k t * r t ^ 2 - r t ^ 2 * k'') * xn ^ 3 +
        ((k' ^ 2 + r' ^ 2 - r t * r'' + k t * k'') * r t ^ 2 +
          2 * ((n : ℝ) - 3) * k t * k' * r t * r' -
          2 * ((n : ℝ) - 2) * k' ^ 2 * k t ^ 2) * xn ^ 2 +
        k t * ((n : ℝ) - 2) * (r t * r' - k t * k') ^ 2 * xn := by
  intro xn n k' r' k'' r'' S_L Z
  have hdc : deriv (0 : ℝ → E) t = 0 := deriv_const t (0 : E)
  have hdc2 : deriv (deriv (0 : ℝ → E)) t = 0 := by
    rw [show deriv (0 : ℝ → E) = 0 by ext s; exact deriv_const s (0 : E)]
    exact deriv_const t (0 : E)
  have htl' : 0 < -(height x ^ 2 * r t ^ 2) +
      (inner ℝ ((x : WithLp 2 (E × ℝ)).fst - (0 : ℝ → E) t) (deriv (0 : ℝ → E) t) +
        (height x - k t) * deriv k t + r t * deriv r t) ^ 2 := by
    simpa only [hdc, inner_zero_right, zero_add] using htimelike
  have h0 := lorentzian_normalized_divergence_sphereLevelFunction (c := (0 : ℝ → E)) hJ
    contDiffOn_const hk hr ht hsph htl'
  have hS_eq : Real.sqrt (-(xn ^ 2 * r t ^ 2) +
      (inner ℝ ((x : WithLp 2 (E × ℝ)).fst - (0 : ℝ → E) t) (deriv (0 : ℝ → E) t) +
        (xn - k t) * k' + r t * r') ^ 2) = S_L := by
    rw [hdc, inner_zero_right, zero_add]
    dsimp only [S_L]
    congr 1; ring
  dsimp only at h0
  rw [hS_eq, hdc, hdc2, norm_zero, zero_pow two_ne_zero, inner_zero_right,
    sphereDivergencePoly_def] at h0
  rw [h0]
  ring

/-- The cubic polynomial inside `[...]^2` on the right-hand side of equation `(3.2)` (Section 3,
lines 321–326 of `arXiv:1002.3897v1`) as printed in the source preprint. -/
def printedLorentzianEq32Poly (n : ℕ) (k r k' r' k'' r'' xn : ℝ) : ℝ :=
  (2 * r * r' * k' - ((n : ℝ) - 2) * k * k' ^ 2 -
      ((n : ℝ) - 1) * k * r ^ 2 + r ^ 2 * k'') * xn ^ 3 +
    ((k' ^ 2 + r' ^ 2 - r * r'' + k * k'') * r ^ 2 -
      2 * ((n : ℝ) - 1) * k * k' * r * r' +
      2 * ((n : ℝ) - 2) * k' ^ 2 * k ^ 2) * xn ^ 2 -
    k * ((n : ℝ) - 2) * (r * r' - k * k') ^ 2 * xn

/-- Definitional unfolding of `printedLorentzianEq32Poly`. -/
theorem printedLorentzianEq32Poly_def (n : ℕ) (k r k' r' k'' r'' xn : ℝ) :
    printedLorentzianEq32Poly n k r k' r' k'' r'' xn =
      (2 * r * r' * k' - ((n : ℝ) - 2) * k * k' ^ 2 -
          ((n : ℝ) - 1) * k * r ^ 2 + r ^ 2 * k'') * xn ^ 3 +
        ((k' ^ 2 + r' ^ 2 - r * r'' + k * k'') * r ^ 2 -
          2 * ((n : ℝ) - 1) * k * k' * r * r' +
          2 * ((n : ℝ) - 2) * k' ^ 2 * k ^ 2) * xn ^ 2 -
        k * ((n : ℝ) - 2) * (r * r' - k * k') ^ 2 * xn := by
  rfl

/-- Near a point `p : M` where `f` is `C²`, `f ∘ φ = 0` locally, and `∇^L f (φ p)` is strictly
timelike, the normalized negative gradient `-Z` is a local unit timelike normal field to `φ`. -/
private theorem eventually_isUnitTimelikeNormalAt_neg_normalized_lorentzGradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
    {φ : M → UpperHalfSpace E × ℝ} (hsp : IsSpacelikeHypersurface I_M φ)
    {f : UpperHalfSpace E × ℝ → ℝ} {U : Set (UpperHalfSpace E × ℝ)} {p : M}
    (hU : IsOpen U) (hpU : φ p ∈ U)
    (hf : ContMDiffOn (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 2 f U)
    (hlevel : (f ∘ φ) =ᶠ[𝓝 p] 0)
    (htimelike : lorentzProductMetric (φ p)
      (lorentzGradient f (φ p)) (lorentzGradient f (φ p)) < 0) :
    let Z : Π q : UpperHalfSpace E × ℝ,
        TangentSpace (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) q :=
      fun q ↦ (Real.sqrt (-lorentzProductMetric q
        (lorentzGradient f q) (lorentzGradient f q)))⁻¹ • lorentzGradient f q
    ∀ᶠ q in 𝓝 p, IsUnitTimelikeNormalAt I_M φ q (-Z) := by
  intro Z
  let I_P := 𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)
  let g := lorentzProductMetric (E := E)
  let G : Π q : UpperHalfSpace E × ℝ, TangentSpace I_P q := lorentzGradient f
  have hG_md_on : ∀ z ∈ U, MDifferentiableAt I_P I_P.tangent
      (fun y ↦ (⟨y, G y⟩ : TangentBundle I_P (UpperHalfSpace E × ℝ))) z :=
    fun z hz ↦ mdifferentiableAt_pseudoGradient g (hf.contMDiffAt (hU.mem_nhds hz))
  have hGG_cont : ContinuousAt (fun z ↦ -g z (G z) (G z)) (φ p) :=
    ((g.mdifferentiableAt_apply (hG_md_on (φ p) hpU) (hG_md_on (φ p) hpU)).neg).continuousAt
  have hφ_cont : Continuous φ := hsp.isImmersion.contMDiff.continuous
  have hU_ev : ∀ᶠ q in 𝓝 p, φ q ∈ U := (hU.preimage hφ_cont).mem_nhds hpU
  have hneg_ev : ∀ᶠ q in 𝓝 p, 0 < -g (φ q) (G (φ q)) (G (φ q)) :=
    (hGG_cont.comp hφ_cont.continuousAt).eventually (Ioi_mem_nhds (neg_pos.mpr htimelike))
  have hlevel_ev : ∀ᶠ q in 𝓝 p, (f ∘ φ) =ᶠ[𝓝 q] 0 := hlevel.eventuallyEq_nhds
  filter_upwards [hU_ev, hneg_ev, hlevel_ev] with q hqU hqpos hqlev
  have hGq_md : MDifferentiableAt I_P I_P.tangent
      (fun y ↦ (⟨y, G y⟩ : TangentBundle I_P (UpperHalfSpace E × ℝ))) (φ q) :=
    hG_md_on (φ q) hqU
  have hGGq_md : MDifferentiableAt I_P 𝓘(ℝ) (fun y ↦ -g y (G y) (G y)) (φ q) :=
    (g.mdifferentiableAt_apply hGq_md hGq_md).neg
  have hsq_pos : 0 < Real.sqrt (-g (φ q) (G (φ q)) (G (φ q))) := Real.sqrt_pos.mpr hqpos
  have hscale_md : MDifferentiableAt I_P 𝓘(ℝ)
      (fun y ↦ (Real.sqrt (-g y (G y) (G y)))⁻¹) (φ q) := by
    have hd : DifferentiableAt ℝ (fun u : ℝ ↦ (Real.sqrt u)⁻¹) (-g (φ q) (G (φ q)) (G (φ q))) :=
      ((Real.hasDerivAt_sqrt hqpos.ne').inv hsq_pos.ne').differentiableAt
    change MDifferentiableAt I_P 𝓘(ℝ)
      ((fun u : ℝ ↦ (Real.sqrt u)⁻¹) ∘ (fun y ↦ -g y (G y) (G y))) (φ q)
    exact hd.mdifferentiableAt.comp (φ q) hGGq_md
  have hZ_md : MDifferentiableAt I_P I_P.tangent
      (fun y ↦ (⟨y, Z y⟩ : TangentBundle I_P (UpperHalfSpace E × ℝ))) (φ q) :=
    hscale_md.smul_section hGq_md
  have hnegZ_md : MDifferentiableAt I_P I_P.tangent
      (fun y ↦ (⟨y, (-Z) y⟩ : TangentBundle I_P (UpperHalfSpace E × ℝ))) (φ q) := by
    have hsm : -Z = (-1 : ℝ) • Z := by ext y; simp
    rw [hsm]
    exact (mdifferentiableAt_const (c := (-1 : ℝ))).smul_section hZ_md
  refine ⟨hnegZ_md, ?_, ?_⟩
  · change g (φ q) (-((Real.sqrt (-g (φ q) (G (φ q)) (G (φ q))))⁻¹ • G (φ q)))
      (-((Real.sqrt (-g (φ q) (G (φ q)) (G (φ q))))⁻¹ • G (φ q))) = -1
    rw [map_neg, map_neg, neg_apply, neg_neg, map_smul, map_smul, smul_apply, smul_eq_mul,
      smul_eq_mul]
    have hsq := Real.sq_sqrt hqpos.le
    field_simp [hsq_pos.ne']
    linarith [hsq]
  · intro v
    have hf_diff : MDifferentiableAt I_P 𝓘(ℝ) f (φ q) :=
      (hf.contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by norm_num)
    have hφ_diff : MDifferentiableAt I_M I_P φ q :=
      (hsp.isImmersion.contMDiff.mdifferentiable (by simp)) q
    have hdfφ : mfderiv I_M 𝓘(ℝ, ℝ) (f ∘ φ) q = 0 :=
      ((hasMFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq hqlev).mfderiv
    have hGv : g (φ q) (G (φ q)) (mfderiv I_M I_P φ q v) = 0 := by
      rw [apply_pseudoGradient]
      change mfderiv I_P 𝓘(ℝ, ℝ) f (φ q) (mfderiv I_M I_P φ q v) = 0
      rw [← mfderiv_comp_apply q hf_diff hφ_diff v, hdfφ]
      rfl
    change g (φ q) (-((Real.sqrt (-g (φ q) (G (φ q)) (G (φ q))))⁻¹ • G (φ q)))
      (mfderiv I_M I_P φ q v) = 0
    rw [map_neg, neg_apply, map_smul, smul_apply, smul_eq_mul, hGv, mul_zero, neg_zero]

/-- **Theorem 3.1** (`arXiv:1002.3897v1`, Section 3, lines 349–355).
Let `φ : M → UpperHalfSpace E × ℝ` be an `n`-dimensional preconnected spacelike hypersurface with
constant mean curvature `H` (`H ≠ 0` with `n ≥ 2`, or `H = 0` with `n ≥ 3`) in the Lorentzian
product `ℍⁿ ×₁ ℝ`, foliated by `(n - 1)`-dimensional hyperbolic spheres in parallel horizontal
hyperplanes. Then `φ` is rotationally symmetric about a vertical geodesic `{p₀} × ℝ`. -/
theorem lorentzian_sphere_foliated_isRotationallySymmetric
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M} [I_M.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
    [PreconnectedSpace M]
    {φ : M → UpperHalfSpace E × ℝ}
    (hsp : IsSpacelikeHypersurface I_M φ)
    (hfol : IsHorizontallySphereFoliated I_M φ)
    {N : Π q : UpperHalfSpace E × ℝ,
      TangentSpace (𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)) q}
    (hN : ∀ p : M, IsUnitTimelikeNormalAt I_M φ p N)
    {H : ℝ}
    (hH_eq : ∀ p : M, lorentzianMeanCurvature hsp p N = H)
    (hH : (H ≠ 0 ∧ 2 ≤ Module.finrank ℝ E_M) ∨ (H = 0 ∧ 3 ≤ Module.finrank ℝ E_M)) :
    IsRotationallySymmetric φ := by
  by_cases hM : Nonempty M
  · have : Nonempty M := hM
    let I_P := 𝓘(ℝ, WithLp 2 (E × ℝ)).prod 𝓘(ℝ, ℝ)
    have hdim_M : Module.finrank ℝ E_M = Module.finrank ℝ E + 1 := by
      rw [hfol.finrank_eq, finrank_upperHalfSpace_model]
    have hE_pos : 1 ≤ Module.finrank ℝ E := by
      rcases hH with ⟨_, h2⟩ | ⟨_, h3⟩ <;> omega
    have hdim_pos : 1 ≤ Module.finrank ℝ E_M := by omega
    have hH' : (H ≠ 0 ∧ 2 ≤ Module.finrank ℝ E + 1) ∨ (H = 0 ∧ 3 ≤ Module.finrank ℝ E + 1) := by
      rwa [← hdim_M]
    refine isRotationallySymmetric_of_local_const_center hfol
      fun p₀ J c k r hJ ht₀ hc hk hr hkr hslice ↦ ?_
    set t₀ := (φ p₀).2
    have hkr₀ := hkr t₀ ht₀
    have hc2 : ContDiffOn ℝ 2 c J := hc.of_le (by simp)
    have hk2 : ContDiffOn ℝ 2 k J := hk.of_le (by simp)
    have hr2 : ContDiffOn ℝ 2 r J := hr.of_le (by simp)
    have hcd : DifferentiableAt ℝ c t₀ := differentiableAt_of_contDiffOn_top hJ hc ht₀
    have hkd : DifferentiableAt ℝ k t₀ := differentiableAt_of_contDiffOn_top hJ hk ht₀
    have hrd : DifferentiableAt ℝ r t₀ := differentiableAt_of_contDiffOn_top hJ hr ht₀
    have hf2 : ContMDiffOn I_P 𝓘(ℝ) 2 (sphereLevelFunction c k r) (univ ×ˢ J) :=
      contMDiffOn_sphereLevelFunction hc2 hk2 hr2
    have hφ_cont : Continuous φ := hsp.isImmersion.contMDiff.continuous
    have hextr := eq_zero_of_meanCurvature_poly_on_sphere hE_pos
      (c' := deriv c t₀) (c'' := deriv (deriv c) t₀)
      (k := k t₀) (r := r t₀) (k' := deriv k t₀) (r' := deriv r t₀)
      (k'' := deriv (deriv k) t₀) (r'' := deriv (deriv r) t₀)
      (H := H) (ε := -1) hkr₀.1 hkr₀.2 hH' fun y xn hsph ↦ ?_
    · exact ⟨hextr.2, hextr.1⟩
    · have hxn_pos : 0 < xn := height_pos_of_sq_add_sub_sq_eq hkr₀.1.le hkr₀.2 hsph
      let x : UpperHalfSpace E := UpperHalfSpace.mk (WithLp.toLp 2 (y + c t₀, xn)) (by
        simpa using hxn_pos)
      have hx_sph : x ∈ euclideanUpperSphere (c t₀) (k t₀) (r t₀) := by
        rw [mem_euclideanUpperSphere_iff, UpperHalfSpace.coe_mk, UpperHalfSpace.height_mk]
        simpa [add_sub_cancel_right] using hsph
      have hx_slice : x ∈ horizontalSlice φ t₀ := by rwa [hslice t₀ ht₀]
      obtain ⟨p, hp⟩ := mem_horizontalSlice_iff.mp hx_slice
      have hp_snd : (φ p).2 = t₀ := by simp [hp]
      have hlevel : (sphereLevelFunction c k r ∘ φ) =ᶠ[𝓝 p] 0 :=
        sphereLevelFunction_comp_eventuallyEq_zero hφ_cont hJ hslice (hp_snd ▸ ht₀)
      have hgrad_ne : lorentzGradient (sphereLevelFunction c k r) (φ p) ≠ 0 := by
        rw [hp]
        exact lorentzGradient_sphereLevelFunction_ne_zero hcd hkd hrd hx_sph hkr₀.1
      have hf_diff : MDifferentiableAt I_P 𝓘(ℝ) (sphereLevelFunction c k r) (φ p) :=
        (hf2.contMDiffAt
          ((isOpen_univ.prod hJ).mem_nhds ⟨mem_univ _, hp_snd ▸ ht₀⟩)).mdifferentiableAt
          (by norm_num)
      have htl := lorentzGradient_timelike_of_spacelike hsp hf_diff hlevel hgrad_ne
      let Z : Π z : UpperHalfSpace E × ℝ, TangentSpace I_P z :=
        fun z ↦ (Real.sqrt (-lorentzProductMetric z
          (lorentzGradient (sphereLevelFunction c k r) z)
          (lorentzGradient (sphereLevelFunction c k r) z)))⁻¹ •
          lorentzGradient (sphereLevelFunction c k r) z
      have hZ_norm : ∀ᶠ q in 𝓝 p, IsUnitTimelikeNormalAt I_M φ q (-Z) :=
        eventually_isUnitTimelikeNormalAt_neg_normalized_lorentzGradient hsp (isOpen_univ.prod hJ)
          ⟨mem_univ _, hp_snd ▸ ht₀⟩ hf2 hlevel htl
      have hH_pm := lorentzianMeanCurvature_eq_or_neg_of_isUnitTimelikeNormalAt hsp hdim_pos p
        (Filter.Eventually.of_forall hN) hZ_norm
      rw [hH_eq p] at hH_pm
      have hdiv_mc := mul_lorentzianMeanCurvature_eq_neg_divVec hsp hdim_pos
        (isOpen_univ.prod hJ) ⟨mem_univ _, hp_snd ▸ ht₀⟩ hf2 hlevel htl
      change (Module.finrank ℝ E_M : ℝ) * lorentzianMeanCurvature hsp p (-Z) =
        -Manifold.divVec lorentzProductMetric.leviCivitaConnection Z (φ p) at hdiv_mc
      rw [hp] at hdiv_mc
      have hy_eq : (x : WithLp 2 (E × ℝ)).fst - c t₀ = y := by simp [x]
      have hxn_eq : height x = xn := by simp [x]
      set n : ℕ := Module.finrank ℝ E + 1
      set A : ℝ := inner ℝ y (deriv c t₀) + (xn - k t₀) * deriv k t₀ + r t₀ * deriv r t₀
      have hquad := neg_lorentzProductMetric_lorentzGradient_sphereLevelFunction x hcd hkd hrd
      dsimp only at hquad
      rw [hy_eq, hxn_eq, hsph] at hquad
      have htl_pos : 0 < -(xn ^ 2 * r t₀ ^ 2) + A ^ 2 := by
        have h1 : 0 < -lorentzProductMetric (x, t₀)
            (lorentzGradient (sphereLevelFunction c k r) (x, t₀))
            (lorentzGradient (sphereLevelFunction c k r) (x, t₀)) := by
          rw [← hp]; exact neg_pos.mpr htl
        rw [hquad] at h1
        linarith
      have htl_poly : 0 < -(height x ^ 2 * r t₀ ^ 2) +
          (inner ℝ ((x : WithLp 2 (E × ℝ)).fst - c t₀) (deriv c t₀) +
            (height x - k t₀) * deriv k t₀ + r t₀ * deriv r t₀) ^ 2 := by
        simpa only [hy_eq, hxn_eq] using htl_pos
      have hdiv_poly := lorentzian_normalized_divergence_sphereLevelFunction hJ hc2 hk2 hr2 ht₀
        hx_sph htl_poly
      dsimp only at hdiv_poly
      rw [hy_eq, hxn_eq, finrank_upperHalfSpace_model] at hdiv_poly
      set S2 : ℝ := (-1 : ℝ) * r t₀ ^ 2 * xn ^ 2 + A ^ 2
      set S_L : ℝ := Real.sqrt (-(xn ^ 2 * r t₀ ^ 2) + A ^ 2)
      set P : ℝ := sphereDivergencePoly (-1) n (k t₀) (r t₀) (deriv k t₀) (deriv r t₀)
        (deriv (deriv k) t₀) (deriv (deriv r) t₀) (‖deriv c t₀‖ ^ 2)
        (inner ℝ y (deriv c t₀)) (inner ℝ y (deriv (deriv c) t₀)) xn
      have hS_sq : S_L ^ 2 = S2 := by
        rw [Real.sq_sqrt htl_pos.le]; dsimp only [S2]; ring
      have hH_sq : ((n : ℝ) * H) ^ 2 =
          (Manifold.divVec lorentzProductMetric.leviCivitaConnection Z (x, t₀)) ^ 2 := by
        have hn_eq : (Module.finrank ℝ E_M : ℝ) = (n : ℝ) := by exact_mod_cast hdim_M
        rw [hn_eq] at hdiv_mc
        rcases hH_pm with hpos | hneg
        · rw [hpos, hdiv_mc, neg_sq]
        · rw [hneg]
          have : (n : ℝ) * -lorentzianMeanCurvature hsp p (-Z) =
              Manifold.divVec lorentzProductMetric.leviCivitaConnection Z (x, t₀) := by linarith
          rw [this]
      have hP_sq : (n : ℝ) ^ 2 * H ^ 2 * S2 ^ 3 = P ^ 2 := by
        calc
          (n : ℝ) ^ 2 * H ^ 2 * S2 ^ 3
              = ((n : ℝ) * H) ^ 2 * (S_L ^ 2) ^ 3 := by rw [hS_sq]; ring
          _ = (S_L ^ 3 *
                Manifold.divVec lorentzProductMetric.leviCivitaConnection Z (x, t₀)) ^ 2 := by
              rw [hH_sq]; ring
          _ = P ^ 2 := by rw [hdiv_poly]
      dsimp only
      simpa only [P, sphereDivergencePoly_def, S2, A, n] using hP_sq
  · rw [isRotationallySymmetric_def]
    refine ⟨UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) (by simp), fun _ _ p ↦ ?_⟩
    exact (hM ⟨p⟩).elim

end LorentzianMain

end

end Papers.arxiv_1002_3897
