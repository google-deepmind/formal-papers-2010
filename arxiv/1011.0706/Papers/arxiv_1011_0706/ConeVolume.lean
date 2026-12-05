module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandru Popa, "Uniform Model of Geometric Spaces", arXiv:1011.0706v1,
https://arxiv.org/abs/1011.0706v1. Original paper copyright (c) 2010 Alexandru Popa, licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1011_0706.Space
public import Papers.arxiv_1011_0706.Trig

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Native Hypersurface Volume and Cone Volume Formula in Cayley–Klein Spaces

Formalization of hypersurface volume (`nativeVolume`) for parameterized figures in the uniform
Cayley–Klein model $\mathbb{B}^n \subset \mathbb{PR}^n$ and its relation to the ambient Euclidean
Lebesgue measure of the open radial cone in $\mathbb{R}^{n+1}$ (`arXiv:1011.0706v1`, Section 2,
Eq. (12)).

Given a parameterized figure $F = \psi(U) \subset \mathbb{R}^{n+1}$ with $\psi(w) \odot \psi(w) = 1$
on a measurable parameter domain $U \subset \mathbb{R}^n$, the native Cayley–Klein hypersurface
density $|\det[\psi(w), \partial_1 \psi(w), \dots, \partial_n \psi(w)]|$ is invariant under the full
generalized orthogonal group (across all elliptic, parabolic, and hyperbolic characteristic tuples
$k \in \{-1, 0, 1\}^n$), agrees with the pseudo-Riemannian metric Gram determinant
$\sqrt{|\det(\partial_p \psi \odot \partial_q \psi)|}$ whenever $k \in \{-1, 1\}^n$, and reduces to
ordinary $n$-dimensional Lebesgue measure on the affine hyperplane patch $x_0 = 1$ when $k_1 = 0$.
Integrating over the open cone $C_F = \{t x \mid t \in (0, 1),\, x \in F\}$ yields
$V_{\mathbb{R}}(C_F) = \frac{1}{n + 1} V_{\mathbb{B}}(F)$.

## Main declarations

- `Papers.arxiv_1011_0706.coneOver`, `Papers.arxiv_1011_0706.coneOver_def`,
  `Papers.arxiv_1011_0706.mem_coneOver_iff`,
  `Papers.arxiv_1011_0706.zero_notMem_coneOver`,
  `Papers.arxiv_1011_0706.zero_notMem_coneOver_of_vecDot_eq_one`,
  `Papers.arxiv_1011_0706.image_mulVec_coneOver`.
- `Papers.arxiv_1011_0706.coneFrameMatrix`, `Papers.arxiv_1011_0706.nativeVolumeDensity`,
  `Papers.arxiv_1011_0706.nativeVolume`,
  `Papers.arxiv_1011_0706.nativeVolumeReal`.
- `Papers.arxiv_1011_0706.IsGeneralizedOrthogonal.nativeVolumeDensity_mulVec`,
  `Papers.arxiv_1011_0706.IsGeneralizedOrthogonal.nativeVolume_mulVec`,
  `Papers.arxiv_1011_0706.IsGeneralizedOrthogonal.nativeVolumeReal_mulVec`.
- `Papers.arxiv_1011_0706.vecDot_fderiv_eq_zero_of_eventually_eq_one`,
  `Papers.arxiv_1011_0706.nativeVolumeDensity_eq_sqrt_abs_gram_det`,
  `Papers.arxiv_1011_0706.nativeVolumeDensity_eq_sqrt_abs_gram_det_of_eventually_eq_one`.
- `Papers.arxiv_1011_0706.affineLift`, `Papers.arxiv_1011_0706.vecDot_affineLift_self_eq_one`,
  `Papers.arxiv_1011_0706.nativeVolumeDensity_affineLift`,
  `Papers.arxiv_1011_0706.nativeVolume_affineLift`,
  `Papers.arxiv_1011_0706.volume_affineLift_image_eq_zero`.
- `Papers.arxiv_1011_0706.measurableSet_coneOver_image`,
  `Papers.arxiv_1011_0706.volume_coneOver_eq_inv_add_one_mul_nativeVolume`,
  `Papers.arxiv_1011_0706.volume_coneOver_ne_top`,
  `Papers.arxiv_1011_0706.volumeReal_coneOver_eq`.
- Concrete benchmarks: `Papers.arxiv_1011_0706.unitSquareFin2`,
  `Papers.arxiv_1011_0706.nativeVolume_affineLift_unitSquareFin2`,
  `Papers.arxiv_1011_0706.volume_coneOver_affineLift_unitSquareFin2`,
  `Papers.arxiv_1011_0706.ckCurve`, `Papers.arxiv_1011_0706.hyperbolicPatch`,
  `Papers.arxiv_1011_0706.volume_coneOver_hyperbolicPatch_unitIntervalFin1`,
  `Papers.arxiv_1011_0706.sphericalPatch`,
  `Papers.arxiv_1011_0706.volume_coneOver_sphericalPatch_unitIntervalFin1`,
  `Papers.arxiv_1011_0706.hyperbolicPlanePatch`,
  `Papers.arxiv_1011_0706.volume_coneOver_hyperbolicPlanePatch_unitSquareFin2`.

## Source correspondence

- Section 2, Eq. (12) and surrounding discussion (`main.tex` lines 170–178).

## Formalization notes

- In `main.tex` line 172 (Eq. (12)), the printed equation reads
  $V_{\mathbb{R}}(F) = \frac{1}{n+1} V_{\mathbb{B}}(C_F)$, with the arguments
  $F \subset \mathbb{B}^n$ and $C_F \subset \mathbb{R}^{n+1}$ transposed relative to lines 174–176
  ("$C_F \subset \mathbb{R}^{n+1}$ is cone having origin $O = \{0,\dots,0\} \notin \mathbb{B}^n$ as
  vertex and figure $F$ as base, $V_{\mathbb{B}}$ is native volume in $\mathbb{B}^n$ and
  $V_{\mathbb{R}}$ is volume in sense of $\mathbb{R}^{n+1}$"). Because $F$ lies in an
  $n$-dimensional hypersurface inside $\mathbb{R}^{n+1}$, its $(n+1)$-dimensional Lebesgue measure
  vanishes (`Papers.arxiv_1011_0706.volume_affineLift_image_eq_zero`), whereas the cone $C_F$ has
  $(n+1)$-dimensional volume $V_{\mathbb{R}}(C_F) = \frac{1}{n+1} V_{\mathbb{B}}(F)$
  (`Papers.arxiv_1011_0706.volume_coneOver_eq_inv_add_one_mul_nativeVolume`).-/

public section

noncomputable section

namespace Papers.arxiv_1011_0706

open MeasureTheory Set Filter
open scoped ENNReal Matrix Topology

/-! ### 1. Open radial cone over a figure in $\mathbb{R}^{n+1}$ -/

section ConeOver

variable {n : ℕ}

/-- Open radial cone in $\mathbb{R}^{n+1}$ with vertex at the origin $0$ and base $F$, consisting of
all points $t \cdot x$ with $t \in (0, 1)$ and $x \in F$. -/
def coneOver (F : Set (Fin (n + 1) → ℝ)) : Set (Fin (n + 1) → ℝ) :=
  {z | ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ x ∈ F, z = t • x}

theorem coneOver_def (F : Set (Fin (n + 1) → ℝ)) :
    coneOver F = {z | ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ x ∈ F, z = t • x} := by rfl

@[simp, grind =] theorem mem_coneOver_iff {F : Set (Fin (n + 1) → ℝ)} {z : Fin (n + 1) → ℝ} :
    z ∈ coneOver F ↔ ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ x ∈ F, z = t • x := by rfl

@[simp] theorem coneOver_empty : coneOver (∅ : Set (Fin (n + 1) → ℝ)) = ∅ := by ext z; simp

/-- Monotonicity of `coneOver` with respect to base inclusion. -/
theorem coneOver_mono {F₁ F₂ : Set (Fin (n + 1) → ℝ)} (h : F₁ ⊆ F₂) :
    coneOver F₁ ⊆ coneOver F₂ := by rintro z ⟨t, ht, x, hx, rfl⟩; exact ⟨t, ht, x, h hx, rfl⟩

/-- If every vector in $F$ is nonzero, the vertex $0 \in \mathbb{R}^{n+1}$ does not belong to
`coneOver F`. -/
theorem zero_notMem_coneOver {F : Set (Fin (n + 1) → ℝ)} (hF : ∀ x ∈ F, x ≠ 0) :
    (0 : Fin (n + 1) → ℝ) ∉ coneOver F := by
  rintro ⟨t, ht, x, hx, h0⟩
  rcases smul_eq_zero.mp h0.symm with rfl | hx0 <;> [exact lt_irrefl 0 ht.1; exact hF x hx hx0]

/-- For any base figure $F$ of unit Cayley–Klein vectors ($x \odot x = 1$), the origin $0$ does not
belong to `coneOver F`. -/
theorem zero_notMem_coneOver_of_vecDot_eq_one {k : Fin n → ℝ} {F : Set (Fin (n + 1) → ℝ)}
    (hF : ∀ x ∈ F, vecDot k x x = 1) : (0 : Fin (n + 1) → ℝ) ∉ coneOver F := by
  refine zero_notMem_coneOver fun x hx hx0 ↦ ?_
  have h1 := hF x hx; rw [hx0, vecDot_zero_left] at h1; exact zero_ne_one h1

/-- Linear maps $x \mapsto M x$ on $\mathbb{R}^{n+1}$ commute with `coneOver`. -/
theorem image_mulVec_coneOver (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (F : Set (Fin (n + 1) → ℝ)) :
    (M *ᵥ ·) '' coneOver F = coneOver ((M *ᵥ ·) '' F) := by
  ext w; constructor
  · rintro ⟨z, ⟨t, ht, x, hx, rfl⟩, rfl⟩
    exact ⟨t, ht, M *ᵥ x, ⟨x, hx, rfl⟩, Matrix.mulVec_smul M t x⟩
  · rintro ⟨t, ht, -, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨t • x, ⟨t, ht, x, hx, rfl⟩, Matrix.mulVec_smul M t x⟩

end ConeOver

/-! ### 2. Native Cayley–Klein hypersurface volume and generalized orthogonal invariance -/

section NativeVolume

variable {n : ℕ}

/-- The $(n + 1) \times (n + 1)$ frame matrix whose $0$-th column is the position vector $v$ and
whose $(p + 1)$-th column is the directional image $L(e_p)$ for $p \in \mathrm{Fin}\,n$. -/
def coneFrameMatrix (v : Fin (n + 1) → ℝ)
    (L : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (v i) (fun p ↦ L (Pi.single p 1) i) j

theorem coneFrameMatrix_def (v : Fin (n + 1) → ℝ)
    (L : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) :
    coneFrameMatrix v L = Matrix.of fun i j ↦ Fin.cases (v i) (fun p ↦ L (Pi.single p 1) i) j := by
  rfl

@[simp, grind =] theorem coneFrameMatrix_apply_zero (v : Fin (n + 1) → ℝ)
    (L : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) (i : Fin (n + 1)) :
    coneFrameMatrix v L i 0 = v i := by simp [coneFrameMatrix]

@[simp, grind =] theorem coneFrameMatrix_apply_succ (v : Fin (n + 1) → ℝ)
    (L : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) (i : Fin (n + 1)) (p : Fin n) :
    coneFrameMatrix v L i p.succ = L (Pi.single p 1) i := by simp [coneFrameMatrix]

/-- Native Cayley–Klein hypersurface volume density $|\det[\psi(w), \partial_1\psi(w), \dots,
\partial_n\psi(w)]|$ of a parameterization $\psi : \mathbb{R}^n \to \mathbb{R}^{n+1}$ at $w$. -/
def nativeVolumeDensity (ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) (w : Fin n → ℝ) : ℝ :=
  |(coneFrameMatrix (ψ w) (fderiv ℝ ψ w)).det|

theorem nativeVolumeDensity_def (ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) (w : Fin n → ℝ) :
    nativeVolumeDensity ψ w = |(coneFrameMatrix (ψ w) (fderiv ℝ ψ w)).det| := by rfl

/-- `nativeVolumeDensity` is everywhere non-negative. -/
theorem nativeVolumeDensity_nonneg (ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) (w : Fin n → ℝ) :
    0 ≤ nativeVolumeDensity ψ w := abs_nonneg _

/-- Native Cayley–Klein hypersurface volume in $\mathbb{R}_{\ge 0}^\infty$ of a parameterized region
$\psi(U)$ over a parameter domain $U \subset \mathbb{R}^n$. -/
def nativeVolume (ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) (U : Set (Fin n → ℝ)) : ℝ≥0∞ :=
  ∫⁻ w in U, ENNReal.ofReal (nativeVolumeDensity ψ w) ∂MeasureTheory.volume

theorem nativeVolume_def (ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) (U : Set (Fin n → ℝ)) :
    nativeVolume ψ U =
      ∫⁻ w in U, ENNReal.ofReal (nativeVolumeDensity ψ w) ∂MeasureTheory.volume := by rfl

@[simp] theorem nativeVolume_empty (ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) :
    nativeVolume ψ ∅ = 0 := by simp [nativeVolume]

/-- Monotonicity of `nativeVolume` with respect to parameter domain inclusion. -/
theorem nativeVolume_mono (ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) {U₁ U₂ : Set (Fin n → ℝ)}
    (h : U₁ ⊆ U₂) : nativeVolume ψ U₁ ≤ nativeVolume ψ U₂ := lintegral_mono_set h

/-- Real-valued native Cayley–Klein hypersurface volume `(nativeVolume ψ U).toReal`. -/
def nativeVolumeReal (ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) (U : Set (Fin n → ℝ)) : ℝ :=
  (nativeVolume ψ U).toReal

theorem nativeVolumeReal_def (ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) (U : Set (Fin n → ℝ)) :
    nativeVolumeReal ψ U = (nativeVolume ψ U).toReal := by rfl

/-- `nativeVolumeReal` is non-negative for every parameterization and domain. -/
theorem nativeVolumeReal_nonneg (ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) (U : Set (Fin n → ℝ)) :
    0 ≤ nativeVolumeReal ψ U := ENNReal.toReal_nonneg

private lemma coneFrameMatrix_mulVec (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (v : Fin (n + 1) → ℝ) (L L' : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))
    (hL : ∀ u, L' u = M *ᵥ L u) :
    coneFrameMatrix (M *ᵥ v) L' = M * coneFrameMatrix v L := by
  ext i j; cases j using Fin.cases with
  | zero => simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  | succ p => simp [Matrix.mul_apply, hL (Pi.single p 1), Matrix.mulVec, dotProduct]

/-- Generalized orthogonal transformations preserve `nativeVolumeDensity` pointwise for every
characteristic tuple $k \in \{-1, 0, 1\}^n$. -/
theorem IsGeneralizedOrthogonal.nativeVolumeDensity_mulVec {k : Fin n → ℝ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : IsGeneralizedOrthogonal k M)
    (hk : IsCharTuple k) (ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) (w : Fin n → ℝ) :
    nativeVolumeDensity (fun y ↦ M *ᵥ ψ y) w = nativeVolumeDensity ψ w := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (hM.det_ne_zero hk)
  let eLin : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toLinearMap := M.mulVecLin
      invFun := M⁻¹.mulVecLin
      left_inv := fun x ↦ by
        change M⁻¹ *ᵥ (M *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        change M *ᵥ (M⁻¹ *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu, Matrix.one_mulVec] }
  let e : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) := eLin.toContinuousLinearEquiv
  have hfderiv : fderiv ℝ (fun y ↦ M *ᵥ ψ y) w =
      (e : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)).comp (fderiv ℝ ψ w) :=
    e.comp_fderiv (f := ψ)
  have hmat : coneFrameMatrix (M *ᵥ ψ w) (fderiv ℝ (fun y ↦ M *ᵥ ψ y) w) =
      M * coneFrameMatrix (ψ w) (fderiv ℝ ψ w) :=
    coneFrameMatrix_mulVec M (ψ w) (fderiv ℝ ψ w) _ fun u ↦ by rw [hfderiv]; rfl
  have hdet_abs : |M.det| = 1 := by
    have hsq : |M.det| ^ 2 = 1 ^ 2 := by rw [sq_abs, one_pow, hM.det_sq_eq_one hk]
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hsq
  rw [nativeVolumeDensity_def, nativeVolumeDensity_def, hmat, Matrix.det_mul, abs_mul, hdet_abs,
    one_mul]

/-- Generalized orthogonal transformations preserve `nativeVolume` over any domain $U$. -/
theorem IsGeneralizedOrthogonal.nativeVolume_mulVec {k : Fin n → ℝ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : IsGeneralizedOrthogonal k M)
    (hk : IsCharTuple k) (ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) (U : Set (Fin n → ℝ)) :
    nativeVolume (fun y ↦ M *ᵥ ψ y) U = nativeVolume ψ U := by
  simp_rw [nativeVolume_def, hM.nativeVolumeDensity_mulVec hk ψ]

/-- Generalized orthogonal transformations preserve `nativeVolumeReal` over any domain $U$. -/
theorem IsGeneralizedOrthogonal.nativeVolumeReal_mulVec {k : Fin n → ℝ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : IsGeneralizedOrthogonal k M)
    (hk : IsCharTuple k) (ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) (U : Set (Fin n → ℝ)) :
    nativeVolumeReal (fun y ↦ M *ᵥ ψ y) U = nativeVolumeReal ψ U := by
  rw [nativeVolumeReal_def, nativeVolumeReal_def, hM.nativeVolume_mulVec hk ψ U]

/-! ### 3. Pseudo-Riemannian metric Gram-determinant agreement -/

/-- If $\psi$ is differentiable at $w$ and satisfies $\psi(y) \odot \psi(y) = 1$ in a neighborhood
of $w$, then every tangent vector $d\psi_w(u)$ is $k$-orthogonal to $\psi(w)$. -/
theorem vecDot_fderiv_eq_zero_of_eventually_eq_one {k : Fin n → ℝ}
    {ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)} {w : Fin n → ℝ}
    (hdiff : DifferentiableAt ℝ ψ w) (hev : ∀ᶠ y in 𝓝 w, vecDot k (ψ y) (ψ y) = 1)
    (u : Fin n → ℝ) :
    vecDot k (ψ w) (fderiv ℝ ψ w u) = 0 := by
  let L := fderiv ℝ ψ w
  have hψ : HasFDerivAt ψ L w := hdiff.hasFDerivAt
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      HasFDerivAt (fun y : Fin n → ℝ ↦ cumChar k i * (ψ y i * ψ y i))
        (cumChar k i • ((ψ w i) • ((ContinuousLinearMap.proj i).comp L) +
          (ψ w i) • ((ContinuousLinearMap.proj i).comp L))) w := fun i _ ↦ by
    have hi : HasFDerivAt (fun y ↦ ψ y i) ((ContinuousLinearMap.proj i).comp L) w :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).hasFDerivAt.comp w hψ
    exact (hi.mul hi).const_mul (cumChar k i)
  have hsum : HasFDerivAt (fun y ↦ vecDot k (ψ y) (ψ y))
      (∑ i : Fin (n + 1), cumChar k i • ((ψ w i) • ((ContinuousLinearMap.proj i).comp L) +
        (ψ w i) • ((ContinuousLinearMap.proj i).comp L))) w :=
    (HasFDerivAt.fun_sum hterm).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ vecDot_def k (ψ y) (ψ y))
  have hconst : HasFDerivAt (fun y ↦ vecDot k (ψ y) (ψ y)) (0 : (Fin n → ℝ) →L[ℝ] ℝ) w :=
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) w).congr_of_eventuallyEq hev
  have heq := DFunLike.congr_fun (hsum.unique hconst) u
  simp only [sum_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, zero_apply, smul_eq_mul] at heq
  have htwo : (∑ i : Fin (n + 1), cumChar k i * (ψ w i * L u i + ψ w i * L u i)) =
      2 * vecDot k (ψ w) (L u) := by
    rw [vecDot_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- For non-degenerate Cayley–Klein signatures $k \in \{-1, 1\}^n$, at any unit point
$\psi(w) \odot \psi(w) = 1$ whose tangent vectors are $k$-orthogonal to $\psi(w)$, the native
hypersurface density equals the square root of the absolute metric Gram determinant
$\sqrt{|\det(\partial_p \psi(w) \odot \partial_q \psi(w))|}$. -/
theorem nativeVolumeDensity_eq_sqrt_abs_gram_det {k : Fin n → ℝ}
    {ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)} {w : Fin n → ℝ}
    (hk : ∀ u : Fin n, k u ∈ ({-1, 1} : Set ℝ))
    (hunit : vecDot k (ψ w) (ψ w) = 1)
    (horth : ∀ u : Fin n → ℝ, vecDot k (ψ w) (fderiv ℝ ψ w u) = 0) :
    nativeVolumeDensity ψ w =
      Real.sqrt |(Matrix.of fun p q : Fin n ↦
        vecDot k (fderiv ℝ ψ w (Pi.single p 1)) (fderiv ℝ ψ w (Pi.single q 1))).det| := by
  have hk_char : IsCharTuple k := isCharTuple_iff.mpr fun u ↦ by
    rcases Set.mem_insert_iff.mp (hk u) with h | h <;>
      [exact Or.inl h; exact Or.inr (Or.inr (Set.mem_singleton_iff.mp h))]
  have hk_ne : ∀ u : Fin n, k u ≠ 0 := fun u ↦ by
    rcases Set.mem_insert_iff.mp (hk u) with h | h <;>
      [norm_num [h]; norm_num [Set.mem_singleton_iff.mp h]]
  have hcum_sq : ∀ i : Fin (n + 1), cumChar k i ^ 2 = 1 := fun i ↦ by
    rw [← relChar_zero_left k i]
    exact relChar_sq_eq_one_of_ne_zero hk_char (relChar_ne_zero_iff.mpr fun u _ _ ↦ hk_ne u)
  let L := fderiv ℝ ψ w; let A := coneFrameMatrix (ψ w) L; let D := Matrix.diagonal (cumChar k)
  let G : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun p q ↦ vecDot k (L (Pi.single p 1)) (L (Pi.single q 1))
  let B := Aᵀ * D * A
  have hB_apply : ∀ i j : Fin (n + 1), B i j = vecDot k (fun r ↦ A r i) (fun r ↦ A r j) := by
    intro i j
    simp only [B, D, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vecDot_def]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hB00 : B 0 0 = 1 := by rw [hB_apply]; simpa [A] using hunit
  have hB0s : ∀ q : Fin n, B 0 q.succ = 0 := fun q ↦ by
    rw [hB_apply]; simpa [A] using horth (Pi.single q 1)
  have hB_sub : B.submatrix Fin.succ ((0 : Fin (n + 1)).succAbove) = G := by
    ext p q
    simp only [Matrix.submatrix_apply, Fin.zero_succAbove, hB_apply, A, coneFrameMatrix_apply_succ,
      G, Matrix.of_apply]
  have hdet_B_eq_G : B.det = G.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, hB00,
      one_mul, hB_sub]
    have hrest : (∑ q : Fin n, (-1 : ℝ) ^ (q.succ : ℕ) * B 0 q.succ *
        (B.submatrix Fin.succ q.succ.succAbove).det) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by rw [hB0s q]; ring
    rw [hrest, add_zero]
  have hdet_D_sq : D.det ^ 2 = 1 := by
    rw [Matrix.det_diagonal, ← Finset.prod_pow]; exact Finset.prod_eq_one fun i _ ↦ hcum_sq i
  have hdet_D_abs : |D.det| = 1 := by
    have hsq : |D.det| ^ 2 = 1 ^ 2 := by rw [sq_abs, one_pow, hdet_D_sq]
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hsq
  have hdet_B_abs : |B.det| = |A.det| ^ 2 := by
    simp only [B, Matrix.det_mul, Matrix.det_transpose, abs_mul, hdet_D_abs, mul_one, ← sq]
  rw [nativeVolumeDensity_def, ← hdet_B_eq_G, hdet_B_abs, Real.sqrt_sq (abs_nonneg _)]

/-- Metric Gram-determinant formula for `nativeVolumeDensity` when $\psi$ is differentiable at $w$
and satisfies $\psi(y) \odot \psi(y) = 1$ in a neighborhood of $w$. -/
theorem nativeVolumeDensity_eq_sqrt_abs_gram_det_of_eventually_eq_one {k : Fin n → ℝ}
    {ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)} {w : Fin n → ℝ}
    (hk : ∀ u : Fin n, k u ∈ ({-1, 1} : Set ℝ)) (hdiff : DifferentiableAt ℝ ψ w)
    (hev : ∀ᶠ y in 𝓝 w, vecDot k (ψ y) (ψ y) = 1) :
    nativeVolumeDensity ψ w =
      Real.sqrt |(Matrix.of fun p q : Fin n ↦
        vecDot k (fderiv ℝ ψ w (Pi.single p 1)) (fderiv ℝ ψ w (Pi.single q 1))).det| :=
  nativeVolumeDensity_eq_sqrt_abs_gram_det hk hev.self_of_nhds
    (vecDot_fderiv_eq_zero_of_eventually_eq_one hdiff hev)

/-! ### 4. Affine / parabolic hyperplane patch agreement -/

/-- Standard affine graph lift $w \mapsto (1, w_1, \dots, w_n) \in \mathbb{R}^{n+1}$ embedding
$\mathbb{R}^n$ into the affine chart $x_0 = 1$. -/
def affineLift (w : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons 1 w

theorem affineLift_def (w : Fin n → ℝ) : affineLift w = Fin.cons 1 w := by rfl

@[simp, grind =] theorem affineLift_zero (w : Fin n → ℝ) : affineLift w 0 = 1 := by
  simp [affineLift]

@[simp, grind =] theorem affineLift_succ (w : Fin n → ℝ) (p : Fin n) :
    affineLift w p.succ = w p := by simp [affineLift]

@[simp, grind =] theorem tail_affineLift (w : Fin n → ℝ) : Fin.tail (affineLift w) = w := by
  ext p; simp [affineLift]

/-- `affineLift` is injective on $\mathbb{R}^n$. -/
theorem injective_affineLift : Function.Injective (@affineLift n) :=
  fun _ _ h ↦ by simpa using congrArg Fin.tail h

/-- In any parabolic space ($k_1 = 0$, or $n = 0$), every point of the affine chart $x_0 = 1$
satisfies $\mathrm{affineLift}(w) \odot \mathrm{affineLift}(w) = 1$. -/
theorem vecDot_affineLift_self_eq_one {k : Fin n → ℝ}
    (hk₀ : ∀ hn : 0 < n, k ⟨0, hn⟩ = 0) (w : Fin n → ℝ) :
    vecDot k (affineLift w) (affineLift w) = 1 := by
  rw [vecDot_def, Fin.sum_univ_succ, cumChar_zero, affineLift_zero]
  have hrest : (∑ p : Fin n, cumChar k p.succ * (affineLift w p.succ * affineLift w p.succ)) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by
      have hn : 0 < n := Nat.zero_lt_of_lt p.isLt
      have hle : (⟨1, Nat.succ_lt_succ hn⟩ : Fin (n + 1)) ≤ p.succ :=
        Nat.succ_le_of_lt (Fin.succ_pos p)
      have hc1 : cumChar k ⟨1, Nat.succ_lt_succ hn⟩ = 0 := by
        have heq : (⟨1, Nat.succ_lt_succ hn⟩ : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).succ := rfl
        have h0 : (⟨0, hn⟩ : Fin n).castSucc = 0 := rfl
        rw [heq, cumChar_succ, h0, cumChar_zero, hk₀ hn, mul_zero]
      rw [cumChar_eq_cumChar_mul_relChar k hle, hc1, zero_mul, zero_mul]
  rw [hrest]; ring

private def affineLiftCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ Fin.cases 0 (fun p ↦ ContinuousLinearMap.proj p) i

private lemma hasFDerivAt_affineLift (w : Fin n → ℝ) :
    HasFDerivAt (@affineLift n) (affineLiftCLM n) w := by
  have heq : (@affineLift n) = fun y ↦ Pi.single (0 : Fin (n + 1)) (1 : ℝ) + affineLiftCLM n y := by
    ext y i; cases i using Fin.cases <;> simp [affineLiftCLM]
  rw [heq]
  simpa using (hasFDerivAt_const (𝕜 := ℝ) (Pi.single (0 : Fin (n + 1)) (1 : ℝ)) w).add
    (affineLiftCLM n).hasFDerivAt

/-- `affineLift` is differentiable everywhere on $\mathbb{R}^n$. -/
theorem differentiable_affineLift : Differentiable ℝ (@affineLift n) :=
  fun w ↦ (hasFDerivAt_affineLift w).differentiableAt

/-- The native Cayley–Klein volume density of `affineLift` is identically $1$. -/
@[simp] theorem nativeVolumeDensity_affineLift (w : Fin n → ℝ) :
    nativeVolumeDensity (@affineLift n) w = 1 := by
  rw [nativeVolumeDensity_def, (hasFDerivAt_affineLift w).fderiv]
  let A := coneFrameMatrix (affineLift w) (affineLiftCLM n)
  have htri : A.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    cases j using Fin.cases with
    | zero => exact absurd hij' (Fin.not_lt_zero i)
    | succ p =>
      cases i using Fin.cases with
      | zero => simp [A, affineLiftCLM]
      | succ q =>
        simp [A, affineLiftCLM, Pi.single_eq_of_ne (ne_of_lt (Fin.succ_lt_succ_iff.mp hij'))]
  have hdet : A.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular A htri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    cases i using Fin.cases <;> simp [A, affineLiftCLM]
  change |A.det| = 1; rw [hdet, abs_one]

/-- On the affine hyperplane patch `affineLift`, `nativeVolume` agrees identically with ordinary
$n$-dimensional Lebesgue measure on $\mathbb{R}^n$. -/
@[simp] theorem nativeVolume_affineLift (U : Set (Fin n → ℝ)) :
    nativeVolume (@affineLift n) U = MeasureTheory.volume U := by simp [nativeVolume_def]

/-- On the affine hyperplane patch `affineLift`, `nativeVolumeReal` agrees with real-valued
$n$-dimensional Lebesgue measure. -/
theorem nativeVolumeReal_affineLift (U : Set (Fin n → ℝ)) :
    nativeVolumeReal (@affineLift n) U = (MeasureTheory.volume U).toReal := by
  rw [nativeVolumeReal_def, nativeVolume_affineLift]

/-- Because `affineLift '' U` lies inside the hyperplane $\{x \in \mathbb{R}^{n+1} \mid x_0 = 1\}$,
its ambient $(n + 1)$-dimensional Lebesgue measure vanishes for every $U \subset \mathbb{R}^n$. -/
theorem volume_affineLift_image_eq_zero (U : Set (Fin n → ℝ)) :
    MeasureTheory.volume ((@affineLift n) '' U) = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hsub : (@affineLift n) '' U ⊆ e ⁻¹' (({1} : Set ℝ) ×ˢ Set.univ) := by
    rintro z ⟨w, -, rfl⟩; exact ⟨by simp [e], trivial⟩
  have hmeas : NullMeasurableSet (({1} : Set ℝ) ×ˢ (Set.univ : Set (Fin n → ℝ)))
      MeasureTheory.volume :=
    ((MeasurableSet.singleton (1 : ℝ)).prod MeasurableSet.univ).nullMeasurableSet
  refine measure_mono_null hsub ?_
  rw [hmp.measure_preimage hmeas, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton,
    zero_mul]

end NativeVolume

/-! ### 5. Main Cone Volume Theorem (repaired Eq. (12)) -/

section ConeVolumeTheorem

variable {n : ℕ}

private def coneDomain (U : Set (Fin n → ℝ)) : Set (Fin (n + 1) → ℝ) :=
  {z | z 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ Fin.tail z ∈ U}

private def coneParam (ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) (z : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ := z 0 • ψ (Fin.tail z)

private def tailCLM (n : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun p ↦ ContinuousLinearMap.proj p.succ

private def coneDeriv (ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)) (z : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  (ContinuousLinearMap.proj (0 : Fin (n + 1))).smulRight (ψ (Fin.tail z)) +
    z 0 • ((fderiv ℝ ψ (Fin.tail z)).comp (tailCLM n))

private lemma image_coneParam_eq_coneOver (ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ))
    (U : Set (Fin n → ℝ)) : coneParam ψ '' coneDomain U = coneOver (ψ '' U) := by
  ext y; constructor
  · rintro ⟨z, ⟨ht, hw⟩, rfl⟩
    exact ⟨z 0, ht, ψ (Fin.tail z), ⟨Fin.tail z, hw, rfl⟩, rfl⟩
  · rintro ⟨t, ht, x, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨Fin.cons t w, ⟨by simpa using ht, by simpa using hw⟩, by simp [coneParam]⟩

private lemma measurableSet_coneDomain {U : Set (Fin n → ℝ)} (hU : MeasurableSet U) :
    MeasurableSet (coneDomain U) :=
  (measurable_pi_apply 0 measurableSet_Ioo).inter
    ((Measurable.of_eval fun p : Fin n ↦ measurable_pi_apply p.succ) hU)

private lemma injOn_coneParam {k : Fin n → ℝ} {ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)}
    {U : Set (Fin n → ℝ)} (hinj : Set.InjOn ψ U) (hunit : ∀ w ∈ U, vecDot k (ψ w) (ψ w) = 1) :
    Set.InjOn (coneParam ψ) (coneDomain U) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hdot : vecDot k (coneParam ψ z₁) (coneParam ψ z₁) =
      vecDot k (coneParam ψ z₂) (coneParam ψ z₂) := by rw [heq]
  simp only [coneParam, vecDot_smul_left, vecDot_smul_right, hunit _ hz₁.2, hunit _ hz₂.2,
    mul_one, ← sq] at hdot
  have ht_eq : z₁ 0 = z₂ 0 := (sq_eq_sq₀ (le_of_lt hz₁.1.1) (le_of_lt hz₂.1.1)).mp hdot
  have hψ_eq : ψ (Fin.tail z₁) = ψ (Fin.tail z₂) := by
    simp only [coneParam, ht_eq] at heq; exact (smul_right_inj (ne_of_gt hz₂.1.1)).mp heq
  rw [← Fin.cons_self_tail z₁, ← Fin.cons_self_tail z₂, ht_eq, hinj hz₁.2 hz₂.2 hψ_eq]

private lemma hasFDerivAt_coneParam {ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)} {z : Fin (n + 1) → ℝ}
    (hdiff : DifferentiableAt ℝ ψ (Fin.tail z)) :
    HasFDerivAt (coneParam ψ) (coneDeriv ψ z) z := by
  have h0 : HasFDerivAt (fun y : Fin (n + 1) → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin (n + 1))) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0).hasFDerivAt
  have htail : HasFDerivAt (@Fin.tail n fun _ ↦ ℝ) (tailCLM n) z := (tailCLM n).hasFDerivAt
  have hψ : HasFDerivAt (fun y : Fin (n + 1) → ℝ ↦ ψ (Fin.tail y))
      ((fderiv ℝ ψ (Fin.tail z)).comp (tailCLM n)) z := hdiff.hasFDerivAt.comp z htail
  simpa [coneParam, coneDeriv, add_comm] using h0.smul hψ

private lemma abs_det_coneDeriv {ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)} {z : Fin (n + 1) → ℝ}
    (hz₀ : 0 ≤ z 0) :
    |(coneDeriv ψ z).det| = z 0 ^ n * nativeVolumeDensity ψ (Fin.tail z) := by
  let d : Fin (n + 1) → ℝ := Fin.cases 1 (fun _ ↦ z 0)
  have hmat : LinearMap.toMatrix' (coneDeriv ψ z : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) =
      coneFrameMatrix (ψ (Fin.tail z)) (fderiv ℝ ψ (Fin.tail z)) * Matrix.diagonal d := by
    ext i j; rw [LinearMap.toMatrix'_apply, Matrix.mul_diagonal]
    cases j using Fin.cases with
    | zero =>
      have htail0 : tailCLM n (Pi.single 0 1) = 0 := by ext p; simp [tailCLM]
      simp [coneDeriv, d, htail0]
    | succ p =>
      have htail_s : tailCLM n (Pi.single p.succ 1) = Pi.single p 1 := by
        ext q; by_cases hqp : q = p
        · subst hqp; simp [tailCLM]
        · simp [tailCLM, Pi.single_eq_of_ne hqp, Pi.single_eq_of_ne ((Fin.succ_injective n).ne hqp)]
      simp [coneDeriv, d, htail_s, mul_comm]
  have hdet_eq : (coneDeriv ψ z).det =
      (LinearMap.toMatrix' (coneDeriv ψ z : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ))).det := by
    rw [LinearMap.det_toMatrix']
  have hdet_diag : (Matrix.diagonal d).det = z 0 ^ n := by
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]; simp [d]
  rw [hdet_eq, hmat, Matrix.det_mul, hdet_diag, abs_mul, abs_of_nonneg (pow_nonneg hz₀ n),
    mul_comm, nativeVolumeDensity_def]

private lemma aemeasurable_ofReal_nativeVolumeDensity {ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)}
    {U : Set (Fin n → ℝ)} (hU : MeasurableSet U) (hdiff : ∀ w ∈ U, DifferentiableAt ℝ ψ w) :
    AEMeasurable (fun w ↦ ENNReal.ofReal (nativeVolumeDensity ψ w))
      (MeasureTheory.volume.restrict U) := by
  have hcont_ψ : ContinuousOn ψ U := fun w hw ↦ (hdiff w hw).continuousAt.continuousWithinAt
  have hae_ψ : AEMeasurable ψ (MeasureTheory.volume.restrict U) := hcont_ψ.aemeasurable hU
  have hcont_frame : Continuous
      (fun q : (Fin (n + 1) → ℝ) × ((Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) ↦
        |(coneFrameMatrix q.1 q.2).det|) := by
    refine continuous_abs.comp (Continuous.matrix_det (continuous_matrix fun i j ↦ ?_))
    cases j using Fin.cases with
    | zero => simp only [coneFrameMatrix_apply_zero]; fun_prop
    | succ p => simp only [coneFrameMatrix_apply_succ]; fun_prop
  exact (ENNReal.measurable_ofReal.comp hcont_frame.measurable).comp_aemeasurable
    (hae_ψ.prodMk (measurable_fderiv ℝ ψ).aemeasurable)

/-- Under the hypotheses of the cone volume formula, the cone `coneOver (ψ '' U)` is Borel
measurable in $\mathbb{R}^{n+1}$. -/
theorem measurableSet_coneOver_image {k : Fin n → ℝ} {ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)}
    {U : Set (Fin n → ℝ)} (hU : MeasurableSet U) (hdiff : ∀ w ∈ U, DifferentiableAt ℝ ψ w)
    (hinj : Set.InjOn ψ U) (hunit : ∀ w ∈ U, vecDot k (ψ w) (ψ w) = 1) :
    MeasurableSet (coneOver (ψ '' U)) := by
  rw [← image_coneParam_eq_coneOver]
  exact measurable_image_of_fderivWithin (measurableSet_coneDomain hU)
    (fun z hz ↦ (hasFDerivAt_coneParam (hdiff (Fin.tail z) hz.2)).hasFDerivWithinAt)
    (injOn_coneParam hinj hunit)

/-- **Cayley–Klein Cone Volume Formula** (repaired Eq. (12)): for any measurable parameter domain
$U \subset \mathbb{R}^n$ and injective, pointwise differentiable parameterization
$\psi : U \to \mathbb{R}^{n+1}$ satisfying $\psi(w) \odot \psi(w) = 1$ on $U$, the ambient
$(n + 1)$-dimensional Lebesgue measure of `coneOver (ψ '' U)` equals $\frac{1}{n + 1}$ times the
native Cayley–Klein hypersurface volume `nativeVolume ψ U`. -/
theorem volume_coneOver_eq_inv_add_one_mul_nativeVolume {k : Fin n → ℝ}
    {ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)} {U : Set (Fin n → ℝ)}
    (hU : MeasurableSet U) (hdiff : ∀ w ∈ U, DifferentiableAt ℝ ψ w)
    (hinj : Set.InjOn ψ U) (hunit : ∀ w ∈ U, vecDot k (ψ w) (ψ w) = 1) :
    MeasureTheory.volume (coneOver (ψ '' U)) =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * nativeVolume ψ U := by
  have hS : MeasurableSet (coneDomain U) := measurableSet_coneDomain hU
  have hΦ' : ∀ z ∈ coneDomain U, HasFDerivWithinAt (coneParam ψ) (coneDeriv ψ z) (coneDomain U) z :=
    fun z hz ↦ (hasFDerivAt_coneParam (hdiff (Fin.tail z) hz.2)).hasFDerivWithinAt
  have hΦ_inj : Set.InjOn (coneParam ψ) (coneDomain U) := injOn_coneParam hinj hunit
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hpre : coneDomain U = e ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ U) := by
    ext z; simp [coneDomain, e, MeasurableEquiv.piFinSuccAbove_apply]
  have hcast : ENNReal.ofReal (1 / ((n : ℝ) + 1)) = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]; norm_cast
  let F : ℝ × (Fin n → ℝ) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (p.1 ^ n) * ENNReal.ofReal (nativeVolumeDensity ψ p.2)
  calc MeasureTheory.volume (coneOver (ψ '' U))
      = ∫⁻ z in coneDomain U, ENNReal.ofReal |(coneDeriv ψ z).det| ∂MeasureTheory.volume := by
          rw [← image_coneParam_eq_coneOver,
            lintegral_abs_det_fderiv_eq_addHaar_image MeasureTheory.volume hS hΦ' hΦ_inj]
    _ = ∫⁻ z in e ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ U), F (e z) ∂MeasureTheory.volume := by
          rw [← hpre]; refine setLIntegral_congr_fun hS fun z hz ↦ ?_
          rw [abs_det_coneDeriv (le_of_lt hz.1.1),
            ENNReal.ofReal_mul (pow_nonneg (le_of_lt hz.1.1) n)]
          simp [F, e, MeasurableEquiv.piFinSuccAbove_apply]
    _ = ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ U, F p ∂MeasureTheory.volume :=
          hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding F (Set.Ioo (0 : ℝ) 1 ×ˢ U)
    _ = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * nativeVolume ψ U := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact (lintegral_prod_mul (f := fun t : ℝ ↦ ENNReal.ofReal (t ^ n))
            (g := fun w : Fin n → ℝ ↦ ENNReal.ofReal (nativeVolumeDensity ψ w))
            (by fun_prop) (aemeasurable_ofReal_nativeVolumeDensity hU hdiff)).trans
            (by rw [TauCeti.lintegral_ofReal_pow_Ioo n zero_le_one, one_pow, nativeVolume_def,
              hcast])

/-- Finiteness of `nativeVolume ψ U` implies finiteness of the cone volume
`MeasureTheory.volume (coneOver (ψ '' U))`. -/
theorem volume_coneOver_ne_top {k : Fin n → ℝ} {ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)}
    {U : Set (Fin n → ℝ)} (hU : MeasurableSet U) (hdiff : ∀ w ∈ U, DifferentiableAt ℝ ψ w)
    (hinj : Set.InjOn ψ U) (hunit : ∀ w ∈ U, vecDot k (ψ w) (ψ w) = 1)
    (hfin : nativeVolume ψ U ≠ ⊤) :
    MeasureTheory.volume (coneOver (ψ '' U)) ≠ ⊤ := by
  rw [volume_coneOver_eq_inv_add_one_mul_nativeVolume hU hdiff hinj hunit]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity)) hfin

/-- Real-valued **Cayley–Klein Cone Volume Formula** for figures of finite native volume:
$V_{\mathbb{R}}(C_F) = \frac{1}{n + 1} V_{\mathbb{B}}(F)$. -/
theorem volumeReal_coneOver_eq {k : Fin n → ℝ} {ψ : (Fin n → ℝ) → (Fin (n + 1) → ℝ)}
    {U : Set (Fin n → ℝ)} (hU : MeasurableSet U) (hdiff : ∀ w ∈ U, DifferentiableAt ℝ ψ w)
    (hinj : Set.InjOn ψ U) (hunit : ∀ w ∈ U, vecDot k (ψ w) (ψ w) = 1)
    (hfin : nativeVolume ψ U ≠ ⊤) :
    (MeasureTheory.volume (coneOver (ψ '' U))).toReal =
      (1 / (n + 1 : ℝ)) * nativeVolumeReal ψ U := by
  have hvol := volume_coneOver_eq_inv_add_one_mul_nativeVolume hU hdiff hinj hunit
  rw [← ENNReal.ofReal_toReal hfin] at hvol
  rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_add,
    Nat.cast_one, one_div, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ← nativeVolumeReal_def]

end ConeVolumeTheorem

/-! ### 6. Concrete non-vacuous benchmark evaluations -/

section Benchmarks

/-- The open unit interval $(0, 1) \subset \mathbb{R}^1$ viewed as a subset of `Fin 1 → ℝ`. -/
def unitIntervalFin1 : Set (Fin 1 → ℝ) := {w | w 0 ∈ Set.Ioo (0 : ℝ) 1}

/-- The open unit square $(0, 1)^2 \subset \mathbb{R}^2$ viewed as a subset of `Fin 2 → ℝ`. -/
def unitSquareFin2 : Set (Fin 2 → ℝ) :=
  {w | w 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ w 1 ∈ Set.Ioo (0 : ℝ) 1}

theorem unitIntervalFin1_def : unitIntervalFin1 = {w | w 0 ∈ Set.Ioo (0 : ℝ) 1} := by rfl

theorem unitSquareFin2_def :
    unitSquareFin2 = {w | w 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ w 1 ∈ Set.Ioo (0 : ℝ) 1} := by rfl

/-- `unitIntervalFin1` is Borel measurable. -/
theorem measurableSet_unitIntervalFin1 : MeasurableSet unitIntervalFin1 :=
  measurable_pi_apply 0 measurableSet_Ioo

/-- `unitSquareFin2` is Borel measurable. -/
theorem measurableSet_unitSquareFin2 : MeasurableSet unitSquareFin2 :=
  (measurable_pi_apply 0 measurableSet_Ioo).inter (measurable_pi_apply 1 measurableSet_Ioo)

/-- `unitIntervalFin1` has Lebesgue measure $1$. -/
@[simp] theorem volume_unitIntervalFin1 : MeasureTheory.volume unitIntervalFin1 = 1 := by
  have heq : unitIntervalFin1 = Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioo (0 : ℝ) 1) := by
    ext w; simp [unitIntervalFin1, Fin.forall_fin_one]
  rw [heq, volume_pi_pi]; simp [Real.volume_Ioo]

/-- `unitSquareFin2` has Lebesgue measure $1$. -/
@[simp] theorem volume_unitSquareFin2 : MeasureTheory.volume unitSquareFin2 = 1 := by
  have heq : unitSquareFin2 = Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) := by
    ext w; simp [unitSquareFin2, Fin.forall_fin_two]
  rw [heq, volume_pi_pi]; simp [Real.volume_Ioo]

/-- Concrete 2D benchmark (valid simultaneously for the Euclidean plane $k = (0, 1)$ and the
Galilean plane $k = (0, 0)$): the native area of the unit square under `affineLift` is $1$. -/
theorem nativeVolume_affineLift_unitSquareFin2 :
    nativeVolume (@affineLift 2) unitSquareFin2 = 1 := by
  rw [nativeVolume_affineLift, volume_unitSquareFin2]

/-- Concrete 2D benchmark: the 3D cone in $\mathbb{R}^3$ over the lifted unit square
`affineLift '' unitSquareFin2` has Lebesgue volume $1 / 3$ (unit-base, unit-height pyramid). -/
theorem volume_coneOver_affineLift_unitSquareFin2 :
    MeasureTheory.volume (coneOver ((@affineLift 2) '' unitSquareFin2)) = 1 / 3 := by
  rw [volume_coneOver_eq_inv_add_one_mul_nativeVolume (k := (![0, 1] : Fin 2 → ℝ))
    measurableSet_unitSquareFin2 (fun w _ ↦ differentiable_affineLift w)
    injective_affineLift.injOn (fun w _ ↦ vecDot_affineLift_self_eq_one (fun _ ↦ rfl) w),
    nativeVolume_affineLift_unitSquareFin2]
  norm_num

/-- Real-valued cone volume for the 2D lifted unit square: $V_{\mathbb{R}}(C_F) = 1 / 3$. -/
theorem volumeReal_coneOver_affineLift_unitSquareFin2 :
    (MeasureTheory.volume (coneOver ((@affineLift 2) '' unitSquareFin2))).toReal = 1 / 3 := by
  rw [volume_coneOver_affineLift_unitSquareFin2]; norm_num

/-- Concrete witness for the argument-swap discrepancy in printed Eq. (12) of `main.tex`: on the
lifted unit square $F = \mathrm{affineLift}((0, 1)^2)$ in the Euclidean plane $k = (0, 1)$, the
ambient 3D volume $V_{\mathbb{R}}(F)$ is $0$, whereas $\frac{1}{3} V_{\mathbb{B}}(F) = 1 / 3$. -/
theorem volume_affineLift_unitSquareFin2_ne_one_third_mul_nativeVolume :
    MeasureTheory.volume ((@affineLift 2) '' unitSquareFin2) ≠
      ((2 + 1 : ℕ) : ℝ≥0∞)⁻¹ * nativeVolume (@affineLift 2) unitSquareFin2 := by
  rw [volume_affineLift_image_eq_zero, nativeVolume_affineLift_unitSquareFin2, mul_one]
  exact Ne.symm (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top 3))

/-- Uniform 1D Cayley–Klein unit-speed curve $w \mapsto (C(\kappa, w_0), S(\kappa, w_0))$ in
$\mathbb{R}^2$ for arbitrary real curvature parameter $\kappa \in \mathbb{R}$. -/
def ckCurve (κ : ℝ) (w : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![TauCeti.curvatureCosine κ (w 0), TauCeti.curvatureSine κ (w 0)]

theorem ckCurve_def (κ : ℝ) (w : Fin 1 → ℝ) :
    ckCurve κ w = ![TauCeti.curvatureCosine κ (w 0), TauCeti.curvatureSine κ (w 0)] := by rfl

/-- For every curvature $\kappa \in \mathbb{R}$, `ckCurve κ` lies on the Cayley–Klein unit locus
$x \odot x = 1$ with characteristic $k = (\kappa)$. -/
theorem vecDot_ckCurve_self_eq_one (κ : ℝ) (w : Fin 1 → ℝ) :
    vecDot (![κ] : Fin 1 → ℝ) (ckCurve κ w) (ckCurve κ w) = 1 := by
  rw [vecDot_def, Fin.sum_univ_two, cumChar_zero]
  have hc1 : cumChar (![κ] : Fin 1 → ℝ) 1 = κ := by
    have heq : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    have h0 : (0 : Fin 1).castSucc = 0 := rfl
    rw [heq, cumChar_succ, h0, cumChar_zero, one_mul]; rfl
  rw [hc1]; simpa [ckCurve, sq] using ckCos_sq_add_mul_ckSin_sq κ (w 0)

private def ckCurveDerivCLM (κ : ℝ) (w : Fin 1 → ℝ) : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi
    ![(-κ * TauCeti.curvatureSine κ (w 0)) • ContinuousLinearMap.proj (0 : Fin 1),
      (TauCeti.curvatureCosine κ (w 0)) • ContinuousLinearMap.proj (0 : Fin 1)]

private lemma hasFDerivAt_ckCurve (κ : ℝ) (w : Fin 1 → ℝ) :
    HasFDerivAt (ckCurve κ) (ckCurveDerivCLM κ w) w := by
  rw [ckCurveDerivCLM, hasFDerivAt_pi]
  intro i; fin_cases i
  · refine ((TauCeti.hasDerivAt_curvatureCosine κ (w 0)).hasFDerivAt.comp w
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt).congr_fderiv ?_
    ext u; simp [mul_comm]
  · refine ((TauCeti.hasDerivAt_curvatureSine κ (w 0)).hasFDerivAt.comp w
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt).congr_fderiv ?_
    ext u; simp [mul_comm]

/-- `ckCurve κ` is differentiable everywhere on `Fin 1 → ℝ` for every $\kappa \in \mathbb{R}$. -/
theorem differentiable_ckCurve (κ : ℝ) : Differentiable ℝ (ckCurve κ) :=
  fun w ↦ (hasFDerivAt_ckCurve κ w).differentiableAt

/-- For every curvature $\kappa \in \mathbb{R}$, `ckCurve κ` is parameterized by unit Cayley–Klein
arc-length density: `nativeVolumeDensity (ckCurve κ) w = 1`. -/
@[simp] theorem nativeVolumeDensity_ckCurve (κ : ℝ) (w : Fin 1 → ℝ) :
    nativeVolumeDensity (ckCurve κ) w = 1 := by
  rw [nativeVolumeDensity_def, (hasFDerivAt_ckCurve κ w).fderiv]
  let A := coneFrameMatrix (ckCurve κ w) (ckCurveDerivCLM κ w)
  have hA : A.det = 1 := by
    rw [Matrix.det_fin_two]
    have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    simp only [A, h1, coneFrameMatrix_apply_zero, coneFrameMatrix_apply_succ, ckCurve,
      ckCurveDerivCLM, ContinuousLinearMap.pi_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    linear_combination ckCos_sq_add_mul_ckSin_sq κ (w 0)
  change |A.det| = 1; rw [hA, abs_one]

/-- For every curvature $\kappa \in \mathbb{R}$, `nativeVolume (ckCurve κ) U` equals the Lebesgue
measure of $U \subset \mathbb{R}^1$. -/
@[simp] theorem nativeVolume_ckCurve (κ : ℝ) (U : Set (Fin 1 → ℝ)) :
    nativeVolume (ckCurve κ) U = MeasureTheory.volume U := by simp [nativeVolume_def]

/-- Standard 1D hyperbolic branch parameterization $w \mapsto (\cosh w_0, \sinh w_0)$ in
$\mathbb{R}^2$ for characteristic $k = (-1)$. -/
def hyperbolicPatch (w : Fin 1 → ℝ) : Fin 2 → ℝ := ![Real.cosh (w 0), Real.sinh (w 0)]

theorem hyperbolicPatch_def (w : Fin 1 → ℝ) :
    hyperbolicPatch w = ![Real.cosh (w 0), Real.sinh (w 0)] := by rfl

/-- `hyperbolicPatch` agrees with `ckCurve (-1)`. -/
theorem hyperbolicPatch_eq_ckCurve : hyperbolicPatch = ckCurve (-1) := by
  ext w i; fin_cases i <;> simp [hyperbolicPatch, ckCurve]

/-- `hyperbolicPatch` is globally injective on `Fin 1 → ℝ`. -/
theorem injective_hyperbolicPatch : Function.Injective hyperbolicPatch := by
  intro w₁ w₂ h; ext i; rw [Subsingleton.elim i 0]
  exact Real.sinh_injective (by simpa [hyperbolicPatch] using congrFun h 1)

/-- Concrete 1D hyperbolic benchmark ($k = (-1)$): the hyperbolic arc over $(0, 1)$ has native
Cayley–Klein length $1$. -/
theorem nativeVolume_hyperbolicPatch_unitIntervalFin1 :
    nativeVolume hyperbolicPatch unitIntervalFin1 = 1 := by
  rw [hyperbolicPatch_eq_ckCurve, nativeVolume_ckCurve, volume_unitIntervalFin1]

/-- Concrete 1D hyperbolic benchmark ($k = (-1)$): the hyperbolic sector `coneOver (hyperbolicPatch
'' unitIntervalFin1)` in $\mathbb{R}^2$ has Euclidean area $1 / 2$. -/
theorem volume_coneOver_hyperbolicPatch_unitIntervalFin1 :
    MeasureTheory.volume (coneOver (hyperbolicPatch '' unitIntervalFin1)) = 1 / 2 := by
  rw [hyperbolicPatch_eq_ckCurve,
    volume_coneOver_eq_inv_add_one_mul_nativeVolume (k := (![-1] : Fin 1 → ℝ))
      measurableSet_unitIntervalFin1 (fun w _ ↦ differentiable_ckCurve (-1) w)
      (hyperbolicPatch_eq_ckCurve ▸ injective_hyperbolicPatch.injOn)
      (fun w _ ↦ vecDot_ckCurve_self_eq_one (-1) w),
    nativeVolume_ckCurve, volume_unitIntervalFin1]
  norm_num

/-- Standard 1D spherical arc parameterization $w \mapsto (\cos w_0, \sin w_0)$ in $\mathbb{R}^2$
for characteristic $k = (1)$. -/
def sphericalPatch (w : Fin 1 → ℝ) : Fin 2 → ℝ := ![Real.cos (w 0), Real.sin (w 0)]

theorem sphericalPatch_def (w : Fin 1 → ℝ) :
    sphericalPatch w = ![Real.cos (w 0), Real.sin (w 0)] := by rfl

/-- `sphericalPatch` agrees with `ckCurve 1`. -/
theorem sphericalPatch_eq_ckCurve : sphericalPatch = ckCurve 1 := by
  ext w i; fin_cases i <;> simp [sphericalPatch, ckCurve]

/-- `sphericalPatch` is injective on `unitIntervalFin1`. -/
theorem injOn_sphericalPatch_unitIntervalFin1 : Set.InjOn sphericalPatch unitIntervalFin1 := by
  intro w₁ hw₁ w₂ hw₂ h
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := fun t ht ↦
    ⟨by linarith [Real.pi_pos, ht.1], by linarith [Real.two_le_pi, ht.2]⟩
  have hsin : Real.sin (w₁ 0) = Real.sin (w₂ 0) := by simpa [sphericalPatch] using congrFun h 1
  ext i; rw [Subsingleton.elim i 0]
  exact Real.strictMonoOn_sin.injOn (hsub hw₁) (hsub hw₂) hsin

/-- Concrete 1D spherical benchmark ($k = (1)$): the circular arc over $(0, 1)$ has native length
$1$. -/
theorem nativeVolume_sphericalPatch_unitIntervalFin1 :
    nativeVolume sphericalPatch unitIntervalFin1 = 1 := by
  rw [sphericalPatch_eq_ckCurve, nativeVolume_ckCurve, volume_unitIntervalFin1]

/-- Concrete 1D spherical benchmark ($k = (1)$): the circular sector `coneOver (sphericalPatch ''
unitIntervalFin1)` in $\mathbb{R}^2$ has Euclidean area $1 / 2$. -/
theorem volume_coneOver_sphericalPatch_unitIntervalFin1 :
    MeasureTheory.volume (coneOver (sphericalPatch '' unitIntervalFin1)) = 1 / 2 := by
  rw [sphericalPatch_eq_ckCurve,
    volume_coneOver_eq_inv_add_one_mul_nativeVolume (k := (![1] : Fin 1 → ℝ))
      measurableSet_unitIntervalFin1 (fun w _ ↦ differentiable_ckCurve 1 w)
      (sphericalPatch_eq_ckCurve ▸ injOn_sphericalPatch_unitIntervalFin1)
      (fun w _ ↦ vecDot_ckCurve_self_eq_one 1 w),
    nativeVolume_ckCurve, volume_unitIntervalFin1]
  norm_num

/-- Fermi-coordinate parameterization $(u, v) \mapsto (\cosh u \cosh v, \sinh u, \cosh u \sinh v)$
of the 2D hyperbolic plane $\mathbb{H}^2 \subset \mathbb{R}^3$ with characteristic $k = (-1, 1)$. -/
def hyperbolicPlanePatch (w : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![Real.cosh (w 0) * Real.cosh (w 1), Real.sinh (w 0), Real.cosh (w 0) * Real.sinh (w 1)]

theorem hyperbolicPlanePatch_def (w : Fin 2 → ℝ) :
    hyperbolicPlanePatch w =
      ![Real.cosh (w 0) * Real.cosh (w 1), Real.sinh (w 0), Real.cosh (w 0) * Real.sinh (w 1)] := by
  rfl

/-- Every point of `hyperbolicPlanePatch` lies on the 2D hyperbolic sheet $x \odot x = 1$ for
$k = (-1, 1)$. -/
theorem vecDot_hyperbolicPlanePatch_self_eq_one (w : Fin 2 → ℝ) :
    vecDot (![-1, 1] : Fin 2 → ℝ) (hyperbolicPlanePatch w) (hyperbolicPlanePatch w) = 1 := by
  rw [vecDot_def, Fin.sum_univ_three, cumChar_zero]
  have hc1 : cumChar (![-1, 1] : Fin 2 → ℝ) 1 = -1 := by
    have heq : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    have h0 : (0 : Fin 2).castSucc = 0 := rfl
    rw [heq, cumChar_succ, h0, cumChar_zero, one_mul]; rfl
  have hc2 : cumChar (![-1, 1] : Fin 2 → ℝ) 2 = -1 := by
    have heq : (2 : Fin 3) = (1 : Fin 2).succ := rfl
    have h1 : (1 : Fin 2).castSucc = 1 := rfl
    rw [heq, cumChar_succ, h1, hc1]; norm_num
  rw [hc1, hc2]
  change 1 * ((Real.cosh (w 0) * Real.cosh (w 1)) * (Real.cosh (w 0) * Real.cosh (w 1))) +
      (-1) * (Real.sinh (w 0) * Real.sinh (w 0)) +
      (-1) * ((Real.cosh (w 0) * Real.sinh (w 1)) * (Real.cosh (w 0) * Real.sinh (w 1))) = 1
  linear_combination (Real.cosh (w 0)) ^ 2 * Real.cosh_sq_sub_sinh_sq (w 1) +
    Real.cosh_sq_sub_sinh_sq (w 0)

/-- `hyperbolicPlanePatch` is globally injective on $\mathbb{R}^2$. -/
theorem injective_hyperbolicPlanePatch : Function.Injective hyperbolicPlanePatch := by
  intro w₁ w₂ h
  have h1 : w₁ 0 = w₂ 0 :=
    Real.sinh_injective (by simpa [hyperbolicPlanePatch] using congrFun h 1)
  have h2_raw : Real.cosh (w₁ 0) * Real.sinh (w₁ 1) = Real.cosh (w₂ 0) * Real.sinh (w₂ 1) :=
    congrFun h 2
  rw [h1] at h2_raw
  have h2 : w₁ 1 = w₂ 1 :=
    Real.sinh_injective (mul_left_cancel₀ (Real.cosh_pos (w₂ 0)).ne' h2_raw)
  ext i; fin_cases i <;> [exact h1; exact h2]

private def hyperbolicPlaneDerivCLM (w : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi
    ![(Real.sinh (w 0) * Real.cosh (w 1)) • ContinuousLinearMap.proj (0 : Fin 2) +
        (Real.cosh (w 0) * Real.sinh (w 1)) • ContinuousLinearMap.proj (1 : Fin 2),
      (Real.cosh (w 0)) • ContinuousLinearMap.proj (0 : Fin 2),
      (Real.sinh (w 0) * Real.sinh (w 1)) • ContinuousLinearMap.proj (0 : Fin 2) +
        (Real.cosh (w 0) * Real.cosh (w 1)) • ContinuousLinearMap.proj (1 : Fin 2)]

private lemma hasFDerivAt_hyperbolicPlanePatch (w : Fin 2 → ℝ) :
    HasFDerivAt hyperbolicPlanePatch (hyperbolicPlaneDerivCLM w) w := by
  rw [hyperbolicPlaneDerivCLM, hasFDerivAt_pi]
  intro i
  have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := w)
  have hp1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt (x := w)
  fin_cases i
  · refine (((Real.hasDerivAt_cosh (w 0)).hasFDerivAt.comp w hp0).mul
      ((Real.hasDerivAt_cosh (w 1)).hasFDerivAt.comp w hp1)).congr_fderiv ?_
    ext u; simp; ring
  · refine ((Real.hasDerivAt_sinh (w 0)).hasFDerivAt.comp w hp0).congr_fderiv ?_
    ext u; simp [mul_comm]
  · refine (((Real.hasDerivAt_cosh (w 0)).hasFDerivAt.comp w hp0).mul
      ((Real.hasDerivAt_sinh (w 1)).hasFDerivAt.comp w hp1)).congr_fderiv ?_
    ext u; simp; ring

/-- `hyperbolicPlanePatch` is differentiable everywhere on $\mathbb{R}^2$. -/
theorem differentiable_hyperbolicPlanePatch : Differentiable ℝ hyperbolicPlanePatch :=
  fun w ↦ (hasFDerivAt_hyperbolicPlanePatch w).differentiableAt

/-- The native hyperbolic area density of `hyperbolicPlanePatch` at $w$ is $\cosh(w_0)$. -/
@[simp] theorem nativeVolumeDensity_hyperbolicPlanePatch (w : Fin 2 → ℝ) :
    nativeVolumeDensity hyperbolicPlanePatch w = Real.cosh (w 0) := by
  rw [nativeVolumeDensity_def, (hasFDerivAt_hyperbolicPlanePatch w).fderiv]
  let A := coneFrameMatrix (hyperbolicPlanePatch w) (hyperbolicPlaneDerivCLM w)
  have hcol : ∀ p : Fin 2, ∀ i : Fin 3,
      A i p.succ = hyperbolicPlaneDerivCLM w (Pi.single p 1) i :=
    fun p i ↦ coneFrameMatrix_apply_succ _ _ i p
  have hA01 : A 0 1 = Real.sinh (w 0) * Real.cosh (w 1) := by
    simpa [hyperbolicPlaneDerivCLM] using hcol 0 0
  have hA11 : A 1 1 = Real.cosh (w 0) := by simpa [hyperbolicPlaneDerivCLM] using hcol 0 1
  have hA21 : A 2 1 = Real.sinh (w 0) * Real.sinh (w 1) := by
    simpa [hyperbolicPlaneDerivCLM] using hcol 0 2
  have hA02 : A 0 2 = Real.cosh (w 0) * Real.sinh (w 1) := by
    simpa [hyperbolicPlaneDerivCLM] using hcol 1 0
  have hA12 : A 1 2 = 0 := by simpa [hyperbolicPlaneDerivCLM] using hcol 1 1
  have hA22 : A 2 2 = Real.cosh (w 0) * Real.cosh (w 1) := by
    simpa [hyperbolicPlaneDerivCLM] using hcol 1 2
  have hdet : A.det = Real.cosh (w 0) := by
    rw [Matrix.det_fin_three, hA01, hA11, hA21, hA02, hA12, hA22]
    change (Real.cosh (w 0) * Real.cosh (w 1)) * Real.cosh (w 0) *
        (Real.cosh (w 0) * Real.cosh (w 1)) -
      (Real.cosh (w 0) * Real.cosh (w 1)) * 0 * (Real.sinh (w 0) * Real.sinh (w 1)) -
      (Real.sinh (w 0) * Real.cosh (w 1)) * Real.sinh (w 0) *
        (Real.cosh (w 0) * Real.cosh (w 1)) +
      (Real.sinh (w 0) * Real.cosh (w 1)) * 0 * (Real.cosh (w 0) * Real.sinh (w 1)) +
      (Real.cosh (w 0) * Real.sinh (w 1)) * Real.sinh (w 0) *
        (Real.sinh (w 0) * Real.sinh (w 1)) -
      (Real.cosh (w 0) * Real.sinh (w 1)) * Real.cosh (w 0) *
        (Real.cosh (w 0) * Real.sinh (w 1)) = Real.cosh (w 0)
    linear_combination
      Real.cosh (w 0) * ((Real.cosh (w 0)) ^ 2 - (Real.sinh (w 0)) ^ 2) *
        Real.cosh_sq_sub_sinh_sq (w 1) +
      Real.cosh (w 0) * Real.cosh_sq_sub_sinh_sq (w 0)
  change |A.det| = Real.cosh (w 0); rw [hdet, abs_of_pos (Real.cosh_pos (w 0))]

/-- Concrete 2D curved benchmark ($k = (-1, 1)$): the Fermi coordinate square $(0, 1)^2$ in the
hyperbolic plane $\mathbb{H}^2$ has native area $\sinh 1$. -/
theorem nativeVolume_hyperbolicPlanePatch_unitSquareFin2 :
    nativeVolume hyperbolicPlanePatch unitSquareFin2 = ENNReal.ofReal (Real.sinh 1) := by
  set e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hmp : MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hpre : unitSquareFin2 = e ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
    ext w; simp [unitSquareFin2, e]
  have hint : IntegrableOn Real.cosh (Set.Ioo (0 : ℝ) 1) :=
    Real.continuous_cosh.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] Real.cosh :=
    ae_of_all _ fun t ↦ (Real.cosh_pos t).le
  have hftc : ∫ t in (0 : ℝ)..1, Real.cosh t = Real.sinh 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_sinh t)
      (Real.continuous_cosh.intervalIntegrable 0 1), Real.sinh_zero, sub_zero]
  let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Real.cosh p.1) * 1
  calc nativeVolume hyperbolicPlanePatch unitSquareFin2
      = ∫⁻ w in e ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1), G (e w) ∂MeasureTheory.volume := by
          simp_rw [nativeVolume_def, nativeVolumeDensity_hyperbolicPlanePatch, hpre]; simp [G, e]
    _ = ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, G p ∂MeasureTheory.volume :=
          hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding G _
    _ = ENNReal.ofReal (Real.sinh 1) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact (lintegral_prod_mul (f := fun t : ℝ ↦ ENNReal.ofReal (Real.cosh t))
            (g := fun _ : ℝ ↦ (1 : ℝ≥0∞)) (by fun_prop) aemeasurable_const).trans
            (by rw [setLIntegral_one, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one,
              ← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le zero_le_one, hftc])

/-- Concrete 2D curved benchmark ($k = (-1, 1)$): the 3D cone in $\mathbb{R}^3$ over the hyperbolic
Fermi square `hyperbolicPlanePatch '' unitSquareFin2` has Euclidean volume $\frac{\sinh 1}{3}$. -/
theorem volume_coneOver_hyperbolicPlanePatch_unitSquareFin2 :
    MeasureTheory.volume (coneOver (hyperbolicPlanePatch '' unitSquareFin2)) =
      ENNReal.ofReal (Real.sinh 1 / 3) := by
  rw [volume_coneOver_eq_inv_add_one_mul_nativeVolume (k := (![-1, 1] : Fin 2 → ℝ))
      measurableSet_unitSquareFin2 (fun w _ ↦ differentiable_hyperbolicPlanePatch w)
      injective_hyperbolicPlanePatch.injOn
      (fun w _ ↦ vecDot_hyperbolicPlanePatch_self_eq_one w),
    nativeVolume_hyperbolicPlanePatch_unitSquareFin2]
  have h3 : ((2 + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (3 : ℝ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]; norm_num
  rw [h3, ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]

end Benchmarks

end Papers.arxiv_1011_0706

end

end
