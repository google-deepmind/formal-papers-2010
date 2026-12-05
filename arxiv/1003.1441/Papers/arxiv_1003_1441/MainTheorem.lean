module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouxin Chen, Long Pei, "Existence and
   uniqueness of generalized monopoles in six-dimensional non-Abelian gauge theory",
   arXiv:1003.1441 (v1), https://arxiv.org/abs/1003.1441. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1003_1441.Asymptotics
public import Papers.arxiv_1003_1441.BogomolnyReduction
public import Papers.arxiv_1003_1441.CliffordMonopole
public import Papers.arxiv_1003_1441.EnergyAndCharge
public import Papers.arxiv_1003_1441.GoverningEquation
public import Papers.arxiv_1003_1441.ShootingPartition
public import Papers.arxiv_1003_1441.UniquenessAndSlope
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis

/-!
# Main Existence, Uniqueness, Soliton Construction, and Formalization Notes Verification

This module combines the Section 2 Clifford-algebraic gauge theory (`CliffordMonopole`,
`BogomolnyReduction`, `EnergyAndCharge`), Section 3 governing-equation equivalences
(`GoverningEquation`, `UniquenessAndSlope`), and Section 4 dynamical shooting and asymptotic
analysis (`ShootingPartition`, `Asymptotics`, `UniquenessAndSlope`) to establish Theorem 1 of
Chen and Pei (*Existence and uniqueness of generalized monopoles in six-dimensional non-Abelian
gauge theory*, `arXiv:1003.1441v1`) under standard Lean axioms:

1. **Normalized modified BVP profile**: `normalizedShift` and `normalizedV` shift `critSol (-2)`
   so that $\lim_{s \to \infty} (-V'(s)) e^{-3s} = 2$, yielding canonical radial profiles
   `monopoleK g H₀` and `monopoleU g H₀` for every $g > 0$ and $H_0 > 0$.
2. **Main existence, uniqueness, monotonicity, asymptotics, and soliton theorem** (`theorem_2_1`,
   `main.tex:347-364`): proves existence and uniqueness of the solution $(K, U)$ of `(2.12)`,
   strict decrease of $K$ and strict increase of $U$ on $(0, \infty)$, all radial asymptotic
   estimates `(4.33)` and `(4.35)`–`(4.37)`, $O(5)$-equivariance of the hedgehog fields, the 5D
   Clifford Bogomolny equation `(2.7)` with scalar constraint `S = 0`, finite 5D BPS energy
   $16\pi^2 H_0 / g^2$, and unit topological charge $\lim_{R \to \infty} \Psi(R) = 1$.
3. **Intended-domain non-vacuity and formalization-note counterexamples**: instantiates the full
   package at non-unit parameters $(g, H_0) = (2, 3)$ showing non-vanishing $\mathfrak{so}(5)$
   gauge and curvature forms, and provides compiling counterexamples for the compiled source
   discrepancies recorded in `Papers/arxiv-1003.1441/README.md` (`## Formalization Notes`),
   including `(2.6)` (`erratum_eq_2_6_missing_H0`) and `(3.1)` (`erratum_eq_3_1_combined_eq`).

## Main declarations

- `Papers.«arxiv-1003.1441».normalizedShift`, `Papers.«arxiv-1003.1441».normalizedV`: normalized
  solution of `(3.12)` with forward asymptotic coefficient $2$.
- `Papers.«arxiv-1003.1441».monopoleK`, `Papers.«arxiv-1003.1441».monopoleU`: canonical radial
  gauge and Higgs profiles for `(2.12)`.
- `Papers.«arxiv-1003.1441».isMonopoleBVP_monopoleKU`,
  `Papers.«arxiv-1003.1441».monopoleKU_unique`,
  `Papers.«arxiv-1003.1441».monopoleKU_asymptotics`,
  `Papers.«arxiv-1003.1441».monopoleKU_clifford_soliton`,
  `Papers.«arxiv-1003.1441».theorem_2_1`: modular and combined statements of Theorem 1.
- `Papers.«arxiv-1003.1441».nonvacuous_monopole_witness`: non-degenerate $(g, H_0) = (2, 3)$
  soliton check.
- `Papers.«arxiv-1003.1441».erratum_eq_2_6_missing_H0`,
  `Papers.«arxiv-1003.1441».erratum_eq_3_1_combined_eq`, and `erratum_*`: compiling
  counterexamples for the documented formalization notes.

## Source correspondence

- `main.tex:347-364` (Theorem 1): `theorem_2_1`, `isMonopoleBVP_monopoleKU`, `monopoleKU_unique`,
  `monopoleKU_strictMono_and_anti`, `monopoleKU_asymptotics`, `monopoleKU_clifford_soliton`.
- `main.tex:280, 369-370, 394, 410, 519-520, 541, 650, 660, 675, 739, 815, 890, 912-913, 931-935`:
  `erratum_eq_2_6_missing_H0`, `erratum_eq_3_1_combined_eq`,
  `erratum_eq_3_4_and_3_7_counterexample`, `erratum_equilibrium_zero_counterexample`,
  `erratum_eq_4_5_missing_one_third`, `erratum_eq_4_15_damping_counterexample`,
  `erratum_eq_4_20_missing_one_third`, `erratum_eq_4_27_second_deriv_sign`,
  `erratum_lemma8_remarks_threshold_counterexample`.
-/

public section

namespace Papers.arxiv_1003_1441

open Asymptotics Filter MeasureTheory Metric Set Topology

/-! ### 1. Normalized Modified BVP Solution and Canonical Radial Profiles -/

private lemma neg_two_lt_neg_one_main : (-2 : ℝ) < -1 := by norm_num

/-- Horizontal shift normalizing `critSol (-2)` so that $-V'(s) e^{-3s} \to 2$ as
$s \to +\infty$. -/
noncomputable def normalizedShift : ℝ :=
  (1 / 3 : ℝ) * Real.log (2 / (-deriv (critSol (-2)) 0 + sigmaLimit (critSol (-2))))

lemma normalizedShift_def :
    normalizedShift =
      (1 / 3 : ℝ) * Real.log (2 / (-deriv (critSol (-2)) 0 + sigmaLimit (critSol (-2)))) := by
  rfl

/-- Normalized global solution of `IsModifiedBVP` with forward blow-up coefficient
$\lim_{s \to +\infty} -V'(s) e^{-3s} = 2$. -/
noncomputable def normalizedV (s : ℝ) : ℝ :=
  critSol (-2) (s + normalizedShift)

lemma normalizedV_def :
    normalizedV = fun s ↦ critSol (-2) (s + normalizedShift) := by
  rfl

@[simp, grind =]
lemma normalizedV_apply (s : ℝ) : normalizedV s = critSol (-2) (s + normalizedShift) := by
  rfl

/-- `normalizedV` solves the modified two-point boundary value problem `(3.12)`. -/
theorem isModifiedBVP_normalizedV : IsModifiedBVP normalizedV :=
  isModifiedBVP_shift (isModifiedBVP_critSol neg_two_lt_neg_one_main) normalizedShift

/-- Forward asymptotic normalization $\lim_{s \to +\infty} -V'(s) e^{-3s} = 2$ for
`normalizedV`. -/
theorem tendsto_neg_deriv_normalizedV_atTop :
    Tendsto (fun s ↦ -deriv normalizedV s * Real.exp (-3 * s)) atTop (𝓝 2) := by
  set V₀ : ℝ → ℝ := critSol (-2)
  have hV₀ : IsModifiedBVP V₀ := isModifiedBVP_critSol neg_two_lt_neg_one_main
  set L₀ : ℝ := -deriv V₀ 0 + sigmaLimit V₀
  have hL₀ : 0 < L₀ := neg_deriv_zero_add_sigmaLimit_pos hV₀
  have hderiv : ∀ s : ℝ, deriv normalizedV s = deriv V₀ (s + normalizedShift) := fun s ↦ by
    have hcomp : HasDerivAt normalizedV (critVel (-2) (s + normalizedShift)) s := by
      rw [normalizedV_def]
      simpa only [Function.comp_def, id_eq, smul_eq_mul, mul_one] using
        (hasDerivAt_critSol (-2) (s + normalizedShift)).comp s
          ((hasDerivAt_id s).add_const normalizedShift)
    rw [hcomp.deriv, (hasDerivAt_critSol (-2) (s + normalizedShift)).deriv]
  have hcongr : (fun s ↦ -deriv normalizedV s * Real.exp (-3 * s)) =
      fun s ↦ (-deriv V₀ (s + normalizedShift) * Real.exp (-3 * (s + normalizedShift))) *
        Real.exp (3 * normalizedShift) := funext fun s ↦ by
    rw [hderiv s, mul_assoc, ← Real.exp_add]
    ring_nf
  have hexp : Real.exp (3 * normalizedShift) = 2 / L₀ := by
    rw [normalizedShift_def,
      show 3 * ((1 / 3 : ℝ) * Real.log (2 / L₀)) = Real.log (2 / L₀) by ring,
      Real.exp_log (div_pos two_pos hL₀)]
  have htend :
      Tendsto (fun s ↦ (-deriv V₀ (s + normalizedShift) *
        Real.exp (-3 * (s + normalizedShift))) * Real.exp (3 * normalizedShift))
        atTop (𝓝 (L₀ * (2 / L₀))) := by
    rw [← hexp]
    exact ((tendsto_neg_deriv_mul_exp_neg_three_atTop hV₀).comp
      (tendsto_atTop_add_const_right atTop normalizedShift tendsto_id)).mul_const
      (Real.exp (3 * normalizedShift))
  rw [mul_div_cancel₀ 2 hL₀.ne'] at htend
  exact hcongr ▸ htend

/-- Canonical radial gauge profile $K(r)$ solving `(2.12)` for coupling $g > 0$ and Higgs scale
$H_0 > 0$. -/
noncomputable def monopoleK (g H₀ : ℝ) (r : ℝ) : ℝ :=
  profileKFromV g H₀ normalizedV r

lemma monopoleK_def (g H₀ : ℝ) : monopoleK g H₀ = profileKFromV g H₀ normalizedV := by rfl

@[simp, grind =]
lemma monopoleK_apply (g H₀ r : ℝ) :
    monopoleK g H₀ r = profileKFromV g H₀ normalizedV r := by rfl

lemma monopoleK_of_pos {g H₀ r : ℝ} (hr : 0 < r) :
    monopoleK g H₀ r =
      Real.exp (qOfV (normalizedV (Real.log (monopoleScale g H₀ * r))) / 2) :=
  profileKFromV_of_pos hr

lemma monopoleK_of_nonpos {g H₀ r : ℝ} (hr : r ≤ 0) : monopoleK g H₀ r = 1 :=
  profileKFromV_of_nonpos hr

lemma monopoleK_zero (g H₀ : ℝ) : monopoleK g H₀ 0 = 1 :=
  profileKFromV_zero g H₀ normalizedV

/-- Canonical radial Higgs profile $U(r)$ solving `(2.12)` for coupling $g > 0$ and Higgs scale
$H_0 > 0$. -/
noncomputable def monopoleU (g H₀ : ℝ) (r : ℝ) : ℝ :=
  profileUFromV g H₀ normalizedV r

lemma monopoleU_def (g H₀ : ℝ) : monopoleU g H₀ = profileUFromV g H₀ normalizedV := by rfl

@[simp, grind =]
lemma monopoleU_apply (g H₀ r : ℝ) :
    monopoleU g H₀ r = profileUFromV g H₀ normalizedV r := by rfl

lemma monopoleU_of_pos {g H₀ r : ℝ} (hr : 0 < r) :
    monopoleU g H₀ r =
      -deriv normalizedV (Real.log (monopoleScale g H₀ * r)) /
        (2 * (monopoleScale g H₀ * r) ^ 3) :=
  profileUFromV_of_pos hr

lemma monopoleU_of_nonpos {g H₀ r : ℝ} (hr : r ≤ 0) : monopoleU g H₀ r = 0 :=
  profileUFromV_of_nonpos hr

lemma monopoleU_zero (g H₀ : ℝ) : monopoleU g H₀ 0 = 0 :=
  profileUFromV_zero g H₀ normalizedV

/-! ### 2. Main Existence, Uniqueness, Asymptotics, and Soliton Theorem (Theorem 1) -/

/-- `(monopoleK g H₀, monopoleU g H₀)` solves the radial monopole BVP `(2.12)` for any $g > 0$
and $H_0 > 0$. -/
theorem isMonopoleBVP_monopoleKU {g H₀ : ℝ} (hg : 0 < g) (hH : 0 < H₀) :
    IsMonopoleBVP g H₀ (monopoleK g H₀) (monopoleU g H₀) :=
  isMonopoleBVP_profileFromV hg hH isModifiedBVP_normalizedV tendsto_neg_deriv_normalizedV_atTop

/-- Uniqueness on $(0, \infty)$: any solution of `IsMonopoleBVP g H₀` coincides with
`(monopoleK g H₀, monopoleU g H₀)` for all $r > 0$. -/
theorem monopoleKU_unique {g H₀ : ℝ} (hg : 0 < g) (hH : 0 < H₀)
    {K' U' : ℝ → ℝ} (hBVP : IsMonopoleBVP g H₀ K' U') :
    ∀ r > (0 : ℝ), K' r = monopoleK g H₀ r ∧ U' r = monopoleU g H₀ r :=
  eq_on_Ioi_of_isMonopoleBVP hg hH hBVP (isMonopoleBVP_monopoleKU hg hH)

/-- Strict monotonicity of the canonical monopole profiles: `monopoleK g H₀` is strictly
decreasing and `monopoleU g H₀` is strictly increasing on $(0, \infty)$. -/
theorem monopoleKU_strictMono_and_anti {g H₀ : ℝ} (hg : 0 < g) (hH : 0 < H₀) :
    StrictAntiOn (monopoleK g H₀) (Ioi (0 : ℝ)) ∧
      StrictMonoOn (monopoleU g H₀) (Ioi (0 : ℝ)) :=
  ⟨isMonopoleBVP_strictAntiOn_K hg hH (isMonopoleBVP_monopoleKU hg hH),
    isMonopoleBVP_strictMonoOn_U hg hH (isMonopoleBVP_monopoleKU hg hH)⟩

/-- Sharp asymptotic estimates `(4.33)` and `(4.35)`–`(4.37)` for `(monopoleK g H₀, monopoleU g
H₀)` as $r \to \infty$ and $r \to 0^+$. -/
theorem monopoleKU_asymptotics {g H₀ : ℝ} (hg : 0 < g) (hH : 0 < H₀) :
    (∃ C > (0 : ℝ), monopoleK g H₀ =O[atTop] (fun r ↦ Real.exp (-C * r ^ 3))) ∧
      deriv (fun r ↦ monopoleU g H₀ r - 1) =O[atTop] (fun r ↦ r ^ (-4 : ℤ)) ∧
      (fun r ↦ monopoleU g H₀ r - 1) =O[atTop] (fun r ↦ r ^ (-3 : ℤ)) ∧
      (fun r ↦ monopoleK g H₀ r - 1) =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 2) ∧
      monopoleU g H₀ =O[𝓝[>] (0 : ℝ)] id :=
  profileFromV_asymptotics hg hH isModifiedBVP_normalizedV tendsto_neg_deriv_normalizedV_atTop

/-- Spherically symmetric, finite-energy, unit-topological-charge five-dimensional
Clifford-algebraic Bogomolny monopole generated by `(monopoleK g H₀, monopoleU g H₀)`. -/
theorem monopoleKU_clifford_soliton {g H₀ : ℝ} (hg : 0 < g) (hH : 0 < H₀) :
    (∀ (L : E5 ≃ₗᵢ[ℝ] E5) (x v : E5),
      hedgehogHiggs H₀ (monopoleU g H₀) (L x) =
        CliffordAlgebra.map (euclidQ5Isometry L) (hedgehogHiggs H₀ (monopoleU g H₀) x) ∧
      hedgehogConn g (monopoleK g H₀) (L x) (L v) =
        CliffordAlgebra.map (euclidQ5Isometry L) (hedgehogConn g (monopoleK g H₀) x v)) ∧
      (∀ x : E5, x ≠ 0 →
        (∀ w : Fin 4 → E5,
          cliffordScalarPart (cliffordWedge2 (curvatureForm g (monopoleK g H₀) x) w) = 0) ∧
        (∀ v : E5,
          hodgeStar4 (cliffordWedge2 (curvatureForm g (monopoleK g H₀) x)) v =
            vol5 * covDerivHiggs g H₀ (monopoleK g H₀) (monopoleU g H₀) x v)) ∧
      Integrable (bpsEnergyDensity g H₀ (monopoleK g H₀) (monopoleU g H₀))
        (volume : Measure E5) ∧
      (∫ x : E5, bpsEnergyDensity g H₀ (monopoleK g H₀) (monopoleU g H₀) x) =
        16 * Real.pi ^ 2 * H₀ / g ^ 2 ∧
      Tendsto (topologicalChargeSphere g H₀ (monopoleK g H₀) (monopoleU g H₀)) atTop (𝓝 1) := by
  have hBVP := isMonopoleBVP_monopoleKU hg hH
  refine ⟨fun L x v ↦ ⟨hedgehogHiggs_equivariant H₀ _ L x, hedgehogConn_equivariant g _ L x v⟩,
    fun x hx ↦ bogomolny_of_isMonopoleBVP hg hH hBVP hx,
    integrable_bpsEnergyDensity hg hH hBVP,
    integral_bpsEnergyDensity hg hH hBVP,
    tendsto_topologicalChargeSphere_atTop hg hH hBVP⟩

/-- Main existence and uniqueness theorem: for any $g > 0$ and $H_0 > 0$, the radial monopole
two-point boundary value problem admits a unique solution $(K, U)$ on $(0, \infty)$ with $K$
strictly decreasing, $U$ strictly increasing, sharp asymptotic rates as $r \to \infty$ and
$r \to 0^+$, and a unique $O(5)$-symmetric finite-energy five-dimensional Clifford Bogomolny
monopole of unit topological charge. -/
theorem theorem_2_1 {g H₀ : ℝ} (hg : 0 < g) (hH : 0 < H₀) :
    ∃ K U : ℝ → ℝ,
      IsMonopoleBVP g H₀ K U ∧
      (∀ K' U' : ℝ → ℝ, IsMonopoleBVP g H₀ K' U' →
        ∀ r > (0 : ℝ), K' r = K r ∧ U' r = U r) ∧
      StrictAntiOn K (Ioi (0 : ℝ)) ∧
      StrictMonoOn U (Ioi (0 : ℝ)) ∧
      (∃ C > (0 : ℝ), K =O[atTop] (fun r ↦ Real.exp (-C * r ^ 3))) ∧
      (fun r ↦ U r - 1) =O[atTop] (fun r ↦ r ^ (-3 : ℤ)) ∧
      (fun r ↦ K r - 1) =O[𝓝[>] (0 : ℝ)] (fun r ↦ r ^ 2) ∧
      U =O[𝓝[>] (0 : ℝ)] id ∧
      (∀ (L : E5 ≃ₗᵢ[ℝ] E5) (x v : E5),
        hedgehogHiggs H₀ U (L x) =
          CliffordAlgebra.map (euclidQ5Isometry L) (hedgehogHiggs H₀ U x) ∧
        hedgehogConn g K (L x) (L v) =
          CliffordAlgebra.map (euclidQ5Isometry L) (hedgehogConn g K x v)) ∧
      (∀ x : E5, x ≠ 0 →
        (∀ w : Fin 4 → E5,
          cliffordScalarPart (cliffordWedge2 (curvatureForm g K x) w) = 0) ∧
        (∀ v : E5,
          hodgeStar4 (cliffordWedge2 (curvatureForm g K x)) v =
            vol5 * covDerivHiggs g H₀ K U x v)) ∧
      Integrable (bpsEnergyDensity g H₀ K U) (volume : Measure E5) ∧
      (∫ x : E5, bpsEnergyDensity g H₀ K U x) = 16 * Real.pi ^ 2 * H₀ / g ^ 2 ∧
      Tendsto (topologicalChargeSphere g H₀ K U) atTop (𝓝 1) := by
  have hasy := monopoleKU_asymptotics hg hH
  have hmono := monopoleKU_strictMono_and_anti hg hH
  have hsol := monopoleKU_clifford_soliton hg hH
  exact ⟨monopoleK g H₀, monopoleU g H₀, isMonopoleBVP_monopoleKU hg hH,
    fun K' U' h' ↦ monopoleKU_unique hg hH h', hmono.1, hmono.2,
    hasy.1, hasy.2.2.1, hasy.2.2.2.1, hasy.2.2.2.2,
    hsol.1, hsol.2.1, hsol.2.2.1, hsol.2.2.2.1, hsol.2.2.2.2⟩

/-! ### 3. Intended-Domain Non-Vacuity Witness and Formalization Note Counterexamples -/

/-- Non-degenerate intended-domain witness at $(g, H_0) = (2, 3)$ ($a = 2$): verifies joint
satisfaction of the governing chain `(3.12)`, `(3.5)`, `(3.2)`, and `(2.12)`, strict interior
profile bounds $0 < K(1), U(1) < 1$, strictly non-zero $\mathfrak{so}(5)$ connection and
curvature 2-form at `stdBasis5 0`, and exact finite BPS energy $12 \pi^2$. -/
theorem nonvacuous_monopole_witness :
    IsModifiedBVP normalizedV ∧
      IsLogEq (fun s ↦ qOfV (normalizedV s)) ∧
      IsSqEq (fun s ↦ Real.exp (qOfV (normalizedV s))) ∧
      IsMonopoleBVP 2 3 (monopoleK 2 3) (monopoleU 2 3) ∧
      (0 < monopoleK 2 3 1 ∧ monopoleK 2 3 1 < 1) ∧
      (0 < monopoleU 2 3 1 ∧ monopoleU 2 3 1 < 1) ∧
      hedgehogConn 2 (monopoleK 2 3) (stdBasis5 0) (stdBasis5 1) ∈ so5 ∧
      hedgehogConn 2 (monopoleK 2 3) (stdBasis5 0) (stdBasis5 1) ≠ 0 ∧
      curvatureForm 2 (monopoleK 2 3) (stdBasis5 0) ![stdBasis5 1, stdBasis5 2] ≠ 0 ∧
      (∫ x : E5, bpsEnergyDensity 2 3 (monopoleK 2 3) (monopoleU 2 3) x) = 12 * Real.pi ^ 2 := by
  have hg : (0 : ℝ) < 2 := by norm_num
  have hH : (0 : ℝ) < 3 := by norm_num
  have hBVP := isMonopoleBVP_monopoleKU hg hH
  have hKb := isMonopoleBVP_K_bounds hg hH hBVP one_pos
  have hUb := isMonopoleBVP_U_bounds hg hH hBVP one_pos
  have hx0 : stdBasis5 0 ≠ (0 : E5) := by
    intro h0
    have hn : ‖stdBasis5 0‖ = ‖(0 : E5)‖ := congrArg norm h0
    rw [stdBasis5.orthonormal.norm_eq_one 0, norm_zero] at hn
    exact one_ne_zero hn
  have hnorm0 : ‖stdBasis5 0‖ = 1 := stdBasis5.orthonormal.norm_eq_one 0
  have hdr1 : drForm (stdBasis5 0) (stdBasis5 1) = 0 := by
    rw [drForm_apply_mul, hnorm0, inv_one, one_mul, stdBasis5.orthonormal.2 (by decide)]
  have hdr2 : drForm (stdBasis5 0) (stdBasis5 2) = 0 := by
    rw [drForm_apply_mul, hnorm0, inv_one, one_mul, stdBasis5.orthonormal.2 (by decide)]
  have hde1 : deForm (stdBasis5 0) (stdBasis5 1) = CliffordAlgebra.ι euclidQ5 (stdBasis5 1) := by
    rw [deForm_eq hx0, hnorm0, inv_one, one_smul, hdr1, zero_smul, sub_zero]
  have hde2 : deForm (stdBasis5 0) (stdBasis5 2) = CliffordAlgebra.ι euclidQ5 (stdBasis5 2) := by
    rw [deForm_eq hx0, hnorm0, inv_one, one_smul, hdr2, zero_smul, sub_zero]
  have he0 : hedgehogUnit (stdBasis5 0) = CliffordAlgebra.ι euclidQ5 (stdBasis5 0) := by
    rw [hedgehogUnit_apply, hnorm0, inv_one, one_smul]
  have hb := euclidQ5_isOrthoᵢ_of_orthonormalBasis stdBasis5
  have hι01 : CliffordAlgebra.ι euclidQ5 (stdBasis5 0) *
      CliffordAlgebra.ι euclidQ5 (stdBasis5 1) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun z : Cl5 ↦
      (CliffordAlgebra.basis euclidQ5 stdBasis5.toBasis).repr z {0, 1}) h0
    have hprod : CliffordAlgebra.ι euclidQ5 (stdBasis5 0) *
        CliffordAlgebra.ι euclidQ5 (stdBasis5 1) =
        CliffordAlgebra.basis euclidQ5 stdBasis5.toBasis {0, 1} := by
      have hset : ({0, 1} : Finset (Fin 5)) = insert (0 : Fin 5) (insert 1 ∅) := by rfl
      rw [hset, CliffordAlgebra.basis_insert_of_forall_lt hb (fun _ hm ↦ by
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hm; subst hm; decide),
        CliffordAlgebra.basis_insert_of_forall_lt hb (by simp), CliffordAlgebra.basis_empty,
        mul_one, OrthonormalBasis.coe_toBasis]
    rw [hprod, Module.Basis.repr_self, Finsupp.single_eq_same, map_zero,
      Finsupp.coe_zero, Pi.zero_apply] at hcoeff
    exact one_ne_zero hcoeff
  have hconn_ne : hedgehogConn 2 (monopoleK 2 3) (stdBasis5 0) (stdBasis5 1) ≠ 0 := by
    rw [hedgehogConn_apply, hnorm0, he0, hde1]
    exact smul_ne_zero (div_ne_zero (sub_ne_zero.mpr hKb.2.ne') (by norm_num)) hι01
  have hcurv_ne : curvatureForm 2 (monopoleK 2 3) (stdBasis5 0) ![stdBasis5 1, stdBasis5 2] ≠
      0 := by
    obtain ⟨K', _, hderiv, -, -, -, -, -⟩ := hBVP
    obtain ⟨hK', _⟩ := hderiv 1 one_pos
    rw [curvatureForm_eq hx0 (by norm_num) (hnorm0.symm ▸ hK'), hnorm0, hdr1, hdr2, hde1, hde2]
    simp only [zero_smul, sub_self, mul_zero, smul_zero, sub_zero]
    have hcomm12 : CliffordAlgebra.ι euclidQ5 (stdBasis5 2) *
        CliffordAlgebra.ι euclidQ5 (stdBasis5 1) =
        -(CliffordAlgebra.ι euclidQ5 (stdBasis5 1) *
          CliffordAlgebra.ι euclidQ5 (stdBasis5 2)) := by
      have h := ι_mul_ι_add_swap (stdBasis5 2) (stdBasis5 1)
      rw [stdBasis5.orthonormal.2 (by decide), mul_zero, map_zero] at h
      exact eq_neg_of_add_eq_zero_left h
    have hι12 : CliffordAlgebra.ι euclidQ5 (stdBasis5 1) *
        CliffordAlgebra.ι euclidQ5 (stdBasis5 2) ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun z : Cl5 ↦
        (CliffordAlgebra.basis euclidQ5 stdBasis5.toBasis).repr z {1, 2}) h0
      have hprod : CliffordAlgebra.ι euclidQ5 (stdBasis5 1) *
          CliffordAlgebra.ι euclidQ5 (stdBasis5 2) =
          CliffordAlgebra.basis euclidQ5 stdBasis5.toBasis {1, 2} := by
        have hset : ({1, 2} : Finset (Fin 5)) = insert (1 : Fin 5) (insert 2 ∅) := by rfl
        rw [hset, CliffordAlgebra.basis_insert_of_forall_lt hb (fun _ hm ↦ by
          simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hm; subst hm; decide),
          CliffordAlgebra.basis_insert_of_forall_lt hb (by simp), CliffordAlgebra.basis_empty,
          mul_one, OrthonormalBasis.coe_toBasis]
      rw [hprod, Module.Basis.repr_self, Finsupp.single_eq_same, map_zero,
        Finsupp.coe_zero, Pi.zero_apply] at hcoeff
      exact one_ne_zero hcoeff
    rw [hcomm12, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    have hKsq : 1 - monopoleK 2 3 1 ^ 2 ≠ 0 :=
      (sub_pos.mpr (isMonopoleBVP_K_sq_lt_one hg hH
        (isMonopoleBVP_monopoleKU hg hH) one_pos)).ne'
    exact smul_ne_zero (mul_ne_zero (div_ne_zero hKsq (by norm_num)) two_ne_zero) hι12
  have hE : (∫ x : E5, bpsEnergyDensity 2 3 (monopoleK 2 3) (monopoleU 2 3) x) =
      12 * Real.pi ^ 2 := by
    rw [integral_bpsEnergyDensity hg hH (isMonopoleBVP_monopoleKU hg hH)]; ring
  exact ⟨isModifiedBVP_normalizedV, isLogEq_of_isModifiedBVP isModifiedBVP_normalizedV,
    isSqEq_of_isLogEq (isLogEq_of_isModifiedBVP isModifiedBVP_normalizedV),
    isMonopoleBVP_monopoleKU hg hH, hKb, hUb,
    hedgehogConn_mem_so5 2 (monopoleK 2 3) hx0 (stdBasis5 1), hconn_ne, hcurv_ne, hE⟩

/-- Counterexample showing that for `G = qOfV ∘ normalizedV` solving `IsLogEq G`,
`deriv (exp ∘ G) ≠ exp(G) * G` (omitting the factor `G'`), and the first-order identity
`(G - exp(G))' - 3(G - exp(G)) + 2(1 - exp(G))² = 0` (omitting the second derivative)
both fail. -/
theorem erratum_eq_3_4_and_3_7_counterexample :
    let G := fun s ↦ qOfV (normalizedV s)
    IsLogEq G ∧
      (∃ s : ℝ, deriv (fun u ↦ Real.exp (G u)) s ≠ Real.exp (G s) * G s) ∧
      ¬ (∀ s : ℝ, deriv (fun u ↦ G u - Real.exp (G u)) s -
        3 * (G s - Real.exp (G s)) + 2 * (1 - Real.exp (G s)) ^ 2 = 0) := by
  intro G
  have hG : IsLogEq G := isLogEq_of_isModifiedBVP isModifiedBVP_normalizedV
  have hG_lt : ∀ s : ℝ, G s < 0 :=
    fun s ↦ qOfV_lt_zero (isModifiedBVP_lt_neg_one isModifiedBVP_normalizedV s)
  have hG_eq : ∀ s : ℝ, G s - Real.exp (G s) = normalizedV s :=
    fun s ↦ qOfV_sub_exp (isModifiedBVP_lt_neg_one isModifiedBVP_normalizedV s)
  have hlim_G : Tendsto G atBot (𝓝 0) := by
    obtain ⟨_, _, _, _, hbot, _⟩ := hG
    exact hbot
  have h_3_4 : ∃ s : ℝ, deriv (fun u ↦ Real.exp (G u)) s ≠ Real.exp (G s) * G s := by
    by_contra hall
    push Not at hall
    have hGd_has : ∀ s : ℝ, HasDerivAt G (deriv G s) s := fun s ↦ by
      have hcomp := hasDerivAt_qOfV_comp isModifiedBVP_normalizedV s
      exact hcomp.congr_deriv hcomp.deriv.symm
    have hGd_eq : ∀ s : ℝ, deriv G s = G s := fun s ↦ by
      have h1 : deriv (fun u ↦ Real.exp (G u)) s = Real.exp (G s) * deriv G s :=
        ((hGd_has s).exp).deriv
      have h2 := h1.symm.trans (hall s)
      exact mul_left_cancel₀ (Real.exp_pos (G s)).ne' h2
    have hconst_d : ∀ s : ℝ, HasDerivAt (fun u ↦ Real.exp (-u) * G u) 0 s := fun s ↦ by
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s :=
        (hasDerivAt_neg s).exp.congr_deriv (by simp)
      have hGd : HasDerivAt G (G s) s := (hGd_eq s) ▸ hGd_has s
      refine (hexp.mul hGd).congr_deriv ?_
      ring
    have hconst : ∀ s : ℝ, Real.exp (-s) * G s = G 0 := fun s ↦ by
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ hconst_d u) intervalIntegrable_const (a := (0 : ℝ)) (b := s)
      simp only [intervalIntegral.integral_zero, neg_zero, Real.exp_zero, one_mul] at hint
      linarith
    have hO : (fun s ↦ Real.exp (-s) * G s) =O[atBot] (fun s ↦ Real.exp s) := by
      have hG_O := (qOfV_isTheta_exp_two_atBot isModifiedBVP_normalizedV).isBigO
      refine ((isBigO_refl (fun s : ℝ ↦ Real.exp (-s)) atBot).mul hG_O).trans
        (IsBigO.of_bound' (Filter.Eventually.of_forall fun s ↦ ?_))
      rw [← Real.exp_add, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by linarith)
    have hlim0 : Tendsto (fun s ↦ Real.exp (-s) * G s) atBot (𝓝 0) :=
      hO.trans_tendsto Real.tendsto_exp_atBot
    have hlimG0 : Tendsto (fun s ↦ Real.exp (-s) * G s) atBot (𝓝 (G 0)) :=
      tendsto_const_nhds.congr fun s ↦ (hconst s).symm
    exact (hG_lt 0).ne (tendsto_nhds_unique hlimG0 hlim0)
  have h_3_7 : ¬ (∀ s : ℝ, deriv (fun u ↦ G u - Real.exp (G u)) s -
      3 * (G s - Real.exp (G s)) + 2 * (1 - Real.exp (G s)) ^ 2 = 0) := by
    intro hall
    have hlim : Tendsto (fun s ↦ deriv (fun u ↦ G u - Real.exp (G u)) s -
        3 * (G s - Real.exp (G s)) + 2 * (1 - Real.exp (G s)) ^ 2) atBot (𝓝 3) := by
      have hderiv_eq : ∀ s : ℝ,
          deriv (fun u ↦ G u - Real.exp (G u)) s = deriv normalizedV s := fun s ↦ by
        congr 1; ext u; exact hG_eq u
      have hd0 : Tendsto (deriv normalizedV) atBot (𝓝 0) :=
        (deriv_isBigO_exp_four_atBot isModifiedBVP_normalizedV).trans_tendsto
          (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num)))
      have hVbot : Tendsto normalizedV atBot (𝓝 (-1)) :=
        isModifiedBVP_normalizedV.choose_spec.2.2.1
      have hexp1 : Tendsto (fun s ↦ Real.exp (G s)) atBot (𝓝 1) := by
        simpa only [Function.comp_def, Real.exp_zero] using
          Real.continuous_exp.continuousAt.tendsto.comp hlim_G
      have hcongr : (fun s ↦ deriv (fun u ↦ G u - Real.exp (G u)) s -
          3 * (G s - Real.exp (G s)) + 2 * (1 - Real.exp (G s)) ^ 2) =
          fun s ↦ deriv normalizedV s - 3 * normalizedV s + 2 * (1 - Real.exp (G s)) ^ 2 :=
        funext fun s ↦ by rw [hderiv_eq s, hG_eq s]
      rw [hcongr]
      simpa using (hd0.sub (hVbot.const_mul 3)).add
        ((((tendsto_const_nhds (x := (1 : ℝ))).sub hexp1).pow 2).const_mul 2)
    have hlim0 : Tendsto (fun s ↦ deriv (fun u ↦ G u - Real.exp (G u)) s -
        3 * (G s - Real.exp (G s)) + 2 * (1 - Real.exp (G s)) ^ 2) atBot (𝓝 0) :=
      tendsto_const_nhds.congr fun s ↦ (hall s).symm
    exact absurd (tendsto_nhds_unique hlim hlim0) (by norm_num)
  exact ⟨hG, h_3_4, h_3_7⟩

/-- Counterexample showing that $V \equiv 0$ is not an equilibrium of $V'' + 3V' = R(V)$:
$R(0) = 4 \neq 0$ and `shootSol 0 0` is not identically $0$, whereas $-1$ is the genuine
equilibrium (`monopoleRHS (-1) = 0` and `shootSol (-1) 0 t = -1`). -/
theorem erratum_equilibrium_zero_counterexample :
    monopoleRHS 0 = 4 ∧
      ¬ (∀ t : ℝ, shootSol 0 0 t = 0) ∧
      monopoleRHS (-1) = 0 ∧
      (∀ t : ℝ, shootSol (-1) 0 t = -1) := by
  refine ⟨by rw [monopoleRHS_of_ge (by norm_num)]; norm_num, ?_,
    monopoleRHS_neg_one, fun t ↦ (shootSol_eq_neg_one_const t).1⟩
  intro hall
  have hvel0 : shootVel 0 0 = fun _ : ℝ ↦ (0 : ℝ) := funext fun t ↦ by
    have hd : HasDerivAt (shootSol 0 0) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hall)
    exact (hasDerivAt_shootSol 0 0 t).unique hd
  have hdv : HasDerivAt (shootVel 0 0) 0 0 := hvel0 ▸ hasDerivAt_const 0 (0 : ℝ)
  have hdv' := hasDerivAt_shootVel 0 0 0
  rw [shootSol_zero, shootVel_zero, monopoleRHS_of_ge (by norm_num)] at hdv'
  linarith [hdv.unique hdv']

/-- Counterexample showing that on the critical shooting trajectory at $m = -2 < -1$,
$n = \mathrm{shootSlope}\ (-2) > 0$, and $t = 1 > 0$ (where $V(s; -2, n) < -1$ for all
$s \ge 0$), the integral formula omitting the factor $1/3$ on $n(1 - e^{-3t})$ disagrees with
`shootSol (-2) (shootSlope (-2)) 1`. -/
theorem erratum_eq_4_5_missing_one_third :
    let m : ℝ := -2
    let n : ℝ := shootSlope (-2)
    m < -1 ∧
      0 < n ∧
      (∀ s ≥ (0 : ℝ), shootSol m n s < -1) ∧
      shootSol m n 1 ≠
        m + n * (1 - Real.exp (-3 * 1)) +
          ∫ s₁ in (0 : ℝ)..1, Real.exp (-3 * s₁) *
            ∫ s₂ in (0 : ℝ)..s₁, monopoleRHS (shootSol m n s₂) * Real.exp (3 * s₂) := by
  intro m n
  have hm : m < -1 := neg_two_lt_neg_one_main
  have hn_mem : n ∈ betaZero m := shootSlope_mem_betaZero hm
  have hn_pos : 0 < n := shootSlope_pos hm
  refine ⟨hm, hn_pos, fun s hs ↦ shootSol_lt_neg_one_of_mem_betaZero hm hn_mem hs, ?_⟩
  rw [shootSol_eq_integral m n 1]
  intro heq
  have h1 := add_right_cancel heq
  have h2 := add_left_cancel h1
  have hexp : Real.exp (-3 * (1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hne : 1 - Real.exp (-3 * (1 : ℝ)) ≠ 0 := (sub_pos.mpr hexp).ne'
  have h3 : n / 3 = n := mul_right_cancel₀ hne h2
  linarith

/-- Counterexample showing that on $(0, \infty)$ for $m = -2 < -1$, $n_1 = \mathrm{shootSlope}\
(-2) / 2$, $n_2 = \mathrm{shootSlope}\ (-2)$, and $w(t) = V(t; m, n_2) - V(t; m, n_1)$ (with
both trajectories remaining below $-1$), the corrected comparison equation
$w''(t) + 3 w'(t) = R'(\xi) w(t)$ holds at every $t > 0$ for an intermediate point
$\xi \in (V(t; m, n_1), V(t; m, n_2))$, whereas for every $t > 0$ the MVT choice fails
$w''(t) + w'(t) = R'(\xi) w(t)$, and for sufficiently small $t > 0$ no $\xi \in \mathbb{R}$
satisfies $w''(t) + w'(t) = R'(\xi) w(t)$. -/
theorem erratum_eq_4_15_damping_counterexample :
    let m : ℝ := -2
    let n₁ : ℝ := shootSlope (-2) / 2
    let n₂ : ℝ := shootSlope (-2)
    let w : ℝ → ℝ := fun t ↦ shootSol m n₂ t - shootSol m n₁ t
    m < -1 ∧
      0 < n₁ ∧ n₁ < n₂ ∧
      (∀ t ≥ (0 : ℝ), shootSol m n₂ t < -1) ∧
      (∀ t > (0 : ℝ), shootSol m n₁ t < shootSol m n₂ t) ∧
      (∀ t > (0 : ℝ),
        (∃ ξ ∈ Ioo (shootSol m n₁ t) (shootSol m n₂ t),
          deriv (deriv w) t + 3 * deriv w t = deriv monopoleRHS ξ * w t) ∧
        (∀ ξ : ℝ,
          monopoleRHS (shootSol m n₂ t) - monopoleRHS (shootSol m n₁ t) =
              deriv monopoleRHS ξ * w t →
            deriv (deriv w) t + deriv w t < deriv monopoleRHS ξ * w t)) ∧
      (∃ t > (0 : ℝ), ∀ ξ : ℝ,
        deriv (deriv w) t + deriv w t < 0 ∧
          deriv (deriv w) t + deriv w t ≠ deriv monopoleRHS ξ * w t) := by
  intro m n₁ n₂ w
  have hm : m < -1 := neg_two_lt_neg_one_main
  have hn₂_mem : n₂ ∈ betaZero m := shootSlope_mem_betaZero hm
  have hn₂_pos : 0 < n₂ := shootSlope_pos hm
  have hn₁_pos : 0 < n₁ := half_pos hn₂_pos
  have hn₁₂ : n₁ < n₂ := by dsimp [n₁, n₂]; linarith
  have hw' : deriv w = fun t ↦ shootVel m n₂ t - shootVel m n₁ t := funext fun t ↦
    ((hasDerivAt_shootSol m n₂ t).fun_sub (hasDerivAt_shootSol m n₁ t)).deriv
  have hw'' : ∀ t : ℝ, deriv (deriv w) t =
      -3 * deriv w t + (monopoleRHS (shootSol m n₂ t) - monopoleRHS (shootSol m n₁ t)) := by
    intro t
    rw [hw']
    have hd := ((hasDerivAt_shootVel m n₂ t).fun_sub (hasDerivAt_shootVel m n₁ t)).deriv
    rw [hd]
    ring
  have hw'_pos : ∀ t ≥ (0 : ℝ), 0 < deriv w t := fun t ht ↦ by
    rw [hw']
    exact sub_pos.mpr (shootVel_lt_shootVel_of_lt hn₁₂ t ht)
  have hsol_lt : ∀ t > (0 : ℝ), shootSol m n₁ t < shootSol m n₂ t :=
    shootSol_lt_shootSol_of_lt hn₁₂
  refine ⟨hm, hn₁_pos, hn₁₂,
    fun t ht ↦ shootSol_lt_neg_one_of_mem_betaZero hm hn₂_mem ht,
    hsol_lt, fun t ht ↦ ⟨?_, ?_⟩, ?_⟩
  · have hlt_t := hsol_lt t ht
    obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope monopoleRHS
      (fun x ↦ if x < -1 then 4 * Real.exp (qOfV x) else 4) hlt_t
      continuous_monopoleRHS.continuousOn (fun x _ ↦ hasDerivAt_monopoleRHS x)
    refine ⟨ξ, hξ_mem, ?_⟩
    have hw_pos : 0 < w t := sub_pos.mpr hlt_t
    have hmvt :
        monopoleRHS (shootSol m n₂ t) - monopoleRHS (shootSol m n₁ t) =
          deriv monopoleRHS ξ * w t := by
      have hslope :
          (monopoleRHS (shootSol m n₂ t) - monopoleRHS (shootSol m n₁ t)) / w t =
            deriv monopoleRHS ξ := by
        simpa [w, slope_def_field, (hasDerivAt_monopoleRHS ξ).deriv] using hξ_slope.symm
      exact (div_eq_iff hw_pos.ne').mp hslope
    linarith [hw'' t]
  · intro ξ hξ
    linarith [hw'' t, hw'_pos t ht.le]
  · let g : ℝ → ℝ := fun t ↦ deriv (deriv w) t + deriv w t
    have hg_eq : g = fun t ↦
        -2 * (shootVel m n₂ t - shootVel m n₁ t) +
          (monopoleRHS (shootSol m n₂ t) - monopoleRHS (shootSol m n₁ t)) := by
      funext t
      dsimp only [g]
      rw [hw'' t, hw']
      ring
    have hg_cont : Continuous g := by
      rw [hg_eq]
      exact (continuous_const.mul
        ((continuous_shootVel_apply m n₂).sub (continuous_shootVel_apply m n₁))).add
        ((continuous_monopoleRHS.comp (continuous_shootSol_apply m n₂)).sub
          (continuous_monopoleRHS.comp (continuous_shootSol_apply m n₁)))
    have hg0 : g 0 < 0 := by
      rw [hg_eq]
      simp only [shootVel_zero, shootSol_zero, sub_self, add_zero]
      linarith
    obtain ⟨t, ht_neg, ht_pos⟩ :=
      ((((hg_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).eventually
        (Iio_mem_nhds hg0))).and self_mem_nhdsWithin).exists
    refine ⟨t, ht_pos, fun ξ ↦ ⟨ht_neg, ?_⟩⟩
    have hR'_pos : 0 < deriv monopoleRHS ξ := by
      rw [(hasDerivAt_monopoleRHS ξ).deriv]
      exact (monopoleRHS_deriv_bounds ξ).1
    have hw_pos : 0 < w t := sub_pos.mpr (hsol_lt t ht_pos)
    have hrhs_pos : 0 < deriv monopoleRHS ξ * w t := mul_pos hR'_pos hw_pos
    exact (ht_neg.trans hrhs_pos).ne

/-- Counterexample showing that for `normalizedV`, $V(s) + (-V'(0) + \sigma(s)) e^{3s}$
multiplied by $e^{-3s}$ does not converge to $0$ as $s \to +\infty$
(it converges to $\frac{2}{3}(-V'(0) + \sigma(\infty)) \neq 0$). -/
theorem erratum_eq_4_20_missing_one_third :
    ¬ Tendsto
        (fun s ↦ (normalizedV s +
          (-deriv normalizedV 0 + sigmaIntegral normalizedV s) * Real.exp (3 * s)) *
            Real.exp (-3 * s))
        atTop (𝓝 0) := by
  intro hlim0
  have hV := isModifiedBVP_normalizedV
  set L : ℝ := -deriv normalizedV 0 + sigmaLimit normalizedV
  have hL : 0 < L := neg_deriv_zero_add_sigmaLimit_pos hV
  have hcongr : (fun s ↦ (normalizedV s +
      (-deriv normalizedV 0 + sigmaIntegral normalizedV s) * Real.exp (3 * s)) *
        Real.exp (-3 * s)) =
      fun s ↦ normalizedV s * Real.exp (-3 * s) +
        (-deriv normalizedV 0 + sigmaIntegral normalizedV s) := funext fun s ↦ by
    rw [add_mul, mul_assoc, ← Real.exp_add]
    simp
  have hlimL :
      Tendsto (fun s ↦ normalizedV s * Real.exp (-3 * s) +
        (-deriv normalizedV 0 + sigmaIntegral normalizedV s)) atTop (𝓝 (-(L / 3) + L)) :=
    (tendsto_mul_exp_neg_three_atTop hV).add
      (tendsto_const_nhds.add (tendsto_sigmaIntegral_atTop hV))
  rw [hcongr] at hlim0
  linarith [tendsto_nhds_unique hlimL hlim0]

/-- Counterexample showing that on the critical shooting trajectory at $m = -2$,
$V_{tt}(0; -2, n(-2)) < 0$ rather than $V_{tt} > 0$. -/
theorem erratum_eq_4_27_second_deriv_sign :
    deriv (shootVel (-2) (shootSlope (-2))) 0 < 0 :=
  deriv_shootVel_neg_of_mem_betaZero neg_two_lt_neg_one_main
    (shootSlope_mem_betaZero neg_two_lt_neg_one_main) le_rfl

/-- Counterexample for Lemma 8 and the Remarks (`main.tex:890, 912-913, 931-935`):
shows that $\beta^0(m) = \emptyset$ for every $m \in (-1, 0)$, and at $m = -2$,
$\beta^-(-2) = (-\infty, \mathrm{shootSlope}\ (-2))$ and
$\beta^+(-2) = (\mathrm{shootSlope}\ (-2), \infty)$ share the critical endpoint. -/
theorem erratum_lemma8_remarks_threshold_counterexample :
    (∀ m ∈ Ioo (-1 : ℝ) 0, betaZero m = ∅) ∧
      (betaNeg (-2) = Iio (shootSlope (-2)) ∧ betaPos (-2) = Ioi (shootSlope (-2))) := by
  refine ⟨fun m hm ↦ ?_, betaNeg_eq_Iio neg_two_lt_neg_one_main,
    betaPos_eq_Ioi neg_two_lt_neg_one_main⟩
  ext n
  simp only [mem_empty_iff_false, iff_false]
  intro hn
  have hcont : ContinuousAt (shootSol m n) 0 := (continuous_shootSol_apply m n).continuousAt
  have hm_gt : (-1 : ℝ) < shootSol m n 0 := by simpa using hm.1
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), (-1 : ℝ) < shootSol m n t :=
    (hcont.tendsto.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds hm_gt)
  obtain ⟨t, ht_gt, ht_pos⟩ := (ht.and self_mem_nhdsWithin).exists
  exact absurd ((mem_betaZero_iff.mp hn) t ht_pos).2 (not_le.mpr ht_gt)

/-- Counterexample showing that omitting $H_0$ in the denominator of the surface-integral
normalization gives $\lim_{R \to \infty} \Psi_{\mathrm{printed}}(R) = 3 \neq 1$ at
$(g, H_0) = (2, 3)$ on `(monopoleK 2 3, monopoleU 2 3)`. -/
theorem erratum_eq_2_6_missing_H0 :
    let ψ_printed := fun R : ℝ ↦
      ((2 : ℝ) ^ 2 / (16 * Real.pi ^ 2)) *
        ∫ x in sphere (0 : E5) R,
          chiralTrace
            (hedgehogHiggs 3 (monopoleU 2 3) x *
              hodgeStar4 (cliffordWedge2 (curvatureForm 2 (monopoleK 2 3) x))
                ((‖x‖⁻¹ : ℝ) • x)) ∂μHE[4]
    Tendsto ψ_printed atTop (𝓝 3) ∧ ¬ Tendsto ψ_printed atTop (𝓝 1) := by
  intro ψ_printed
  have hg : (0 : ℝ) < 2 := by norm_num
  have hH : (0 : ℝ) < 3 := by norm_num
  have hcharge := tendsto_topologicalChargeSphere_atTop hg hH (isMonopoleBVP_monopoleKU hg hH)
  have hcongr : ψ_printed =
      fun R : ℝ ↦ 3 * topologicalChargeSphere 2 3 (monopoleK 2 3) (monopoleU 2 3) R := by
    funext R
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    simp only [ψ_printed, topologicalChargeSphere_apply]
    field_simp [hpi]
  have hlim3 : Tendsto ψ_printed atTop (𝓝 3) := by
    rw [hcongr]
    simpa only [mul_one] using hcharge.const_mul 3
  exact ⟨hlim3, fun hlim1 ↦ absurd (tendsto_nhds_unique hlim3 hlim1) (by norm_num)⟩

/-- Counterexample showing that pulling $dK/d\tau$ outside the $\tau$-derivative and omitting
the exponent $2$ on $(1 - K^2)^2$ fails on $(0, \infty)$ for
$K_\tau(\tau) = \mathrm{monopoleK}\ 2\ 3\ (\tau / \mathrm{monopoleScale}\ 2\ 3)$: `Kτ` solves
`IsCombinedRadialEq Kτ`, whereas the un-squared left-hand side diverges to $-\infty$ as
$\tau \to \infty$ and is nonzero at some $\tau > 0$. -/
theorem erratum_eq_3_1_combined_eq :
    let Kτ : ℝ → ℝ := fun τ ↦ monopoleK 2 3 (τ / monopoleScale 2 3)
    let lhs_printed : ℝ → ℝ := fun τ ↦
      deriv (fun t ↦ (1 - Kτ t ^ 2) / (t ^ 2 * Kτ t)) τ * deriv Kτ τ +
        (1 - Kτ τ ^ 2) / τ ^ 4
    IsCombinedRadialEq Kτ ∧
      Tendsto lhs_printed atTop atBot ∧
      ∃ τ > (0 : ℝ), lhs_printed τ ≠ 0 := by
  intro Kτ lhs_printed
  have hg : (0 : ℝ) < 2 := by norm_num
  have hH : (0 : ℝ) < 3 := by norm_num
  have hBVP := isMonopoleBVP_monopoleKU hg hH
  have hBVP_unfold := hBVP
  rw [isMonopoleBVP_iff] at hBVP_unfold
  obtain ⟨K', U', hderiv, heq, -, hKinf, -, hUinf⟩ := hBVP_unfold
  set a : ℝ := monopoleScale 2 3
  have ha : 0 < a := monopoleScale_pos hg hH
  have ha_ne : a ≠ 0 := ha.ne'
  have hK_bds : ∀ r > (0 : ℝ), 0 < monopoleK 2 3 r ∧ monopoleK 2 3 r < 1 :=
    fun r hr ↦ isMonopoleBVP_K_bounds hg hH hBVP hr
  have hlhs_eq : ∀ τ > (0 : ℝ),
      lhs_printed τ =
        -((1 + Kτ τ ^ 2) * monopoleU 2 3 (τ / a) ^ 2 / (1 - Kτ τ ^ 2) ^ 2) * τ ^ 2 +
          2 * monopoleU 2 3 (τ / a) / τ + (1 - Kτ τ ^ 2) / τ ^ 4 := by
    intro τ hτ
    have hτa : 0 < τ / a := div_pos hτ ha
    have hK_pos : 0 < Kτ τ := (hK_bds (τ / a) hτa).1
    have hK_lt : Kτ τ < 1 := (hK_bds (τ / a) hτa).2
    have h1K : 0 < 1 - Kτ τ ^ 2 := by nlinarith
    have hKτ_d : ∀ t > (0 : ℝ), HasDerivAt Kτ (K' (t / a) / a) t := fun t ht ↦
      ((hderiv (t / a) (div_pos ht ha)).1.comp t ((hasDerivAt_id t).div_const a)).congr_deriv
        (by ring)
    have hnum_d : HasDerivAt (fun t ↦ 1 - Kτ t ^ 2) (-(2 * Kτ τ * (K' (τ / a) / a))) τ :=
      ((hasDerivAt_const τ (1 : ℝ)).fun_sub ((hKτ_d τ hτ).pow 2)).congr_deriv (by ring)
    have hden_d :
        HasDerivAt (fun t ↦ t ^ 2 * Kτ t) (2 * τ * Kτ τ + τ ^ 2 * (K' (τ / a) / a)) τ :=
      ((hasDerivAt_pow 2 τ).fun_mul (hKτ_d τ hτ)).congr_deriv (by ring)
    have hden_ne : τ ^ 2 * Kτ τ ≠ 0 := by positivity
    have hquo_d := hnum_d.fun_div hden_d hden_ne
    have hK'_eq :
        K' (τ / a) / a = -(τ ^ 2 * Kτ τ * monopoleU 2 3 (τ / a)) / (1 - Kτ τ ^ 2) := by
      have hKU := (heq (τ / a) hτa).1
      have hden1 : a ^ 3 * (τ / a) ^ 2 ≠ 0 := by positivity
      have hmul : a * τ ^ 2 * Kτ τ * monopoleU 2 3 (τ / a) =
          -((1 - Kτ τ ^ 2) * K' (τ / a)) := by
        calc
          a * τ ^ 2 * Kτ τ * monopoleU 2 3 (τ / a)
              = a ^ 3 * (τ / a) ^ 2 * (Kτ τ * monopoleU 2 3 (τ / a)) := by
                field_simp [ha_ne]
          _ = a ^ 3 * (τ / a) ^ 2 *
                (-((1 - Kτ τ ^ 2) / (a ^ 3 * (τ / a) ^ 2)) * K' (τ / a)) := by
                rw [show Kτ τ = monopoleK 2 3 (τ / a) from rfl, hKU]
          _ = -((1 - Kτ τ ^ 2) * K' (τ / a)) := by field_simp [hden1]
      field_simp [ha_ne, h1K.ne']
      linarith
    dsimp only [lhs_printed]
    rw [hquo_d.deriv, (hKτ_d τ hτ).deriv, hK'_eq]
    field_simp [hτ.ne', hK_pos.ne', h1K.ne']
    ring
  have hlim : Tendsto lhs_printed atTop atBot := by
    have hdiv_top : Tendsto (fun τ : ℝ ↦ τ / a) atTop atTop := tendsto_id.atTop_div_const ha
    have hKτ_top : Tendsto Kτ atTop (𝓝 0) := hKinf.comp hdiv_top
    have hUτ_top : Tendsto (fun τ : ℝ ↦ monopoleU 2 3 (τ / a)) atTop (𝓝 1) := hUinf.comp hdiv_top
    have hc_top : Tendsto
        (fun τ : ℝ ↦ (1 + Kτ τ ^ 2) * monopoleU 2 3 (τ / a) ^ 2 / (1 - Kτ τ ^ 2) ^ 2)
        atTop (𝓝 1) := by
      have hnum : Tendsto (fun τ : ℝ ↦ (1 + Kτ τ ^ 2) * monopoleU 2 3 (τ / a) ^ 2) atTop
          (𝓝 ((1 + (0 : ℝ) ^ 2) * (1 : ℝ) ^ 2)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).add (hKτ_top.pow 2)).mul (hUτ_top.pow 2)
      have hden :
          Tendsto (fun τ : ℝ ↦ (1 - Kτ τ ^ 2) ^ 2) atTop (𝓝 ((1 - (0 : ℝ) ^ 2) ^ 2)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hKτ_top.pow 2)).pow 2
      simpa [Pi.div_def] using hnum.div hden (by norm_num)
    have htail_top : Tendsto
        (fun τ : ℝ ↦ 2 * monopoleU 2 3 (τ / a) / τ + (1 - Kτ τ ^ 2) / τ ^ 4) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun τ : ℝ ↦ 2 * monopoleU 2 3 (τ / a) * τ⁻¹) atTop (𝓝 (2 * 1 * 0)) :=
        (hUτ_top.const_mul 2).mul tendsto_inv_atTop_zero
      have ht2 : Tendsto (fun τ : ℝ ↦ (1 - Kτ τ ^ 2) * (τ⁻¹) ^ 4) atTop
          (𝓝 ((1 - (0 : ℝ) ^ 2) * 0 ^ 4)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hKτ_top.pow 2)).mul
          (tendsto_inv_atTop_zero.pow 4)
      have hsum : Tendsto
          (fun τ : ℝ ↦ 2 * monopoleU 2 3 (τ / a) * τ⁻¹ + (1 - Kτ τ ^ 2) * (τ⁻¹) ^ 4)
          atTop (𝓝 (2 * 1 * 0 + (1 - (0 : ℝ) ^ 2) * 0 ^ 4)) := ht1.add ht2
      simpa [div_eq_mul_inv, inv_pow] using hsum
    have hle : ∀ᶠ τ in atTop, lhs_printed τ ≤ -(1 / 2 : ℝ) * τ ^ 2 + 1 := by
      have h1 := eventually_gt_atTop (0 : ℝ)
      have h2 := hc_top.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
      have h3 := htail_top.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
      filter_upwards [h1, h2, h3] with τ hτ hc htail
      rw [hlhs_eq τ hτ]
      have hsq_nn : 0 ≤ τ ^ 2 := sq_nonneg τ
      nlinarith
    have hbound : Tendsto (fun τ : ℝ ↦ -(1 / 2 : ℝ) * τ ^ 2 + 1) atTop atBot :=
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop_of_neg
        (by norm_num : -(1 / 2 : ℝ) < 0)).atBot_add tendsto_const_nhds
    exact tendsto_atBot_mono' atTop hle hbound
  refine ⟨isCombinedRadialEq_of_isMonopoleBVP hg hH hBVP, hlim, ?_⟩
  obtain ⟨τ, hτ_pos, hτ_neg⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually (eventually_lt_atBot (0 : ℝ)))).exists
  exact ⟨τ, hτ_pos, hτ_neg.ne⟩

end Papers.arxiv_1003_1441
