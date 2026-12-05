module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun Daochun, Gu Zhendong, Liu Weiqun, Yue
   Chao, "The order of complex numbers", arXiv:1003.4906 (v1), https://arxiv.org/abs/1003.4906.
   Original paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1003_4906.LexOrder
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Set Operations in the Complex Plane

Formalizes Section 3 (and Definition 8) of Sun, Gu, Liu, and Yue, *The order of complex numbers*
(`arXiv:1003.4906v1`), defining rotation, dilation, translation, inversion, and radication (square
root) operations on subsets of `ℂ`, proving their fundamental membership equivalences, and
characterizing the images of lexicographic half-planes `{z : ℂ | z ≥ᶜ A}`.

## Main declarations

- `Papers.arxiv_1003_4906.halfPlane`: the lexicographic half-plane `{z : ℂ | z ≥ᶜ A}`
  (`Definition 8`), with partition lemma `halfPlane_re_partition`.
- `Papers.arxiv_1003_4906.rotSet`, `Papers.arxiv_1003_4906.mul_exp_mem_iff_mem_rotSet_neg`,
  `Papers.arxiv_1003_4906.rotSet_halfPlane`: rotation set (`Definition 2`), geometric properties
  (`Remark 1`), membership equivalence (`Theorem 6`), and rotated half-plane (`Example 1`).
- `Papers.arxiv_1003_4906.dilSet`, `Papers.arxiv_1003_4906.divSet`,
  `Papers.arxiv_1003_4906.smul_mem_iff_mem_divSet`: dilation and division sets (`Definition 3`),
  stretching properties (`Remark 2`), and membership equivalence (`Theorem 7`).
- `Papers.arxiv_1003_4906.transSet`, `Papers.arxiv_1003_4906.subSet`,
  `Papers.arxiv_1003_4906.add_mem_iff_mem_subSet`: translation sets (`Definition 4`), translation
  properties (`Remark 3`), and membership equivalence (`Theorem 8`).
- `Papers.arxiv_1003_4906.invSet`, `Papers.arxiv_1003_4906.inv_mem_iff_mem_invSet`,
  `Papers.arxiv_1003_4906.invSet_halfPlane_sdiff_zero`,
  `Papers.arxiv_1003_4906.invSet_halfPlane_open_part_eq_ball`: inversion set (`Definition 5`),
  unit-circle reflection (`Remark 4`), membership equivalence (`Theorem 9`), and inverted
  half-plane (`Example 2`, correcting the source's reversed inequality `a₁ z₁² + a₁ z₂² > z₁` to
  `a₁ (z₁² + z₂²) < z₁`, witnessed by `example2_source_counterexample`).
- `Papers.arxiv_1003_4906.sqrtSet`, `Papers.arxiv_1003_4906.sq_mem_iff_mem_sqrtSet`,
  `Papers.arxiv_1003_4906.sqrtSet_halfPlane`: radication set (`Definition 6`), membership
  equivalence (`Theorem 10`), and hyperbolic radication domain (`Example 3`).

## Paper correspondence

- Section 3, Definition 2 (rotation set): `rotSet`.
- Section 3, Remark 1 (identity, composition, modulus preservation): `rotSet_zero`, `rotSet_add`,
  `mem_rotSet_norm_eq`.
- Section 3, Theorem 6 (rotation membership equivalence): `mul_exp_mem_iff_mem_rotSet_neg`.
- Section 3, Example 1 (rotated lexicographic half-plane): `rotSet_halfPlane`.
- Section 3, Definition 3 (dilation and division sets): `dilSet`, `divSet`.
- Section 3, Remark 2 (unit dilation and multiplicative composition): `dilSet_one`, `dilSet_mul`.
- Section 3, Theorem 7 (dilation/division membership equivalence, explicitly requiring `r ≠ 0` or
  `0 < r`): `smul_mem_iff_mem_divSet`, `smul_mem_iff_mem_divSet_of_pos`.
- Section 3, Definition 4 (translation and difference sets): `transSet`, `subSet`.
- Section 3, Remark 3 (zero translation and additive composition): `transSet_zero`,
  `transSet_add`.
- Section 3, Theorem 8 (translation membership equivalence): `add_mem_iff_mem_subSet`.
- Section 3, Definition 5 (inversion set): `invSet`.
- Section 3, Remark 4 (involutivity and unit-circle reflection): `invSet_invSet`,
  `mem_invSet_unitCircle_iff`.
- Section 3, Theorem 9 (inversion membership equivalence): `inv_mem_iff_mem_invSet`.
- Section 3, Example 2 (inverted half-plane, repairing `a₁ z₁² + a₁ z₂² > z₁` to
  `a₁ (z₁² + z₂²) < z₁` and explicitly assuming `0 < A.re` for the open-disc locus):
  `invSet_halfPlane_sdiff_zero`, `invSet_halfPlane_open_part_eq_ball`,
  `example2_source_counterexample`.
- Section 3, Definition 6 (radication set): `sqrtSet`.
- Section 3, Theorem 10 (radication membership equivalence): `sq_mem_iff_mem_sqrtSet`.
- Section 3, Example 3 (hyperbolic radication domain): `sqrtSet_halfPlane`,
  `zero_notMem_sqrtSet_halfPlane_of_pos`, `zero_mem_sqrtSet_halfPlane_of_neg`.
- Section 4, Definition 8 (lexicographic half-plane): `halfPlane`, `halfPlane_re_partition`.
-/

public section

namespace Papers.arxiv_1003_4906

/-! ### Lexicographic Half-Plane (Definition 8) -/

/-- The lexicographic half-plane `𝒟(A) = {z ∈ ℂ | z ≥ᶜ A}` (Definition 8). -/
def halfPlane (A : ℂ) : Set ℂ :=
  {z : ℂ | z ≥ᶜ A}

@[simp, grind =]
theorem mem_halfPlane_iff (z A : ℂ) : z ∈ halfPlane A ↔ (z ≥ᶜ A) :=
  Iff.rfl

/-- The vertical line `{z : ℂ | z.re = A.re}` splits `ℂ` into three regions, and `halfPlane A`
consists of the open right half-plane `{z | A.re < z.re}` together with the closed upper half-line
`{z | z.re = A.re ∧ A.im ≤ z.im}`. -/
theorem halfPlane_re_partition (A : ℂ) :
    halfPlane A =
      {z : ℂ | A.re < z.re} ∪ {z : ℂ | z.re = A.re ∧ A.im ≤ z.im} := by
  ext z
  simp only [mem_halfPlane_iff, cge_def, Set.mem_union, Set.mem_ofPred_eq, eq_comm]

/-! ### Rotation Set (Definition 2, Remark 1, Theorem 6, Example 1) -/

/-- The rotation set `e^{iθ} ℬ = {z e^{iθ} | z ∈ ℬ}` for `θ : ℝ` and `ℬ : Set ℂ`
(Definition 2). -/
def rotSet (θ : ℝ) (B : Set ℂ) : Set ℂ :=
  {w : ℂ | ∃ z ∈ B, z * Complex.exp ((θ : ℂ) * Complex.I) = w}

@[simp, grind =]
theorem mem_rotSet_iff (w : ℂ) (θ : ℝ) (B : Set ℂ) :
    w ∈ rotSet θ B ↔ ∃ z ∈ B, z * Complex.exp ((θ : ℂ) * Complex.I) = w :=
  Iff.rfl

/-- Membership in `rotSet θ B` characterized by rotating back by `-θ`. -/
theorem mem_rotSet_iff_mul_neg (w : ℂ) (θ : ℝ) (B : Set ℂ) :
    w ∈ rotSet θ B ↔ w * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) ∈ B := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hexp :
        z * Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) = z := by
      rw [mul_assoc, ← Complex.exp_add]
      have harg : (θ : ℂ) * Complex.I + ((-θ : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast
        ring
      rw [harg, Complex.exp_zero, mul_one]
    rwa [hexp]
  · intro hw
    refine ⟨w * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I), hw, ?_⟩
    rw [mul_assoc, ← Complex.exp_add]
    have harg : ((-θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    rw [harg, Complex.exp_zero, mul_one]

/-- Rotation by `0` radians is the identity on sets (Remark 1). -/
@[simp]
theorem rotSet_zero (B : Set ℂ) : rotSet 0 B = B := by
  ext w
  rw [mem_rotSet_iff_mul_neg]
  simp

/-- Sequential rotations compose additively (Remark 1). -/
theorem rotSet_add (θ₁ θ₂ : ℝ) (B : Set ℂ) :
    rotSet (θ₁ + θ₂) B = rotSet θ₁ (rotSet θ₂ B) := by
  ext w
  simp only [mem_rotSet_iff_mul_neg]
  have harg :
      ((- (θ₁ + θ₂) : ℝ) : ℂ) * Complex.I =
        ((-θ₁ : ℝ) : ℂ) * Complex.I + ((-θ₂ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_add, ← mul_assoc]

/-- Rotation around the origin preserves Euclidean modulus (Remark 1). -/
theorem mem_rotSet_norm_eq {w : ℂ} {θ : ℝ} {B : Set ℂ} (hw : w ∈ rotSet θ B) :
    ∃ z ∈ B, ‖w‖ = ‖z‖ := by
  rcases hw with ⟨z, hz, rfl⟩
  refine ⟨z, hz, ?_⟩
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Fundamental membership equivalence for rotation sets (Theorem 6):
`w * exp (i * θ) ∈ B ↔ w ∈ rotSet (-θ) B`. -/
theorem mul_exp_mem_iff_mem_rotSet_neg (w : ℂ) (θ : ℝ) (B : Set ℂ) :
    w * Complex.exp ((θ : ℂ) * Complex.I) ∈ B ↔ w ∈ rotSet (-θ) B := by
  rw [mem_rotSet_iff_mul_neg, neg_neg]

/-- Image of a lexicographic half-plane under rotation by `θ` radians (Example 1). -/
theorem rotSet_halfPlane (θ : ℝ) (A : ℂ) :
    rotSet θ (halfPlane A) =
      {z : ℂ | (A.re < z.re * Real.cos θ + z.im * Real.sin θ) ∨
        (z.re * Real.cos θ + z.im * Real.sin θ = A.re ∧
          A.im ≤ z.im * Real.cos θ - z.re * Real.sin θ)} := by
  ext z
  rw [mem_rotSet_iff_mul_neg, mem_halfPlane_iff, cge_def]
  have hexp :
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
        (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hre :
      (z * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)).re =
        z.re * Real.cos θ + z.im * Real.sin θ := by
    rw [hexp]
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_im,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im]
    ring
  have him :
      (z * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)).im =
        z.im * Real.cos θ - z.re * Real.sin θ := by
    rw [hexp]
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_im,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im]
    ring
  rw [hre, him]
  simp only [Set.mem_ofPred_eq, eq_comm]

/-! ### Dilation Set (Definition 3, Remark 2, Theorem 7) -/

/-- The dilation set `r ℬ = {r * z | z ∈ ℬ}` for `r : ℝ` and `ℬ : Set ℂ` (Definition 3). -/
def dilSet (r : ℝ) (B : Set ℂ) : Set ℂ :=
  {w : ℂ | ∃ z ∈ B, (r : ℂ) * z = w}

/-- The scaled quotient set `ℬ / r = {z / r | z ∈ ℬ}` for `r : ℝ` and `ℬ : Set ℂ`
(Theorem 7). -/
def divSet (r : ℝ) (B : Set ℂ) : Set ℂ :=
  {w : ℂ | ∃ z ∈ B, z / (r : ℂ) = w}

@[simp, grind =]
theorem mem_dilSet_iff (w : ℂ) (r : ℝ) (B : Set ℂ) :
    w ∈ dilSet r B ↔ ∃ z ∈ B, (r : ℂ) * z = w :=
  Iff.rfl

@[simp, grind =]
theorem mem_divSet_iff (w : ℂ) (r : ℝ) (B : Set ℂ) :
    w ∈ divSet r B ↔ ∃ z ∈ B, z / (r : ℂ) = w :=
  Iff.rfl

/-- Dilation by `1` is the identity on sets (Remark 2). -/
@[simp]
theorem dilSet_one (B : Set ℂ) : dilSet 1 B = B := by
  ext w
  simp

/-- Sequential dilations compose multiplicatively (Remark 2). -/
theorem dilSet_mul (r₁ r₂ : ℝ) (B : Set ℂ) :
    dilSet (r₁ * r₂) B = dilSet r₁ (dilSet r₂ B) := by
  ext w
  simp only [mem_dilSet_iff, Complex.ofReal_mul]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(r₂ : ℂ) * z, ⟨z, hz, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by ring⟩

/-- Membership equivalence for dilation and division sets (Theorem 7): for `r ≠ 0`,
`r * w ∈ B ↔ w ∈ B / r`. -/
theorem smul_mem_iff_mem_divSet {r : ℝ} (hr : r ≠ 0) (w : ℂ) (B : Set ℂ) :
    (r : ℂ) * w ∈ B ↔ w ∈ divSet r B := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  constructor
  · intro hw
    refine ⟨(r : ℂ) * w, hw, ?_⟩
    exact mul_div_cancel_left₀ w hrc
  · rintro ⟨z, hz, rfl⟩
    rwa [mul_div_cancel₀ z hrc]

/-- Positive-ratio form of `smul_mem_iff_mem_divSet` (Theorem 7). -/
theorem smul_mem_iff_mem_divSet_of_pos {r : ℝ} (hr : 0 < r) (w : ℂ) (B : Set ℂ) :
    (r : ℂ) * w ∈ B ↔ w ∈ divSet r B :=
  smul_mem_iff_mem_divSet hr.ne' w B

/-! ### Translation Set (Definition 4, Remark 3, Theorem 8) -/

/-- The right-translation set `ℬ + A = {z + A | z ∈ ℬ}` for `ℬ : Set ℂ` and `A : ℂ`
(Definition 4). -/
def transSet (B : Set ℂ) (A : ℂ) : Set ℂ :=
  {w : ℂ | ∃ z ∈ B, z + A = w}

/-- The difference-translation set `ℬ - A = {z - A | z ∈ ℬ}` for `ℬ : Set ℂ` and `A : ℂ`
(Theorem 8). -/
def subSet (B : Set ℂ) (A : ℂ) : Set ℂ :=
  {w : ℂ | ∃ z ∈ B, z - A = w}

@[simp, grind =]
theorem mem_transSet_iff (w : ℂ) (B : Set ℂ) (A : ℂ) :
    w ∈ transSet B A ↔ ∃ z ∈ B, z + A = w :=
  Iff.rfl

@[simp, grind =]
theorem mem_subSet_iff (w : ℂ) (B : Set ℂ) (A : ℂ) :
    w ∈ subSet B A ↔ ∃ z ∈ B, z - A = w :=
  Iff.rfl

/-- Translation by `0` is the identity on sets (Remark 3). -/
@[simp]
theorem transSet_zero (B : Set ℂ) : transSet B 0 = B := by
  ext w
  simp

/-- Sequential translations compose additively (Remark 3). -/
theorem transSet_add (B : Set ℂ) (A₁ A₂ : ℂ) :
    transSet (transSet B A₁) A₂ = transSet B (A₁ + A₂) := by
  ext w
  simp only [mem_transSet_iff]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by ring⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z + A₁, ⟨z, hz, rfl⟩, by ring⟩

/-- Fundamental membership equivalence for translation sets (Theorem 8):
`A + w ∈ B ↔ w ∈ B - A`. -/
theorem add_mem_iff_mem_subSet (A w : ℂ) (B : Set ℂ) :
    A + w ∈ B ↔ w ∈ subSet B A := by
  constructor
  · intro hw
    refine ⟨A + w, hw, ?_⟩
    exact add_sub_cancel_left A w
  · rintro ⟨z, hz, rfl⟩
    rwa [add_sub_cancel]

/-! ### Inversion Set (Definition 5, Remark 4, Theorem 9, Example 2) -/

/-- The inversion set `1 / ℬ = {1 / z | z ∈ ℬ}` for `ℬ : Set ℂ` (Definition 5). -/
def invSet (B : Set ℂ) : Set ℂ :=
  {w : ℂ | ∃ z ∈ B, (1 : ℂ) / z = w}

@[simp, grind =]
theorem mem_invSet_iff (w : ℂ) (B : Set ℂ) :
    w ∈ invSet B ↔ ∃ z ∈ B, (1 : ℂ) / z = w :=
  Iff.rfl

/-- Inversion on subsets of `ℂ` is an involution (Remark 4). -/
@[simp]
theorem invSet_invSet (B : Set ℂ) : invSet (invSet B) = B := by
  ext w
  simp only [mem_invSet_iff, one_div]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    simpa [inv_inv] using hz
  · intro hw
    exact ⟨w⁻¹, ⟨w, hw, rfl⟩, inv_inv w⟩

/-- On the unit circle `{w : ℂ | ‖w‖ = 1}`, inversion agrees with complex conjugation (Remark 4). -/
theorem mem_invSet_unitCircle_iff {w : ℂ} (hw : ‖w‖ = 1) (B : Set ℂ) :
    w ∈ invSet B ↔ star w ∈ B := by
  have hmul : w * star w = 1 := by
    rw [Complex.star_def, Complex.mul_conj]
    exact_mod_cast (by rw [Complex.normSq_eq_norm_sq, hw]; norm_num : Complex.normSq w = 1)
  have hinv : (1 : ℂ) / w = star w := by
    rw [one_div]
    exact inv_eq_of_mul_eq_one_right hmul
  simp only [mem_invSet_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h2 : (1 : ℂ) / ((1 : ℂ) / z) = star ((1 : ℂ) / z) := hinv
    rw [← h2, one_div_one_div]
    exact hz
  · intro hstar
    refine ⟨star w, hstar, ?_⟩
    rw [← hinv, one_div_one_div]

/-- Fundamental membership equivalence for inversion sets (Theorem 9):
`1 / w ∈ B ↔ w ∈ 1 / B`. -/
theorem inv_mem_iff_mem_invSet (w : ℂ) (B : Set ℂ) :
    (1 : ℂ) / w ∈ B ↔ w ∈ invSet B := by
  simp only [mem_invSet_iff, one_div]
  constructor
  · intro hw
    exact ⟨w⁻¹, hw, inv_inv w⟩
  · rintro ⟨z, hz, rfl⟩
    simpa [inv_inv] using hz

/-- Nonzero image of a lexicographic half-plane under complex inversion (Section 3, Example 2,
correcting the reversed inequality `a₁ z₁² + a₁ z₂² > z₁` in the source paper to
`a₁ (z₁² + z₂²) < z₁`). -/
theorem invSet_halfPlane_sdiff_zero (A : ℂ) :
    invSet (halfPlane A) \ {0} =
      {z : ℂ | z ≠ 0 ∧
        ((A.re * (z.re ^ 2 + z.im ^ 2) < z.re) ∨
          (A.re * (z.re ^ 2 + z.im ^ 2) = z.re ∧
            A.im * (z.re ^ 2 + z.im ^ 2) ≤ -z.im))} := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, ← inv_mem_iff_mem_invSet,
    mem_halfPlane_iff, cge_def, Set.mem_ofPred_eq]
  rw [and_comm]
  refine and_congr_right fun hz ↦ ?_
  have hden : 0 < z.re ^ 2 + z.im ^ 2 := by
    simp only [sq, ← Complex.normSq_apply, Complex.normSq_pos]
    exact hz
  have hre : ((1 : ℂ) / z).re = z.re / (z.re ^ 2 + z.im ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    ring
  have him : ((1 : ℂ) / z).im = -z.im / (z.re ^ 2 + z.im ^ 2) := by
    rw [one_div, Complex.inv_im, Complex.normSq_apply]
    ring
  rw [hre, him, lt_div_iff₀ hden, eq_div_iff hden.ne', le_div_iff₀ hden]

/-- When `0 < A.re`, the strict-inequality locus in `invSet (halfPlane A) \ {0}` is the open
Euclidean disc centered at `1 / (2 * A.re)` of radius `1 / (2 * A.re)` (Example 2). -/
theorem invSet_halfPlane_open_part_eq_ball {A : ℂ} (ha : 0 < A.re) :
    {z : ℂ | z ≠ 0 ∧ A.re * (z.re ^ 2 + z.im ^ 2) < z.re} =
      Metric.ball ((1 / (2 * A.re) : ℝ) : ℂ) (1 / (2 * A.re)) := by
  ext z
  simp only [Set.mem_ofPred_eq, Metric.mem_ball, Complex.dist_eq]
  have hrad : 0 < 1 / (2 * A.re) := by positivity
  rw [← sq_lt_sq₀ (norm_nonneg _) hrad.le, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero, ← sq]
  constructor
  · rintro ⟨_, hlt⟩
    have hmul : A.re * ((z.re - 1 / (2 * A.re)) ^ 2 + z.im ^ 2) < A.re * (1 / (2 * A.re)) ^ 2 := by
      have hid :
          A.re * ((z.re - 1 / (2 * A.re)) ^ 2 + z.im ^ 2) - A.re * (1 / (2 * A.re)) ^ 2 =
            A.re * (z.re ^ 2 + z.im ^ 2) - z.re := by
        field_simp [ha.ne']
        ring
      linarith
    exact lt_of_mul_lt_mul_left hmul ha.le
  · intro hball
    have hmul : A.re * ((z.re - 1 / (2 * A.re)) ^ 2 + z.im ^ 2) < A.re * (1 / (2 * A.re)) ^ 2 :=
      mul_lt_mul_of_pos_left hball ha
    have hid :
        A.re * ((z.re - 1 / (2 * A.re)) ^ 2 + z.im ^ 2) - A.re * (1 / (2 * A.re)) ^ 2 =
          A.re * (z.re ^ 2 + z.im ^ 2) - z.re := by
      field_simp [ha.ne']
      ring
    have hlt : A.re * (z.re ^ 2 + z.im ^ 2) < z.re := by linarith
    refine ⟨?_, hlt⟩
    rintro rfl
    simp at hlt

/-- Counterexample to the reversed inequality `a₁ z₁² + a₁ z₂² > z₁` stated in Section 3,
Example 2 of the source paper: for `A = 1` and `z = 1 / 2`, `z ∈ invSet (halfPlane A) \ {0}`
holds, whereas `A.re * (z.re ^ 2 + z.im ^ 2) > z.re` fails. -/
theorem example2_source_counterexample :
    ∃ (A z : ℂ),
      z ∈ invSet (halfPlane A) \ {0} ∧ ¬(A.re * (z.re ^ 2 + z.im ^ 2) > z.re) := by
  refine ⟨1, (1 / 2 : ℂ), ?_, ?_⟩
  · rw [invSet_halfPlane_sdiff_zero]
    norm_num
  · norm_num

/-! ### Radication Set (Definition 6, Theorem 10, Example 3) -/

/-- The radication (square-root) set `ℬ^{1/2} = {w ∈ ℂ | w ^ 2 ∈ ℬ}` for `ℬ : Set ℂ`
(Definition 6). -/
def sqrtSet (B : Set ℂ) : Set ℂ :=
  {w : ℂ | w ^ 2 ∈ B}

@[simp, grind =]
theorem mem_sqrtSet_iff (w : ℂ) (B : Set ℂ) : w ∈ sqrtSet B ↔ w ^ 2 ∈ B :=
  Iff.rfl

/-- Fundamental membership equivalence for radication sets (Theorem 10):
`w ^ 2 ∈ B ↔ w ∈ B^{1/2}`. -/
theorem sq_mem_iff_mem_sqrtSet (w : ℂ) (B : Set ℂ) : w ^ 2 ∈ B ↔ w ∈ sqrtSet B :=
  Iff.rfl

/-- Image of a lexicographic half-plane under radication (Example 3): a hyperbolic domain bounded
by `z.re ^ 2 - z.im ^ 2 = A.re`. -/
theorem sqrtSet_halfPlane (A : ℂ) :
    sqrtSet (halfPlane A) =
      {z : ℂ | (A.re < z.re ^ 2 - z.im ^ 2) ∨
        (z.re ^ 2 - z.im ^ 2 = A.re ∧ A.im ≤ 2 * z.re * z.im)} := by
  ext z
  simp only [mem_sqrtSet_iff, mem_halfPlane_iff, cge_def, Set.mem_ofPred_eq, sq]
  have hre : (z * z).re = z.re * z.re - z.im * z.im := Complex.mul_re z z
  have him : (z * z).im = 2 * z.re * z.im := by
    rw [Complex.mul_im]
    ring
  rw [hre, him]
  simp only [eq_comm]

/-- When `0 < A.re`, the origin does not belong to `sqrtSet (halfPlane A)` (Example 3). -/
theorem zero_notMem_sqrtSet_halfPlane_of_pos {A : ℂ} (ha : 0 < A.re) :
    (0 : ℂ) ∉ sqrtSet (halfPlane A) := by
  rw [sqrtSet_halfPlane]
  simp only [Set.mem_ofPred_eq, Complex.zero_re, Complex.zero_im]
  rintro (hlt | ⟨heq, _⟩) <;> linarith

/-- When `A.re < 0`, the origin belongs to `sqrtSet (halfPlane A)` (Example 3). -/
theorem zero_mem_sqrtSet_halfPlane_of_neg {A : ℂ} (ha : A.re < 0) :
    (0 : ℂ) ∈ sqrtSet (halfPlane A) := by
  rw [sqrtSet_halfPlane]
  simp only [Set.mem_ofPred_eq, Complex.zero_re, Complex.zero_im]
  exact Or.inl (by linarith)

end Papers.arxiv_1003_4906

end
