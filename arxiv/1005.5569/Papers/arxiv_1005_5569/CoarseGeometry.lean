module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Lochmann,
   "Shared Rough and Quasi-Isometries of Groups", arXiv:1005.5569 (arXiv:1005.5569v1),
   https://arxiv.org/abs/1005.5569. Original paper copyright (c) 2010 Andreas Lochmann, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.QuasiIsometry

/-!
# Coarse Nearness, Quasi-Isometry Pairs, and Rough Isometries

This module formalizes Section 1.1 of Andreas Lochmann's *"Shared Rough and Quasi-Isometries of
Groups"* (`arXiv:1005.5569v1`, `main.tex`) under standard Lean axioms, developing coarse nearness,
coarse surjectivity, pair-based `(L, C)`-quasi-isometries, and `ε`-rough isometries on
pseudometric spaces, bridged to the canonical `Metric.IsQuasiIsometricEmbedding`,
`Metric.IsRoughIsometricEmbedding`, `Metric.IsQuasiIsometry`, and `Metric.IsQuasiIsometric`
predicates in `PaperLib`.

## Main declarations

- `Papers.«arxiv-1005.5569».AreNear`, `Papers.«arxiv-1005.5569».IsCoarseSurjective`,
  `Papers.«arxiv-1005.5569».isQuasiIsometry_iff_isCoarseSurjective`: `ε`-near maps and
  `ε`-surjective maps between pseudometric spaces.
- `Papers.«arxiv-1005.5569».isQuasiIsometricEmbedding_of_pos_bounds`,
  `Papers.«arxiv-1005.5569».IsQuasiIsometricPair`,
  `Papers.«arxiv-1005.5569».IsQuasiIsometricPair.comp`,
  `Papers.«arxiv-1005.5569».exists_isQuasiIsometricPair_of_isQuasiIsometry`,
  `Papers.«arxiv-1005.5569».isQuasiIsometric_iff_exists_quasiIsometricPair`: pair-form
  `(L, C)`-quasi-isometries and equivalence with `Metric.IsQuasiIsometry` and
  `Metric.IsQuasiIsometric`.
- `Papers.«arxiv-1005.5569».IsRoughIsometry`, `Papers.«arxiv-1005.5569».IsRoughlyIsometric`:
  `ε`-isometries (`(1, ε)`-quasi-isometry pairs) and rough-isometry equivalence of pseudometric
  spaces.

## Source correspondence

- Definition 1 (`main.tex`, lines 166–174): `AreNear`, `IsCoarseSurjective`.
- Definition 2 (`main.tex`, lines 176–195):
  `isQuasiIsometricEmbedding_of_pos_bounds`, `IsQuasiIsometricPair`,
  `exists_isQuasiIsometricPair_of_isQuasiIsometry`,
  `isQuasiIsometric_iff_exists_quasiIsometricPair`.
- Definition 3 (`main.tex`, lines 197–211): `IsRoughIsometry`,
  `IsRoughlyIsometric`, `isRoughIsometry_iff`, `isRoughIsometricEmbedding_iff_abs_dist`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1005_5569

open Metric

/-! ### Near Mappings and Coarse Surjectivity -/

section NearMaps

variable {X Y : Type*} [PseudoMetricSpace Y]

/-- Two mappings `α, β : X → Y` are `ε`-near (`0 ≤ ε`) if `dist (α x) (β x) ≤ ε` for all
`x : X`. -/
def AreNear (ε : ℝ) (α β : X → Y) : Prop := 0 ≤ ε ∧ ∀ x : X, dist (α x) (β x) ≤ ε

lemma areNear_def (ε : ℝ) (α β : X → Y) :
    AreNear ε α β = (0 ≤ ε ∧ ∀ x : X, dist (α x) (β x) ≤ ε) := by rfl

@[simp, grind =] lemma areNear_iff {ε : ℝ} {α β : X → Y} :
    AreNear ε α β ↔ 0 ≤ ε ∧ ∀ x : X, dist (α x) (β x) ≤ ε := Iff.rfl

/-- Reflexivity of `AreNear` for any nonnegative error `0 ≤ ε`. -/
theorem AreNear.refl {ε : ℝ} (hε : 0 ≤ ε) (α : X → Y) : AreNear ε α α :=
  ⟨hε, fun x ↦ by simpa using hε⟩

/-- Symmetry of `AreNear`. -/
theorem AreNear.symm {ε : ℝ} {α β : X → Y} (h : AreNear ε α β) : AreNear ε β α :=
  ⟨h.1, fun x ↦ by rw [dist_comm]; exact h.2 x⟩

/-- Monotonicity of `AreNear` in `ε`. -/
theorem AreNear.mono {ε ε' : ℝ} {α β : X → Y} (h : AreNear ε α β) (hε : ε ≤ ε') :
    AreNear ε' α β :=
  ⟨h.1.trans hε, fun x ↦ (h.2 x).trans hε⟩

/-- Triangle inequality for `AreNear`. -/
theorem AreNear.trans {ε₁ ε₂ : ℝ} {α β γ : X → Y}
    (h₁ : AreNear ε₁ α β) (h₂ : AreNear ε₂ β γ) : AreNear (ε₁ + ε₂) α γ :=
  ⟨add_nonneg h₁.1 h₂.1, fun x ↦ (dist_triangle _ _ _).trans (add_le_add (h₁.2 x) (h₂.2 x))⟩

/-- A mapping `α : X → Y` is `ε`-surjective (`0 ≤ ε`) if every `y : Y` lies within distance `ε`
of `α x` for some `x : X`. -/
def IsCoarseSurjective (ε : ℝ) (α : X → Y) : Prop := 0 ≤ ε ∧ ∀ y : Y, ∃ x : X, dist (α x) y ≤ ε

lemma isCoarseSurjective_def (ε : ℝ) (α : X → Y) :
    IsCoarseSurjective ε α = (0 ≤ ε ∧ ∀ y : Y, ∃ x : X, dist (α x) y ≤ ε) := by rfl

@[simp, grind =] lemma isCoarseSurjective_iff {ε : ℝ} {α : X → Y} :
    IsCoarseSurjective ε α ↔ 0 ≤ ε ∧ ∀ y : Y, ∃ x : X, dist (α x) y ≤ ε := Iff.rfl

/-- Monotonicity of `IsCoarseSurjective` in `ε`. -/
theorem IsCoarseSurjective.mono {ε ε' : ℝ} {α : X → Y}
    (h : IsCoarseSurjective ε α) (hε : ε ≤ ε') : IsCoarseSurjective ε' α :=
  ⟨h.1.trans hε, fun y ↦ let ⟨x, hx⟩ := h.2 y; ⟨x, hx.trans hε⟩⟩

end NearMaps

/-! ### Quasi-Isometry Pairs and Rough Isometries -/

section CoarseMaps

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Any two-sided `(L, C)`-quasi-isometric distortion bound with `0 < L` and `0 ≤ C` yields a
canonical `Metric.IsQuasiIsometricEmbedding (max L 1) C η` (since `0 < L ≤ 1` automatically
strengthens to scale `1`). -/
theorem isQuasiIsometricEmbedding_of_pos_bounds {L C : ℝ} {η : X → Y}
    (hL : 0 < L) (hC : 0 ≤ C)
    (hdist : ∀ x x' : X, L⁻¹ * dist x x' - C ≤ dist (η x) (η x') ∧
      dist (η x) (η x') ≤ L * dist x x' + C) :
    IsQuasiIsometricEmbedding (max L 1) C η := by
  refine isQuasiIsometricEmbedding_iff.mpr ⟨le_max_right L 1, hC, fun x x' ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hdist x x'
  have hd : 0 ≤ dist x x' := dist_nonneg
  have hinv : (max L 1)⁻¹ ≤ L⁻¹ := inv_anti₀ hL (le_max_left L 1)
  refine ⟨?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hinv hd]
  · linarith [mul_le_mul_of_nonneg_right (le_max_left L 1) hd]

/-- Characterization of `Metric.IsQuasiIsometry` via `IsCoarseSurjective`. -/
theorem isQuasiIsometry_iff_isCoarseSurjective {L C : ℝ} {η : X → Y} :
    IsQuasiIsometry L C η ↔ IsQuasiIsometricEmbedding L C η ∧ IsCoarseSurjective C η :=
  ⟨fun h ↦ ⟨h.isQuasiIsometricEmbedding, h.isQuasiIsometricEmbedding.nonneg, h.exists_dist_le⟩,
   fun h ↦ isQuasiIsometry_iff.mpr ⟨h.1, h.2.2⟩⟩

/-- Absolute-difference characterization `|dist x x' - dist (η x) (η x')| ≤ ε` of an
`ε`-isometric embedding (`Metric.IsRoughIsometricEmbedding`). -/
theorem isRoughIsometricEmbedding_iff_abs_dist {ε : ℝ} {η : X → Y} :
    IsRoughIsometricEmbedding ε η ↔
      0 ≤ ε ∧ ∀ x x' : X, |dist x x' - dist (η x) (η x')| ≤ ε := by
  rw [isRoughIsometricEmbedding_iff_abs]
  exact and_congr_right' (forall₂_congr fun x x' ↦ by rw [abs_sub_comm])

/-- A pair `(η, η')` of maps `η : X → Y` and `η' : Y → X` is an `(L, C)`-quasi-isometry pair if
both maps are `(L, C)`-quasi-isometric embeddings, `η ∘ η'` is `C`-near `id`, and `η' ∘ η` is
`C`-near `id`. -/
def IsQuasiIsometricPair (L C : ℝ) (η : X → Y) (η' : Y → X) : Prop :=
  IsQuasiIsometricEmbedding L C η ∧ IsQuasiIsometricEmbedding L C η' ∧
    AreNear C (η ∘ η') id ∧ AreNear C (η' ∘ η) id

lemma isQuasiIsometricPair_def (L C : ℝ) (η : X → Y) (η' : Y → X) :
    IsQuasiIsometricPair L C η η' =
      (IsQuasiIsometricEmbedding L C η ∧ IsQuasiIsometricEmbedding L C η' ∧
        AreNear C (η ∘ η') id ∧ AreNear C (η' ∘ η) id) := by rfl

@[simp, grind =] lemma isQuasiIsometricPair_iff {L C : ℝ} {η : X → Y} {η' : Y → X} :
    IsQuasiIsometricPair L C η η' ↔
      IsQuasiIsometricEmbedding L C η ∧ IsQuasiIsometricEmbedding L C η' ∧
        AreNear C (η ∘ η') id ∧ AreNear C (η' ∘ η) id := Iff.rfl

/-- Symmetry of `IsQuasiIsometricPair`. -/
theorem IsQuasiIsometricPair.symm {L C : ℝ} {η : X → Y} {η' : Y → X}
    (h : IsQuasiIsometricPair L C η η') : IsQuasiIsometricPair L C η' η :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Monotonicity of `IsQuasiIsometricPair` in `L` and `C`. -/
theorem IsQuasiIsometricPair.mono {L L' C C' : ℝ} {η : X → Y} {η' : Y → X}
    (h : IsQuasiIsometricPair L C η η') (hL : L ≤ L') (hC : C ≤ C') :
    IsQuasiIsometricPair L' C' η η' :=
  ⟨h.1.mono hL hC, h.2.1.mono hL hC, h.2.2.1.mono hC, h.2.2.2.mono hC⟩

/-- Forward map of an `(L, C)`-quasi-isometry pair is a `Metric.IsQuasiIsometry L C η`. -/
theorem IsQuasiIsometricPair.isQuasiIsometry {L C : ℝ} {η : X → Y} {η' : Y → X}
    (h : IsQuasiIsometricPair L C η η') : IsQuasiIsometry L C η :=
  isQuasiIsometry_iff.mpr ⟨h.1, fun y ↦ ⟨η' y, h.2.2.1.2 y⟩⟩

/-- Inverse map of an `(L, C)`-quasi-isometry pair is a `Metric.IsQuasiIsometry L C η'`. -/
theorem IsQuasiIsometricPair.isQuasiIsometry_symm {L C : ℝ} {η : X → Y} {η' : Y → X}
    (h : IsQuasiIsometricPair L C η η') : IsQuasiIsometry L C η' :=
  h.symm.isQuasiIsometry

/-- Every `(L, C)`-quasi-isometry pair witnesses `Metric.IsQuasiIsometric X Y`. -/
theorem IsQuasiIsometricPair.isQuasiIsometric {L C : ℝ} {η : X → Y} {η' : Y → X}
    (h : IsQuasiIsometricPair L C η η') : IsQuasiIsometric X Y :=
  h.isQuasiIsometry.isQuasiIsometric

/-- Composition of an `(L₁, C₁)`-quasi-isometry pair and an `(L₂, C₂)`-quasi-isometry pair. -/
theorem IsQuasiIsometricPair.comp {Z : Type*} [PseudoMetricSpace Z]
    {L₁ C₁ L₂ C₂ : ℝ} {η₁ : X → Y} {η₁' : Y → X} {η₂ : Y → Z} {η₂' : Z → Y}
    (h₂ : IsQuasiIsometricPair L₂ C₂ η₂ η₂') (h₁ : IsQuasiIsometricPair L₁ C₁ η₁ η₁') :
    IsQuasiIsometricPair (L₁ * L₂) (max (L₂ * C₁ + 2 * C₂) (L₁ * C₂ + 2 * C₁))
      (η₂ ∘ η₁) (η₁' ∘ η₂') := by
  have hL₂ : 0 ≤ L₂ := zero_le_one.trans h₂.1.one_le
  have hL₁ : 0 ≤ L₁ := zero_le_one.trans h₁.1.one_le
  have hC₁ : 0 ≤ C₁ := h₁.1.nonneg
  have hC₂ : 0 ≤ C₂ := h₂.1.nonneg
  let M : ℝ := max (L₂ * C₁ + 2 * C₂) (L₁ * C₂ + 2 * C₁)
  have h₁₂ : L₂ * C₁ + C₂ ≤ M :=
    (by linarith : L₂ * C₁ + C₂ ≤ L₂ * C₁ + 2 * C₂).trans (le_max_left _ _)
  have h₂₁ : L₁ * C₂ + C₁ ≤ M :=
    (by linarith : L₁ * C₂ + C₁ ≤ L₁ * C₂ + 2 * C₁).trans (le_max_right _ _)
  refine ⟨(h₂.1.comp h₁.1).mono le_rfl h₁₂,
    (h₁.2.1.comp h₂.2.1).mono (by rw [mul_comm L₂ L₁]) h₂₁,
    ⟨le_trans (by positivity) h₁₂, fun z ↦ ?_⟩,
    ⟨le_trans (by positivity) h₁₂, fun x ↦ ?_⟩⟩
  · calc dist (η₂ (η₁ (η₁' (η₂' z)))) z
        ≤ dist (η₂ (η₁ (η₁' (η₂' z)))) (η₂ (η₂' z)) + dist (η₂ (η₂' z)) z := dist_triangle _ _ _
      _ ≤ (L₂ * dist (η₁ (η₁' (η₂' z))) (η₂' z) + C₂) + C₂ :=
          add_le_add (h₂.1.dist_le _ _) (h₂.2.2.1.2 z)
      _ ≤ (L₂ * C₁ + C₂) + C₂ := by gcongr; exact h₁.2.2.1.2 (η₂' z)
      _ ≤ M := (by linarith : L₂ * C₁ + C₂ + C₂ ≤ L₂ * C₁ + 2 * C₂).trans (le_max_left _ _)
  · calc dist (η₁' (η₂' (η₂ (η₁ x)))) x
        ≤ dist (η₁' (η₂' (η₂ (η₁ x)))) (η₁' (η₁ x)) + dist (η₁' (η₁ x)) x := dist_triangle _ _ _
      _ ≤ (L₁ * dist (η₂' (η₂ (η₁ x))) (η₁ x) + C₁) + C₁ :=
          add_le_add (h₁.2.1.dist_le _ _) (h₁.2.2.2.2 x)
      _ ≤ (L₁ * C₂ + C₁) + C₁ := by gcongr; exact h₂.2.2.2.2 (η₁ x)
      _ ≤ M := (by linarith : L₁ * C₂ + C₁ + C₁ ≤ L₁ * C₂ + 2 * C₁).trans (le_max_right _ _)

/-- Bridge from `Metric.IsQuasiIsometry L C η` to an explicit quasi-isometry pair with constants
`(L, 3 * L * C)`. -/
theorem exists_isQuasiIsometricPair_of_isQuasiIsometry {L C : ℝ} {η : X → Y}
    (hη : IsQuasiIsometry L C η) : ∃ η' : Y → X, IsQuasiIsometricPair L (3 * L * C) η η' := by
  obtain ⟨g, hg, hfg, hgf⟩ := hη.exists_quasiInverse
  have hL : 1 ≤ L := hη.isQuasiIsometricEmbedding.one_le
  have hC : 0 ≤ C := hη.isQuasiIsometricEmbedding.nonneg
  have hC3 : C ≤ 3 * L * C := by nlinarith
  exact ⟨g, hη.isQuasiIsometricEmbedding.mono le_rfl hC3, hg.isQuasiIsometricEmbedding,
    ⟨by positivity, fun y ↦ (hfg y).trans hC3⟩,
    ⟨by positivity, fun x ↦ (hgf x).trans (by nlinarith)⟩⟩

/-- Existence of `(L, C)` and `η'` making `(η, η')` a quasi-isometry pair characterizes
`Metric.IsQuasiIsometric X Y`. -/
theorem isQuasiIsometric_iff_exists_quasiIsometricPair :
    IsQuasiIsometric X Y ↔
      ∃ (L C : ℝ) (η : X → Y) (η' : Y → X), IsQuasiIsometricPair L C η η' := by
  rw [isQuasiIsometric_iff]
  refine ⟨fun ⟨L, C, η, hη⟩ ↦ ?_, fun ⟨L, C, η, _, h⟩ ↦ ⟨L, C, η, h.isQuasiIsometry⟩⟩
  obtain ⟨η', hpair⟩ := exists_isQuasiIsometricPair_of_isQuasiIsometry hη
  exact ⟨L, 3 * L * C, η, η', hpair⟩

/-- An `ε`-isometry (`IsRoughIsometry ε η`) is a map admitting a quasi-inverse `η'` such that
`(η, η')` is a `(1, ε)`-quasi-isometry pair. -/
def IsRoughIsometry (ε : ℝ) (η : X → Y) : Prop := ∃ η' : Y → X, IsQuasiIsometricPair 1 ε η η'

lemma isRoughIsometry_def (ε : ℝ) (η : X → Y) :
    IsRoughIsometry ε η = ∃ η' : Y → X, IsQuasiIsometricPair 1 ε η η' := by rfl

@[simp, grind =] lemma isRoughIsometry_iff {ε : ℝ} {η : X → Y} :
    IsRoughIsometry ε η ↔ ∃ η' : Y → X, IsQuasiIsometricPair 1 ε η η' := Iff.rfl

/-- Nonnegativity `0 ≤ ε` of the additive error of an `ε`-isometry. -/
theorem IsRoughIsometry.nonneg {ε : ℝ} {η : X → Y} (h : IsRoughIsometry ε η) : 0 ≤ ε :=
  let ⟨_, hpair⟩ := h; hpair.1.nonneg

/-- An `ε`-isometry is an `ε`-rough isometric embedding (`Metric.IsRoughIsometricEmbedding`). -/
theorem IsRoughIsometry.isRoughIsometricEmbedding {ε : ℝ} {η : X → Y}
    (h : IsRoughIsometry ε η) : IsRoughIsometricEmbedding ε η :=
  let ⟨_, hpair⟩ := h; isRoughIsometricEmbedding_iff.mpr hpair.1

/-- An `ε`-isometry is a `(1, ε)`-quasi-isometry. -/
theorem IsRoughIsometry.isQuasiIsometry {ε : ℝ} {η : X → Y}
    (h : IsRoughIsometry ε η) : IsQuasiIsometry 1 ε η :=
  let ⟨_, hpair⟩ := h; hpair.isQuasiIsometry

/-- Monotonicity of `IsRoughIsometry` under increasing `ε`. -/
theorem IsRoughIsometry.mono {ε ε' : ℝ} {η : X → Y}
    (h : IsRoughIsometry ε η) (hε : ε ≤ ε') : IsRoughIsometry ε' η :=
  let ⟨η', hpair⟩ := h; ⟨η', hpair.mono le_rfl hε⟩

/-- Any isometric equivalence `X ≃ᵢ Y` is a `0`-isometry. -/
theorem isRoughIsometry_of_isometryEquiv (e : X ≃ᵢ Y) : IsRoughIsometry 0 e :=
  ⟨e.symm, e.isometry.isQuasiIsometricEmbedding, e.symm.isometry.isQuasiIsometricEmbedding,
    ⟨le_rfl, fun y ↦ by simp⟩, ⟨le_rfl, fun x ↦ by simp⟩⟩

/-- If `η` is a `(1, ε)`-quasi-isometry, then `η` is a `(3 * ε)`-isometry. -/
theorem isRoughIsometry_of_isQuasiIsometry_one {ε : ℝ} {η : X → Y}
    (h : IsQuasiIsometry 1 ε η) : IsRoughIsometry (3 * ε) η := by
  simpa using exists_isQuasiIsometricPair_of_isQuasiIsometry h

end CoarseMaps

section RoughEq

/-- Raw positive-scale `(L, C)`-quasi-isometry pair (`0 < L`, `0 ≤ C`) using the two-sided
distortion inequalities directly without pre-clamping `1 ≤ L`. -/
def IsPosQuasiIsometricPair {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (L C : ℝ) (η : X → Y) (η' : Y → X) : Prop :=
  0 < L ∧ 0 ≤ C ∧
    (∀ x x' : X, L⁻¹ * dist x x' - C ≤ dist (η x) (η x') ∧
      dist (η x) (η x') ≤ L * dist x x' + C) ∧
    (∀ y y' : Y, L⁻¹ * dist y y' - C ≤ dist (η' y) (η' y') ∧
      dist (η' y) (η' y') ≤ L * dist y y' + C) ∧
    AreNear C (η ∘ η') id ∧ AreNear C (η' ∘ η) id

lemma isPosQuasiIsometricPair_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (L C : ℝ) (η : X → Y) (η' : Y → X) :
    IsPosQuasiIsometricPair L C η η' =
      (0 < L ∧ 0 ≤ C ∧
        (∀ x x' : X, L⁻¹ * dist x x' - C ≤ dist (η x) (η x') ∧
          dist (η x) (η x') ≤ L * dist x x' + C) ∧
        (∀ y y' : Y, L⁻¹ * dist y y' - C ≤ dist (η' y) (η' y') ∧
          dist (η' y) (η' y') ≤ L * dist y y' + C) ∧
        AreNear C (η ∘ η') id ∧ AreNear C (η' ∘ η) id) := by rfl

/-- Any raw positive-scale `(L, C)`-quasi-isometry pair upgrades to a canonical
`IsQuasiIsometricPair (max L 1) C η η'`. -/
theorem IsPosQuasiIsometricPair.isQuasiIsometricPair {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {L C : ℝ} {η : X → Y} {η' : Y → X}
    (h : IsPosQuasiIsometricPair L C η η') :
    IsQuasiIsometricPair (max L 1) C η η' :=
  ⟨isQuasiIsometricEmbedding_of_pos_bounds h.1 h.2.1 h.2.2.1,
   isQuasiIsometricEmbedding_of_pos_bounds h.1 h.2.1 h.2.2.2.1,
   h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Two pseudometric spaces are `ε`-isometric (`AreRoughIsometric ε X Y`) if there exists an
`ε`-isometry `η : X → Y`. -/
def AreRoughIsometric (ε : ℝ) (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] : Prop :=
  ∃ η : X → Y, IsRoughIsometry ε η

lemma areRoughIsometric_def (ε : ℝ) (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    AreRoughIsometric ε X Y = ∃ η : X → Y, IsRoughIsometry ε η := by rfl

@[simp, grind =] lemma areRoughIsometric_iff {ε : ℝ} {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    AreRoughIsometric ε X Y ↔ ∃ η : X → Y, IsRoughIsometry ε η := Iff.rfl

/-- Symmetry of `AreRoughIsometric ε`. -/
theorem AreRoughIsometric.symm {ε : ℝ} {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (h : AreRoughIsometric ε X Y) : AreRoughIsometric ε Y X :=
  let ⟨_, η', hp⟩ := h; ⟨η', _, hp.symm⟩

/-- Two pseudometric spaces are roughly isometric (`IsRoughlyIsometric X Y`) if there exist
`ε : ℝ` and an `ε`-isometry `η : X → Y` (with `0 ≤ ε` entailed by `IsRoughIsometry`). -/
def IsRoughlyIsometric (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] : Prop :=
  ∃ (ε : ℝ) (η : X → Y), IsRoughIsometry ε η

lemma isRoughlyIsometric_def (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    IsRoughlyIsometric X Y = ∃ (ε : ℝ) (η : X → Y), IsRoughIsometry ε η := by rfl

@[simp, grind =] lemma isRoughlyIsometric_iff {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    IsRoughlyIsometric X Y ↔ ∃ (ε : ℝ) (η : X → Y), IsRoughIsometry ε η := Iff.rfl

/-- `IsRoughlyIsometric X Y` holds iff `AreRoughIsometric ε X Y` holds for some `ε ≥ 0`. -/
theorem isRoughlyIsometric_iff_exists_areRoughIsometric {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    IsRoughlyIsometric X Y ↔ ∃ ε ≥ 0, AreRoughIsometric ε X Y :=
  ⟨fun ⟨ε, η, h⟩ ↦ ⟨ε, h.nonneg, η, h⟩, fun ⟨ε, _, η, h⟩ ↦ ⟨ε, η, h⟩⟩

/-- Rough-isometry equivalence is reflexive. -/
theorem IsRoughlyIsometric.refl (X : Type*) [PseudoMetricSpace X] : IsRoughlyIsometric X X :=
  ⟨0, id, isRoughIsometry_of_isometryEquiv (IsometryEquiv.refl X)⟩

/-- Rough-isometry equivalence is symmetric. -/
theorem IsRoughlyIsometric.symm {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (h : IsRoughlyIsometric X Y) : IsRoughlyIsometric Y X :=
  let ⟨ε, _, η', hpair⟩ := h; ⟨ε, η', _, hpair.symm⟩

/-- Rough-isometry equivalence is transitive. -/
theorem IsRoughlyIsometric.trans {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] (h₁ : IsRoughlyIsometric X Y) (h₂ : IsRoughlyIsometric Y Z) :
    IsRoughlyIsometric X Z := by
  obtain ⟨ε₁, η₁, η₁', hpair₁⟩ := h₁
  obtain ⟨ε₂, η₂, η₂', hpair₂⟩ := h₂
  exact ⟨max (1 * ε₁ + 2 * ε₂) (1 * ε₂ + 2 * ε₁), η₂ ∘ η₁, η₁' ∘ η₂',
    by simpa using hpair₂.comp hpair₁⟩

/-- Roughly isometric spaces are quasi-isometric. -/
theorem IsRoughlyIsometric.isQuasiIsometric {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (h : IsRoughlyIsometric X Y) : IsQuasiIsometric X Y :=
  let ⟨_, _, hη⟩ := h; hη.isQuasiIsometry.isQuasiIsometric

end RoughEq

end Papers.arxiv_1005_5569

end
