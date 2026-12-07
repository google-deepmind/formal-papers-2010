module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Adiprasito, "Characterization of
   polytopes via tilings with similar pieces", arXiv:1011.4651 (v4),
   https://arxiv.org/abs/1011.4651. Original paper copyright (c) 2010 Karim Adiprasito, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Papers.arxiv_1011_4651.Defs

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Sharpness of the Tip-Simplex Dimension Bound and Similar-Tile Proliferation

Formalization of Subsection *Sharpness of results* (`main.tex` lines 170–180) and the dimension
$\ge 4$ unbounded-tile-count remark (`main.tex` lines 79–80) of Karim Adiprasito,
*Characterization of polytopes via tilings with similar pieces* (`arXiv:1011.4651v4`).

## Main declarations

- `Papers.«arxiv-1011.4651».exists_isProperTiling_ncard_similar_ge`,
  `Papers.«arxiv-1011.4651».exists_isProperTiling_homothety_tipSimplex_subset`,
  `Papers.«arxiv-1011.4651».exists_isProperTiling_card_similar_ge_preserving_tipSimplex`:
  tile-count proliferation via `tilingIterate`, preserving tip-simplex containment and
  affine-dimension bounds for homotheties.
- `Papers.«arxiv-1011.4651».sharpnessCone`, `Papers.«arxiv-1011.4651».sharpnessHomothety`,
  `Papers.«arxiv-1011.4651».sharpnessHalfspace`, `Papers.«arxiv-1011.4651».sharpnessRestTile`,
  `Papers.«arxiv-1011.4651».sharpnessTiling`: Adiprasito's generalized circular-cone sharpness
  construction in $\mathbb{R}^n$ ($n \ge 3$).
- `Papers.«arxiv-1011.4651».isConvexBody_sharpnessCone`,
  `Papers.«arxiv-1011.4651».isConvexBody_sharpnessRestTile`,
  `Papers.«arxiv-1011.4651».not_isPolytope_sharpnessCone`,
  `Papers.«arxiv-1011.4651».isProperTiling_sharpnessTiling`,
  `Papers.«arxiv-1011.4651».ncard_sharpnessTiling`: convex-body, non-polytopality, and
  proper-tiling properties.
- `Papers.«arxiv-1011.4651».tipSimplex_sharpnessHomothety_eq`,
  `Papers.«arxiv-1011.4651».affineIndependent_sharpnessFixedPoints`,
  `Papers.«arxiv-1011.4651».affineDim_tipSimplex_sharpnessHomothety`,
  `Papers.«arxiv-1011.4651».exists_nonPolytope_isProperTiling_tipSimplex_dim_sub_three`,
  `Papers.«arxiv-1011.4651».exists_nonPolytope_isProperTiling_ncard_similar_ge`:
  $(n - 3)$-dimensionality of the tip simplex ($n \ge 3$), optimality of the $(n - 2)$-dimensional
  tip-simplex hypothesis, and insufficiency of pure similar-tile counts in dimensions $n \ge 4$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1011.4651v4`):
- Line 171: `exists_isProperTiling_ncard_similar_ge`,
  `exists_isProperTiling_homothety_tipSimplex_subset`,
  `exists_isProperTiling_card_similar_ge_preserving_tipSimplex`.
- Lines 172–180: `sharpnessCone`, `sharpnessHomothety`, `sharpnessHalfspace`, `sharpnessRestTile`,
  `sharpnessTiling`, `isConvexBody_sharpnessCone`, `isConvexBody_sharpnessRestTile`,
  `not_isPolytope_sharpnessCone`, `isProperTiling_sharpnessTiling`, `ncard_sharpnessTiling`,
  `tipSimplex_sharpnessHomothety_eq`, `affineIndependent_sharpnessFixedPoints`,
  `affineDim_tipSimplex_sharpnessHomothety`,
  `exists_nonPolytope_isProperTiling_tipSimplex_dim_sub_three`.
- Lines 79–80 & 171–180: `exists_nonPolytope_isProperTiling_ncard_similar_ge`.

## Formalization notes

Note that `main.tex` line 171 remarks that iterating $T \mapsto f_L(T) + T$ cannot turn a
degenerate tip simplex into a nondegenerate one; containment of iterated fixed points in the
original tip simplex holds for homotheties (as after Lemma 5 in `main.tex` or in lines 176–178),
while nontrivial orthogonal rotations can rotate another fixed point out of their segment. Both
the unconditional proliferation theorem and the homothety tip-simplex bound are formalized here.
-/

@[expose] public section

open Convex Function Metric Set
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_1011_4651

/-! ### 1. Tile-count proliferation via tiling iteration -/

section TileProliferationHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma image_tile_ne_other_tile {K : Set E} {T : Set (Set E)} (hT : IsTiling K T)
    {M P Q : Set E} (hM : M ∈ T) (hP : P ∈ T) (hQ : Q ∈ T) (hQM : Q ≠ M)
    {f : E ≃ᵈ E} (hf : f '' K = M) : f '' P ≠ Q := by
  intro heq
  obtain ⟨x, hx⟩ := (hT.isConvexBody_of_mem hQ).nonempty_interior
  have hsub : Q ⊆ M := heq ▸ hf ▸ image_mono (hT.subset_of_mem hP)
  exact disjoint_left.mp (hT.pairwise_disjoint_interior hQ hM hQM) hx (interior_mono hsub hx)

private lemma simFixedPoint_mul_homothety_mem_convexHull [CompleteSpace E] {C : Set E}
    (hC : Convex ℝ C) {a b : E ≃ᵈ E} (ha_lt : simRatio a < 1) (hb_lt : simRatio b < 1)
    (ha_orth : simOrthogonal a = 1) (hb_orth : simOrthogonal b = 1)
    (ha_mem : simFixedPoint a ∈ C) (hb_mem : simFixedPoint b ∈ C) :
    simFixedPoint (a * b) ∈ C ∧ simOrthogonal (a * b) = 1 := by
  have ha_pos : 0 < simRatio a := simRatio_pos a; have hb_pos : 0 < simRatio b := simRatio_pos b
  have hab_lt : simRatio (a * b) < 1 := by rw [simRatio_mul]; nlinarith
  have hab_orth : simOrthogonal (a * b) = 1 := by rw [simOrthogonal_mul, ha_orth, hb_orth, mul_one]
  let xa : E := simFixedPoint a; let xb : E := simFixedPoint b
  have ha_eq (x : E) : a x = xa + simRatio a • (x - xa) := by
    rw [dilationEquiv_apply_sub_fixedPoint (simFixedPoint_fixed_of_ratio_lt_one ha_lt), ha_orth]
    rfl
  have hb_eq (x : E) : b x = xb + simRatio b • (x - xb) := by
    rw [dilationEquiv_apply_sub_fixedPoint (simFixedPoint_fixed_of_ratio_lt_one hb_lt), hb_orth]
    rfl
  let r : ℝ := simRatio a; let s : ℝ := simRatio b
  have hden_pos : 0 < 1 - r * s := by nlinarith
  let t : ℝ := r * (1 - s) / (1 - r * s)
  have ht_nonneg : 0 ≤ t := div_nonneg (mul_nonneg ha_pos.le (by linarith)) hden_pos.le
  have h1t : 1 - t = (1 - r) / (1 - r * s) := by dsimp only [t]; field_simp [hden_pos.ne']; ring
  let z : E := (1 - t) • xa + t • xb
  have hz_mem : z ∈ C :=
    hC ha_mem hb_mem (h1t ▸ div_nonneg (by linarith) hden_pos.le) ht_nonneg (sub_add_cancel 1 t)
  have hz_fix : (a * b) z = z := by
    change a (b z) = z; rw [hb_eq z, ha_eq]
    have hzb : z - xb = ((1 - r) / (1 - r * s)) • (xa - xb) := by
      dsimp only [z]; rw [h1t]
      have ht1 : t - 1 = -((1 - r) / (1 - r * s)) := by linarith
      calc ((1 - r) / (1 - r * s)) • xa + t • xb - xb
          = ((1 - r) / (1 - r * s)) • xa + (t - 1) • xb := by rw [sub_smul, one_smul]; abel
        _ = ((1 - r) / (1 - r * s)) • (xa - xb) := by rw [ht1, neg_smul, smul_sub]; abel
    have hbx : xb + (s * ((1 - r) / (1 - r * s))) • (xa - xb) - xa =
        ((s * (1 - r) - (1 - r * s)) / (1 - r * s)) • (xa - xb) := by
      have hcoef : s * ((1 - r) / (1 - r * s)) - 1 =
          (s * (1 - r) - (1 - r * s)) / (1 - r * s) := by
        rw [mul_div_assoc', div_sub_one hden_pos.ne']
      calc xb + (s * ((1 - r) / (1 - r * s))) • (xa - xb) - xa
          = (s * ((1 - r) / (1 - r * s))) • (xa - xb) - (1 : ℝ) • (xa - xb) := by
            rw [one_smul]; abel
        _ = ((s * (1 - r) - (1 - r * s)) / (1 - r * s)) • (xa - xb) := by rw [← sub_smul, hcoef]
    have hrcoef : r * ((s * (1 - r) - (1 - r * s)) / (1 - r * s)) = -t := by
      dsimp only [t]; field_simp [hden_pos.ne']; ring
    rw [hzb, smul_smul, hbx, smul_smul, hrcoef]; dsimp only [z]
    rw [sub_smul, one_smul, neg_smul, smul_sub]; abel
  exact ⟨eq_simFixedPoint_of_ratio_lt_one hab_lt hz_fix ▸ hz_mem, hab_orth⟩

end TileProliferationHelpers

section TileProliferation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma exists_step_tilingIterate {m : ℕ} {K : Set E} {T : Set (Set E)}
    (hT : IsProperTiling K T) {M : Fin (m + 2) → Set E} (hM_inj : Function.Injective M)
    (hM_mem : ∀ j, M j ∈ T) {g : Fin (m + 2) → (E ≃ᵈ E)} (hg : ∀ j, g j '' K = M j) :
    ∃ (M' : Fin (m + 3) → Set E) (g' : Fin (m + 3) → (E ≃ᵈ E)),
      IsProperTiling K (tilingIterate T (M 0) (g 0)) ∧ Function.Injective M' ∧
      (∀ j, M' j ∈ tilingIterate T (M 0) (g 0)) ∧ (∀ j, g' j '' K = M' j) ∧
      (∀ C : Set E, Convex ℝ C → (∀ j, simOrthogonal (g j) = 1) →
        (∀ j, simFixedPoint (g j) ∈ C) →
        (∀ j, simOrthogonal (g' j) = 1) ∧ (∀ j, simFixedPoint (g' j) ∈ C)) := by
  let M' : Fin (m + 3) → Set E :=
    Fin.cons (g 0 '' M 0) (Fin.cons (g 0 '' M 1) (fun i : Fin (m + 1) ↦ M i.succ))
  let g' : Fin (m + 3) → (E ≃ᵈ E) :=
    Fin.cons (g 0 * g 0) (Fin.cons (g 0 * g 1) (fun i : Fin (m + 1) ↦ g i.succ))
  have hM'_mem : ∀ j, M' j ∈ tilingIterate T (M 0) (g 0) :=
    Fin.cases (mem_tilingIterate_iff.mpr (Or.inr ⟨M 0, hM_mem 0, rfl⟩))
      (Fin.cases (mem_tilingIterate_iff.mpr (Or.inr ⟨M 1, hM_mem 1, rfl⟩)) fun i ↦
        mem_tilingIterate_iff.mpr (Or.inl ⟨hM_mem i.succ, fun h ↦ Fin.succ_ne_zero i (hM_inj h)⟩))
  have hg' : ∀ j, g' j '' K = M' j :=
    Fin.cases (by simp only [g', M', Fin.cons_zero, DilationEquiv.coe_mul, image_comp, hg 0])
      (Fin.cases (by simp only [g', M', Fin.cons_succ, Fin.cons_zero, DilationEquiv.coe_mul,
          image_comp, hg 1]) fun i ↦ by simp only [g', M', Fin.cons_succ, hg i.succ])
  have hM'_inj : Function.Injective M' := by
    have himg01 : g 0 '' M 0 ≠ g 0 '' M 1 := fun h ↦
      (by simp : (0 : Fin (m + 2)) ≠ 1) (hM_inj ((image_injective.mpr (g 0).injective) h))
    have hne_succ (p : Fin (m + 2)) (i : Fin (m + 1)) : g 0 '' M p ≠ M i.succ :=
      image_tile_ne_other_tile hT.isTiling (hM_mem 0) (hM_mem p) (hM_mem i.succ)
        (fun h ↦ Fin.succ_ne_zero i (hM_inj h)) (hg 0)
    intro a b hab
    refine Fin.cases (motive := fun a ↦ ∀ b, M' a = M' b → a = b) ?_ (Fin.cases ?_ ?_) a b hab
    · exact Fin.cases (fun _ ↦ rfl) (Fin.cases (fun h ↦ (himg01 h).elim)
        fun i h ↦ (hne_succ 0 i h).elim)
    · exact Fin.cases (fun h ↦ (himg01 h.symm).elim)
        (Fin.cases (fun _ ↦ rfl) fun i h ↦ (hne_succ 1 i h).elim)
    · exact fun i ↦ Fin.cases (fun h ↦ (hne_succ 0 i h.symm).elim)
        (Fin.cases (fun h ↦ (hne_succ 1 i h.symm).elim) fun j h ↦
          congrArg (fun x : Fin (m + 1) ↦ x.succ.succ) (Fin.succ_injective _ (hM_inj h)))
  refine ⟨M', g', hT.tilingIterate (hM_mem 0) (hg 0), hM'_inj, hM'_mem, hg',
    fun C hC horth hmem ↦ ?_⟩
  have hr (j : Fin (m + 2)) : simRatio (g j) < 1 :=
    simRatio_lt_one_of_mem_isProperTiling hT (hM_mem j) (hg j)
  have h00 := simFixedPoint_mul_homothety_mem_convexHull hC (hr 0) (hr 0) (horth 0) (horth 0)
    (hmem 0) (hmem 0)
  have h01 := simFixedPoint_mul_homothety_mem_convexHull hC (hr 0) (hr 1) (horth 0) (horth 1)
    (hmem 0) (hmem 1)
  exact ⟨Fin.cases h00.2 (Fin.cases h01.2 fun i ↦ horth i.succ),
    Fin.cases h00.1 (Fin.cases h01.1 fun i ↦ hmem i.succ)⟩
private lemma pair_injective {α : Type*} {a b : α} (hab : a ≠ b) :
    Function.Injective ![a, b] := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hab hij).elim | exact (hab hij.symm).elim

/-- Given any proper tiling `T` of a convex body `K` containing two distinct tiles `L₁, L₂` similar
to `K`, repeated tile iteration produces for every `m` a proper tiling `T'` of `K` containing at
least `m` distinct tiles similar to `K`. -/
theorem exists_isProperTiling_ncard_similar_ge {K L₁ L₂ : Set E} {T : Set (Set E)}
    (hT : IsProperTiling K T) (hL₁ : L₁ ∈ T) (hL₂ : L₂ ∈ T) (h12 : L₁ ≠ L₂)
    (hsim₁ : IsSimilarSet K L₁) (hsim₂ : IsSimilarSet K L₂) (m : ℕ) :
    ∃ T' : Set (Set E), IsProperTiling K T' ∧ m ≤ {P ∈ T' | IsSimilarSet K P}.ncard := by
  obtain ⟨f₁, hf₁⟩ := isSimilarSet_iff.mp hsim₁; obtain ⟨f₂, hf₂⟩ := isSimilarSet_iff.mp hsim₂
  have hrec (k : ℕ) : ∃ (Tk : Set (Set E)) (M : Fin (k + 2) → Set E) (g : Fin (k + 2) → (E ≃ᵈ E)),
      IsProperTiling K Tk ∧ Function.Injective M ∧ (∀ j, M j ∈ Tk) ∧ (∀ j, g j '' K = M j) := by
    induction k with
    | zero => exact ⟨T, ![L₁, L₂], ![f₁, f₂], hT, pair_injective h12,
        fun j ↦ by fin_cases j <;> assumption, fun j ↦ by fin_cases j <;> assumption⟩
    | succ k ih =>
      obtain ⟨Tk, M, g, hTk, hM_inj, hM_mem, hg⟩ := ih
      obtain ⟨M', g', hTk', hM'_inj, hM'_mem, hg', -⟩ :=
        exists_step_tilingIterate hTk hM_inj hM_mem hg
      exact ⟨tilingIterate Tk (M 0) (g 0), M', g', hTk', hM'_inj, hM'_mem, hg'⟩
  obtain ⟨Tm, M, g, hTm, hM_inj, hM_mem, hg⟩ := hrec m
  have hsub : Set.range M ⊆ {P ∈ Tm | IsSimilarSet K P} := fun _ hP ↦ by
    rcases hP with ⟨j, rfl⟩; exact ⟨hM_mem j, isSimilarSet_iff.mpr ⟨g j, hg j⟩⟩
  have hle := ncard_le_ncard hsub (hTm.isTiling.finite.sep _)
  rw [ncard_range_of_injective hM_inj, Nat.card_fin] at hle
  exact ⟨Tm, hTm, by omega⟩

/-- Given a proper tiling `T` of `K` with two distinct homothetic tiles `L₁ = f₁ '' K` and
`L₂ = f₂ '' K` (`simOrthogonal f₁ = 1`, `simOrthogonal f₂ = 1`), for every `m ≥ 2` there exists a
proper tiling `T'` of `K` containing `m` distinct homothetic copies `L' j = g j '' K` whose tip
simplex lies inside `convexHull ℝ {simFixedPoint f₁, simFixedPoint f₂}`. -/
theorem exists_isProperTiling_homothety_tipSimplex_subset {K L₁ L₂ : Set E} {T : Set (Set E)}
    (hT : IsProperTiling K T) (hL₁ : L₁ ∈ T) (hL₂ : L₂ ∈ T) (h12 : L₁ ≠ L₂)
    {f₁ f₂ : E ≃ᵈ E} (hf₁ : f₁ '' K = L₁) (hf₂ : f₂ '' K = L₂)
    (ho₁ : simOrthogonal f₁ = 1) (ho₂ : simOrthogonal f₂ = 1) {m : ℕ} (hm : 2 ≤ m) :
    ∃ (T' : Set (Set E)) (L' : Fin m → Set E) (g : Fin m → (E ≃ᵈ E)),
      IsProperTiling K T' ∧ Function.Injective L' ∧ (∀ j, L' j ∈ T') ∧
      (∀ j, g j '' K = L' j) ∧ (∀ j, simOrthogonal (g j) = 1) ∧
      tipSimplex g ⊆ convexHull ℝ {simFixedPoint f₁, simFixedPoint f₂} := by
  let C : Set E := convexHull ℝ {simFixedPoint f₁, simFixedPoint f₂}
  have hC : Convex ℝ C := convex_convexHull ℝ _
  have hrec (k : ℕ) : ∃ (Tk : Set (Set E)) (M : Fin (k + 2) → Set E) (g : Fin (k + 2) → (E ≃ᵈ E)),
      IsProperTiling K Tk ∧ Function.Injective M ∧ (∀ j, M j ∈ Tk) ∧
      (∀ j, g j '' K = M j) ∧ (∀ j, simOrthogonal (g j) = 1) ∧
      (∀ j, simFixedPoint (g j) ∈ C) := by
    induction k with
    | zero =>
      refine ⟨T, ![L₁, L₂], ![f₁, f₂], hT, pair_injective h12,
        fun j ↦ by fin_cases j <;> assumption, fun j ↦ by fin_cases j <;> assumption,
        fun j ↦ by fin_cases j <;> assumption, fun j ↦ ?_⟩
      fin_cases j
      · exact subset_convexHull ℝ _ (Or.inl rfl)
      · exact subset_convexHull ℝ _ (Or.inr (mem_singleton _))
    | succ k ih =>
      obtain ⟨Tk, M, g, hTk, hM_inj, hM_mem, hg, horth, hmem⟩ := ih
      obtain ⟨M', g', hTk', hM'_inj, hM'_mem, hg', hpres⟩ :=
        exists_step_tilingIterate hTk hM_inj hM_mem hg
      obtain ⟨horth', hmem'⟩ := hpres C hC horth hmem
      exact ⟨tilingIterate Tk (M 0) (g 0), M', g', hTk', hM'_inj, hM'_mem, hg', horth', hmem'⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  obtain ⟨Tk, M, g, hTk, hM_inj, hM_mem, hg, horth, hmem⟩ := hrec k
  exact ⟨Tk, M, g, hTk, hM_inj, hM_mem, hg, horth,
    tipSimplex_def g ▸ convexHull_min (fun _ ⟨j, hj⟩ ↦ hj ▸ hmem j) hC⟩

/-- Iterating a proper tiling `T` containing `k ≥ 2` distinct homothetic copies `L i = f i '' K`
(`simOrthogonal (f i) = 1`) produces for every `m ≥ 2` a proper tiling `T'` with `m` distinct
homothetic copies `L' j = g j '' K` satisfying `tipSimplex g ⊆ tipSimplex f` and hence
`affineDim (tipSimplex g) ≤ affineDim (tipSimplex f)`. -/
theorem exists_isProperTiling_card_similar_ge_preserving_tipSimplex {k : ℕ} (hk : 2 ≤ k)
    {K : Set E} {T : Set (Set E)} (hT : IsProperTiling K T)
    {L : Fin k → Set E} (hL_inj : Function.Injective L) (hL_mem : ∀ i, L i ∈ T)
    {f : Fin k → (E ≃ᵈ E)} (hf : ∀ i, f i '' K = L i)
    (horth : ∀ i, simOrthogonal (f i) = 1) {m : ℕ} (hm : 2 ≤ m) :
    ∃ (T' : Set (Set E)) (L' : Fin m → Set E) (g : Fin m → (E ≃ᵈ E)),
      IsProperTiling K T' ∧ Function.Injective L' ∧ (∀ j, L' j ∈ T') ∧
      (∀ j, g j '' K = L' j) ∧ (∀ j, simOrthogonal (g j) = 1) ∧
      tipSimplex g ⊆ tipSimplex f ∧ affineDim (tipSimplex g) ≤ affineDim (tipSimplex f) := by
  let i₀ : Fin k := ⟨0, by omega⟩; let i₁ : Fin k := ⟨1, by omega⟩
  have hL01 : L i₀ ≠ L i₁ := fun h ↦ (by simp [i₀, i₁, Fin.ext_iff] : i₀ ≠ i₁) (hL_inj h)
  obtain ⟨T', L', g, hT', hL'_inj, hL'_mem, hg, horth_g, hsub_pair⟩ :=
    exists_isProperTiling_homothety_tipSimplex_subset hT (hL_mem i₀) (hL_mem i₁) hL01
      (hf i₀) (hf i₁) (horth i₀) (horth i₁) hm
  have hsub : tipSimplex g ⊆ tipSimplex f := hsub_pair.trans (convexHull_min (fun x hx ↦
    hx.elim (fun h ↦ h ▸ simFixedPoint_mem_tipSimplex f i₀)
      (fun h ↦ mem_singleton_iff.mp h ▸ simFixedPoint_mem_tipSimplex f i₁)) (convex_tipSimplex f))
  exact ⟨T', L', g, hT', hL'_inj, hL'_mem, hg, horth_g, hsub, affineDim_mono hsub⟩

end TileProliferation

/-! ### 2. Adiprasito's generalized circular-cone sharpness example -/

section SharpnessExample

/-- Adiprasito's generalized circular cone in `EuclideanSpace ℝ (Fin n)`:
`√(∑_{i < 2} x_i²) + ∑_{2 ≤ i} x_i ≤ 1` with `x_i ≥ 0` for all `2 ≤ i`. -/
noncomputable def sharpnessCone (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 2), (x i) ^ 2) +
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val), x i ≤ 1 ∧
    ∀ i : Fin n, 2 ≤ i.val → 0 ≤ x i}

theorem sharpnessCone_def (n : ℕ) :
    sharpnessCone n =
      {x | Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 2), (x i) ^ 2) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val), x i ≤ 1 ∧
        ∀ i : Fin n, 2 ≤ i.val → 0 ≤ x i} := rfl
@[simp, grind =] theorem mem_sharpnessCone_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sharpnessCone n ↔
      Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < 2), (x i) ^ 2) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val), x i ≤ 1 ∧
        ∀ i : Fin n, 2 ≤ i.val → 0 ≤ x i := Iff.rfl

private lemma filter_lt_two_eq_pair {n : ℕ} (hn : 2 ≤ n) :
    Finset.univ.filter (fun i : Fin n ↦ i.val < 2) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]; omega

/-- For `2 ≤ n`, membership in `sharpnessCone n` matches the coordinate inequality
`√(x₀² + x₁²) + ∑_{2 ≤ i} x_i ≤ 1` and `x_i ≥ 0` (`2 ≤ i`) verbatim. -/
theorem mem_sharpnessCone_iff_coord {n : ℕ} (hn : 2 ≤ n) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sharpnessCone n ↔
      Real.sqrt ((x ⟨0, by omega⟩) ^ 2 + (x ⟨1, by omega⟩) ^ 2) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val), x i ≤ 1 ∧
        ∀ i : Fin n, 2 ≤ i.val → 0 ≤ x i := by
  rw [mem_sharpnessCone_iff, filter_lt_two_eq_pair hn, Finset.sum_pair (by simp [Fin.ext_iff])]

/-- Half-scale homothety `f_i(x) = e_i + (1 / 2) • (x - e_i)` centered at the `i`-th standard
basis vector `e_i` for `2 ≤ i`. -/
noncomputable def sharpnessHomothety {n : ℕ} (i : {i : Fin n // 2 ≤ i.val}) :
    EuclideanSpace ℝ (Fin n) ≃ᵈ EuclideanSpace ℝ (Fin n) :=
  homothetyDilation (EuclideanSpace.single i.1 (1 : ℝ)) (r := 1 / 2) (by norm_num)
theorem sharpnessHomothety_def {n : ℕ} (i : {i : Fin n // 2 ≤ i.val}) :
    sharpnessHomothety i =
      homothetyDilation (EuclideanSpace.single i.1 (1 : ℝ)) (r := 1 / 2) (by norm_num) := rfl
@[simp, grind =] theorem sharpnessHomothety_apply {n : ℕ} (i : {i : Fin n // 2 ≤ i.val})
    (x : EuclideanSpace ℝ (Fin n)) :
    sharpnessHomothety i x =
      EuclideanSpace.single i.1 (1 : ℝ) + (1 / 2 : ℝ) • (x - EuclideanSpace.single i.1 (1 : ℝ)) :=
  rfl
@[simp] theorem simFixedPoint_sharpnessHomothety {n : ℕ} (i : {i : Fin n // 2 ≤ i.val}) :
    simFixedPoint (sharpnessHomothety i) = EuclideanSpace.single i.1 (1 : ℝ) := by
  rw [sharpnessHomothety_def]; exact simFixedPoint_homothetyDilation _ (by norm_num) (by norm_num)
@[simp] theorem simOrthogonal_sharpnessHomothety {n : ℕ} (i : {i : Fin n // 2 ≤ i.val}) :
    simOrthogonal (sharpnessHomothety i) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [sharpnessHomothety_def, simOrthogonal_homothetyDilation]; rfl

/-- Closed coordinate half-space `X_i = {x | x_i ≤ 1 / 2}` in `EuclideanSpace ℝ (Fin n)`. -/
def sharpnessHalfspace {n : ℕ} (i : Fin n) : Set (EuclideanSpace ℝ (Fin n)) := {x | x i ≤ 1 / 2}
theorem sharpnessHalfspace_def {n : ℕ} (i : Fin n) :
    sharpnessHalfspace i = {x : EuclideanSpace ℝ (Fin n) | x i ≤ 1 / 2} := rfl
@[simp, grind =] theorem mem_sharpnessHalfspace_iff {n : ℕ} {i : Fin n}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ sharpnessHalfspace i ↔ x i ≤ 1 / 2 := Iff.rfl

/-- The central residual tile `sharpnessCone n ∩ ⋂_{2 ≤ i} X_i` obtained after removing the `n - 2`
apical half-scale cones. -/
noncomputable def sharpnessRestTile (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  sharpnessCone n ∩ ⋂ (i : Fin n) (_ : 2 ≤ i.val), sharpnessHalfspace i
theorem sharpnessRestTile_def (n : ℕ) :
    sharpnessRestTile n =
      sharpnessCone n ∩ ⋂ (i : Fin n) (_ : 2 ≤ i.val), sharpnessHalfspace i := rfl
@[simp, grind =] theorem mem_sharpnessRestTile_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sharpnessRestTile n ↔ x ∈ sharpnessCone n ∧ ∀ i : Fin n, 2 ≤ i.val → x i ≤ 1 / 2 := by
  simp [sharpnessRestTile]

/-- Adiprasito's proper tiling of `sharpnessCone n` consisting of `sharpnessRestTile n` together
with the `n - 2` homothetic copies `sharpnessHomothety i '' sharpnessCone n` (`2 ≤ i`). -/
noncomputable def sharpnessTiling (n : ℕ) : Set (Set (EuclideanSpace ℝ (Fin n))) :=
  {sharpnessRestTile n} ∪
    Set.range (fun i : {i : Fin n // 2 ≤ i.val} ↦ sharpnessHomothety i '' sharpnessCone n)
theorem sharpnessTiling_def (n : ℕ) :
    sharpnessTiling n =
      {sharpnessRestTile n} ∪
        Set.range (fun i : {i : Fin n // 2 ≤ i.val} ↦ sharpnessHomothety i '' sharpnessCone n) :=
  rfl
@[simp, grind =] theorem mem_sharpnessTiling_iff {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))} :
    P ∈ sharpnessTiling n ↔ P = sharpnessRestTile n ∨
      ∃ i : {i : Fin n // 2 ≤ i.val}, sharpnessHomothety i '' sharpnessCone n = P := by
  simp [sharpnessTiling]

private noncomputable def proj01 {n : ℕ} (hn : 2 ≤ n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x ⟨0, by omega⟩, x ⟨1, by omega⟩]
      map_add' := fun x y ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun r x ↦ by ext k; fin_cases k <;> simp }

private lemma norm_proj01_eq {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖proj01 hn x‖ = Real.sqrt ((x ⟨0, by omega⟩) ^ 2 + (x ⟨1, by omega⟩) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [proj01, sq_abs]

private lemma mem_sharpnessCone_iff_norm_proj01 {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sharpnessCone n ↔
      ‖proj01 hn x‖ + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val), x i ≤ 1 ∧
        ∀ i : Fin n, 2 ≤ i.val → 0 ≤ x i := by
  rw [mem_sharpnessCone_iff_coord hn, norm_proj01_eq]

private lemma convex_sharpnessCone {n : ℕ} (hn : 2 ≤ n) : Convex ℝ (sharpnessCone n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_sharpnessCone_iff_norm_proj01 hn] at hx hy ⊢
  refine ⟨?_, fun i hi ↦ ?_⟩
  · have hnorm : ‖proj01 hn (a • x + b • y)‖ ≤ a * ‖proj01 hn x‖ + b * ‖proj01 hn y‖ := by
      rw [map_add, map_smul, map_smul]
      exact (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val), (a • x + b • y) i =
        a * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val), x i +
          b * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val), y i := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]
    nlinarith [hx.1, hy.1]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.2 i hi)) (mul_nonneg hb (hy.2 i hi))

private lemma continuous_sum_ge_two (n : ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val), x i) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val), x i) =
      ⇑(∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val), EuclideanSpace.proj i) := by
    ext x; simp
  exact heq ▸ ContinuousLinearMap.continuous _

private lemma isClosed_sharpnessCone {n : ℕ} (hn : 2 ≤ n) : IsClosed (sharpnessCone n) := by
  have heq : sharpnessCone n =
      {x | ‖proj01 hn x‖ + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val), x i ≤ 1} ∩
        ⋂ (i : Fin n) (_ : 2 ≤ i.val), {x | 0 ≤ x i} := by
    ext x; simp [mem_sharpnessCone_iff_norm_proj01 hn]
  exact heq ▸ IsClosed.inter
    (isClosed_le ((proj01 hn).continuous.norm.add (continuous_sum_ge_two n)) continuous_const)
    (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (EuclideanSpace.proj i).continuous)

private lemma isBounded_sharpnessCone {n : ℕ} (hn : 2 ≤ n) :
    Bornology.IsBounded (sharpnessCone n) := by
  refine Metric.isBounded_iff_subset_closedBall (c := 0) |>.mpr ⟨Real.sqrt n, fun x hx ↦ ?_⟩
  rw [mem_sharpnessCone_iff_norm_proj01 hn] at hx
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val), x i :=
    Finset.sum_nonneg fun i hi ↦ hx.2 i (Finset.mem_filter.mp hi).2
  have hcoord_sq (i : Fin n) : (x i) ^ 2 ≤ 1 := by
    by_cases hi : i.val < 2
    · have hsq : (x ⟨0, by omega⟩) ^ 2 + (x ⟨1, by omega⟩) ^ 2 ≤ 1 :=
        Real.sqrt_le_one.mp (norm_proj01_eq hn x ▸ (by linarith [hx.1] : ‖proj01 hn x‖ ≤ 1))
      have hi01 : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by simp only [Fin.ext_iff]; omega
      rcases hi01 with h0 | h1 <;> [rw [h0]; rw [h1]] <;>
        nlinarith [sq_nonneg (x ⟨1, by omega⟩), sq_nonneg (x ⟨0, by omega⟩)]
    · have hi2 : 2 ≤ i.val := by omega
      nlinarith [hx.2 i hi2, hx.1, norm_nonneg (proj01 hn x),
        Finset.single_le_sum (fun j hj ↦ hx.2 j (Finset.mem_filter.mp hj).2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi2⟩)]
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
  simpa [sq_abs] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcoord_sq i

private noncomputable def sharpnessCenter (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if 2 ≤ i.val then 1 / (2 * (n : ℝ)) else 0)

private lemma mem_interior_sharpnessRestTile_center {n : ℕ} (hn : 3 ≤ n) :
    sharpnessCenter n ∈ interior (sharpnessRestTile n) := by
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ‖proj01 hn2 x‖ + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val), x i < 1} ∩
      (⋂ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val), {x | 0 < x i ∧ x i < 1 / 2})
  have hU_open : IsOpen U := IsOpen.inter
    (isOpen_lt ((proj01 hn2).continuous.norm.add (continuous_sum_ge_two n)) continuous_const)
    (isOpen_biInter_finset fun i _ ↦
      (isOpen_lt continuous_const (EuclideanSpace.proj i).continuous).inter
        (isOpen_lt (EuclideanSpace.proj i).continuous continuous_const))
  have hU_sub : U ⊆ sharpnessRestTile n := fun x ⟨hx1, hx2⟩ ↦ by
    rw [mem_sharpnessRestTile_iff, mem_sharpnessCone_iff_norm_proj01 hn2]
    exact ⟨⟨hx1.le, fun i hi ↦
        (mem_iInter₂.mp hx2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).1.le⟩,
      fun i hi ↦ (mem_iInter₂.mp hx2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).2.le⟩
  refine interior_maximal hU_sub hU_open ⟨?_, mem_iInter₂.mpr fun i hi ↦ ?_⟩
  · have hp01 : proj01 hn2 (sharpnessCenter n) = 0 := by
      ext k; fin_cases k <;> simp [proj01, sharpnessCenter]
    have hc : ((Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val)).card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val), sharpnessCenter n i ≤
        1 / 2 := by
      rw [Finset.sum_congr rfl fun i hi ↦ (by simp [sharpnessCenter, (Finset.mem_filter.mp hi).2] :
          sharpnessCenter n i = 1 / (2 * (n : ℝ))), Finset.sum_const, nsmul_eq_mul]
      calc ((Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val)).card : ℝ) * (1 / (2 * (n : ℝ)))
          ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = 1 / 2 := by field_simp [hn_pos.ne']
    change ‖proj01 hn2 (sharpnessCenter n)‖ +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val), sharpnessCenter n i < 1
    rw [hp01, norm_zero, zero_add]; linarith
  · have hval : sharpnessCenter n i = 1 / (2 * (n : ℝ)) := by
      simp [sharpnessCenter, (Finset.mem_filter.mp hi).2]
    change 0 < sharpnessCenter n i ∧ sharpnessCenter n i < 1 / 2
    rw [hval]
    refine ⟨by positivity, (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr ?_⟩
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

/-- For `3 ≤ n`, `sharpnessCone n` is a full-dimensional convex body in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isConvexBody_sharpnessCone {n : ℕ} (hn : 3 ≤ n) : IsConvexBody (sharpnessCone n) :=
  ⟨convex_sharpnessCone (by omega),
    Metric.isCompact_of_isClosed_isBounded (isClosed_sharpnessCone (by omega))
      (isBounded_sharpnessCone (by omega)),
    ⟨sharpnessCenter n,
      interior_mono inter_subset_left (mem_interior_sharpnessRestTile_center hn)⟩⟩

/-- For `3 ≤ n`, the central residual tile `sharpnessRestTile n` is a full-dimensional convex
body. -/
theorem isConvexBody_sharpnessRestTile {n : ℕ} (hn : 3 ≤ n) :
    IsConvexBody (sharpnessRestTile n) := by
  have hK := isConvexBody_sharpnessCone hn
  exact ⟨hK.convex.inter (convex_iInter fun i ↦ convex_iInter fun _ ↦
      (convex_Iic (1 / 2 : ℝ)).linear_preimage (EuclideanSpace.projₗ i)),
    hK.isCompact.inter_right (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_le (EuclideanSpace.proj i).continuous continuous_const),
    ⟨sharpnessCenter n, mem_interior_sharpnessRestTile_center hn⟩⟩

/-! ### 3. Non-polytopality of `sharpnessCone` -/

private noncomputable def circleEmbed (n : ℕ) (θ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦
    if i.val = 0 then Real.cos θ else if i.val = 1 then Real.sin θ else 0)

private lemma norm_proj01_circleEmbed {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    ‖proj01 (by omega : 2 ≤ n) (circleEmbed n θ)‖ = 1 := by
  rw [norm_proj01_eq]
  have h0 : circleEmbed n θ ⟨0, by omega⟩ = Real.cos θ := by simp [circleEmbed]
  have h1 : circleEmbed n θ ⟨1, by omega⟩ = Real.sin θ := by simp [circleEmbed]
  rw [h0, h1, Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma circleEmbed_coord_ge_two (n : ℕ) (θ : ℝ) {i : Fin n} (hi : 2 ≤ i.val) :
    circleEmbed n θ i = 0 := by
  have h0 : i.val ≠ 0 := (by omega); have h1 : i.val ≠ 1 := by omega
  simp [circleEmbed, h0, h1]

private lemma circleEmbed_mem_sharpnessCone {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    circleEmbed n θ ∈ sharpnessCone n := by
  rw [mem_sharpnessCone_iff_norm_proj01 (by omega)]
  refine ⟨?_, fun i hi ↦ (circleEmbed_coord_ge_two n θ hi).symm.le⟩
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val), circleEmbed n θ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ circleEmbed_coord_ge_two n θ (Finset.mem_filter.mp hi).2
  rw [norm_proj01_circleEmbed hn θ, hsum, add_zero]

private lemma circleEmbed_mem_extremePoints {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    circleEmbed n θ ∈ (sharpnessCone n).extremePoints ℝ := by
  have hn2 : 2 ≤ n := by omega
  refine mem_extremePoints_iff_left.mpr ⟨circleEmbed_mem_sharpnessCone hn θ, ?_⟩
  rintro u hu v hv ⟨a, b, ha, hb, hab, hcomb⟩
  rw [mem_sharpnessCone_iff_norm_proj01 hn2] at hu hv
  have hge2 (i : Fin n) (hi : 2 ≤ i.val) : u i = 0 ∧ v i = 0 := by
    have hci : (a • u + b • v) i = 0 := by rw [hcomb, circleEmbed_coord_ge_two n θ hi]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hci
    exact ⟨by nlinarith [hu.2 i hi, hv.2 i hi], by nlinarith [hu.2 i hi, hv.2 i hi]⟩
  have hu0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val), u i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ (hge2 i (Finset.mem_filter.mp hi).2).1
  have hv0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 2 ≤ i.val), v i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ (hge2 i (Finset.mem_filter.mp hi).2).2
  let x : EuclideanSpace ℝ (Fin 2) := proj01 hn2 u; let y : EuclideanSpace ℝ (Fin 2) := proj01 hn2 v
  have hx_sq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x, hu.1]
  have hy_sq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y, hv.1]
  have hcomb_sq : ‖a • x + b • y‖ ^ 2 = 1 := by
    have hmap : a • x + b • y = proj01 hn2 (circleEmbed n θ) := by
      dsimp only [x, y]; rw [← map_smul, ← map_smul, ← map_add, hcomb]
    rw [hmap, norm_proj01_circleEmbed hn θ, one_pow]
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg hb.le, mul_pow, mul_pow, real_inner_smul_left,
    real_inner_smul_right] at hcomb_sq
  have hab_sq : a ^ 2 + 2 * (a * b) + b ^ 2 = 1 := by
    linear_combination (a + b + 1) * hab
  have hinner_ge : 1 ≤ ⟪x, y⟫ := by
    have h2ab : 2 * (a * b) ≤ 2 * (a * (b * ⟪x, y⟫)) := by nlinarith
    nlinarith [mul_pos ha hb]
  have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp (by
    have hsub_sq : ‖x - y‖ ^ 2 ≤ 0 := by rw [norm_sub_sq_real]; linarith
    nlinarith [norm_nonneg (x - y), sq_nonneg ‖x - y‖]))
  have huv : u = v := by
    ext i; by_cases hi : i.val < 2
    · have hi01 : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by simp only [Fin.ext_iff]; omega
      rcases hi01 with h0 | h1
      · rw [h0]; simpa [x, y, proj01] using congrArg (fun z ↦ z 0) hxy
      · rw [h1]; simpa [x, y, proj01] using congrArg (fun z ↦ z 1) hxy
    · rw [(hge2 i (by omega)).1, (hge2 i (by omega)).2]
  rw [← hcomb, huv, ← add_smul, hab, one_smul]

/-- For `3 ≤ n`, `sharpnessCone n` has infinitely many extreme points and is therefore not a
polytope. -/
theorem not_isPolytope_sharpnessCone {n : ℕ} (hn : 3 ≤ n) : ¬ IsPolytope (sharpnessCone n) := by
  intro hpoly
  have hinj : InjOn (circleEmbed n) (Ico 0 Real.pi) := fun θ₁ hθ₁ θ₂ hθ₂ heq ↦
    Real.injOn_cos (Ico_subset_Icc_self hθ₁) (Ico_subset_Icc_self hθ₂) (by
      simpa [circleEmbed] using congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, by omega⟩) heq)
  have hsub : circleEmbed n '' Ico 0 Real.pi ⊆ (sharpnessCone n).extremePoints ℝ := by
    rintro _ ⟨θ, -, rfl⟩; exact circleEmbed_mem_extremePoints hn θ
  exact (((Ico_infinite Real.pi_pos).image hinj).mono hsub) hpoly.extremePoints_finite

/-! ### 4. Proper-tiling verification and cardinality of `sharpnessTiling` -/

private lemma sum_ge_two_single {n : ℕ} (i : {i : Fin n // 2 ≤ i.val}) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.val),
      (EuclideanSpace.single i.1 (1 : ℝ)) j = 1 := by
  rw [Finset.sum_eq_single i.1]
  · simp
  · intro j _ hji; simp [hji]
  · exact fun h ↦ (h (Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, i.2⟩)).elim

private lemma mem_image_sharpnessHomothety_iff {n : ℕ} (hn : 2 ≤ n)
    (i : {i : Fin n // 2 ≤ i.val}) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ sharpnessHomothety i '' sharpnessCone n ↔ y ∈ sharpnessCone n ∧ 1 / 2 ≤ y i.1 := by
  let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i.1 (1 : ℝ)
  have hei_proj : proj01 hn ei = 0 := by
    have hi0 : ⟨0, by omega⟩ ≠ i.1 := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hi1 : ⟨1, by omega⟩ ≠ i.1 := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    ext k; fin_cases k <;> simp [proj01, ei, hi0, hi1]
  have hei_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.val), ei j = 1 :=
    sum_ge_two_single i
  refine ⟨?_, fun ⟨hy, hyi⟩ ↦ ⟨(2 : ℝ) • y - ei, ?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_sharpnessCone_iff_norm_proj01 hn] at hx ⊢
    have happly : sharpnessHomothety i x = (1 / 2 : ℝ) • ei + (1 / 2 : ℝ) • x := by
      rw [sharpnessHomothety_apply, smul_sub]
      change ei + ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • ei) = (1 / 2 : ℝ) • ei + (1 / 2 : ℝ) • x; module
    have hy_proj : ‖proj01 hn (sharpnessHomothety i x)‖ = (1 / 2) * ‖proj01 hn x‖ := by
      rw [happly, map_add, map_smul, map_smul, hei_proj, smul_zero, zero_add, norm_smul,
        Real.norm_of_nonneg (by norm_num)]
    have hy_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.val), sharpnessHomothety i x j =
        1 / 2 + (1 / 2) * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.val), x j := by
      rw [happly]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hei_sum, mul_one]
    refine ⟨⟨by rw [hy_proj, hy_sum]; linarith [hx.1], fun j hj ↦ ?_⟩, ?_⟩
    · rw [happly]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have heij : 0 ≤ ei j := by by_cases hji : j = i.1 <;> simp [ei, hji]
      nlinarith [hx.2 j hj]
    · rw [happly]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have heii : ei i.1 = 1 := by simp [ei]
      rw [heii]; linarith [hx.2 i.1 i.2]
  · rw [mem_sharpnessCone_iff_norm_proj01 hn] at hy ⊢
    have hx_proj : ‖proj01 hn ((2 : ℝ) • y - ei)‖ = 2 * ‖proj01 hn y‖ := by
      rw [map_sub, map_smul, hei_proj, sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hx_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.val), ((2 : ℝ) • y - ei) j =
        2 * (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.val), y j) - 1 := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hei_sum]
    refine ⟨by rw [hx_proj, hx_sum]; linarith [hy.1], fun j hj ↦ ?_⟩
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hji : j = i.1
    · subst hji; have heii : ei i.1 = 1 := by simp [ei]
      rw [heii]; linarith
    · have heij : ei j = 0 := by simp [ei, hji]
      rw [heij]; linarith [hy.2 j hj]
  · rw [sharpnessHomothety_apply]
    change ei + (1 / 2 : ℝ) • ((2 : ℝ) • y - ei - ei) = y; module

private lemma sum_ge_two_lt_one_of_mem_interior_sharpnessCone {n : ℕ} (hn : 3 ≤ n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior (sharpnessCone n)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.val), y j < 1 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  let j₀ : {j : Fin n // 2 ≤ j.val} := ⟨⟨2, by omega⟩, le_rfl⟩
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j₀.1 (1 : ℝ)
  have hz_ball : y + (ε / 2) • ej ∈ Metric.ball y ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (half_pos hε).le,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 j₀.1, mul_one]
    exact half_lt_self hε
  have hz_mem := (mem_sharpnessCone_iff_norm_proj01 (by omega)).mp (interior_subset (hball hz_ball))
  have hej_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.val), ej j = 1 :=
    sum_ge_two_single j₀
  have hz_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.val), (y + (ε / 2) • ej) j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.val), y j) + ε / 2 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hej_sum, mul_one]
  linarith [hz_mem.1, norm_nonneg (proj01 (by omega) (y + (ε / 2) • ej)), half_pos hε]

private lemma not_mem_both_homothety_images_of_interior {n : ℕ} (hn : 3 ≤ n)
    {i j : {i : Fin n // 2 ≤ i.val}} (hij : i ≠ j) {y : EuclideanSpace ℝ (Fin n)}
    (hyI : y ∈ interior (sharpnessHomothety i '' sharpnessCone n))
    (hyJ : y ∈ sharpnessHomothety j '' sharpnessCone n) : False := by
  have hn2 : 2 ≤ n := by omega
  have hy_cone_int : y ∈ interior (sharpnessCone n) :=
    interior_mono (fun z hz ↦ ((mem_image_sharpnessHomothety_iff hn2 i z).mp hz).1) hyI
  have hlt := sum_ge_two_lt_one_of_mem_interior_sharpnessCone hn hy_cone_int
  have hy_cone := (mem_sharpnessCone_iff_norm_proj01 hn2).mp (interior_subset hy_cone_int)
  let F := Finset.univ.filter (fun k : Fin n ↦ 2 ≤ k.val)
  have hpair_sub : ({i.1, j.1} : Finset (Fin n)) ⊆ F := fun k hk ↦
    (Finset.mem_insert.mp hk).elim (fun h ↦ h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i.1, i.2⟩)
      fun h ↦ Finset.mem_singleton.mp h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, j.2⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub
    fun k hk _ ↦ hy_cone.2 k (Finset.mem_filter.mp hk).2
  rw [Finset.sum_pair (fun h ↦ hij (Subtype.ext h))] at hle
  change ∑ k ∈ F, y k < 1 at hlt
  linarith [((mem_image_sharpnessHomothety_iff hn2 i y).mp (interior_subset hyI)).2,
    ((mem_image_sharpnessHomothety_iff hn2 j y).mp hyJ).2]

private lemma interior_sharpnessRestTile_coord_lt_half {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ interior (sharpnessRestTile n)) {i : Fin n} (hi : 2 ≤ i.val) : y i < 1 / 2 := by
  have hy_int := interior_mono (s := sharpnessRestTile n)
    (t := (EuclideanSpace.proj i).supportingHalfspace (1 / 2))
    (fun z hz ↦ (mem_sharpnessRestTile_iff.mp hz).2 i hi) hy
  have hproj_ne : (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0 :=
    fun h0 ↦ by simpa using DFunLike.congr_fun h0 (EuclideanSpace.single i (1 : ℝ))
  rwa [ContinuousLinearMap.interior_supportingHalfspace hproj_ne] at hy_int

private lemma sharpnessRestTile_ne_homothety_image {n : ℕ} (hn : 3 ≤ n)
    (i : {i : Fin n // 2 ≤ i.val}) :
    sharpnessRestTile n ≠ sharpnessHomothety i '' sharpnessCone n := fun heq ↦ by
  have hc_int := mem_interior_sharpnessRestTile_center hn
  linarith [interior_sharpnessRestTile_coord_lt_half hc_int i.2,
    ((mem_image_sharpnessHomothety_iff (by omega) i (sharpnessCenter n)).mp
      (heq ▸ interior_subset hc_int)).2]

private lemma injective_sharpnessHomothety_image {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective
      (fun i : {i : Fin n // 2 ≤ i.val} ↦ sharpnessHomothety i '' sharpnessCone n) := by
  intro i j hij; by_contra hne
  obtain ⟨y, hy_int⟩ :=
    (IsConvexBody.image_dilationEquiv (isConvexBody_sharpnessCone hn)
      (sharpnessHomothety i)).nonempty_interior
  exact not_mem_both_homothety_images_of_interior hn hne hy_int (by
    change y ∈ (fun k ↦ sharpnessHomothety k '' sharpnessCone n) j
    rw [← hij]; exact interior_subset hy_int)

/-- For `3 ≤ n`, `sharpnessTiling n` is a proper tiling of `sharpnessCone n`. -/
theorem isProperTiling_sharpnessTiling {n : ℕ} (hn : 3 ≤ n) :
    IsProperTiling (sharpnessCone n) (sharpnessTiling n) := by
  have hn2 : 2 ≤ n := by omega
  have hK := isConvexBody_sharpnessCone hn
  have hfin : (sharpnessTiling n).Finite := (finite_singleton _).union (finite_range _)
  have htil : IsTiling (sharpnessCone n) (sharpnessTiling n) := by
    refine ⟨hK, hfin, fun P hP ↦ ?_, Subset.antisymm ?_ ?_, fun P hP Q hQ hPQ ↦ ?_⟩
    · rcases mem_sharpnessTiling_iff.mp hP with rfl | ⟨i, rfl⟩
      · exact isConvexBody_sharpnessRestTile hn
      · exact IsConvexBody.image_dilationEquiv hK (sharpnessHomothety i)
    · rintro y ⟨P, hP, hyP⟩
      rcases mem_sharpnessTiling_iff.mp hP with rfl | ⟨i, rfl⟩
      · exact (mem_sharpnessRestTile_iff.mp hyP).1
      · exact ((mem_image_sharpnessHomothety_iff hn2 i y).mp hyP).1
    · intro y hy
      by_cases hall : ∀ i : Fin n, 2 ≤ i.val → y i ≤ 1 / 2
      · exact ⟨sharpnessRestTile n, mem_sharpnessTiling_iff.mpr (Or.inl rfl),
          mem_sharpnessRestTile_iff.mpr ⟨hy, hall⟩⟩
      · push Not at hall; obtain ⟨i, hi2, hyi⟩ := hall
        exact ⟨sharpnessHomothety ⟨i, hi2⟩ '' sharpnessCone n,
          mem_sharpnessTiling_iff.mpr (Or.inr ⟨⟨i, hi2⟩, rfl⟩),
          (mem_image_sharpnessHomothety_iff hn2 ⟨i, hi2⟩ y).mpr ⟨hy, hyi.le⟩⟩
    · rcases mem_sharpnessTiling_iff.mp hP with rfl | ⟨i, rfl⟩
      · rcases mem_sharpnessTiling_iff.mp hQ with rfl | ⟨j, rfl⟩
        · exact (hPQ rfl).elim
        · exact disjoint_left.mpr fun y hyR hyJ ↦ by
            linarith [interior_sharpnessRestTile_coord_lt_half hyR j.2,
              ((mem_image_sharpnessHomothety_iff hn2 j y).mp (interior_subset hyJ)).2]
      · rcases mem_sharpnessTiling_iff.mp hQ with rfl | ⟨j, rfl⟩
        · exact disjoint_left.mpr fun y hyI hyR ↦ by
            linarith [interior_sharpnessRestTile_coord_lt_half hyR i.2,
              ((mem_image_sharpnessHomothety_iff hn2 i y).mp (interior_subset hyI)).2]
        · exact disjoint_left.mpr fun y hyI hyJ ↦
            not_mem_both_homothety_images_of_interior hn
              (fun h : i = j ↦ hPQ (congrArg (fun k ↦ sharpnessHomothety k '' sharpnessCone n) h))
              hyI (interior_subset hyJ)
  refine isProperTiling_iff.mpr ⟨htil, ?_⟩
  let i₀ : {i : Fin n // 2 ≤ i.val} := ⟨⟨2, by omega⟩, le_rfl⟩
  have hsub : ({sharpnessRestTile n, sharpnessHomothety i₀ '' sharpnessCone n} :
      Set (Set (EuclideanSpace ℝ (Fin n)))) ⊆ sharpnessTiling n := fun P hP ↦ by
    rcases hP with rfl | hP
    · exact mem_sharpnessTiling_iff.mpr (Or.inl rfl)
    · exact mem_singleton_iff.mp hP ▸ mem_sharpnessTiling_iff.mpr (Or.inr ⟨i₀, rfl⟩)
  have hle := ncard_le_ncard hsub hfin
  rwa [ncard_pair (sharpnessRestTile_ne_homothety_image hn i₀)] at hle

private lemma card_subtype_ge_two (n : ℕ) :
    Fintype.card {i : Fin n // 2 ≤ i.val} = n - 2 := by
  by_cases hn : 2 ≤ n
  · have hcompl := Fintype.card_subtype_compl (fun i : Fin n ↦ 2 ≤ i.val)
    rw [Fintype.card_fin] at hcompl
    have hlt2 : Fintype.card {i : Fin n // ¬ 2 ≤ i.val} = 2 := by
      rw [Fintype.card_subtype, show Finset.univ.filter (fun i : Fin n ↦ ¬ 2 ≤ i.val) =
          Finset.univ.filter (fun i : Fin n ↦ i.val < 2) by ext i; simp,
        filter_lt_two_eq_pair hn, Finset.card_pair (by simp [Fin.ext_iff])]
    omega
  · have : IsEmpty {i : Fin n // 2 ≤ i.val} := ⟨fun i ↦ hn (i.2.trans (Nat.le_of_lt i.1.isLt))⟩
    rw [Fintype.card_eq_zero]; omega

/-- For `3 ≤ n`, `sharpnessTiling n` consists of `n - 1` tiles (`1` residual tile and `n - 2`
homothetic copies of `sharpnessCone n`). -/
theorem ncard_sharpnessTiling {n : ℕ} (hn : 3 ≤ n) :
    (sharpnessTiling n).ncard = n - 1 := by
  rw [sharpnessTiling_def]
  have hdisj : Disjoint ({sharpnessRestTile n} : Set (Set (EuclideanSpace ℝ (Fin n))))
      (Set.range (fun i : {i : Fin n // 2 ≤ i.val} ↦ sharpnessHomothety i '' sharpnessCone n)) :=
    disjoint_singleton_left.mpr fun ⟨i, hi⟩ ↦ sharpnessRestTile_ne_homothety_image hn i hi.symm
  rw [ncard_union_eq hdisj (finite_singleton _) (finite_range _), ncard_singleton,
    ncard_range_of_injective (injective_sharpnessHomothety_image hn), Nat.card_eq_fintype_card,
    card_subtype_ge_two]
  omega

/-! ### 5. Tip simplex and optimality of the dimension bound -/

/-- The tip simplex of `sharpnessHomothety` in `EuclideanSpace ℝ (Fin n)` is the convex hull of the
standard basis vectors `e_i` for `2 ≤ i`. -/
theorem tipSimplex_sharpnessHomothety_eq (n : ℕ) :
    tipSimplex (sharpnessHomothety (n := n)) =
      convexHull ℝ (⋃ (i : Fin n) (_ : 2 ≤ i.val), {EuclideanSpace.single i (1 : ℝ)}) := by
  rw [tipSimplex_def]; congr 1; ext x
  simp only [mem_range, Subtype.exists, simFixedPoint_sharpnessHomothety, mem_iUnion,
    mem_singleton_iff, eq_comm]

/-- The fixed points of `sharpnessHomothety` are affinely independent in
`EuclideanSpace ℝ (Fin n)`. -/
theorem affineIndependent_sharpnessFixedPoints (n : ℕ) :
    AffineIndependent ℝ (fun i : {i : Fin n // 2 ≤ i.val} ↦
      simFixedPoint (sharpnessHomothety i)) := by
  have hfn : (fun i : {i : Fin n // 2 ≤ i.val} ↦ simFixedPoint (sharpnessHomothety i)) =
      fun i : {i : Fin n // 2 ≤ i.val} ↦ EuclideanSpace.single i.1 (1 : ℝ) := by ext i; simp
  rw [hfn]
  exact ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).linearIndependent.comp
    Subtype.val Subtype.val_injective).affineIndependent

/-- For `3 ≤ n`, the tip simplex of `sharpnessHomothety` has affine dimension `n - 3`. -/
theorem affineDim_tipSimplex_sharpnessHomothety {n : ℕ} (hn : 3 ≤ n) :
    affineDim (tipSimplex (sharpnessHomothety (n := n))) = n - 3 := by
  rw [affineDim_eq_finrank_direction_affineSpan, tipSimplex_def, affineSpan_convexHull,
    direction_affineSpan]
  have : Nonempty {i : Fin n // 2 ≤ i.val} := ⟨⟨⟨2, by omega⟩, le_rfl⟩⟩
  have hfin :=
    AffineIndependent.finrank_vectorSpan_add_one (affineIndependent_sharpnessFixedPoints n)
  rw [card_subtype_ge_two] at hfin; omega

/-- **Optimality of the tip-simplex dimension bound**: for every `n ≥ 3`, there exists a
non-polytopal full-dimensional convex body `K` in `EuclideanSpace ℝ (Fin n)` admitting a proper
tiling `T` with `n - 2` distinct homothetic copies of `K` whose tip simplex has affine dimension
`n - 3`. -/
theorem exists_nonPolytope_isProperTiling_tipSimplex_dim_sub_three {n : ℕ} (hn : 3 ≤ n) :
    ∃ (K : Set (EuclideanSpace ℝ (Fin n))) (T : Set (Set (EuclideanSpace ℝ (Fin n))))
      (L : {i : Fin n // 2 ≤ i.val} → Set (EuclideanSpace ℝ (Fin n)))
      (f : {i : Fin n // 2 ≤ i.val} → (EuclideanSpace ℝ (Fin n) ≃ᵈ EuclideanSpace ℝ (Fin n))),
      IsConvexBody K ∧ ¬ IsPolytope K ∧ IsProperTiling K T ∧
      Function.Injective L ∧ (∀ i, L i ∈ T) ∧ (∀ i, f i '' K = L i) ∧
      (∀ i, simOrthogonal (f i) = 1) ∧ AffineIndependent ℝ (fun i ↦ simFixedPoint (f i)) ∧
      affineDim (tipSimplex f) = n - 3 :=
  ⟨sharpnessCone n, sharpnessTiling n, fun i ↦ sharpnessHomothety i '' sharpnessCone n,
    sharpnessHomothety, isConvexBody_sharpnessCone hn, not_isPolytope_sharpnessCone hn,
    isProperTiling_sharpnessTiling hn, injective_sharpnessHomothety_image hn,
    fun i ↦ mem_sharpnessTiling_iff.mpr (Or.inr ⟨i, rfl⟩), fun _ ↦ rfl,
    simOrthogonal_sharpnessHomothety, affineIndependent_sharpnessFixedPoints n,
    affineDim_tipSimplex_sharpnessHomothety hn⟩

/-- **Insufficiency of pure similar-tile counts in dimensions `≥ 4`**: for every `n ≥ 4` and every
`m : ℕ`, there exists a non-polytopal full-dimensional convex body `K` in
`EuclideanSpace ℝ (Fin n)` and a proper tiling `T'` of `K` containing at least `m` distinct tiles
similar to `K` (and in fact homothetic to `K` with tip simplex of affine dimension `≤ n - 3`). -/
theorem exists_nonPolytope_isProperTiling_ncard_similar_ge {n : ℕ} (hn : 4 ≤ n) (m : ℕ) :
    ∃ (K : Set (EuclideanSpace ℝ (Fin n))) (T' : Set (Set (EuclideanSpace ℝ (Fin n)))),
      IsConvexBody K ∧ ¬ IsPolytope K ∧ IsProperTiling K T' ∧
      m ≤ {P ∈ T' | IsSimilarSet K P}.ncard := by
  have hn3 : 3 ≤ n := by omega
  let i₀ : {i : Fin n // 2 ≤ i.val} := ⟨⟨2, by omega⟩, le_rfl⟩
  let i₁ : {i : Fin n // 2 ≤ i.val} := ⟨⟨3, by omega⟩, by norm_num⟩
  have hL01 : sharpnessHomothety i₀ '' sharpnessCone n ≠ sharpnessHomothety i₁ '' sharpnessCone n :=
    fun h ↦ (by simp [i₀, i₁, Fin.ext_iff] : i₀ ≠ i₁) (injective_sharpnessHomothety_image hn3 h)
  obtain ⟨T', hT', hcard⟩ := exists_isProperTiling_ncard_similar_ge
    (isProperTiling_sharpnessTiling hn3) (mem_sharpnessTiling_iff.mpr (Or.inr ⟨i₀, rfl⟩))
    (mem_sharpnessTiling_iff.mpr (Or.inr ⟨i₁, rfl⟩)) hL01
    (isSimilarSet_iff.mpr ⟨sharpnessHomothety i₀, rfl⟩)
    (isSimilarSet_iff.mpr ⟨sharpnessHomothety i₁, rfl⟩) m
  exact ⟨sharpnessCone n, T', isConvexBody_sharpnessCone hn3, not_isPolytope_sharpnessCone hn3,
    hT', hcard⟩
end SharpnessExample
end Papers.arxiv_1011_4651
