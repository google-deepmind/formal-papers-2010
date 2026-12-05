module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Multidimensional
   Kruskal-Katona theorem", arXiv:1009.2375 (v2), https://arxiv.org/abs/1009.2375. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2375.ClaimFinalTwoDim
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Multidimensional Claim 5 (`\label{claim_final}`) via Slice Symmetrization

This module completes the proof of Claim 5 (`\label{claim_final}`, lines 209–231 of
`kkmultidim.tex`) in Boris Bukh's *Multidimensional Kruskal–Katona theorem* (`arXiv:1009.2375v2`)
for all dimensions `1 ≤ d`, deducing the general case from
`Papers.«arxiv-1009.2375».ClaimFinalTwoDim`.

## Main declarations

- `planeSection`, `planeSection_def`, `mem_planeSection`, `isClosed_planeSection`,
  `isOrthantMonotone_planeSection`: two-dimensional coordinate-plane sections parallel to `(i, j)`.
- `sliceSymm`, `sliceSymm_def`, `mem_sliceSymm`, `isOrthantMonotone_sliceSymm`: coordinate-plane
  slice symmetrization replacing each nonempty two-dimensional section by the origin-anchored
  square `[0, √(area)]^2` of equal area.
- `claim_final_ineq`, `claim_final_real_ineq`: multidimensional volume lower bound
  `(f ((volume.real M) ^ (1 / (d : ℝ)))) ^ d ≤ volume ((fun x i ↦ f (x i)) '' M)`.
- `claim_final_eq_ae`, `claim_final_eq`: almost-everywhere cube characterization in the equality
  case, and exact cube equality `M = orthantCube ((volume.real M) ^ (1 / (d : ℝ))) d` under
  nonemptiness and positive-orthant regularity `closure (M ∩ posOrthant d) = M`.

## Source correspondence & formalization notes

From `kkmultidim.tex` (`arXiv:1009.2375v2`, lines 209–231): Claim 5
and coordinate-plane section replacement. Because closed finite-volume orthant-monotone sets may
carry Lebesgue-null boundary spikes on `{x_k = 0}` without altering `volume M` or `volume (f '' M)`,
equality holds a.e. (`claim_final_eq_ae`) and exactly under positive-orthant regularity
(`claim_final_eq`), as witnessed in `Papers.«arxiv-1009.2375».Errata`.
-/

public section

namespace Papers.arxiv_1009_2375

open Filter MeasureTheory Set Topology
open scoped Topology ENNReal

/-! ### 1. Two-Dimensional Coordinate-Plane Sections and Slice Symmetrization -/

section PlaneSection

private def planeLift {d : ℕ} (i j : Fin d)
    (z : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ) (p : Fin 2 → ℝ) : Fin d → ℝ :=
  fun k ↦ if hki : k = i then p 0 else if hkj : k = j then p 1 else z ⟨k, hki, hkj⟩

private lemma planeLift_continuous {d : ℕ} (i j : Fin d) :
    Continuous (fun q : (Fin 2 → ℝ) × ({k : Fin d // k ≠ i ∧ k ≠ j} → ℝ) ↦
      planeLift i j q.2 q.1) := by
  refine continuous_pi fun k ↦ ?_
  dsimp only [planeLift]; split_ifs with hki hkj
  · exact (continuous_apply 0).comp continuous_fst
  · exact (continuous_apply 1).comp continuous_fst
  · exact (continuous_apply (⟨k, hki, hkj⟩ : {m : Fin d // m ≠ i ∧ m ≠ j})).comp continuous_snd

private lemma planeLift_left {d : ℕ} {i j : Fin d} (z : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ)
    (p : Fin 2 → ℝ) : planeLift i j z p i = p 0 := by simp [planeLift]

private lemma planeLift_right {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (z : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ) (p : Fin 2 → ℝ) : planeLift i j z p j = p 1 := by
  simp [planeLift, hij.symm]

private lemma planeLift_other {d : ℕ} {i j : Fin d} (z : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ)
    (p : Fin 2 → ℝ) (k : {k : Fin d // k ≠ i ∧ k ≠ j}) : planeLift i j z p k.1 = z k := by
  simp [planeLift, k.2.1, k.2.2]

/-- The two-dimensional section of `M : Set (Fin d → ℝ)` parallel to the `(i, j)` coordinate plane
over `z : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ`, placing `p 0` in coordinate `i`, `p 1` in coordinate
`j` (when `i ≠ j`), and `z ⟨k, _⟩` in every remaining coordinate `k`. -/
def planeSection {d : ℕ} (M : Set (Fin d → ℝ)) (i j : Fin d)
    (z : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ) : Set (Fin 2 → ℝ) :=
  {p : Fin 2 → ℝ |
    (fun k : Fin d ↦
      if hki : k = i then p 0 else if hkj : k = j then p 1 else z ⟨k, hki, hkj⟩) ∈ M}

/-- Definitional expansion of `planeSection`. -/
theorem planeSection_def {d : ℕ} (M : Set (Fin d → ℝ)) (i j : Fin d)
    (z : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ) :
    planeSection M i j z =
      {p : Fin 2 → ℝ |
        (fun k : Fin d ↦
          if hki : k = i then p 0 else if hkj : k = j then p 1 else z ⟨k, hki, hkj⟩) ∈ M} := by
  rfl

@[simp, grind =]
theorem mem_planeSection {d : ℕ} {M : Set (Fin d → ℝ)} {i j : Fin d}
    {z : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ} {p : Fin 2 → ℝ} :
    p ∈ planeSection M i j z ↔
      (fun k : Fin d ↦
        if hki : k = i then p 0 else if hkj : k = j then p 1 else z ⟨k, hki, hkj⟩) ∈ M :=
  Iff.rfl

private lemma mem_planeSection_lift {d : ℕ} {M : Set (Fin d → ℝ)} {i j : Fin d}
    {z : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ} {p : Fin 2 → ℝ} :
    p ∈ planeSection M i j z ↔ planeLift i j z p ∈ M := Iff.rfl

/-- Every coordinate-plane section of a closed set `M : Set (Fin d → ℝ)` is closed. -/
theorem isClosed_planeSection {d : ℕ} {M : Set (Fin d → ℝ)} (hM : IsClosed M) (i j : Fin d)
    (z : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ) : IsClosed (planeSection M i j z) :=
  hM.preimage ((planeLift_continuous i j).comp (Continuous.prodMk_left z))

/-- Every coordinate-plane section of an orthant-monotone set `M` with `i ≠ j` is
orthant-monotone. -/
theorem isOrthantMonotone_planeSection {d : ℕ} {M : Set (Fin d → ℝ)} (hM : IsOrthantMonotone M)
    {i j : Fin d} (hij : i ≠ j) (z : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ) :
    IsOrthantMonotone (planeSection M i j z) := by
  rw [isOrthantMonotone_iff]
  refine ⟨fun p hp a ↦ ?_, fun p q hq hp0 hpq ↦ ?_⟩
  · fin_cases a
    · simpa [planeLift_left] using hM.nonneg (mem_planeSection_lift.mp hp) i
    · simpa [planeLift_right hij] using hM.nonneg (mem_planeSection_lift.mp hp) j
  · rw [mem_planeSection_lift] at hq ⊢
    refine hM.down hq (fun k ↦ ?_) (fun k ↦ ?_)
    · dsimp only [planeLift]; split_ifs with hki hkj
      · exact hp0 0
      · exact hp0 1
      · simpa [planeLift, hki, hkj] using hM.nonneg hq k
    · dsimp only [planeLift]; split_ifs <;> [exact hpq 0; exact hpq 1; exact le_rfl]

/-- Coordinate-plane slice symmetrization of `M : Set (Fin d → ℝ)` in coordinates `(i, j)`,
replacing each nonempty two-dimensional section `planeSection M i j z` by the origin-anchored
square `[0, √(area(planeSection M i j z))]^2` in coordinates `(i, j)`. -/
noncomputable def sliceSymm {d : ℕ} (M : Set (Fin d → ℝ)) (i j : Fin d) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ |
    (∀ k : Fin d, 0 ≤ x k) ∧
      (planeSection M i j (fun k ↦ x k.1)).Nonempty ∧
      x i ≤ Real.sqrt (volume.real (planeSection M i j (fun k ↦ x k.1))) ∧
      x j ≤ Real.sqrt (volume.real (planeSection M i j (fun k ↦ x k.1)))}

/-- Definitional expansion of `sliceSymm`. -/
theorem sliceSymm_def {d : ℕ} (M : Set (Fin d → ℝ)) (i j : Fin d) :
    sliceSymm M i j =
      {x : Fin d → ℝ |
        (∀ k : Fin d, 0 ≤ x k) ∧
          (planeSection M i j (fun k ↦ x k.1)).Nonempty ∧
          x i ≤ Real.sqrt (volume.real (planeSection M i j (fun k ↦ x k.1))) ∧
          x j ≤ Real.sqrt (volume.real (planeSection M i j (fun k ↦ x k.1)))} := by
  rfl

@[simp, grind =]
theorem mem_sliceSymm {d : ℕ} {M : Set (Fin d → ℝ)} {i j : Fin d} {x : Fin d → ℝ} :
    x ∈ sliceSymm M i j ↔
      (∀ k : Fin d, 0 ≤ x k) ∧
        (planeSection M i j (fun k ↦ x k.1)).Nonempty ∧
        x i ≤ Real.sqrt (volume.real (planeSection M i j (fun k ↦ x k.1))) ∧
        x j ≤ Real.sqrt (volume.real (planeSection M i j (fun k ↦ x k.1))) :=
  Iff.rfl

/-- If every two-dimensional section of an orthant-monotone set `M` parallel to `(i, j)` has finite
area (for example when `M` is bounded), then `sliceSymm M i j` is orthant-monotone. -/
theorem isOrthantMonotone_sliceSymm {d : ℕ} {M : Set (Fin d → ℝ)} (hM : IsOrthantMonotone M)
    {i j : Fin d} (hfin : ∀ z, volume (planeSection M i j z) ≠ ⊤) :
    IsOrthantMonotone (sliceSymm M i j) := by
  rw [isOrthantMonotone_iff]
  refine ⟨fun x hx k ↦ hx.1 k, fun x y hy hx0 hxy ↦ ?_⟩
  have hsub : planeSection M i j (fun k ↦ y k.1) ⊆ planeSection M i j (fun k ↦ x k.1) :=
    fun p hp ↦ by
      rw [mem_planeSection_lift] at hp ⊢
      refine hM.down hp (fun k ↦ ?_) (fun k ↦ ?_)
      · dsimp only [planeLift]; split_ifs with hki hkj
        · simpa [planeLift, hki] using hM.nonneg hp i
        · subst hkj; simpa [planeLift, hki] using hM.nonneg hp k
        · exact hx0 k
      · dsimp only [planeLift]; split_ifs <;> [exact le_rfl; exact le_rfl; exact hxy _]
  have hle := Real.sqrt_le_sqrt (measureReal_mono hsub (hfin _))
  exact ⟨hx0, hy.2.1.mono hsub, (hxy i).trans (hy.2.2.1.trans hle),
    (hxy j).trans (hy.2.2.2.trans hle)⟩

end PlaneSection

/-! ### 2. Fubini Decomposition, Compact Slice Symmetrization, and Exhaustion Helpers -/

section FubiniAndSymm

private def pairSubEquiv {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    Fin 2 ≃ {k : Fin d // k = i ∨ k = j} where
  toFun a := if a = 0 then ⟨i, Or.inl rfl⟩ else ⟨j, Or.inr rfl⟩
  invFun k := if k.1 = i then 0 else 1
  left_inv a := by fin_cases a <;> simp [hij.symm]
  right_inv := by rintro ⟨k, rfl | rfl⟩ <;> simp [hij.symm]

private def complSubEquiv {d : ℕ} (i j : Fin d) :
    {k : Fin d // k ≠ i ∧ k ≠ j} ≃ {k : Fin d // ¬ (k = i ∨ k = j)} where
  toFun k := ⟨k.1, not_or.mpr k.2⟩
  invFun k := ⟨k.1, not_or.mp k.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def planeEquiv {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    (Fin d → ℝ) ≃ᵐ (Fin 2 → ℝ) × ({k : Fin d // k ≠ i ∧ k ≠ j} → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) (fun k ↦ k = i ∨ k = j)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : {k : Fin d // k = i ∨ k = j} ↦ ℝ)
        (pairSubEquiv hij)).symm
      (MeasurableEquiv.piCongrLeft (fun _ : {k : Fin d // ¬ (k = i ∨ k = j)} ↦ ℝ)
        (complSubEquiv i j)).symm)

private lemma preimage_planeEquiv_symm_section {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (S : Set (Fin d → ℝ)) (z : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ) :
    (fun p : Fin 2 → ℝ ↦ (p, z)) ⁻¹' ((planeEquiv hij).symm ⁻¹' S) = planeSection S i j z := by
  have hsymm : ∀ p : Fin 2 → ℝ, (planeEquiv hij).symm (p, z) = planeLift i j z p := fun p ↦ by
    rw [MeasurableEquiv.symm_apply_eq]; symm; ext a
    · change planeLift i j z p ((pairSubEquiv hij a).1) = p a
      fin_cases a <;> simp [pairSubEquiv, planeLift, hij.symm]
    · change planeLift i j z p ((complSubEquiv i j a).1) = z a
      simp [complSubEquiv, planeLift, a.2.1, a.2.2]
  ext p; rw [mem_planeSection_lift]; simp [hsymm]

private lemma measurePreserving_planeEquiv {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    MeasurePreserving (planeEquiv hij) volume volume := by
  rw [MeasureTheory.Measure.volume_eq_prod]
  exact ((MeasureTheory.volume_measurePreserving_piCongrLeft _ (pairSubEquiv hij)).symm.prod
    (MeasureTheory.volume_measurePreserving_piCongrLeft _ (complSubEquiv i j)).symm).comp
    (MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d ↦ ℝ) _)

private lemma volume_eq_lintegral_planeSection {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {S : Set (Fin d → ℝ)} (hS : MeasurableSet S) :
    volume S = ∫⁻ z, volume (planeSection S i j z) := by
  rw [← (measurePreserving_planeEquiv hij).symm.measure_preimage hS.nullMeasurableSet,
    MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_apply_symm ((planeEquiv hij).symm.measurable hS)]
  simp_rw [preimage_planeEquiv_symm_section hij S]

private lemma measurable_volume_planeSection {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {S : Set (Fin d → ℝ)} (hS : MeasurableSet S) :
    Measurable (fun z ↦ volume (planeSection S i j z)) := by
  simpa only [preimage_planeEquiv_symm_section hij S] using
    measurable_measure_prodMk_right (μ := (volume : Measure (Fin 2 → ℝ)))
      ((planeEquiv hij).symm.measurable hS)

private lemma ae_volume_planeSection_lt_top {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {S : Set (Fin d → ℝ)} (hS : MeasurableSet S) (hvol : volume S ≠ ⊤) :
    ∀ᵐ z ∂volume, volume (planeSection S i j z) < ⊤ :=
  ae_lt_top (measurable_volume_planeSection hij hS)
    (by rwa [← volume_eq_lintegral_planeSection hij hS])

private lemma planeSection_subset_orthantCube {d : ℕ} {K : Set (Fin d → ℝ)} {R : ℝ}
    (hK_sub : K ⊆ orthantCube R d) {i j : Fin d} (hij : i ≠ j)
    (z : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ) : planeSection K i j z ⊆ orthantCube R 2 := fun p hp ↦ by
  have hb := mem_orthantCube.mp (hK_sub (mem_planeSection_lift.mp hp))
  refine mem_orthantCube.mpr fun a ↦ ?_
  fin_cases a
  · simpa [planeLift_left] using hb i
  · simpa [planeLift_right hij] using hb j

private lemma planeSection_ne_top_of_sub {d : ℕ} {K : Set (Fin d → ℝ)} {R : ℝ}
    (hK_sub : K ⊆ orthantCube R d) {i j : Fin d} (hij : i ≠ j)
    (z : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ) : volume (planeSection K i j z) ≠ ⊤ :=
  ((measure_mono (planeSection_subset_orthantCube hK_sub hij z)).trans_lt
    (isCompact_orthantCube R 2).measure_lt_top).ne

private lemma planeSection_sliceSymm_of_nonempty {d : ℕ} {M : Set (Fin d → ℝ)} {i j : Fin d}
    (hij : i ≠ j) {z : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ}
    (hz0 : ∀ k, 0 ≤ z k) (hne : (planeSection M i j z).Nonempty) :
    planeSection (sliceSymm M i j) i j z =
      orthantCube (Real.sqrt (volume.real (planeSection M i j z))) 2 := by
  ext p
  have hproj : (fun k : {k : Fin d // k ≠ i ∧ k ≠ j} ↦ planeLift i j z p k.1) = z :=
    funext fun k ↦ planeLift_other z p k
  rw [mem_planeSection_lift, mem_sliceSymm, hproj, planeLift_left, planeLift_right hij,
    mem_orthantCube, Fin.forall_fin_two]
  refine ⟨fun ⟨hnn, _, h0, h1⟩ ↦ ⟨⟨by simpa [planeLift_left] using hnn i, h0⟩,
      ⟨by simpa [planeLift_right hij] using hnn j, h1⟩⟩,
    fun ⟨⟨h0n, h0⟩, ⟨h1n, h1⟩⟩ ↦ ⟨fun k ↦ ?_, hne, h0, h1⟩⟩
  dsimp only [planeLift]; split_ifs with hki hkj <;> [exact h0n; exact h1n; exact hz0 ⟨k, hki, hkj⟩]

private lemma planeSection_sliceSymm_of_empty {d : ℕ} {M : Set (Fin d → ℝ)} {i j : Fin d}
    {z : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ} (hne : ¬ (planeSection M i j z).Nonempty) :
    planeSection (sliceSymm M i j) i j z = ∅ := by
  ext p
  have hproj : (fun k : {k : Fin d // k ≠ i ∧ k ≠ j} ↦ planeLift i j z p k.1) = z :=
    funext fun k ↦ planeLift_other z p k
  rw [mem_planeSection_lift, mem_sliceSymm, hproj]; simp [hne]

private lemma sliceSymm_subset_orthantCube {d : ℕ} {K : Set (Fin d → ℝ)} {R : ℝ} (hR : 0 ≤ R)
    (hK_mono : IsOrthantMonotone K) (hK_sub : K ⊆ orthantCube R d)
    {i j : Fin d} (hij : i ≠ j) : sliceSymm K i j ⊆ orthantCube R d := fun x hx ↦ by
  rw [mem_sliceSymm] at hx
  have hsqrt_le : Real.sqrt (volume.real (planeSection K i j (fun k ↦ x k.1))) ≤ R :=
    (Real.sqrt_le_sqrt ((volume_real_orthantCube hR 2 ▸
      measureReal_mono (planeSection_subset_orthantCube hK_sub hij _)
        (isCompact_orthantCube R 2).measure_lt_top.ne))).trans_eq (Real.sqrt_sq hR)
  have h0_sub := mem_orthantCube.mp (hK_sub (mem_planeSection_lift.mp
    ((isOrthantMonotone_planeSection hK_mono hij _).zero_mem hx.2.1)))
  refine mem_orthantCube.mpr fun k ↦ ⟨hx.1 k, ?_⟩
  by_cases hki : k = i
  · subst hki; exact hx.2.2.1.trans hsqrt_le
  · by_cases hkj : k = j
    · subst hkj; exact hx.2.2.2.trans hsqrt_le
    · simpa [planeLift_other _ _ ⟨k, hki, hkj⟩] using (h0_sub k).2

private lemma isClosed_sliceSymm_of_sub {d : ℕ} {K : Set (Fin d → ℝ)} {R : ℝ}
    (hK_closed : IsClosed K) (hK_mono : IsOrthantMonotone K) (hK_sub : K ⊆ orthantCube R d)
    {i j : Fin d} (hij : i ≠ j) : IsClosed (sliceSymm K i j) := by
  refine IsSeqClosed.isClosed fun u x hu hx_lim ↦ ?_
  rw [mem_sliceSymm]
  have hx_nn : ∀ k : Fin d, 0 ≤ x k := fun k ↦
    ge_of_tendsto ((continuous_apply k).continuousAt.tendsto.comp hx_lim)
      (Eventually.of_forall fun n ↦ (hu n).1 k)
  let z : ℕ → {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ := fun n k ↦ u n k.1
  let z₀ : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ := fun k ↦ x k.1
  have hz_lim : Tendsto z atTop (𝓝 z₀) :=
    tendsto_pi_nhds.mpr fun k ↦ (continuous_apply k.1).continuousAt.tendsto.comp hx_lim
  have hne : (planeSection K i j z₀).Nonempty := ⟨0, mem_planeSection_lift.mpr
    (hK_closed.mem_of_tendsto
      ((planeLift_continuous i j).continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hz_lim))
      (Eventually.of_forall fun n ↦ mem_planeSection_lift.mp
        ((isOrthantMonotone_planeSection hK_mono hij (z n)).zero_mem (hu n).2.1)))⟩
  let S : ℕ → Set (Fin 2 → ℝ) := fun n ↦ planeSection K i j (z n)
  have hlimsup_vol : limsup (fun n ↦ volume (S n)) atTop ≤ volume (planeSection K i j z₀) := by
    have hg_int : ∫⁻ p : Fin 2 → ℝ, (orthantCube R 2).indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) p ≠ ⊤ := by
      rw [lintegral_indicator_one (isClosed_orthantCube R 2).measurableSet]
      exact (isCompact_orthantCube R 2).measure_lt_top.ne
    have hl := limsup_lintegral_le (f := fun n ↦ (S n).indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞))
      ((orthantCube R 2).indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞))
      (fun n ↦ measurable_const.indicator (isClosed_planeSection hK_closed i j (z n)).measurableSet)
      (fun n ↦ Eventually.of_forall fun p ↦ Set.indicator_le_indicator_of_subset
        (planeSection_subset_orthantCube hK_sub hij (z n)) (fun _ ↦ zero_le) p) hg_int
    have hS_int : ∀ n, (∫⁻ p, (S n).indicator (1 : (Fin 2 → ℝ) → ℝ≥0∞) p) = volume (S n) :=
      fun n ↦ lintegral_indicator_one (isClosed_planeSection hK_closed i j (z n)).measurableSet
    simp_rw [hS_int] at hl
    refine hl.trans ((lintegral_mono fun p ↦ ?_).trans_eq
      (lintegral_indicator_one (isClosed_planeSection hK_closed i j z₀).measurableSet))
    by_cases hp : p ∈ planeSection K i j z₀
    · simp only [Set.indicator_of_mem hp, Pi.one_apply]
      refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
      by_cases hpn : p ∈ S n <;> simp [hpn]
    · simp only [Set.indicator_of_notMem hp, nonpos_iff_eq_zero]
      have hev : ∀ᶠ n : ℕ in atTop, p ∉ S n := by
        by_contra hfreq; rw [not_eventually] at hfreq
        exact hp (mem_planeSection_lift.mpr (hK_closed.mem_of_frequently_of_tendsto
          (hfreq.mono fun n hn ↦ mem_planeSection_lift.mp (not_not.mp hn))
          ((planeLift_continuous i j).continuousAt.tendsto.comp
            (tendsto_const_nhds.prodMk_nhds hz_lim))))
      rw [limsup_congr (hev.mono fun n hn ↦ Set.indicator_of_notMem hn _), limsup_const]
  have hbound : ∀ k : Fin d, (∀ n, u n k ≤ Real.sqrt (volume.real (S n))) →
      x k ≤ Real.sqrt (volume.real (planeSection K i j z₀)) := fun k huk ↦ by
    have hpt : ∀ n, ENNReal.ofReal ((u n k) ^ 2) ≤ volume (S n) := fun n ↦ by
      rw [← ENNReal.ofReal_toReal (planeSection_ne_top_of_sub hK_sub hij (z n)), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal (by
        simpa [sq, Real.mul_self_sqrt MeasureTheory.measureReal_nonneg] using
          mul_self_le_mul_self ((hu n).1 k) (huk n))
    have hten : Tendsto (fun n ↦ ENNReal.ofReal ((u n k) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal ((x k) ^ 2))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((continuous_apply k).continuousAt.tendsto.comp hx_lim).pow 2)
    have hle_z0 : ENNReal.ofReal ((x k) ^ 2) ≤ volume (planeSection K i j z₀) :=
      (hten.limsup_eq.symm.trans_le (limsup_le_limsup (Eventually.of_forall hpt))).trans hlimsup_vol
    refine Real.le_sqrt_of_sq_le ?_
    rw [measureReal_def, ← ENNReal.toReal_ofReal (sq_nonneg (x k))]
    exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
      (planeSection_ne_top_of_sub hK_sub hij z₀)).mpr hle_z0
  exact ⟨hx_nn, hne, hbound i fun n ↦ (hu n).2.2.1, hbound j fun n ↦ (hu n).2.2.2⟩

private lemma volume_sliceSymm_eq_of_sub {d : ℕ} {K : Set (Fin d → ℝ)} {R : ℝ}
    (hK_closed : IsClosed K) (hK_mono : IsOrthantMonotone K) (hK_sub : K ⊆ orthantCube R d)
    {i j : Fin d} (hij : i ≠ j) : volume (sliceSymm K i j) = volume K := by
  rw [volume_eq_lintegral_planeSection hij
      (isClosed_sliceSymm_of_sub hK_closed hK_mono hK_sub hij).measurableSet,
    volume_eq_lintegral_planeSection hij hK_closed.measurableSet]
  congr 1 with z
  by_cases hz0 : ∀ k, 0 ≤ z k
  · by_cases hne : (planeSection K i j z).Nonempty
    · rw [planeSection_sliceSymm_of_nonempty hij hz0 hne, volume_orthantCube (Real.sqrt_nonneg _) 2,
        Real.sq_sqrt MeasureTheory.measureReal_nonneg, measureReal_def,
        ENNReal.ofReal_toReal (planeSection_ne_top_of_sub hK_sub hij z)]
    · rw [planeSection_sliceSymm_of_empty hne, Set.not_nonempty_iff_eq_empty.mp hne]
  · push Not at hz0; obtain ⟨k, hk⟩ := hz0
    have hemp : planeSection K i j z = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      hk.not_ge (by simpa [planeLift_other] using hK_mono.nonneg (mem_planeSection_lift.mp hp) k.1)
    rw [planeSection_sliceSymm_of_empty (by simp [hemp]), hemp]

private lemma iUnion_inter_orthantCube {d : ℕ} {M : Set (Fin d → ℝ)}
    (hM_nn : ∀ x ∈ M, ∀ k, 0 ≤ x k) : (⋃ n : ℕ, M ∩ orthantCube (n : ℝ) d) = M := by
  ext x; simp only [mem_iUnion, mem_inter_iff, mem_orthantCube]
  refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (∑ k : Fin d, |x k|)
  exact ⟨n, hx, fun k ↦ ⟨hM_nn x hx k, (le_abs_self _).trans
    ((Finset.single_le_sum (fun m _ ↦ abs_nonneg (x m)) (Finset.mem_univ k)).trans hn)⟩⟩

private lemma monotone_inter_orthantCube {d : ℕ} (M : Set (Fin d → ℝ)) :
    Monotone (fun n : ℕ ↦ M ∩ orthantCube (n : ℝ) d) := fun _ _ hmn _ hx ↦
  ⟨hx.1, mem_orthantCube.mpr fun k ↦
    ⟨(mem_orthantCube.mp hx.2 k).1, (mem_orthantCube.mp hx.2 k).2.trans (Nat.cast_le.mpr hmn)⟩⟩

private lemma tendsto_volume_real_inter_orthantCube {d : ℕ} {M : Set (Fin d → ℝ)}
    (hM_vol : volume M ≠ ⊤) (hM_nn : ∀ x ∈ M, ∀ k, 0 ≤ x k) :
    Tendsto (fun n : ℕ ↦ volume.real (M ∩ orthantCube (n : ℝ) d)) atTop (𝓝 (volume.real M)) := by
  have ht := tendsto_measure_iUnion_atTop (μ := (volume : Measure (Fin d → ℝ)))
    (monotone_inter_orthantCube M)
  rw [iUnion_inter_orthantCube hM_nn] at ht
  exact (ENNReal.tendsto_toReal hM_vol).comp ht

private lemma tendsto_ofReal_f_rpow {d : ℕ} {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0))
    {u : ℕ → ℝ} {L : ℝ} (hu : ∀ n, 0 ≤ u n) (hL : 0 ≤ L) (hten : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((f ((u n) ^ (1 / (d : ℝ)))) ^ d)) atTop
      (𝓝 (ENNReal.ofReal ((f (L ^ (1 / (d : ℝ)))) ^ d))) := by
  have hrpow :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / (d : ℝ))).continuousAt.tendsto.comp hten
  have hf_t := (hf_cont _ (mem_Ici.mpr (Real.rpow_nonneg hL _))).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrpow
      (Eventually.of_forall fun n ↦ mem_Ici.mpr (Real.rpow_nonneg (hu n) _)))
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hf_t.pow d)

private def posExt (f : ℝ → ℝ) (x : ℝ) : ℝ := f (max 0 x)

private lemma continuous_posExt {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0)) :
    Continuous (posExt f) :=
  hf_cont.comp_continuous (continuous_const.max continuous_id) fun t ↦ mem_Ici.mpr (le_max_left 0 t)

private lemma image_posExt_eq {d : ℕ} {M : Set (Fin d → ℝ)} (hM_nn : ∀ x ∈ M, ∀ k, 0 ≤ x k)
    (f : ℝ → ℝ) :
    (fun x : Fin d → ℝ ↦ fun k ↦ f (x k)) '' M =
      (fun x : Fin d → ℝ ↦ fun k ↦ posExt f (x k)) '' M := by
  ext y; constructor <;> · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, funext fun k ↦ by
    simp [posExt, max_eq_right (hM_nn x hx k)]⟩

private lemma measurableSet_coordImage_of_isClosed {d : ℕ} {M : Set (Fin d → ℝ)}
    (hM_closed : IsClosed M) (hM_nn : ∀ x ∈ M, ∀ k, 0 ≤ x k)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0)) :
    MeasurableSet ((fun x : Fin d → ℝ ↦ fun k ↦ f (x k)) '' M) := by
  have hg : Continuous (fun x : Fin d → ℝ ↦ fun k ↦ posExt f (x k)) :=
    continuous_pi fun k ↦ (continuous_posExt hf_cont).comp (continuous_apply k)
  rw [image_posExt_eq hM_nn, ← iUnion_inter_orthantCube hM_nn, Set.image_iUnion]
  exact MeasurableSet.iUnion fun n ↦ (((isCompact_orthantCube (n : ℝ) d).of_isClosed_subset
    (hM_closed.inter (isClosed_orthantCube (n : ℝ) d)) inter_subset_right).image
      hg).isClosed.measurableSet

private lemma volume_coordImage_ne_top_of_sub {d : ℕ} {K : Set (Fin d → ℝ)} {R : ℝ} (hR : 0 ≤ R)
    (hK_sub : K ⊆ orthantCube R d) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_mono : StrictMonoOn f (Set.Ici 0)) :
    volume ((fun x : Fin d → ℝ ↦ fun k ↦ f (x k)) '' K) ≠ ⊤ := by
  have hsub : (fun x : Fin d → ℝ ↦ fun k ↦ f (x k)) '' K ⊆ orthantCube (f R) d := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_orthantCube.mpr fun k ↦
      ⟨hf0 ▸ hf_mono.monotoneOn (mem_Ici.mpr le_rfl)
          (mem_Ici.mpr (mem_orthantCube.mp (hK_sub hx) k).1) (mem_orthantCube.mp (hK_sub hx) k).1,
        hf_mono.monotoneOn (mem_Ici.mpr (mem_orthantCube.mp (hK_sub hx) k).1)
          (mem_Ici.mpr hR) (mem_orthantCube.mp (hK_sub hx) k).2⟩
  exact ((measure_mono hsub).trans_lt (isCompact_orthantCube (f R) d).measure_lt_top).ne

private lemma planeSection_coordImage_eq {d : ℕ} (S : Set (Fin d → ℝ))
    (hS_nn : ∀ x ∈ S, ∀ k, 0 ≤ x k) {f : ℝ → ℝ} (hf_mono : StrictMonoOn f (Set.Ici 0))
    {i j : Fin d} (hij : i ≠ j) {z : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ} (hz : ∀ k, 0 ≤ z k) :
    planeSection ((fun x : Fin d → ℝ ↦ fun k ↦ f (x k)) '' S) i j (fun k ↦ f (z k)) =
      (fun p : Fin 2 → ℝ ↦ fun a ↦ f (p a)) '' planeSection S i j z := by
  ext q; rw [mem_planeSection_lift]; constructor
  · rintro ⟨x, hxS, hfx⟩
    refine ⟨![x i, x j], ?_, ?_⟩
    · rw [mem_planeSection_lift]
      have heq_x : planeLift i j z ![x i, x j] = x := by
        ext k; dsimp only [planeLift]; split_ifs with hki hkj
        · subst hki; simp
        · subst hkj; simp
        · have hk := congrFun hfx k
          simp only [planeLift, hki, hkj, ↓reduceDIte] at hk
          exact hf_mono.injOn (mem_Ici.mpr (hz ⟨k, hki, hkj⟩))
            (mem_Ici.mpr (hS_nn x hxS k)) hk.symm
      rwa [heq_x]
    · ext a; fin_cases a
      · simpa [planeLift_left] using congrFun hfx i
      · simpa [planeLift_right hij] using congrFun hfx j
  · rintro ⟨p, hpS, rfl⟩
    refine ⟨planeLift i j z p, mem_planeSection_lift.mp hpS, ?_⟩
    ext k; dsimp only [planeLift]; split_ifs <;> rfl

private lemma volume_planeSection_coordImage_sliceSymm_le {d : ℕ} {K : Set (Fin d → ℝ)} {R : ℝ}
    (hK_closed : IsClosed K) (hK_mono : IsOrthantMonotone K) (hK_sub : K ⊆ orthantCube R d)
    {i j : Fin d} (hij : i ≠ j)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_elast : ∀ ⦃x y : ℝ⦄, 0 < y → y < x →
      y * (deriv f y / f y) < x * (deriv f x / f x))
    (w : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ) :
    volume (planeSection ((fun x : Fin d → ℝ ↦ fun k ↦ f (x k)) '' sliceSymm K i j) i j w) ≤
      volume (planeSection ((fun x : Fin d → ℝ ↦ fun k ↦ f (x k)) '' K) i j w) := by
  by_cases hw : ∀ k, w k ∈ f '' Set.Ici 0
  · choose z hz_mem hz_eq using hw
    have hhw : w = fun k ↦ f (z k) := funext fun k ↦ (hz_eq k).symm
    rw [hhw, planeSection_coordImage_eq (sliceSymm K i j) (fun _ hx k ↦ hx.1 k) hf_mono hij hz_mem,
      planeSection_coordImage_eq K (fun _ hx k ↦ hK_mono.nonneg hx k) hf_mono hij hz_mem]
    by_cases hne : (planeSection K i j z).Nonempty
    · rw [planeSection_sliceSymm_of_nonempty hij hz_mem hne,
        volume_image_orthantCube hf0 hf_mono hf_cont (Real.sqrt_nonneg _) 2]
      exact claim_final_two_dim_ineq (isClosed_planeSection hK_closed i j z)
        (planeSection_ne_top_of_sub hK_sub hij z)
        (isOrthantMonotone_planeSection hK_mono hij z) hf0 hf_cont hf_c1 hf_mono hf_conc hf_elast
    · rw [planeSection_sliceSymm_of_empty hne, Set.not_nonempty_iff_eq_empty.mp hne]
  · push Not at hw; obtain ⟨k, hk⟩ := hw
    have hemp : ∀ (S : Set (Fin d → ℝ)), (∀ x ∈ S, ∀ m, 0 ≤ x m) →
        planeSection ((fun x : Fin d → ℝ ↦ fun m ↦ f (x m)) '' S) i j w = ∅ := fun S hS ↦
      Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
        rcases mem_planeSection_lift.mp hp with ⟨x, hxS, hfx⟩
        have hwk := congrFun hfx k.1; rw [planeLift_other] at hwk
        exact hk ⟨x k.1, mem_Ici.mpr (hS x hxS k.1), hwk⟩
    rw [hemp (sliceSymm K i j) (fun _ hx m ↦ hx.1 m),
      hemp K (fun _ hx m ↦ hK_mono.nonneg hx m)]

private lemma ae_coordMap_of_ae {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_mono : StrictMonoOn f (Set.Ici 0)) (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    {P : (ι → ℝ) → Prop} (hP : ∀ᵐ w ∂volume, P w) :
    ∀ᵐ z : ι → ℝ ∂volume, (∀ k, 0 < z k) → P (fun k ↦ f (z k)) := by
  obtain ⟨M, hNM, hM_meas, hM0⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hg_cont : Continuous (posExt f) := continuous_posExt hf_cont
  rw [ae_iff]
  have hsub : {z : ι → ℝ | ¬ ((∀ k, 0 < z k) → P (fun k ↦ f (z k)))} ⊆
      ⋃ n : ℕ, (Set.univ.pi fun _ : ι ↦ Set.Ioc (0 : ℝ) ((n : ℝ) + 1)) ∩
        (fun z : ι → ℝ ↦ fun k ↦ posExt f (z k)) ⁻¹' M := fun z hz ↦ by
    simp only [Set.mem_ofPred_eq, not_imp] at hz
    obtain ⟨n, hn⟩ := exists_nat_ge (∑ k : ι, |z k|)
    refine mem_iUnion.mpr ⟨n, fun k _ ↦ ⟨hz.1 k, (le_abs_self _).trans
      ((Finset.single_le_sum (fun m _ ↦ abs_nonneg (z m)) (Finset.mem_univ k)).trans
        (hn.trans (by linarith)))⟩, ?_⟩
    have heq : (fun k : ι ↦ posExt f (z k)) = fun k : ι ↦ f (z k) :=
      funext fun k ↦ by simp [posExt, max_eq_right (hz.1 k).le]
    rw [mem_preimage, heq]; exact hNM hz.2
  refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) ((n : ℝ) + 1))
  have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
  have : IsFiniteMeasure (μ₁.map (posExt f)) := Measure.isFiniteMeasure_map μ₁ (posExt f)
  have hac₁ : μ₁.map (posExt f) ≪ volume := Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ by
    rw [Measure.map_apply hg_cont.measurable hB, Measure.restrict_apply (hg_cont.measurable hB),
      inter_comm]
    have hcov : Set.Ioc (0 : ℝ) ((n : ℝ) + 1) ∩ posExt f ⁻¹' B ⊆
        ⋃ m : ℕ, Set.Ioc (1 / ((m : ℝ) + 1)) ((n : ℝ) + 1) ∩ posExt f ⁻¹' B :=
      fun x ⟨⟨h0, hn⟩, hx⟩ ↦
        let ⟨m, hm⟩ := exists_nat_one_div_lt h0; mem_iUnion.mpr ⟨m, ⟨hm, hn⟩, hx⟩
    refine measure_mono_null hcov (measure_iUnion_null fun m ↦ ?_)
    set a : ℝ := 1 / ((m : ℝ) + 1); set b : ℝ := (n : ℝ) + 1
    have ha_pos : 0 < a := by positivity
    have hab : a ≤ b := by
      have ha1 : a ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlin := lintegral_Ioc_deriv_mul_eq hf_cont hf_c1 hf_mono ha_pos.le hab (φ := B.indicator 1)
    rw [lintegral_indicator_one hB, Measure.restrict_apply hB,
      measure_mono_null inter_subset_left hB0] at hlin
    have hc_pos := deriv_pos_of_strictMono_concave hf_c1 hf_mono hf_conc (ha_pos.trans_le hab)
    have hanti : AntitoneOn (deriv f) (Set.Ioi 0) :=
      (hf_conc.subset Ioi_subset_Ici_self (convex_Ioi 0)).antitoneOn_deriv fun z hz ↦
        (hf_c1.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hz)
    have hle : ENNReal.ofReal (deriv f b) * volume (Set.Ioc a b ∩ posExt f ⁻¹' B) ≤
        ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (deriv f x) * B.indicator 1 (f x) := by
      have h1 : ENNReal.ofReal (deriv f b) * volume (Set.Ioc a b ∩ posExt f ⁻¹' B) =
          ∫⁻ x in Set.Ioc a b,
            (posExt f ⁻¹' B).indicator (fun _ ↦ ENNReal.ofReal (deriv f b)) x := by
        rw [lintegral_indicator (hg_cont.measurable hB), setLIntegral_const,
          Measure.restrict_apply (hg_cont.measurable hB), inter_comm]
      rw [h1]
      refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_
      by_cases hxB : x ∈ posExt f ⁻¹' B
      · have hfxB : f x ∈ B := by simpa [posExt, max_eq_right (ha_pos.trans hx.1).le] using hxB
        simp only [Set.indicator_of_mem hxB, Set.indicator_of_mem hfxB, Pi.one_apply, mul_one]
        exact ENNReal.ofReal_le_ofReal (hanti (ha_pos.trans hx.1) (ha_pos.trans_le hab) hx.2)
      · simp [Set.indicator_of_notMem hxB]
    rw [hlin, nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.resolve_left (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hpi_zero : Measure.pi (fun _ : ι ↦ μ₁.map (posExt f)) M = 0 :=
    (Measure.AbsolutelyContinuous.pi fun _ ↦ hac₁) hM0
  rw [← Measure.pi_map_pi fun _ : ι ↦ hg_cont.measurable.aemeasurable] at hpi_zero
  have hG_cont : Continuous (fun z : ι → ℝ ↦ fun k ↦ posExt f (z k)) :=
    continuous_pi fun k ↦ hg_cont.comp (continuous_apply k)
  rw [Measure.map_apply hG_cont.measurable hM_meas, ← Measure.restrict_pi_pi,
    Measure.restrict_apply (hG_cont.measurable hM_meas), inter_comm] at hpi_zero
  exact hpi_zero

end FubiniAndSymm

/-! ### 3. Coordinate-Lifting from Almost-Everywhere Square Sections -/

section CoordinateLifting

private lemma volume_pi_Ioo_pos {ι : Type*} [Fintype ι] {a b : ι → ℝ} (hab : ∀ k, a k < b k) :
    0 < volume (Set.univ.pi fun k ↦ Set.Ioo (a k) (b k)) :=
  (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measure_pos volume
    ⟨fun k ↦ (a k + b k) / 2, fun k _ ↦ ⟨by linarith [hab k], by linarith [hab k]⟩⟩

private lemma orthantCube_subset_of_isClosed_of_ae {d : ℕ} {M : Set (Fin d → ℝ)} {T : ℝ}
    (hT_pos : 0 < T) (hM_closed : IsClosed M) (hae : M =ᵐ[volume] orthantCube T d) :
    orthantCube T d ⊆ M := by
  have hopen_sub : (Set.univ.pi fun _ : Fin d ↦ Set.Ioo 0 T) ⊆ M := fun x hx ↦ by
    by_contra hx_not
    have hU_open : IsOpen ((Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) T) ∩ Mᶜ) :=
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).inter hM_closed.isOpen_compl
    have hU_sub : (Set.univ.pi fun _ : Fin d ↦ Set.Ioo 0 T) ∩ Mᶜ ⊆ orthantCube T d \ M :=
      fun y ⟨hy, hy_not⟩ ↦
        ⟨mem_orthantCube.mpr fun k ↦ ⟨(hy k (mem_univ k)).1.le, (hy k (mem_univ k)).2.le⟩, hy_not⟩
    exact (hU_open.measure_pos volume ⟨x, hx, hx_not⟩).ne'
      (measure_mono_null hU_sub (ae_eq_set.mp hae).2)
  have hclos := closure_minimal hopen_sub hM_closed
  rw [closure_pi_set] at hclos
  simpa [orthantCube_def, closure_Ioo hT_pos.ne] using hclos

private lemma ae_eq_of_sdiff_null_of_volume_eq {d : ℕ} {A B : Set (Fin d → ℝ)}
    (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B)
    (hB_fin : volume B ≠ ⊤) (hAB_null : volume (A \ B) = 0) (hvol : volume A = volume B) :
    A =ᵐ[volume] B := by
  have h_inter : volume (A ∩ B) = volume B := by
    have hsplit := measure_inter_add_sdiff (μ := volume) A hB_meas
    rwa [hAB_null, add_zero, hvol] at hsplit
  have hBA_fin : volume (B \ A) ≠ ⊤ := ne_top_of_le_ne_top hB_fin (measure_mono Set.sdiff_subset)
  have hBA_null : volume (B \ A) = 0 := by
    have hsplit := measure_inter_add_sdiff (μ := volume) B hA_meas
    rw [inter_comm, h_inter] at hsplit
    have hreal := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add hB_fin hBA_fin] at hreal
    exact (measureReal_eq_zero_iff hBA_fin).mp (by rw [measureReal_def]; linarith)
  exact ae_eq_set.mpr ⟨hAB_null, hBA_null⟩

private lemma max_le_of_ae_eq_square {S : Set (Fin 2 → ℝ)} {g : ℝ}
    (hS_mono : IsOrthantMonotone S) (hg : 0 ≤ g) (hae : S =ᵐ[volume] orthantCube g 2)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hmem : ![u, v] ∈ S) : max u v ≤ g := by
  have hcoord : ∀ a : Fin 2, ![u, v] a ≤ g := fun a ↦ by
    by_contra hgt; push Not at hgt
    let lo : Fin 2 → ℝ := fun b ↦ if b = a then g else 0
    have hpos := volume_pi_Ioo_pos (a := lo) (b := ![u, v]) fun b ↦ by
      dsimp only [lo]; split_ifs with hba
      · subst hba; exact hgt
      · fin_cases b <;> simpa
    have hsub : (Set.univ.pi fun b : Fin 2 ↦ Set.Ioo (lo b) (![u, v] b)) ⊆ S \ orthantCube g 2 :=
      fun p hp ↦ ⟨hS_mono.down hmem
        (fun b ↦ by
          have hb := (hp b (mem_univ b)).1.le; dsimp only [lo] at hb; split_ifs at hb <;> linarith)
        (fun b ↦ (hp b (mem_univ b)).2.le),
        fun hc ↦ (by simpa [lo] using (hp a (mem_univ a)).1 : g < p a).not_ge
          (mem_orthantCube.mp hc a).2⟩
    exact hpos.ne' (measure_mono_null hsub (ae_eq_set.mp hae).1)
  exact max_le (hcoord 0) (hcoord 1)

private lemma mem_diag_of_ae_eq_square {S : Set (Fin 2 → ℝ)} {g c : ℝ}
    (hS_mono : IsOrthantMonotone S) (hae : S =ᵐ[volume] orthantCube g 2)
    (hc0 : 0 ≤ c) (hcg : c < g) : ![c, c] ∈ S := by
  let U : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo c g
  have hU_inter : (U ∩ S).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : U ⊆ orthantCube g 2 \ S := fun p hp ↦
      ⟨mem_orthantCube.mpr fun a ↦ ⟨hc0.trans (hp a (mem_univ a)).1.le, (hp a (mem_univ a)).2.le⟩,
        fun hpS ↦ hemp.subset ⟨hp, hpS⟩⟩
    exact (volume_pi_Ioo_pos fun _ : Fin 2 ↦ hcg).ne' (measure_mono_null hsub (ae_eq_set.mp hae).2)
  obtain ⟨p, hpU, hpS⟩ := hU_inter
  exact hS_mono.down hpS (fun a ↦ by fin_cases a <;> exact hc0) fun a ↦ by
    fin_cases a <;> [exact (hpU 0 (mem_univ 0)).1.le; exact (hpU 1 (mem_univ 1)).1.le]

private lemma update_max_mem_of_ae_square_sections {d : ℕ} {M : Set (Fin d → ℝ)}
    (hM_closed : IsClosed M) (hM_mono : IsOrthantMonotone M)
    {i j : Fin d} (hij : i ≠ j)
    (hae : ∀ᵐ z : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ ∂volume, (∀ k, 0 < z k) →
      planeSection M i j z =ᵐ[volume]
        orthantCube (Real.sqrt (volume.real (planeSection M i j z))) 2)
    {x : Fin d → ℝ} (hxM : x ∈ M) (hx_pos : x ∈ posOrthant d) :
    Function.update (Function.update x i (max (x i) (x j))) j (max (x i) (x j)) ∈ M := by
  set m : ℝ := max (x i) (x j)
  have hm_pos : 0 < m := (mem_posOrthant.mp hx_pos i).trans_le (le_max_left _ _)
  have hex_seq : ∀ n : ℕ, ∃ y ∈ M,
      y i = m - min (m / 2) (1 / ((n : ℝ) + 1)) ∧ y j = m - min (m / 2) (1 / ((n : ℝ) + 1)) ∧
      ∀ k : {k : Fin d // k ≠ i ∧ k ≠ j},
        max 0 (x k.1 - 1 / ((n : ℝ) + 1)) < y k.1 ∧ y k.1 < x k.1 := fun n ↦ by
    let U : Set ({k : Fin d // k ≠ i ∧ k ≠ j} → ℝ) :=
      Set.univ.pi fun k ↦ Set.Ioo (max 0 (x k.1 - 1 / ((n : ℝ) + 1))) (x k.1)
    have hU_pos : 0 < volume U := volume_pi_Ioo_pos fun k ↦
      max_lt (mem_posOrthant.mp hx_pos k.1) (sub_lt_self _ (by positivity))
    have hgood : ∃ z ∈ U, planeSection M i j z =ᵐ[volume]
        orthantCube (Real.sqrt (volume.real (planeSection M i j z))) 2 := by
      by_contra hnone; push Not at hnone
      have hsub : U ⊆ {z | ¬ ((∀ k, 0 < z k) → planeSection M i j z =ᵐ[volume]
          orthantCube (Real.sqrt (volume.real (planeSection M i j z))) 2)} := fun z hz h ↦
        hnone z hz (h fun k ↦ lt_of_le_of_lt (le_max_left _ _) (hz k (mem_univ k)).1)
      exact hU_pos.ne' (measure_mono_null hsub (ae_iff.mp hae))
    obtain ⟨z, hzU, hz_ae⟩ := hgood
    have hx_sec : ![x i, x j] ∈ planeSection M i j z := by
      rw [mem_planeSection_lift]; refine hM_mono.down hxM (fun k ↦ ?_) (fun k ↦ ?_)
      · dsimp only [planeLift]; split_ifs with hki hkj
        · exact (mem_posOrthant.mp hx_pos i).le
        · exact (mem_posOrthant.mp hx_pos j).le
        · exact (le_max_left _ _).trans (hzU ⟨k, hki, hkj⟩ (mem_univ _)).1.le
      · dsimp only [planeLift]; split_ifs with hki hkj
        · subst hki; exact le_rfl
        · subst hkj; exact le_rfl
        · exact (hzU ⟨k, hki, hkj⟩ (mem_univ _)).2.le
    have hm_le := max_le_of_ae_eq_square (isOrthantMonotone_planeSection hM_mono hij z)
      (Real.sqrt_nonneg _) hz_ae (mem_posOrthant.mp hx_pos i) (mem_posOrthant.mp hx_pos j) hx_sec
    let c : ℝ := m - min (m / 2) (1 / ((n : ℝ) + 1))
    have hc0 : 0 ≤ c := by linarith [min_le_left (m / 2) (1 / ((n : ℝ) + 1))]
    have hc_lt : c < Real.sqrt (volume.real (planeSection M i j z)) :=
      (sub_lt_self m (lt_min (half_pos hm_pos) (by positivity))).trans_le hm_le
    have hc_sec : ![c, c] ∈ planeSection M i j z :=
      mem_diag_of_ae_eq_square (isOrthantMonotone_planeSection hM_mono hij z) hz_ae hc0 hc_lt
    exact ⟨planeLift i j z ![c, c], mem_planeSection_lift.mp hc_sec,
      (planeLift_left z ![c, c]).trans (Matrix.cons_val_zero c ![c]),
      (planeLift_right hij z ![c, c]).trans (Matrix.cons_val_one c ![c]),
      fun k ↦ by simpa [planeLift_other] using hzU k (mem_univ k)⟩
  choose y hyM hyi hyj hyk using hex_seq
  have hm_lim : Tendsto (fun n : ℕ ↦ m - min (m / 2) (1 / ((n : ℝ) + 1))) atTop (𝓝 m) := by
    have hmin0 : Tendsto (fun n : ℕ ↦ min (m / 2) (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [← min_eq_right (half_pos hm_pos).le]
      exact tendsto_const_nhds.min h1
    simpa using tendsto_const_nhds.sub hmin0
  refine hM_closed.mem_of_tendsto (b := atTop) (tendsto_pi_nhds.mpr fun k ↦ ?_)
    (Eventually.of_forall hyM)
  by_cases hkj : k = j
  · subst hkj; simpa [hyj] using hm_lim
  · by_cases hki : k = i
    · subst hki; simpa [Function.update_of_ne hkj, hyi] using hm_lim
    · simp only [Function.update_of_ne hkj, Function.update_of_ne hki]
      have hlow : Tendsto (fun n : ℕ ↦ max (0 : ℝ) (x k - 1 / ((n : ℝ) + 1))) atTop (𝓝 (x k)) := by
        have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hsub : Tendsto (fun n : ℕ ↦ x k - 1 / ((n : ℝ) + 1)) atTop (𝓝 (x k)) := by
          simpa using (tendsto_const_nhds (x := x k)).sub h1
        have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max hsub
        rwa [max_eq_right (mem_posOrthant.mp hx_pos k).le] at hmax
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
        (fun n ↦ (hyk n ⟨k, hki, hkj⟩).1.le) (fun n ↦ (hyk n ⟨k, hki, hkj⟩).2.le)

private lemma ae_eq_cube_of_ae_square_sections {d : ℕ} (hd : 1 ≤ d) {M : Set (Fin d → ℝ)}
    (hM_closed : IsClosed M) (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M)
    (hsec : ∀ ⦃i j : Fin d⦄, i ≠ j →
      ∀ᵐ z : {k : Fin d // k ≠ i ∧ k ≠ j} → ℝ ∂volume, (∀ k, 0 < z k) →
        planeSection M i j z =ᵐ[volume]
          orthantCube (Real.sqrt (volume.real (planeSection M i j z))) 2) :
    M =ᵐ[volume] orthantCube ((volume.real M) ^ (1 / (d : ℝ))) d := by
  set T : ℝ := (volume.real M) ^ (1 / (d : ℝ))
  have hT_nn : 0 ≤ T := Real.rpow_nonneg MeasureTheory.measureReal_nonneg _
  have hT_pow : T ^ d = volume.real M := by
    simpa [T, one_div] using Real.rpow_inv_natCast_pow MeasureTheory.measureReal_nonneg (by omega)
  have hpos_sub : M ∩ posOrthant d ⊆ orthantCube T d := by
    rintro x ⟨hxM, hx_pos⟩
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    set s : ℝ := Finset.univ.sup' Finset.univ_nonempty x
    have hs_pos : 0 < s := hi₀ ▸ mem_posOrthant.mp hx_pos i₀
    have hlift : ∀ A : Finset (Fin d), (fun k ↦ if k ∈ A then s else x k) ∈ M := by
      intro A
      induction A using Finset.induction_on with
      | empty => simpa using hxM
      | @insert j A hjA ih =>
        by_cases hij : i₀ = j
        · subst hij
          convert ih using 1; ext k; by_cases hk : k = i₀ <;> simp [hk, hi₀]
        · have hy_pos : (fun k ↦ if k ∈ A then s else x k) ∈ posOrthant d :=
            mem_posOrthant.mpr fun k ↦ by
              split_ifs <;> [exact hs_pos; exact mem_posOrthant.mp hx_pos k]
          have hstep := update_max_mem_of_ae_square_sections hM_closed hM_mono hij (hsec hij)
            ih hy_pos
          have hmax : max (if i₀ ∈ A then s else x i₀) (if j ∈ A then s else x j) = s := by
            have hi : (if i₀ ∈ A then s else x i₀) = s := by split_ifs <;> [rfl; exact hi₀.symm]
            have hj : (if j ∈ A then s else x j) ≤ s := by
              simp only [hjA, ↓reduceIte]
              exact Finset.le_sup' x (Finset.mem_univ j)
            rw [hi, max_eq_left hj]
          rw [hmax] at hstep
          convert hstep using 1; ext k
          by_cases hkj : k = j
          · subst hkj; simp
          · by_cases hki : k = i₀
            · subst hki; simp [hkj, hi₀]
            · simp [hkj, hki]
    have hconst_mem : (fun _ : Fin d ↦ s) ∈ M := by simpa using hlift Finset.univ
    have hcube_sub : orthantCube s d ⊆ M := fun y hy ↦
      hM_mono.down hconst_mem (fun k ↦ (mem_orthantCube.mp hy k).1)
        (fun k ↦ (mem_orthantCube.mp hy k).2)
    have hpow_le : s ^ d ≤ T ^ d := by
      rw [← volume_real_orthantCube hs_pos.le d, hT_pow]
      exact measureReal_mono hcube_sub hM_vol
    have hs_le_T : s ≤ T := (pow_le_pow_iff_left₀ hs_pos.le hT_nn (by omega)).mp hpow_le
    exact mem_orthantCube.mpr fun k ↦
      ⟨(mem_posOrthant.mp hx_pos k).le, (Finset.le_sup' x (Finset.mem_univ k)).trans hs_le_T⟩
  have hdiff_null : volume (M \ orthantCube T d) = 0 :=
    measure_mono_null
      (show M \ orthantCube T d ⊆ M \ posOrthant d from
        fun _ ⟨hxM, hx_not⟩ ↦ ⟨hxM, fun hx_pos ↦ hx_not (hpos_sub ⟨hxM, hx_pos⟩)⟩)
      (volume_sdiff_posOrthant_eq_zero fun x hx k ↦ hM_mono.nonneg hx k)
  have hvol_eq : volume M = volume (orthantCube T d) := by
    rw [volume_orthantCube hT_nn d, hT_pow, measureReal_def, ENNReal.ofReal_toReal hM_vol]
  exact ae_eq_of_sdiff_null_of_volume_eq hM_closed.measurableSet
    (isClosed_orthantCube T d).measurableSet (isCompact_orthantCube T d).measure_lt_top.ne
    hdiff_null hvol_eq

end CoordinateLifting

/-! ### 4. Multidimensional Claim 5 (`\label{claim_final}`) -/

section ClaimFinal

private lemma orthantBox_const_eq_orthantCube (R : ℝ) (d : ℕ) :
    orthantBox (fun _ : Fin d ↦ R) = orthantCube R d := by
  ext x; simp [mem_orthantBox, mem_orthantCube]

private lemma compact_claim_final_real_ineq {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} {R : ℝ} (hR : 0 ≤ R)
    (hK_closed : IsClosed K) (hK_mono : IsOrthantMonotone K) (hK_sub : K ⊆ orthantCube R d)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_elast : ∀ ⦃x y : ℝ⦄, 0 < y → y < x →
      y * (deriv f y / f y) < x * (deriv f x / f x)) :
    (f ((volume.real K) ^ (1 / (d : ℝ)))) ^ d ≤
      volume.real ((fun x : Fin d → ℝ ↦ fun i ↦ f (x i)) '' K) := by
  rcases eq_or_lt_of_le (MeasureTheory.measureReal_nonneg (μ := volume) (s := K)) with h0 | hV_pos
  · rw [← h0, Real.zero_rpow (by positivity), hf0, zero_pow (by omega)]
    exact MeasureTheory.measureReal_nonneg
  · set V : ℝ := volume.real K
    set T : ℝ := V ^ (1 / (d : ℝ))
    have hT_pos : 0 < T := Real.rpow_pos_of_pos hV_pos _
    have hK_ne : K.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [V, hemp] at hV_pos
    let KC : TopologicalSpace.NonemptyCompacts (Fin d → ℝ) :=
      ⟨⟨K, (isCompact_orthantCube R d).of_isClosed_subset hK_closed hK_sub⟩, hK_ne⟩
    have hKC_mem : KC ∈ {L : TopologicalSpace.NonemptyCompacts (Fin d → ℝ) |
        (L : Set (Fin d → ℝ)) ⊆ orthantBox (fun _ : Fin d ↦ R) ∧
          IsOrthantMonotone (L : Set (Fin d → ℝ)) ∧ volume.real (L : Set (Fin d → ℝ)) = V} :=
      ⟨orthantBox_const_eq_orthantCube R d ▸ hK_sub, hK_mono, rfl⟩
    obtain ⟨K₀, hK₀_mem, hK₀_min⟩ :=
      exists_isMinOn_monotone_orthantBox (fun _ : Fin d ↦ R) V hf0 hf_cont hf_mono ⟨KC, hKC_mem⟩
    have hK₀_sub : (K₀ : Set (Fin d → ℝ)) ⊆ orthantCube R d :=
      orthantBox_const_eq_orthantCube R d ▸ hK₀_mem.1
    have hK₀_mono : IsOrthantMonotone (K₀ : Set (Fin d → ℝ)) := hK₀_mem.2.1
    have hK₀_vol_eq : volume.real (K₀ : Set (Fin d → ℝ)) = V := hK₀_mem.2.2
    have hK₀_closed : IsClosed (K₀ : Set (Fin d → ℝ)) := K₀.isCompact.isClosed
    have hK₀_ae : (K₀ : Set (Fin d → ℝ)) =ᵐ[volume] orthantCube T d := by
      dsimp only [T]; rw [← hK₀_vol_eq]
      refine ae_eq_cube_of_ae_square_sections hd hK₀_closed K₀.isCompact.measure_lt_top.ne
        hK₀_mono fun i j hij ↦ ?_
      let S' : Set (Fin d → ℝ) := sliceSymm (K₀ : Set (Fin d → ℝ)) i j
      have hS'_sub := sliceSymm_subset_orthantCube hR hK₀_mono hK₀_sub hij
      have hS'_closed := isClosed_sliceSymm_of_sub hK₀_closed hK₀_mono hK₀_sub hij
      have hS'_mono := isOrthantMonotone_sliceSymm hK₀_mono
        (planeSection_ne_top_of_sub hK₀_sub hij)
      have h0_S' : (0 : Fin d → ℝ) ∈ S' :=
        ⟨fun _ ↦ le_rfl, ⟨0, by
          rw [mem_planeSection_lift]
          convert hK₀_mono.zero_mem K₀.nonempty using 1; ext k; simp [planeLift]⟩,
          Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩
      have hS'_vol := volume_sliceSymm_eq_of_sub hK₀_closed hK₀_mono hK₀_sub hij
      let L' : TopologicalSpace.NonemptyCompacts (Fin d → ℝ) :=
        ⟨⟨S', (isCompact_orthantCube R d).of_isClosed_subset hS'_closed hS'_sub⟩, ⟨0, h0_S'⟩⟩
      have hL'_mem : L' ∈ {L : TopologicalSpace.NonemptyCompacts (Fin d → ℝ) |
          (L : Set (Fin d → ℝ)) ⊆ orthantBox (fun _ : Fin d ↦ R) ∧
            IsOrthantMonotone (L : Set (Fin d → ℝ)) ∧ volume.real (L : Set (Fin d → ℝ)) = V} :=
        ⟨orthantBox_const_eq_orthantCube R d ▸ hS'_sub, hS'_mono, by
          change volume.real S' = V; rw [measureReal_def, hS'_vol, ← measureReal_def, hK₀_vol_eq]⟩
      let F : (Fin d → ℝ) → (Fin d → ℝ) := fun x k ↦ f (x k)
      have hFK₀_meas := measurableSet_coordImage_of_isClosed hK₀_closed
        (fun x hx k ↦ hK₀_mono.nonneg hx k) hf_cont
      have hFS'_meas := measurableSet_coordImage_of_isClosed hS'_closed
        (fun x hx k ↦ hS'_mono.nonneg hx k) hf_cont
      have hFK₀_fin := volume_coordImage_ne_top_of_sub hR hK₀_sub hf0 hf_mono
      have hpt_le := volume_planeSection_coordImage_sliceSymm_le hK₀_closed hK₀_mono hK₀_sub hij
        hf0 hf_cont hf_c1 hf_mono hf_conc hf_elast
      have hvol_le : volume (F '' S') ≤ volume (F '' (K₀ : Set (Fin d → ℝ))) := by
        rw [volume_eq_lintegral_planeSection hij hFS'_meas,
          volume_eq_lintegral_planeSection hij hFK₀_meas]
        exact lintegral_mono hpt_le
      have hvol_ge : volume (F '' (K₀ : Set (Fin d → ℝ))) ≤ volume (F '' S') :=
        (ENNReal.toReal_le_toReal hFK₀_fin (ne_top_of_le_ne_top hFK₀_fin hvol_le)).mp (by
          rw [← measureReal_def, ← measureReal_def]; exact hK₀_min hL'_mem)
      have hlint_eq : (∫⁻ w, volume (planeSection (F '' S') i j w)) =
          ∫⁻ w, volume (planeSection (F '' (K₀ : Set (Fin d → ℝ))) i j w) := by
        rw [← volume_eq_lintegral_planeSection hij hFS'_meas,
          ← volume_eq_lintegral_planeSection hij hFK₀_meas]
        exact le_antisymm hvol_le hvol_ge
      have hae_w := (lintegral_eq_iff_ae_eq_of_ae_le
        (by rw [← volume_eq_lintegral_planeSection hij hFS'_meas]
            exact ne_top_of_le_ne_top hFK₀_fin hvol_le)
        (measurable_volume_planeSection hij hFK₀_meas).aemeasurable
        (Eventually.of_forall hpt_le)).mp hlint_eq
      filter_upwards [ae_coordMap_of_ae hf_cont hf_c1 hf_mono hf_conc hae_w] with z hz hz_pos
      have hw_eq := hz hz_pos
      have hz0 : ∀ k, 0 ≤ z k := fun k ↦ (hz_pos k).le
      rw [planeSection_coordImage_eq S' (fun _ hx k ↦ hS'_mono.nonneg hx k) hf_mono hij hz0,
        planeSection_coordImage_eq (K₀ : Set (Fin d → ℝ)) (fun _ hx k ↦ hK₀_mono.nonneg hx k)
          hf_mono hij hz0] at hw_eq
      by_cases hne_sec : (planeSection (K₀ : Set (Fin d → ℝ)) i j z).Nonempty
      · rw [planeSection_sliceSymm_of_nonempty hij hz0 hne_sec,
          volume_image_orthantCube hf0 hf_mono hf_cont (Real.sqrt_nonneg _) 2] at hw_eq
        exact claim_final_two_dim_eq_ae (isClosed_planeSection hK₀_closed i j z)
          (planeSection_ne_top_of_sub hK₀_sub hij z)
          (isOrthantMonotone_planeSection hK₀_mono hij z) hf0 hf_cont hf_c1 hf_mono hf_conc
          hf_elast hw_eq.symm
      · have hemp := Set.not_nonempty_iff_eq_empty.mp hne_sec
        rw [hemp, show volume.real (∅ : Set (Fin 2 → ℝ)) = 0 by simp, Real.sqrt_zero]
        exact (ae_eq_empty.mpr measure_empty).trans
          (ae_eq_empty.mpr (by rw [volume_orthantCube le_rfl 2]; simp)).symm
    calc (f T) ^ d
        = volume.real ((fun x : Fin d → ℝ ↦ fun k ↦ f (x k)) '' orthantCube T d) :=
          (volume_image_orthantCube_real hf0 hf_mono hf_cont hT_pos.le d).symm
      _ ≤ volume.real ((fun x : Fin d → ℝ ↦ fun k ↦ f (x k)) '' (K₀ : Set (Fin d → ℝ))) :=
          measureReal_mono
            (Set.image_mono (orthantCube_subset_of_isClosed_of_ae hT_pos hK₀_closed hK₀_ae))
            (volume_coordImage_ne_top_of_sub hR hK₀_sub hf0 hf_mono)
      _ ≤ volume.real ((fun x : Fin d → ℝ ↦ fun k ↦ f (x k)) '' K) := hK₀_min hKC_mem

/-- Multidimensional orthant-monotone volume inequality: for every dimension `1 ≤ d`, every closed
finite-volume orthant-monotone set `M : Set (Fin d → ℝ)`, and every strictly increasing concave
`C^1` function `f : ℝ → ℝ` on `(0, ∞)` continuous on `[0, ∞)` with `f 0 = 0` and strictly
increasing elasticity on `(0, ∞)`, the Lebesgue volume of the coordinatewise `f`-image of `M` is
at least `(f ((volume.real M) ^ (1 / (d : ℝ)))) ^ d`. -/
theorem claim_final_ineq {d : ℕ} (hd : 1 ≤ d) {M : Set (Fin d → ℝ)}
    (hM_closed : IsClosed M) (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_elast : ∀ ⦃x y : ℝ⦄, 0 < y → y < x →
      y * (deriv f y / f y) < x * (deriv f x / f x)) :
    ENNReal.ofReal ((f ((volume.real M) ^ (1 / (d : ℝ)))) ^ d) ≤
      volume ((fun x : Fin d → ℝ ↦ fun i ↦ f (x i)) '' M) := by
  have hten_f := tendsto_ofReal_f_rpow (d := d) hf_cont
    (fun _ ↦ MeasureTheory.measureReal_nonneg) MeasureTheory.measureReal_nonneg
    (tendsto_volume_real_inter_orthantCube hM_vol fun x hx k ↦ hM_mono.nonneg hx k)
  refine le_of_tendsto hten_f (Eventually.of_forall fun n ↦ ?_)
  have hineq := compact_claim_final_real_ineq hd (Nat.cast_nonneg n)
    (hM_closed.inter (isClosed_orthantCube (n : ℝ) d))
    (hM_mono.inter (isOrthantMonotone_orthantCube (n : ℝ) d)) inter_subset_right
    hf0 hf_cont hf_c1 hf_mono hf_conc hf_elast
  calc ENNReal.ofReal ((f ((volume.real (M ∩ orthantCube (n : ℝ) d)) ^ (1 / (d : ℝ)))) ^ d)
      ≤ ENNReal.ofReal (volume.real ((fun x : Fin d → ℝ ↦ fun i ↦ f (x i)) ''
          (M ∩ orthantCube (n : ℝ) d))) := ENNReal.ofReal_le_ofReal hineq
    _ ≤ volume ((fun x : Fin d → ℝ ↦ fun i ↦ f (x i)) '' (M ∩ orthantCube (n : ℝ) d)) := by
        rw [measureReal_def]; exact ENNReal.ofReal_toReal_le
    _ ≤ volume ((fun x : Fin d → ℝ ↦ fun i ↦ f (x i)) '' M) :=
        measure_mono (Set.image_mono inter_subset_left)

/-- Compact real-valued orthant-monotone volume inequality: for every `1 ≤ d` and every compact
orthant-monotone set `M : Set (Fin d → ℝ)`,
`(f ((volume.real M) ^ (1 / (d : ℝ)))) ^ d ≤ volume.real ((fun x i ↦ f (x i)) '' M)`. -/
theorem claim_final_real_ineq {d : ℕ} (hd : 1 ≤ d) {M : Set (Fin d → ℝ)}
    (hM_cpt : IsCompact M) (hM_mono : IsOrthantMonotone M)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_elast : ∀ ⦃x y : ℝ⦄, 0 < y → y < x →
      y * (deriv f y / f y) < x * (deriv f x / f x)) :
    (f ((volume.real M) ^ (1 / (d : ℝ)))) ^ d ≤
      volume.real ((fun x : Fin d → ℝ ↦ fun i ↦ f (x i)) '' M) := by
  have hineq := claim_final_ineq hd hM_cpt.isClosed hM_cpt.measure_lt_top.ne hM_mono
    hf0 hf_cont hf_c1 hf_mono hf_conc hf_elast
  have hfin : volume ((fun x : Fin d → ℝ ↦ fun k ↦ f (x k)) '' M) ≠ ⊤ := by
    rw [image_posExt_eq fun x hx k ↦ hM_mono.nonneg hx k]
    exact (hM_cpt.image (continuous_pi fun k ↦
      (continuous_posExt hf_cont).comp (continuous_apply k))).measure_lt_top.ne
  have hT_nn : 0 ≤ (volume.real M) ^ (1 / (d : ℝ)) :=
    Real.rpow_nonneg MeasureTheory.measureReal_nonneg _
  have hf_nn : 0 ≤ f ((volume.real M) ^ (1 / (d : ℝ))) :=
    hf0 ▸ hf_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT_nn) hT_nn
  rw [measureReal_def volume ((fun x : Fin d → ℝ ↦ fun i ↦ f (x i)) '' M),
    ← ENNReal.toReal_ofReal (pow_nonneg hf_nn d)]
  exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).mpr hineq

/-- Almost-everywhere cube characterization in the equality case of `claim_final_ineq`: if a closed
finite-volume orthant-monotone set `M : Set (Fin d → ℝ)` (`1 ≤ d`) achieves equality in
`claim_final_ineq`, then `M` agrees almost everywhere with the origin-anchored cube
`orthantCube ((volume.real M) ^ (1 / (d : ℝ))) d`. -/
theorem claim_final_eq_ae {d : ℕ} (hd : 1 ≤ d) {M : Set (Fin d → ℝ)}
    (hM_closed : IsClosed M) (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_elast : ∀ ⦃x y : ℝ⦄, 0 < y → y < x →
      y * (deriv f y / f y) < x * (deriv f x / f x))
    (heq : volume ((fun x : Fin d → ℝ ↦ fun i ↦ f (x i)) '' M) =
      ENNReal.ofReal ((f ((volume.real M) ^ (1 / (d : ℝ)))) ^ d)) :
    M =ᵐ[volume] orthantCube ((volume.real M) ^ (1 / (d : ℝ))) d := by
  refine ae_eq_cube_of_ae_square_sections hd hM_closed hM_vol hM_mono fun i j hij ↦ ?_
  let F : (Fin d → ℝ) → (Fin d → ℝ) := fun x k ↦ f (x k)
  let M_R : ℕ → Set (Fin d → ℝ) := fun R ↦ M ∩ orthantCube (R : ℝ) d
  let M'_R : ℕ → Set (Fin d → ℝ) := fun R ↦ sliceSymm (M_R R) i j
  let φ : ℕ → ({k : Fin d // k ≠ i ∧ k ≠ j} → ℝ) → ℝ≥0∞ := fun R w ↦
    volume (planeSection (F '' M_R R) i j w) - volume (planeSection (F '' M'_R R) i j w)
  have hFM_meas := measurableSet_coordImage_of_isClosed hM_closed
    (fun x hx k ↦ hM_mono.nonneg hx k) hf_cont
  have hFM_vol : volume (F '' M) ≠ ⊤ := heq ▸ ENNReal.ofReal_ne_top
  have hMR_closed : ∀ R, IsClosed (M_R R) := fun R ↦ hM_closed.inter (isClosed_orthantCube _ d)
  have hMR_mono : ∀ R, IsOrthantMonotone (M_R R) :=
    fun R ↦ hM_mono.inter (isOrthantMonotone_orthantCube _ d)
  have hM'R_closed : ∀ R, IsClosed (M'_R R) := fun R ↦
    isClosed_sliceSymm_of_sub (hMR_closed R) (hMR_mono R) inter_subset_right hij
  have hM'R_mono : ∀ R, IsOrthantMonotone (M'_R R) := fun R ↦
    isOrthantMonotone_sliceSymm (hMR_mono R) (planeSection_ne_top_of_sub inter_subset_right hij)
  have hφ_meas : ∀ R : ℕ, Measurable (φ R) := fun R ↦
    (measurable_volume_planeSection hij (measurableSet_coordImage_of_isClosed (hMR_closed R)
      (fun x hx k ↦ (hMR_mono R).nonneg hx k) hf_cont)).sub
    (measurable_volume_planeSection hij (measurableSet_coordImage_of_isClosed (hM'R_closed R)
      (fun x hx k ↦ (hM'R_mono R).nonneg hx k) hf_cont))
  have hlint_φ_lim : Tendsto (fun R : ℕ ↦ ∫⁻ w, φ R w) atTop (𝓝 0) := by
    have h_upper : ∀ R : ℕ, (∫⁻ w, φ R w) ≤
        ENNReal.ofReal ((f ((volume.real M) ^ (1 / (d : ℝ)))) ^ d) -
          ENNReal.ofReal ((f ((volume.real (M_R R)) ^ (1 / (d : ℝ)))) ^ d) := fun R ↦ by
      have hFMR_meas := measurableSet_coordImage_of_isClosed (hMR_closed R)
        (fun x hx k ↦ (hMR_mono R).nonneg hx k) hf_cont
      have hFM'R_meas := measurableSet_coordImage_of_isClosed (hM'R_closed R)
        (fun x hx k ↦ (hM'R_mono R).nonneg hx k) hf_cont
      have hpt_le := volume_planeSection_coordImage_sliceSymm_le (hMR_closed R) (hMR_mono R)
        inter_subset_right hij hf0 hf_cont hf_c1 hf_mono hf_conc hf_elast
      have hFMR_le : volume (F '' M_R R) ≤ volume (F '' M) :=
        measure_mono (Set.image_mono inter_subset_left)
      have hFM'R_fin : (∫⁻ w, volume (planeSection (F '' M'_R R) i j w)) ≠ ⊤ := by
        rw [← volume_eq_lintegral_planeSection hij hFM'R_meas]
        have hle : volume (F '' M'_R R) ≤ volume (F '' M_R R) := by
          rw [volume_eq_lintegral_planeSection hij hFM'R_meas,
            volume_eq_lintegral_planeSection hij hFMR_meas]
          exact lintegral_mono hpt_le
        exact ne_top_of_le_ne_top hFM_vol (hle.trans hFMR_le)
      have hsub_eq : (∫⁻ w, φ R w) = volume (F '' M_R R) - volume (F '' M'_R R) := by
        dsimp only [φ]
        rw [lintegral_sub (measurable_volume_planeSection hij hFM'R_meas) hFM'R_fin
            (Eventually.of_forall hpt_le),
          ← volume_eq_lintegral_planeSection hij hFMR_meas,
          ← volume_eq_lintegral_planeSection hij hFM'R_meas]
      have hM'R_real_eq : volume.real (M'_R R) = volume.real (M_R R) := by
        rw [measureReal_def, measureReal_def,
          volume_sliceSymm_eq_of_sub (hMR_closed R) (hMR_mono R) inter_subset_right hij]
      have hlow_M'R : ENNReal.ofReal ((f ((volume.real (M_R R)) ^ (1 / (d : ℝ)))) ^ d) ≤
          volume (F '' M'_R R) := by
        rw [← hM'R_real_eq]
        exact claim_final_ineq hd (hM'R_closed R)
          ((measure_mono (sliceSymm_subset_orthantCube (Nat.cast_nonneg R) (hMR_mono R)
            inter_subset_right hij)).trans_lt (isCompact_orthantCube (R : ℝ) d).measure_lt_top).ne
          (hM'R_mono R) hf0 hf_cont hf_c1 hf_mono hf_conc hf_elast
      rw [hsub_eq, ← heq]; exact tsub_le_tsub hFMR_le hlow_M'R
    have hten_rhs : Tendsto (fun R : ℕ ↦
        ENNReal.ofReal ((f ((volume.real M) ^ (1 / (d : ℝ)))) ^ d) -
          ENNReal.ofReal ((f ((volume.real (M_R R)) ^ (1 / (d : ℝ)))) ^ d)) atTop (𝓝 0) := by
      have hsub := ENNReal.Tendsto.sub
        (tendsto_const_nhds (x := ENNReal.ofReal ((f ((volume.real M) ^ (1 / (d : ℝ)))) ^ d)))
        (tendsto_ofReal_f_rpow (d := d) hf_cont (fun _ ↦ MeasureTheory.measureReal_nonneg)
          MeasureTheory.measureReal_nonneg
          (tendsto_volume_real_inter_orthantCube hM_vol fun x hx k ↦ hM_mono.nonneg hx k))
        (Or.inl ENNReal.ofReal_ne_top)
      simpa [tsub_self] using hsub
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hten_rhs
      (fun _ ↦ zero_le) h_upper
  have hae_w_liminf : ∀ᵐ w ∂volume, liminf (fun R ↦ φ R w) atTop = 0 := by
    have hfatou := lintegral_liminf_le (μ := volume) hφ_meas (u := atTop)
    rw [hlint_φ_lim.liminf_eq, nonpos_iff_eq_zero] at hfatou
    exact (lintegral_eq_zero_iff (Measurable.liminf hφ_meas)).mp hfatou
  filter_upwards [ae_volume_planeSection_lt_top hij hM_closed.measurableSet hM_vol,
    ae_coordMap_of_ae hf_cont hf_c1 hf_mono hf_conc
      (hae_w_liminf.and (ae_volume_planeSection_lt_top hij hFM_meas hFM_vol))]
    with z hz_fin hz_pull hz_pos
  obtain ⟨hliminf_z, hFMz_fin⟩ := hz_pull hz_pos
  have hz0 : ∀ k, 0 ≤ z k := fun k ↦ (hz_pos k).le
  rw [planeSection_coordImage_eq M (fun _ hx k ↦ hM_mono.nonneg hx k) hf_mono hij hz0] at hFMz_fin
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge (∑ k : {k : Fin d // k ≠ i ∧ k ≠ j}, |z k|)
  have hMR_sec : ∀ R ≥ R₀,
      planeSection (M_R R) i j z = planeSection M i j z ∩ orthantCube (R : ℝ) 2 := fun R hR ↦ by
    ext p; simp only [M_R, mem_planeSection_lift, mem_inter_iff, mem_orthantCube]
    refine and_congr_right fun _ ↦ ⟨fun hpR a ↦ by
        fin_cases a
        · simpa [planeLift_left] using hpR i
        · simpa [planeLift_right hij] using hpR j,
      fun hp2 k ↦ by
        dsimp only [planeLift]; split_ifs with hki hkj
        · exact hp2 0
        · exact hp2 1
        · exact ⟨hz0 ⟨k, hki, hkj⟩, (le_abs_self _).trans
            ((Finset.single_le_sum (fun m _ ↦ abs_nonneg (z m)) (Finset.mem_univ _)).trans
              (hR₀.trans (Nat.cast_le.mpr hR)))⟩⟩
  have hsec_nn : ∀ p ∈ planeSection M i j z, ∀ a, 0 ≤ p a :=
    fun _ hp a ↦ (isOrthantMonotone_planeSection hM_mono hij z).nonneg hp a
  let F₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun p a ↦ f (p a)
  have hten_sec_vol : Tendsto (fun R : ℕ ↦ volume (planeSection (M_R R) i j z)) atTop
      (𝓝 (volume (planeSection M i j z))) := by
    have ht := tendsto_measure_iUnion_atTop (μ := (volume : Measure (Fin 2 → ℝ)))
      (monotone_inter_orthantCube (planeSection M i j z))
    rw [iUnion_inter_orthantCube hsec_nn] at ht
    exact ht.congr' ((eventually_ge_atTop R₀).mono fun R hR ↦ by
      dsimp only [Function.comp_apply]; rw [hMR_sec R hR])
  have hten_F2_vol : Tendsto
      (fun R : ℕ ↦ volume (planeSection (F '' M_R R) i j (fun k ↦ f (z k))))
      atTop (𝓝 (volume (F₂ '' planeSection M i j z))) := by
    have ht := tendsto_measure_iUnion_atTop (μ := (volume : Measure (Fin 2 → ℝ)))
      (fun _ _ hmn ↦ Set.image_mono (f := F₂)
        (monotone_inter_orthantCube (planeSection M i j z) hmn))
    rw [← Set.image_iUnion, iUnion_inter_orthantCube hsec_nn] at ht
    exact ht.congr' ((eventually_ge_atTop R₀).mono fun R hR ↦ by
      dsimp only [Function.comp_apply]
      rw [planeSection_coordImage_eq (M_R R) (fun _ hx k ↦ (hMR_mono R).nonneg hx k)
        hf_mono hij hz0, hMR_sec R hR])
  have hten_FM'_vol : Tendsto
      (fun R : ℕ ↦ volume (planeSection (F '' M'_R R) i j (fun k ↦ f (z k))))
      atTop (𝓝 (ENNReal.ofReal ((f (Real.sqrt (volume.real (planeSection M i j z)))) ^ 2))) := by
    have heq_ev : (fun R : ℕ ↦ volume (planeSection (F '' M'_R R) i j (fun k ↦ f (z k)))) =ᶠ[atTop]
        fun R ↦ ENNReal.ofReal ((f (Real.sqrt (volume.real (planeSection (M_R R) i j z)))) ^ 2) :=
      Eventually.of_forall fun R ↦ by
        dsimp only
        rw [planeSection_coordImage_eq (M'_R R) (fun _ hx k ↦ (hM'R_mono R).nonneg hx k)
          hf_mono hij hz0]
        by_cases hne : (planeSection (M_R R) i j z).Nonempty
        · rw [planeSection_sliceSymm_of_nonempty hij hz0 hne,
            volume_image_orthantCube hf0 hf_mono hf_cont (Real.sqrt_nonneg _) 2]
        · rw [planeSection_sliceSymm_of_empty hne, Set.not_nonempty_iff_eq_empty.mp hne]
          simp [hf0]
    have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((ENNReal.tendsto_toReal hz_fin.ne).comp hten_sec_vol)
    have hf_t := (hf_cont _ (mem_Ici.mpr (Real.sqrt_nonneg _))).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsq
        (Eventually.of_forall fun _ ↦ mem_Ici.mpr (Real.sqrt_nonneg _)))
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hf_t.pow 2)).congr' heq_ev.symm
  have hten_φ := ENNReal.Tendsto.sub hten_F2_vol hten_FM'_vol (Or.inl hFMz_fin.ne)
  have hle_sec : volume (F₂ '' planeSection M i j z) ≤
      ENNReal.ofReal ((f (Real.sqrt (volume.real (planeSection M i j z)))) ^ 2) :=
    tsub_eq_zero_iff_le.mp (hten_φ.liminf_eq ▸ hliminf_z)
  exact claim_final_two_dim_eq_ae (isClosed_planeSection hM_closed i j z) hz_fin.ne
    (isOrthantMonotone_planeSection hM_mono hij z) hf0 hf_cont hf_c1 hf_mono hf_conc hf_elast
    (le_antisymm hle_sec (claim_final_two_dim_ineq (isClosed_planeSection hM_closed i j z) hz_fin.ne
      (isOrthantMonotone_planeSection hM_mono hij z) hf0 hf_cont hf_c1 hf_mono hf_conc hf_elast))

/-- Exact cube characterization in the equality case of `claim_final_ineq`: if a nonempty closed
finite-volume orthant-monotone set `M : Set (Fin d → ℝ)` (`1 ≤ d`) satisfies
`closure (M ∩ posOrthant d) = M` and achieves equality in `claim_final_ineq`, then `M` equals the
origin-anchored cube `orthantCube ((volume.real M) ^ (1 / (d : ℝ))) d`. -/
theorem claim_final_eq {d : ℕ} (hd : 1 ≤ d) {M : Set (Fin d → ℝ)}
    (hM_closed : IsClosed M) (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M)
    (hM_ne : M.Nonempty) (hM_reg : closure (M ∩ posOrthant d) = M)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_elast : ∀ ⦃x y : ℝ⦄, 0 < y → y < x →
      y * (deriv f y / f y) < x * (deriv f x / f x))
    (heq : volume ((fun x : Fin d → ℝ ↦ fun i ↦ f (x i)) '' M) =
      ENNReal.ofReal ((f ((volume.real M) ^ (1 / (d : ℝ)))) ^ d)) :
    M = orthantCube ((volume.real M) ^ (1 / (d : ℝ))) d := by
  have hae := claim_final_eq_ae hd hM_closed hM_vol hM_mono hf0 hf_cont hf_c1 hf_mono hf_conc
    hf_elast heq
  set T : ℝ := (volume.real M) ^ (1 / (d : ℝ))
  have hpos_ne : (M ∩ posOrthant d).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, closure_empty] at hM_reg; exact hM_ne.ne_empty hM_reg.symm
  obtain ⟨x₀, hx₀M, hx₀_pos⟩ := hpos_ne
  have hV_pos : 0 < volume.real M := by
    have hbox_sub : orthantBox x₀ ⊆ M := fun y hy ↦
      hM_mono.down hx₀M (fun k ↦ (mem_orthantBox.mp hy k).1) (fun k ↦ (mem_orthantBox.mp hy k).2)
    have hbox_pos : 0 < ∏ k : Fin d, x₀ k :=
      Finset.prod_pos fun k _ ↦ mem_posOrthant.mp hx₀_pos k
    have hvol_box : volume.real (orthantBox x₀) = ∏ k : Fin d, x₀ k := by
      rw [measureReal_def, volume_orthantBox fun k ↦ (mem_posOrthant.mp hx₀_pos k).le,
        ENNReal.toReal_ofReal hbox_pos.le]
    exact (hvol_box ▸ hbox_pos).trans_le (measureReal_mono hbox_sub hM_vol)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hV_pos _
  refine Set.Subset.antisymm ?_ (orthantCube_subset_of_isClosed_of_ae hT_pos hM_closed hae)
  have hpos_sub : M ∩ posOrthant d ⊆ orthantCube T d := by
    rintro x ⟨hxM, hx_pos⟩
    refine mem_orthantCube.mpr fun k ↦ ⟨(mem_posOrthant.mp hx_pos k).le, ?_⟩
    by_contra hgt; push Not at hgt
    let lo : Fin d → ℝ := fun m ↦ if m = k then T else 0
    have hpos := volume_pi_Ioo_pos (a := lo) (b := x) fun m ↦ by
      dsimp only [lo]; split_ifs with hmk
      · subst hmk; exact hgt
      · exact mem_posOrthant.mp hx_pos m
    have hsub : (Set.univ.pi fun m : Fin d ↦ Set.Ioo (lo m) (x m)) ⊆ M \ orthantCube T d :=
      fun y hy ↦ ⟨hM_mono.down hxM
        (fun m ↦ by
          have hm := (hy m (mem_univ m)).1.le; dsimp only [lo] at hm; split_ifs at hm <;> linarith)
        (fun m ↦ (hy m (mem_univ m)).2.le),
        fun hc ↦ (by simpa [lo] using (hy k (mem_univ k)).1 : T < y k).not_ge
          (mem_orthantCube.mp hc k).2⟩
    exact hpos.ne' (measure_mono_null hsub (ae_eq_set.mp hae).1)
  exact hM_reg ▸ closure_minimal hpos_sub (isClosed_orthantCube T d)

end ClaimFinal

end Papers.arxiv_1009_2375
