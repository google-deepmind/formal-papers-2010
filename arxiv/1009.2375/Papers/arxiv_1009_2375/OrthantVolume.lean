module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Multidimensional
   Kruskal-Katona theorem", arXiv:1009.2375 (v2), https://arxiv.org/abs/1009.2375. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Orthant-Monotone Sets, Boxes, and One-Dimensional Change of Variables

This module introduces orthant-monotone subsets of `Fin d → ℝ`, the strictly positive orthant,
origin-anchored cubes `[0, T]^d` and boxes `∏ i, [0, b i]`, their volumes under coordinatewise
monotone maps `f : ℝ → ℝ`, and one-dimensional Lebesgue change-of-variables lemmas used in the
formalization of Boris Bukh's *Multidimensional Kruskal–Katona theorem* (`arXiv:1009.2375v2`).
All results are proved under standard Lean axioms.

## Main declarations

- `IsOrthantMonotone`: downward closure in the nonnegative orthant `[0, ∞)^d`, closed under
  intersections, unions, closures, and coordinatewise strictly increasing continuous images.
- `posOrthant`: the open positive orthant `(0, ∞)^d`, with null-boundary lemma
  `volume_sdiff_posOrthant_eq_zero`.
- `orthantCube`, `orthantBox`: origin-anchored cubes `[0, T]^d` and boxes `∏ i, [0, b i]` with
  closedness, compactness, orthant-monotonicity, regularity, and Lebesgue volume formulas.
- `lintegral_deriv_Ioc_eq`, `integrableOn_deriv_Ioc`, `lintegral_Ioc_deriv_mul_eq`,
  `integral_deriv_Ioc_eq`: one-dimensional change-of-variables and derivative integration lemmas
  for `C¹` strictly increasing functions on `(0, ∞)` continuous on `[0, ∞)`.
-/

public section

namespace Papers.arxiv_1009_2375

open Filter MeasureTheory Set Topology
open scoped Topology ENNReal

/-! ### 1. Orthant-Monotone Subsets -/

section OrthantMonotone

/-- A subset `M : Set (Fin d → ℝ)` is orthant-monotone (`IsOrthantMonotone M`) if it lies in the
nonnegative orthant `[0, ∞)^d` and is downward closed in the coordinatewise order on `[0, ∞)^d`.
-/
def IsOrthantMonotone {d : ℕ} (M : Set (Fin d → ℝ)) : Prop :=
  (∀ x ∈ M, ∀ i : Fin d, 0 ≤ x i) ∧
    ∀ ⦃x y : Fin d → ℝ⦄, y ∈ M → (∀ i : Fin d, 0 ≤ x i) → (∀ i : Fin d, x i ≤ y i) → x ∈ M

/-- Definitional expansion of `IsOrthantMonotone`. -/
theorem isOrthantMonotone_def {d : ℕ} (M : Set (Fin d → ℝ)) :
    IsOrthantMonotone M =
      ((∀ x ∈ M, ∀ i : Fin d, 0 ≤ x i) ∧
        ∀ ⦃x y : Fin d → ℝ⦄, y ∈ M → (∀ i : Fin d, 0 ≤ x i) →
          (∀ i : Fin d, x i ≤ y i) → x ∈ M) := by rfl

/-- Characterization of `IsOrthantMonotone` as a logical equivalence. -/
@[simp, grind =]
theorem isOrthantMonotone_iff {d : ℕ} {M : Set (Fin d → ℝ)} :
    IsOrthantMonotone M ↔
      (∀ x ∈ M, ∀ i : Fin d, 0 ≤ x i) ∧
        ∀ ⦃x y : Fin d → ℝ⦄, y ∈ M → (∀ i : Fin d, 0 ≤ x i) →
          (∀ i : Fin d, x i ≤ y i) → x ∈ M := Iff.rfl

/-- The empty set in `Fin d → ℝ` is orthant-monotone. -/
theorem isOrthantMonotone_empty (d : ℕ) : IsOrthantMonotone (∅ : Set (Fin d → ℝ)) :=
  ⟨fun _ h ↦ h.elim, fun _ _ h ↦ h.elim⟩

/-- Every point of an orthant-monotone set has nonnegative coordinates. -/
theorem IsOrthantMonotone.nonneg {d : ℕ} {M : Set (Fin d → ℝ)} (hM : IsOrthantMonotone M)
    {x : Fin d → ℝ} (hx : x ∈ M) (i : Fin d) : 0 ≤ x i :=
  hM.1 x hx i

/-- An orthant-monotone set is downward closed in the nonnegative orthant. -/
theorem IsOrthantMonotone.down {d : ℕ} {M : Set (Fin d → ℝ)} (hM : IsOrthantMonotone M)
    {x y : Fin d → ℝ} (hy : y ∈ M) (hx0 : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) : x ∈ M :=
  hM.2 hy hx0 hxy

/-- Any nonempty orthant-monotone set contains the origin `0 : Fin d → ℝ`. -/
theorem IsOrthantMonotone.zero_mem {d : ℕ} {M : Set (Fin d → ℝ)} (hM : IsOrthantMonotone M)
    (hne : M.Nonempty) : (0 : Fin d → ℝ) ∈ M :=
  let ⟨_, hy⟩ := hne
  hM.down hy (fun _ ↦ le_rfl) fun i ↦ hM.nonneg hy i

/-- The image of an orthant-monotone set under coordinatewise application of a strictly increasing
continuous map `f : ℝ → ℝ` with `f 0 = 0` is orthant-monotone. -/
theorem IsOrthantMonotone.image {d : ℕ} {M : Set (Fin d → ℝ)} (hM : IsOrthantMonotone M)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hf_cont : ContinuousOn f (Set.Ici 0)) :
    IsOrthantMonotone ((fun x : Fin d → ℝ ↦ fun i ↦ f (x i)) '' M) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ i
    exact hf0 ▸ hf_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr (hM.nonneg hx i))
      (hM.nonneg hx i)
  · rintro y z ⟨w, hw, rfl⟩ hy0 hyz
    have hex : ∀ i : Fin d, ∃ x : ℝ, 0 ≤ x ∧ x ≤ w i ∧ f x = y i := fun i ↦ by
      have hwi : 0 ≤ w i := hM.nonneg hw i
      have hym : y i ∈ Set.Icc (f 0) (f (w i)) := ⟨hf0.symm ▸ hy0 i, hyz i⟩
      obtain ⟨x, hx_icc, hx_eq⟩ :=
        intermediate_value_Icc hwi (hf_cont.mono Icc_subset_Ici_self) hym
      exact ⟨x, hx_icc.1, hx_icc.2, hx_eq⟩
    choose x hx0 hxw hfx using hex
    exact ⟨x, hM.down hw hx0 hxw, funext hfx⟩

/-- The intersection of two orthant-monotone sets is orthant-monotone. -/
theorem IsOrthantMonotone.inter {d : ℕ} {M N : Set (Fin d → ℝ)}
    (hM : IsOrthantMonotone M) (hN : IsOrthantMonotone N) :
    IsOrthantMonotone (M ∩ N) :=
  ⟨fun _ hx i ↦ hM.nonneg hx.1 i,
   fun _ _ hy hx0 hxy ↦ ⟨hM.down hy.1 hx0 hxy, hN.down hy.2 hx0 hxy⟩⟩

/-- The union of two orthant-monotone sets is orthant-monotone. -/
theorem IsOrthantMonotone.union {d : ℕ} {M N : Set (Fin d → ℝ)}
    (hM : IsOrthantMonotone M) (hN : IsOrthantMonotone N) :
    IsOrthantMonotone (M ∪ N) := by
  refine ⟨fun x hx i ↦ hx.elim (fun h ↦ hM.nonneg h i) (fun h ↦ hN.nonneg h i), ?_⟩
  rintro x y (hy | hy) hx0 hxy
  · exact Or.inl (hM.down hy hx0 hxy)
  · exact Or.inr (hN.down hy hx0 hxy)

/-- The topological closure of an orthant-monotone set is orthant-monotone. -/
theorem IsOrthantMonotone.closure {d : ℕ} {M : Set (Fin d → ℝ)} (hM : IsOrthantMonotone M) :
    IsOrthantMonotone (closure M) := by
  refine ⟨?_, ?_⟩
  · have hsub : M ⊆ Set.univ.pi fun _ : Fin d ↦ Set.Ici 0 :=
      fun x hx i _ ↦ hM.nonneg hx i
    have hclosed : IsClosed (Set.univ.pi fun _ : Fin d ↦ Set.Ici (0 : ℝ)) :=
      isClosed_set_pi fun _ _ ↦ isClosed_Ici
    intro x hx i
    exact closure_minimal hsub hclosed hx i (mem_univ i)
  · intro x y hy hx0 hxy
    let g : (Fin d → ℝ) → (Fin d → ℝ) := fun z i ↦ min (x i) (z i)
    have hg_cont : Continuous g :=
      continuous_pi fun i ↦ continuous_const.min (continuous_apply i)
    have hgx : g y = x := funext fun i ↦ min_eq_left (hxy i)
    have hgM : g '' M ⊆ M := by
      rintro _ ⟨z, hz, rfl⟩
      exact hM.down hz (fun i ↦ le_min (hx0 i) (hM.nonneg hz i)) fun i ↦ min_le_right _ _
    rw [← hgx]
    exact closure_mono hgM (image_closure_subset_closure_image hg_cont ⟨y, hy, rfl⟩)

end OrthantMonotone

/-! ### 2. Positive Orthant, Cubes, and Boxes -/

section OrthantSets

/-- The open strictly positive orthant `(0, ∞)^d` in `Fin d → ℝ`. -/
def posOrthant (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d ↦ Set.Ioi 0

/-- Definitional expansion of `posOrthant`. -/
theorem posOrthant_def (d : ℕ) :
    posOrthant d = Set.univ.pi fun _ : Fin d ↦ Set.Ioi 0 := by rfl

/-- Membership characterization for `posOrthant d`. -/
@[simp, grind =]
theorem mem_posOrthant {d : ℕ} {x : Fin d → ℝ} :
    x ∈ posOrthant d ↔ ∀ i : Fin d, 0 < x i := by
  simp only [posOrthant, mem_univ_pi, mem_Ioi]

/-- The strictly positive orthant `posOrthant d` is open. -/
theorem isOpen_posOrthant (d : ℕ) : IsOpen (posOrthant d) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi

/-- A subset of the nonnegative orthant `[0, ∞)^d` differs from its intersection with the open
positive orthant `(0, ∞)^d` by a Lebesgue null set. -/
theorem volume_sdiff_posOrthant_eq_zero {d : ℕ} {M : Set (Fin d → ℝ)}
    (hM : ∀ x ∈ M, ∀ i : Fin d, 0 ≤ x i) :
    volume (M \ posOrthant d) = 0 := by
  have hsub : M \ posOrthant d ⊆ ⋃ i : Fin d, {x : Fin d → ℝ | x i = 0} := by
    rintro x ⟨hxM, hx_not⟩
    rw [mem_posOrthant, not_forall] at hx_not
    obtain ⟨i, hi⟩ := hx_not
    exact mem_iUnion.mpr ⟨i, le_antisymm (not_lt.mp hi) (hM x hxM i)⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  have heq : {x : Fin d → ℝ | x i = 0} =
      Set.univ.pi fun j : Fin d ↦ if j = i then {(0 : ℝ)} else Set.univ := by
    ext x
    simp
  rw [heq, MeasureTheory.volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

/-- The origin-anchored closed cube `[0, T]^d` in `Fin d → ℝ`. -/
def orthantCube (T : ℝ) (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d ↦ Set.Icc 0 T

/-- Definitional expansion of `orthantCube`. -/
theorem orthantCube_def (T : ℝ) (d : ℕ) :
    orthantCube T d = Set.univ.pi fun _ : Fin d ↦ Set.Icc 0 T := by rfl

/-- Membership characterization for `orthantCube T d`. -/
@[simp, grind =]
theorem mem_orthantCube {T : ℝ} {d : ℕ} {x : Fin d → ℝ} :
    x ∈ orthantCube T d ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ T := by
  simp only [orthantCube, mem_univ_pi, mem_Icc]

/-- Every origin-anchored cube `orthantCube T d` is closed. -/
theorem isClosed_orthantCube (T : ℝ) (d : ℕ) : IsClosed (orthantCube T d) :=
  isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- Every origin-anchored cube `orthantCube T d` is compact. -/
theorem isCompact_orthantCube (T : ℝ) (d : ℕ) : IsCompact (orthantCube T d) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every origin-anchored cube `orthantCube T d` is orthant-monotone. -/
theorem isOrthantMonotone_orthantCube (T : ℝ) (d : ℕ) : IsOrthantMonotone (orthantCube T d) :=
  ⟨fun _ hx i ↦ (mem_orthantCube.mp hx i).1,
   fun _ _ hy hx0 hxy ↦ mem_orthantCube.mpr fun i ↦
     ⟨hx0 i, (hxy i).trans (mem_orthantCube.mp hy i).2⟩⟩

/-- Lebesgue measure of `orthantCube T d` for `0 ≤ T`. -/
theorem volume_orthantCube {T : ℝ} (hT : 0 ≤ T) (d : ℕ) :
    volume (orthantCube T d) = ENNReal.ofReal (T ^ d) := by
  rw [orthantCube_def, MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc, ENNReal.ofReal_pow hT]

/-- Real-valued Lebesgue measure of `orthantCube T d` for `0 ≤ T`. -/
theorem volume_real_orthantCube {T : ℝ} (hT : 0 ≤ T) (d : ℕ) :
    volume.real (orthantCube T d) = T ^ d := by
  simp [Measure.real, volume_orthantCube hT, ENNReal.toReal_ofReal (pow_nonneg hT d)]

/-- Lebesgue measure of the coordinatewise image of `orthantCube T d` under a strictly increasing
continuous map `f : ℝ → ℝ` with `f 0 = 0`. -/
theorem volume_image_orthantCube {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_mono : StrictMonoOn f (Set.Ici 0)) (hf_cont : ContinuousOn f (Set.Ici 0))
    {T : ℝ} (hT : 0 ≤ T) (d : ℕ) :
    volume ((fun x : Fin d → ℝ ↦ fun i ↦ f (x i)) '' orthantCube T d) =
      ENNReal.ofReal ((f T) ^ d) := by
  have hf_img : f '' Set.Icc 0 T = Set.Icc 0 (f T) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hf0 ▸ hf_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.1) hx.1,
        hf_mono.monotoneOn (mem_Ici.mpr hx.1) (mem_Ici.mpr hT) hx.2⟩
    · intro hy
      have hy' : y ∈ Set.Icc (f 0) (f T) := ⟨hf0.symm ▸ hy.1, hy.2⟩
      exact intermediate_value_Icc hT (hf_cont.mono Icc_subset_Ici_self) hy'
  have himg :
      (fun x : Fin d → ℝ ↦ fun i ↦ f (x i)) '' orthantCube T d = orthantCube (f T) d := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_orthantCube]
      intro i
      have hxi := mem_orthantCube.mp hx i
      exact ⟨hf0 ▸ hf_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hxi.1) hxi.1,
        hf_mono.monotoneOn (mem_Ici.mpr hxi.1) (mem_Ici.mpr hT) hxi.2⟩
    · intro hy
      have hex : ∀ i : Fin d, ∃ x ∈ Set.Icc (0 : ℝ) T, f x = y i := fun i ↦ by
        have hyi : y i ∈ f '' Set.Icc 0 T := by
          rw [hf_img]
          exact mem_orthantCube.mp hy i
        exact hyi
      choose x hx_mem hx_eq using hex
      exact ⟨x, mem_orthantCube.mpr hx_mem, funext hx_eq⟩
  have hfT_nonneg : 0 ≤ f T := hf0 ▸ hf_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT) hT
  rw [himg, volume_orthantCube hfT_nonneg d]

/-- Real-valued Lebesgue measure of the coordinatewise image of `orthantCube T d` under a strictly
increasing continuous map `f : ℝ → ℝ` with `f 0 = 0`. -/
theorem volume_image_orthantCube_real {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_mono : StrictMonoOn f (Set.Ici 0)) (hf_cont : ContinuousOn f (Set.Ici 0))
    {T : ℝ} (hT : 0 ≤ T) (d : ℕ) :
    volume.real ((fun x : Fin d → ℝ ↦ fun i ↦ f (x i)) '' orthantCube T d) = (f T) ^ d := by
  have hfT_nonneg : 0 ≤ f T := hf0 ▸ hf_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT) hT
  simp [Measure.real, volume_image_orthantCube hf0 hf_mono hf_cont hT d,
    ENNReal.toReal_ofReal (pow_nonneg hfT_nonneg d)]

/-- For `T > 0`, `orthantCube T d` equals the closure of its intersection with `posOrthant d`. -/
theorem orthantCube_regular {T : ℝ} (hT : 0 < T) (d : ℕ) :
    closure (orthantCube T d ∩ posOrthant d) = orthantCube T d := by
  have hinter : orthantCube T d ∩ posOrthant d = Set.univ.pi fun _ : Fin d ↦ Set.Ioc 0 T := by
    ext x
    simp only [mem_inter_iff, mem_orthantCube, mem_posOrthant, mem_univ_pi, mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h2 i, (h1 i).2⟩,
      fun h ↦ ⟨fun i ↦ ⟨(h i).1.le, (h i).2⟩, fun i ↦ (h i).1⟩⟩
  rw [hinter, closure_pi_set, orthantCube_def]
  simp only [closure_Ioc hT.ne]

/-- The origin-anchored closed box `∏ i, [0, b i]` in `Fin d → ℝ`. -/
def orthantBox {d : ℕ} (b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.Icc 0 (b i)

/-- Definitional expansion of `orthantBox`. -/
theorem orthantBox_def {d : ℕ} (b : Fin d → ℝ) :
    orthantBox b = Set.univ.pi fun i ↦ Set.Icc 0 (b i) := by rfl

/-- Membership characterization for `orthantBox b`. -/
@[simp, grind =]
theorem mem_orthantBox {d : ℕ} {b x : Fin d → ℝ} :
    x ∈ orthantBox b ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ b i := by
  simp only [orthantBox, mem_univ_pi, mem_Icc]

/-- Every origin-anchored box `orthantBox b` is closed. -/
theorem isClosed_orthantBox {d : ℕ} (b : Fin d → ℝ) : IsClosed (orthantBox b) :=
  isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- Every origin-anchored box `orthantBox b` is compact. -/
theorem isCompact_orthantBox {d : ℕ} (b : Fin d → ℝ) : IsCompact (orthantBox b) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every origin-anchored box `orthantBox b` is orthant-monotone. -/
theorem isOrthantMonotone_orthantBox {d : ℕ} (b : Fin d → ℝ) : IsOrthantMonotone (orthantBox b) :=
  ⟨fun _ hx i ↦ (mem_orthantBox.mp hx i).1,
   fun _ _ hy hx0 hxy ↦ mem_orthantBox.mpr fun i ↦
     ⟨hx0 i, (hxy i).trans (mem_orthantBox.mp hy i).2⟩⟩

/-- Lebesgue measure of `orthantBox b` when every upper bound `b i` is nonnegative. -/
theorem volume_orthantBox {d : ℕ} {b : Fin d → ℝ} (hb : ∀ i : Fin d, 0 ≤ b i) :
    volume (orthantBox b) = ENNReal.ofReal (∏ i : Fin d, b i) := by
  rw [orthantBox_def, MeasureTheory.volume_pi_pi]
  simp_rw [Real.volume_Icc, sub_zero]
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hb i).symm

end OrthantSets

/-! ### 3. Real-Variable Change of Variables Along `f` -/

section ChangeOfVar

/-- A strictly increasing concave `C¹` function on `(0, ∞)` has strictly positive derivative
everywhere on `(0, ∞)`. -/
lemma deriv_pos_of_strictMono_concave {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) {x : ℝ} (hx : 0 < x) : 0 < deriv f x := by
  have hconc_ioi : ConcaveOn ℝ (Set.Ioi 0) f := hf_conc.subset Ioi_subset_Ici_self (convex_Ioi 0)
  have hdiff : DifferentiableAt ℝ f x :=
    (hf_c1.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hx)
  have hslope_pos : 0 < slope f x (x + 1) := by
    rw [slope_def_field]
    refine div_pos
      (sub_pos.mpr (hf_mono (mem_Ici.mpr hx.le) (mem_Ici.mpr (by linarith)) (by linarith)))
      (by linarith)
  exact hslope_pos.trans_le
    (hconc_ioi.slope_le_deriv hx (by linarith : 0 < x + 1) (by linarith) hdiff)

/-- A `C¹` function on `(0, ∞)` has `HasDerivWithinAt f (deriv f x) s x` for any `s ⊆ (0, ∞)` and
`x ∈ s`. -/
lemma hasDerivWithinAt_of_contDiffOn {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) {s : Set ℝ} (hs_sub : s ⊆ Set.Ioi 0)
    {x : ℝ} (hx : x ∈ s) : HasDerivWithinAt f (deriv f x) s x :=
  ((hf_c1.differentiableOn one_ne_zero).differentiableAt
    (Ioi_mem_nhds (hs_sub hx))).hasDerivAt.hasDerivWithinAt

/-- A strictly increasing function on `[0, ∞)` has nonnegative derivative on `(0, ∞)`. -/
lemma deriv_nonneg_of_strictMonoOn {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ici 0)) {x : ℝ} (hx : 0 < x) : 0 ≤ deriv f x := by
  rw [← derivWithin_of_isOpen isOpen_Ioi hx]
  exact (hf_mono.monotoneOn.mono Ioi_subset_Ici_self).derivWithin_nonneg

private lemma lintegral_image_on_pos {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_mono : StrictMonoOn f (Set.Ici 0))
    (s : Set ℝ) (hs : MeasurableSet s) (hs_sub : s ⊆ Set.Ioi 0) :
    ∫⁻ _ in f '' s, (1 : ℝ≥0∞) = ∫⁻ x in s, ENNReal.ofReal (deriv f x) := by
  have hderiv : ∀ x ∈ s, HasDerivWithinAt f (deriv f x) s x := fun x hx ↦
    hasDerivWithinAt_of_contDiffOn hf_c1 hs_sub hx
  have hinj : InjOn f s := hf_mono.injOn.mono (hs_sub.trans Ioi_subset_Ici_self)
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hs hderiv hinj]
  refine setLIntegral_congr_fun hs fun x hx ↦ ?_
  rw [abs_of_nonneg (deriv_nonneg_of_strictMonoOn hf_mono (hs_sub hx)), mul_one]

/-- Lebesgue lower integral of `ENNReal.ofReal (deriv f)` on `(0, b]` equals `ENNReal.ofReal (f b)`
when `f 0 = 0` and `f` is continuous, strictly increasing on `[0, ∞)`, and `C¹` on `(0, ∞)`. -/
lemma lintegral_deriv_Ioc_eq {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_mono : StrictMonoOn f (Set.Ici 0))
    {b : ℝ} (hb : 0 ≤ b) :
    ∫⁻ x in Set.Ioc 0 b, ENNReal.ofReal (deriv f x) = ENNReal.ofReal (f b) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [hf0]
  · rw [← lintegral_image_on_pos hf_c1 hf_mono (Set.Ioc 0 b) measurableSet_Ioc fun _ hx ↦ hx.1]
    have himg : f '' Set.Ioc 0 b = Set.Ioc 0 (f b) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hf0 ▸ hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.1.le) hx.1,
          hf_mono.monotoneOn (mem_Ici.mpr hx.1.le) (mem_Ici.mpr hb) hx.2⟩
      · intro hy
        have hy_icc : y ∈ Set.Icc (f 0) (f b) := ⟨hf0.symm ▸ hy.1.le, hy.2⟩
        obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hb (hf_cont.mono Icc_subset_Ici_self) hy_icc
        refine ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ ?_, hx.2⟩, rfl⟩
        rw [← h, hf0] at hy; exact hy.1.false
    rw [himg, setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero]

/-- Integrability of `deriv f` on `(0, b]` when `f` is continuous and strictly increasing on
`[0, ∞)` and `C¹` on `(0, ∞)`. -/
lemma integrableOn_deriv_Ioc {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_mono : StrictMonoOn f (Set.Ici 0)) {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (deriv f) (Set.Ioc 0 b) volume := by
  have hm : AEStronglyMeasurable (deriv f) (volume.restrict (Set.Ioc 0 b)) := by
    have hd_cont : ContinuousOn (deriv f) (Set.Ioi 0) :=
      hf_c1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
    exact (hd_cont.aestronglyMeasurable measurableSet_Ioi).mono_measure
      (Measure.restrict_mono (fun _ (h : _ ∈ Set.Ioc 0 b) ↦ h.1) le_rfl)
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun x ↦ ‖deriv f x‖ₑ) =ᵐ[volume.restrict (Set.Ioc 0 b)]
      fun x ↦ ENNReal.ofReal (deriv f x) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (deriv_nonneg_of_strictMonoOn hf_mono hx.1)]
  rw [lintegral_congr_ae heq]
  let g : ℝ → ℝ := fun t ↦ f t - f 0
  have hg0 : g 0 = 0 := sub_self (f 0)
  have hg_cont : ContinuousOn g (Set.Ici 0) := hf_cont.sub continuousOn_const
  have hg_c1 : ContDiffOn ℝ 1 g (Set.Ioi 0) := ContDiffOn.sub hf_c1 contDiffOn_const
  have hg_mono : StrictMonoOn g (Set.Ici 0) := fun x hx y hy hxy ↦
    sub_lt_sub_right (hf_mono hx hy hxy) (f 0)
  have hderiv_g : ∀ x ∈ Set.Ioc 0 b, deriv g x = deriv f x := fun x _ ↦ by
    change deriv (fun t ↦ f t - f 0) x = deriv f x
    rw [deriv_sub_const]
  have hfin : ∫⁻ x in Set.Ioc 0 b, ENNReal.ofReal (deriv f x) = ENNReal.ofReal (f b - f 0) := by
    rw [setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦
      congrArg ENNReal.ofReal (hderiv_g x hx).symm]
    exact lintegral_deriv_Ioc_eq hg0 hg_cont hg_c1 hg_mono hb
  change ∫⁻ x in Set.Ioc 0 b, ENNReal.ofReal (deriv f x) < ⊤
  rw [hfin]
  exact ENNReal.ofReal_lt_top

/-- One-dimensional Lebesgue change of variables on `(a, b]` along a strictly increasing function
`f` continuous on `[0, ∞)` and `C¹` on `(0, ∞)`. -/
lemma lintegral_Ioc_deriv_mul_eq {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_mono : StrictMonoOn f (Set.Ici 0))
    {φ : ℝ → ℝ≥0∞} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (deriv f x) * φ (f x) =
      ∫⁻ y in Set.Ioc (f a) (f b), φ y := by
  have hsub : Set.Ioc a b ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_le_of_lt ha hx.1
  have hderiv : ∀ x ∈ Set.Ioc a b, HasDerivWithinAt f (deriv f x) (Set.Ioc a b) x := fun x hx ↦
    hasDerivWithinAt_of_contDiffOn hf_c1 hsub hx
  have hinj : InjOn f (Set.Ioc a b) := hf_mono.injOn.mono (hsub.trans Ioi_subset_Ici_self)
  have heq : ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (deriv f x) * φ (f x) =
      ∫⁻ x in Set.Ioc a b, ENNReal.ofReal |deriv f x| * φ (f x) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [abs_of_nonneg (deriv_nonneg_of_strictMonoOn hf_mono (hsub hx))]
  rw [heq, ← MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc hderiv hinj]
  have himg : f '' Set.Ioc a b = Set.Ioc (f a) (f b) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hf_mono (mem_Ici.mpr ha) (mem_Ici.mpr (hsub hx).le) hx.1,
        hf_mono.monotoneOn (mem_Ici.mpr (hsub hx).le) (mem_Ici.mpr (ha.trans hab)) hx.2⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hab
        (hf_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))) ⟨hy.1.le, hy.2⟩
      refine ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ ?_, hx.2⟩, rfl⟩
      rw [h] at hy; exact hy.1.false
  rw [himg]

/-- Bochner integral of `deriv f` on `(0, b]` equals `f b` when `f 0 = 0`, `f` is continuous and
strictly increasing on `[0, ∞)`, and `f` is `C¹` on `(0, ∞)`. -/
lemma integral_deriv_Ioc_eq {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_mono : StrictMonoOn f (Set.Ici 0))
    {b : ℝ} (hb : 0 ≤ b) :
    ∫ x in Set.Ioc 0 b, deriv f x = f b := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 b)] deriv f :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
      deriv_nonneg_of_strictMonoOn hf_mono hx.1
  have hm := (integrableOn_deriv_Ioc hf_cont hf_c1 hf_mono hb).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hm,
    lintegral_deriv_Ioc_eq hf0 hf_cont hf_c1 hf_mono hb]
  have hfb : 0 ≤ f b :=
    hf0 ▸ hf_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hb) hb
  exact ENNReal.toReal_ofReal hfb

end ChangeOfVar

end Papers.arxiv_1009_2375
