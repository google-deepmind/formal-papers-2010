module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Multidimensional
   Kruskal-Katona theorem", arXiv:1009.2375 (v2), https://arxiv.org/abs/1009.2375. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2375.CompressionRigidity
public import Papers.arxiv_1009_2375.SmoothLovasz
public import Papers.arxiv_1009_2375.OrthantVolume

/-!
# Lattice Boxes, Shadow-Volume Bridge, and Discrete-Cube Characterization

This module develops the geometric embedding `L ↦ L + [-1, 0]^d` (`latticeBoxUnion`) of finite
subsets `L ⊆ (ℕ+)^d` into `[0, ∞)^d`, bridges the smooth Lovász shadow lower bound `smoothLovasz`
with multidimensional set-family shadows (`tupleShadow`), and characterizes cube-shaped lattice-box
unions back to discrete product initial segments for Boris Bukh's multidimensional Kruskal–Katona
theorem (`arXiv:1009.2375v2`). All results are proved under standard Lean axioms.

## Main declarations

- `latticeBox`, `latticeBox_def`, `mem_latticeBox`, `isClosed_latticeBox`, `isCompact_latticeBox`,
  `volume_latticeBox`, `volume_latticeBox_inter_of_ne`, `closure_latticeBox_inter_posOrthant`:
  unit lattice boxes `∏ i, [a i - 1, a i]` indexed by `a : Fin d → ℕ+`.
- `latticeBoxUnion`, `latticeBoxUnion_def`, `mem_latticeBoxUnion`, `isClosed_latticeBoxUnion`,
  `isCompact_latticeBoxUnion`, `latticeBoxUnion_subset_orthantCube`,
  `isOrthantMonotone_latticeBoxUnion`, `volume_latticeBoxUnion`, `volume_real_latticeBoxUnion`,
  `closure_latticeBoxUnion_inter_posOrthant`, `latticeBoxUnion_eq_orthantCube`: union
  `⋃ a ∈ L, latticeBox a` corresponding to `L + [-1, 0]^d`, its orthant-monotonicity, volume `#L`,
  positive-orthant regularity, and cube rigidity.
- `smoothLovasz_image_latticeBoxUnion_subset`, `volume_smoothLovasz_image_latticeBoxUnion_le`,
  `volume_real_smoothLovasz_image_latticeBoxUnion_le`: shadow-volume bridge showing
  `smoothLovasz r '' latticeBoxUnion (tupleColexRanks n r ℱ)` embeds into the shadow's lattice-box
  union and has volume at most `#(tupleShadow ℱ)`.
- `eq_piFinset_colexInitSeg_of_tupleColexRanks_eq_piFinset_Iic`,
  `card_tupleShadow_piFinset_colexInitSeg`: identification of cube-indexed families with
  `Fintype.piFinset fun _ ↦ colexInitSeg n r m` and exact shadow cardinality formula.

## Source correspondence

From `kkmultidim.tex` (`arXiv:1009.2375v2`, lines 197–208):

- Lattice-box realization `M = L + [-1, 0]^d` of a monotone set `L ⊆ ℕ^d` with `vol(M) = |L|`:
  `latticeBox`, `latticeBoxUnion`, `isClosed_latticeBoxUnion`, `isOrthantMonotone_latticeBoxUnion`,
  `volume_latticeBoxUnion`, `volume_real_latticeBoxUnion`.
- Shadow-volume bridge `vol(LL_r(M)) ≤ |∂ ℱ|` using `LL_r(0) = 0` and `LL_r ≤ KK_r`:
  `smoothLovasz_image_latticeBoxUnion_subset`, `volume_smoothLovasz_image_latticeBoxUnion_le`,
  `volume_real_smoothLovasz_image_latticeBoxUnion_le`.
- Cube rigidity back to product initial segments: `latticeBoxUnion_eq_orthantCube`,
  `eq_piFinset_colexInitSeg_of_tupleColexRanks_eq_piFinset_Iic`,
  `card_tupleShadow_piFinset_colexInitSeg`.
-/

public section

namespace Papers.arxiv_1009_2375

open Finset MeasureTheory Set Topology
open scoped Topology ENNReal FinsetFamily

/-! ### 1. Unit Lattice Boxes `latticeBox` -/

section LatticeBox

/-- Unit lattice box `∏ i, [a i - 1, a i]` in `Fin d → ℝ` indexed by `a : Fin d → ℕ+`. -/
def latticeBox {d : ℕ} (a : Fin d → ℕ+) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.Icc ((a i : ℝ) - 1) (a i : ℝ)

/-- Definitional expansion of `latticeBox`. -/
theorem latticeBox_def {d : ℕ} (a : Fin d → ℕ+) :
    latticeBox a = Set.univ.pi fun i ↦ Set.Icc ((a i : ℝ) - 1) (a i : ℝ) := by
  rfl

/-- Membership characterization for `latticeBox a`. -/
@[simp, grind =]
theorem mem_latticeBox {d : ℕ} {a : Fin d → ℕ+} {x : Fin d → ℝ} :
    x ∈ latticeBox a ↔ ∀ i : Fin d, (a i : ℝ) - 1 ≤ x i ∧ x i ≤ (a i : ℝ) := by
  simp only [latticeBox_def, mem_univ_pi, Set.mem_Icc]

/-- Every lattice box `latticeBox a` is nonempty, containing its upper corner `i ↦ (a i : ℝ)`. -/
theorem coe_mem_latticeBox {d : ℕ} (a : Fin d → ℕ+) :
    (fun i : Fin d ↦ (a i : ℝ)) ∈ latticeBox a :=
  mem_latticeBox.mpr fun i ↦ ⟨by linarith, le_rfl⟩

/-- Every point of `latticeBox a` has nonnegative coordinates. -/
theorem nonneg_of_mem_latticeBox {d : ℕ} {a : Fin d → ℕ+} {x : Fin d → ℝ}
    (hx : x ∈ latticeBox a) (i : Fin d) : 0 ≤ x i := by
  have h1 : (1 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast (a i).pos
  linarith [(mem_latticeBox.mp hx i).1]

/-- Every unit lattice box `latticeBox a` is closed. -/
theorem isClosed_latticeBox {d : ℕ} (a : Fin d → ℕ+) : IsClosed (latticeBox a) := by
  rw [latticeBox_def]
  exact isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- Every unit lattice box `latticeBox a` is compact. -/
theorem isCompact_latticeBox {d : ℕ} (a : Fin d → ℕ+) : IsCompact (latticeBox a) := by
  rw [latticeBox_def]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every unit lattice box `latticeBox a` has Lebesgue measure `1`. -/
theorem volume_latticeBox {d : ℕ} (a : Fin d → ℕ+) : volume (latticeBox a) = 1 := by
  rw [latticeBox_def, MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

/-- Distinct lattice boxes `latticeBox a` and `latticeBox b` intersect in a Lebesgue null set. -/
theorem volume_latticeBox_inter_of_ne {d : ℕ} {a b : Fin d → ℕ+} (hab : a ≠ b) :
    volume (latticeBox a ∩ latticeBox b) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
  have hinter : latticeBox a ∩ latticeBox b =
      Set.univ.pi fun j ↦
        Set.Icc ((a j : ℝ) - 1) (a j : ℝ) ∩ Set.Icc ((b j : ℝ) - 1) (b j : ℝ) := by
    ext x
    simp [mem_latticeBox, forall_and]
  rw [hinter, MeasureTheory.volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [Set.Icc_inter_Icc, Real.volume_Icc]
  have hne_nat : (a i : ℕ) ≠ (b i : ℕ) := fun h ↦ hi (PNat.coe_inj.mp h)
  have hle : min (a i : ℝ) (b i : ℝ) ≤ max ((a i : ℝ) - 1) ((b i : ℝ) - 1) := by
    rcases Nat.lt_trichotomy (a i : ℕ) (b i : ℕ) with hlt | heq | hgt
    · have hreal : (a i : ℝ) ≤ (b i : ℝ) - 1 := by
        have hnat : (a i : ℕ) + 1 ≤ (b i : ℕ) := hlt
        have : ((a i : ℕ) : ℝ) + 1 ≤ ((b i : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      exact (min_le_left _ _).trans (hreal.trans (le_max_right _ _))
    · exact (hne_nat heq).elim
    · have hreal : (b i : ℝ) ≤ (a i : ℝ) - 1 := by
        have hnat : (b i : ℕ) + 1 ≤ (a i : ℕ) := hgt
        have : ((b i : ℕ) : ℝ) + 1 ≤ ((a i : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      exact (min_le_right _ _).trans (hreal.trans (le_max_left _ _))
  exact ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hle)

/-- Every unit lattice box equals the closure of its intersection with the open positive orthant
`posOrthant d`. -/
theorem closure_latticeBox_inter_posOrthant {d : ℕ} (a : Fin d → ℕ+) :
    closure (latticeBox a ∩ posOrthant d) = latticeBox a := by
  have hinter : latticeBox a ∩ posOrthant d =
      Set.univ.pi fun i ↦ Set.Icc ((a i : ℝ) - 1) (a i : ℝ) ∩ Set.Ioi 0 := by
    ext x
    simp only [mem_inter_iff, mem_latticeBox, mem_posOrthant, mem_univ_pi, Set.mem_Icc,
      Set.mem_Ioi, forall_and]
  rw [hinter, closure_pi_set, latticeBox_def]
  refine congrArg Set.univ.pi (funext fun i ↦ ?_)
  have h1 : (1 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast (a i).pos
  have hsub1 : Set.Ioc ((a i : ℝ) - 1) (a i : ℝ) ⊆
      Set.Icc ((a i : ℝ) - 1) (a i : ℝ) ∩ Set.Ioi 0 := fun y hy ↦ by
    rcases Set.mem_Ioc.mp hy with ⟨hy1, hy2⟩
    exact ⟨⟨hy1.le, hy2⟩, Set.mem_Ioi.mpr (by linarith)⟩
  have hsub2 : Set.Icc ((a i : ℝ) - 1) (a i : ℝ) ∩ Set.Ioi 0 ⊆
      Set.Icc ((a i : ℝ) - 1) (a i : ℝ) := inter_subset_left
  refine Subset.antisymm ?_ ?_
  · exact (closure_mono hsub2).trans_eq isClosed_Icc.closure_eq
  · exact (closure_Ioc (by linarith : (a i : ℝ) - 1 ≠ (a i : ℝ))).symm.trans_subset
      (closure_mono hsub1)

private lemma mem_Icc_pnatCeil_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    let b : ℕ+ := ⟨max 1 ⌈y⌉₊, by omega⟩
    (b : ℝ) - 1 ≤ y ∧ y ≤ (b : ℝ) := by
  intro b
  refine ⟨?_, (Nat.le_ceil y).trans (by exact_mod_cast (le_max_right 1 ⌈y⌉₊ : ⌈y⌉₊ ≤ (b : ℕ)))⟩
  by_cases hc : ⌈y⌉₊ ≤ 1
  · have hbi : (b : ℝ) = 1 := by exact_mod_cast (by simp [b, max_eq_left hc] : (b : ℕ) = 1)
    linarith
  · have hlt1 : 1 < ⌈y⌉₊ := Nat.lt_of_not_ge hc
    have hbi : (b : ℝ) = (⌈y⌉₊ : ℝ) := by
      exact_mod_cast (by simp [b, max_eq_right hlt1.le] : (b : ℕ) = ⌈y⌉₊)
    linarith [Nat.ceil_lt_add_one hy]

end LatticeBox

/-! ### 2. Lattice-Box Unions `latticeBoxUnion` -/

section LatticeBoxUnion

/-- Union `⋃ a ∈ L, latticeBox a` (`L + [-1, 0]^d`) associated with a finite subset
`L ⊆ (ℕ+)^d`. -/
def latticeBoxUnion {d : ℕ} (L : Finset (Fin d → ℕ+)) : Set (Fin d → ℝ) :=
  ⋃ a ∈ L, latticeBox a

/-- Definitional expansion of `latticeBoxUnion`. -/
theorem latticeBoxUnion_def {d : ℕ} (L : Finset (Fin d → ℕ+)) :
    latticeBoxUnion L = ⋃ a ∈ L, latticeBox a := by
  rfl

/-- Membership characterization for `latticeBoxUnion L`. -/
theorem mem_latticeBoxUnion {d : ℕ} {L : Finset (Fin d → ℕ+)} {x : Fin d → ℝ} :
    x ∈ latticeBoxUnion L ↔ ∃ a ∈ L, x ∈ latticeBox a := by
  simp only [latticeBoxUnion_def, mem_iUnion, exists_prop]

/-- Each constituent box `latticeBox a` for `a ∈ L` is a subset of `latticeBoxUnion L`. -/
theorem latticeBox_subset_latticeBoxUnion {d : ℕ} {L : Finset (Fin d → ℕ+)} {a : Fin d → ℕ+}
    (ha : a ∈ L) : latticeBox a ⊆ latticeBoxUnion L := fun _ hx ↦
  mem_latticeBoxUnion.mpr ⟨a, ha, hx⟩

/-- Every finite lattice-box union `latticeBoxUnion L` is closed. -/
theorem isClosed_latticeBoxUnion {d : ℕ} (L : Finset (Fin d → ℕ+)) :
    IsClosed (latticeBoxUnion L) := by
  rw [latticeBoxUnion_def]
  exact L.finite_toSet.isClosed_biUnion fun a _ ↦ isClosed_latticeBox a

/-- Every finite lattice-box union `latticeBoxUnion L` is compact. -/
theorem isCompact_latticeBoxUnion {d : ℕ} (L : Finset (Fin d → ℕ+)) :
    IsCompact (latticeBoxUnion L) := by
  rw [latticeBoxUnion_def]
  exact L.finite_toSet.isCompact_biUnion fun a _ ↦ isCompact_latticeBox a

/-- Every finite lattice-box union `latticeBoxUnion L` is contained in `orthantCube T d` whenever
all coordinates of elements in `L` are at most `T`. -/
theorem latticeBoxUnion_subset_orthantCube {d : ℕ} {L : Finset (Fin d → ℕ+)} {T : ℝ}
    (hT : ∀ a ∈ L, ∀ i : Fin d, (a i : ℝ) ≤ T) :
    latticeBoxUnion L ⊆ orthantCube T d := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := mem_latticeBoxUnion.mp hx
  rw [mem_orthantCube]
  intro i
  exact ⟨nonneg_of_mem_latticeBox hxa i, (mem_latticeBox.mp hxa i).2.trans (hT a ha i)⟩

/-- Every finite lattice-box union `latticeBoxUnion L` is contained in some `orthantCube T d` with
`0 ≤ T`. -/
theorem exists_latticeBoxUnion_subset_orthantCube {d : ℕ} (L : Finset (Fin d → ℕ+)) :
    ∃ T : ℝ, 0 ≤ T ∧ latticeBoxUnion L ⊆ orthantCube T d := by
  let supFn : (Fin d → ℕ+) → ℕ := fun a ↦ Finset.univ.sup fun i : Fin d ↦ (a i : ℕ)
  refine ⟨(L.sup supFn : ℕ), Nat.cast_nonneg _, latticeBoxUnion_subset_orthantCube fun a ha i ↦ ?_⟩
  have h1 : (a i : ℕ) ≤ supFn a :=
    Finset.le_sup (f := fun j : Fin d ↦ (a j : ℕ)) (Finset.mem_univ i)
  have h2 : supFn a ≤ L.sup supFn := Finset.le_sup (f := supFn) ha
  exact_mod_cast h1.trans h2

/-- If `L ⊆ (ℕ+)^d` is downward closed (`IsPnatMonotone L`), then `latticeBoxUnion L` is
orthant-monotone. -/
theorem isOrthantMonotone_latticeBoxUnion {d : ℕ} {L : Finset (Fin d → ℕ+)}
    (hL : IsPnatMonotone L) : IsOrthantMonotone (latticeBoxUnion L) := by
  rw [isOrthantMonotone_iff]
  refine ⟨?_, ?_⟩
  · intro x hx i
    obtain ⟨a, _, hxa⟩ := mem_latticeBoxUnion.mp hx
    exact nonneg_of_mem_latticeBox hxa i
  · intro x y hy hx0 hxy
    obtain ⟨a, haL, hya⟩ := mem_latticeBoxUnion.mp hy
    let b : Fin d → ℕ+ := fun i ↦ ⟨max 1 ⌈x i⌉₊, by omega⟩
    have hba : b ≤ a := fun i ↦ by
      change max 1 ⌈x i⌉₊ ≤ (a i : ℕ)
      exact max_le (a i).pos (Nat.ceil_le.mpr ((hxy i).trans (mem_latticeBox.mp hya i).2))
    have hbL : b ∈ L := (isPnatMonotone_def L).mp hL haL hba
    exact mem_latticeBoxUnion.mpr ⟨b, hbL, mem_latticeBox.mpr fun i ↦
      mem_Icc_pnatCeil_of_nonneg (hx0 i)⟩

/-- Lebesgue measure of `latticeBoxUnion L` equals the cardinality `#L` in `ℝ≥0∞`. -/
theorem volume_latticeBoxUnion {d : ℕ} (L : Finset (Fin d → ℕ+)) :
    volume (latticeBoxUnion L) = (#L : ℝ≥0∞) := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    have he : latticeBoxUnion (∅ : Finset (Fin d → ℕ+)) = ∅ := by
      ext x; simp [mem_latticeBoxUnion]
    simp [he]
  | @insert a s ha ih =>
    have hunion : latticeBoxUnion (insert a s) = latticeBox a ∪ latticeBoxUnion s := by
      ext x; simp [mem_latticeBoxUnion]
    have hinter_null : volume (latticeBox a ∩ latticeBoxUnion s) = 0 := by
      have hinter_eq : latticeBox a ∩ latticeBoxUnion s =
          ⋃ b ∈ s, (latticeBox a ∩ latticeBox b) := by
        ext x; simp [mem_latticeBoxUnion]
      rw [hinter_eq]
      exact (measure_biUnion_null_iff s.countable_toSet).mpr fun b hb ↦
        volume_latticeBox_inter_of_ne (fun hab ↦ ha (hab ▸ hb))
    rw [hunion, measure_union₀ (isClosed_latticeBoxUnion s).nullMeasurableSet hinter_null,
      volume_latticeBox, ih, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_comm]

/-- Real-valued Lebesgue measure of `latticeBoxUnion L` equals `(#L : ℝ)`. -/
theorem volume_real_latticeBoxUnion {d : ℕ} (L : Finset (Fin d → ℕ+)) :
    volume.real (latticeBoxUnion L) = (#L : ℝ) := by
  simp [Measure.real, volume_latticeBoxUnion]

/-- Every finite lattice-box union equals the closure of its intersection with `posOrthant d`. -/
theorem closure_latticeBoxUnion_inter_posOrthant {d : ℕ} (L : Finset (Fin d → ℕ+)) :
    closure (latticeBoxUnion L ∩ posOrthant d) = latticeBoxUnion L := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    have he : latticeBoxUnion (∅ : Finset (Fin d → ℕ+)) = ∅ := by
      ext x; simp [mem_latticeBoxUnion]
    simp [he]
  | @insert a s _ ih =>
    have hunion : latticeBoxUnion (insert a s) = latticeBox a ∪ latticeBoxUnion s := by
      ext x; simp [mem_latticeBoxUnion]
    rw [hunion, Set.union_inter_distrib_right, closure_union,
      closure_latticeBox_inter_posOrthant a, ih]

/-- For `1 ≤ d` and `0 < u`, if a monotone finite subset `L ⊆ (ℕ+)^d` satisfies
`latticeBoxUnion L = orthantCube u d`, then `u` is a positive integer `m : ℕ+` and
`L = Fintype.piFinset fun _ : Fin d ↦ Finset.Iic m`. -/
theorem latticeBoxUnion_eq_orthantCube {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : 0 < u)
    {L : Finset (Fin d → ℕ+)} (hL : IsPnatMonotone L)
    (heq : latticeBoxUnion L = orthantCube u d) :
    ∃ m : ℕ+, (m : ℝ) = u ∧ L = Fintype.piFinset fun _ : Fin d ↦ Finset.Iic m := by
  have hcorner : (fun _ : Fin d ↦ u) ∈ latticeBoxUnion L := by
    rw [heq, mem_orthantCube]
    exact fun _ ↦ ⟨hu.le, le_rfl⟩
  obtain ⟨a, haL, ha_mem⟩ := mem_latticeBoxUnion.mp hcorner
  have ha_sub : latticeBox a ⊆ orthantCube u d :=
    heq ▸ latticeBox_subset_latticeBoxUnion haL
  have ha_eq_u : ∀ i : Fin d, (a i : ℝ) = u := fun i ↦ by
    have h1 : u ≤ (a i : ℝ) := (mem_latticeBox.mp ha_mem i).2
    have h2 : (a i : ℝ) ≤ u := (mem_orthantCube.mp (ha_sub (coe_mem_latticeBox a)) i).2
    exact le_antisymm h2 h1
  let i₀ : Fin d := ⟨0, hd⟩
  let m : ℕ+ := a i₀
  have hm_eq : (m : ℝ) = u := ha_eq_u i₀
  have ha_eq_m : ∀ i : Fin d, a i = m := fun i ↦ by
    have hcoe : ((a i : ℕ) : ℝ) = ((m : ℕ) : ℝ) := (ha_eq_u i).trans hm_eq.symm
    exact PNat.coe_inj.mp (Nat.cast_injective hcoe)
  refine ⟨m, hm_eq, ?_⟩
  ext b
  rw [Fintype.mem_piFinset]
  constructor
  · intro hbL i
    have hb_sub : latticeBox b ⊆ orthantCube u d :=
      heq ▸ latticeBox_subset_latticeBoxUnion hbL
    have hb_le : ((b i : ℕ) : ℝ) ≤ ((m : ℕ) : ℝ) := by
      have hbu : (b i : ℝ) ≤ u := (mem_orthantCube.mp (hb_sub (coe_mem_latticeBox b)) i).2
      exact hbu.trans_eq hm_eq.symm
    exact Finset.mem_Iic.mpr (Subtype.coe_le_coe.mp (Nat.cast_le.mp hb_le))
  · intro hb_iic
    have hba : b ≤ a := fun i ↦ by
      rw [ha_eq_m i]
      exact Finset.mem_Iic.mp (hb_iic i)
    exact (isPnatMonotone_def L).mp hL haL hba

end LatticeBoxUnion

/-! ### 3. Shadow-Volume Bridge via `smoothLovasz` -/

section ShadowVolumeBridge

/-- For `2 ≤ r` and a colexicographically monotone `r`-uniform family `ℱ`, the coordinatewise
`smoothLovasz r`-image of `latticeBoxUnion (tupleColexRanks n r ℱ)` is contained in
`latticeBoxUnion (tupleColexRanks n (r - 1) (tupleShadow ℱ))`. -/
theorem smoothLovasz_image_latticeBoxUnion_subset {n d r : ℕ} (hr : 2 ≤ r)
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : IsTupleColexMonotone ℱ r) :
    (fun p : Fin d → ℝ ↦ fun i ↦ smoothLovasz r (p i)) ''
        latticeBoxUnion (tupleColexRanks n r ℱ) ⊆
      latticeBoxUnion (tupleColexRanks n (r - 1) (tupleShadow ℱ)) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha_ranks, hxa⟩ := mem_latticeBoxUnion.mp hx
  obtain ⟨S, hS_mem, rfl⟩ := mem_tupleColexRanks.mp ha_ranks
  let b : Fin d → ℕ+ := fun i ↦ ⟨max 1 ⌈smoothLovasz r (x i)⌉₊, by omega⟩
  have hb_box : (fun i : Fin d ↦ smoothLovasz r (x i)) ∈ latticeBox b :=
    mem_latticeBox.mpr fun i ↦ mem_Icc_pnatCeil_of_nonneg (smoothLovasz_nonneg hr (x i))
  have hb_ranks : b ∈ tupleColexRanks n (r - 1) (tupleShadow ℱ) := by
    rw [tupleColexRanks_tupleShadow_eq_pnatMclos (by omega : 1 ≤ r) hℱ, mem_pnatMclos]
    refine ⟨fun i ↦ kruskalKatonaPNat n r (colexRankPNat n r (S i)),
      mem_image.mpr ⟨fun i ↦ colexRankPNat n r (S i),
        mem_tupleColexRanks.mpr ⟨S, hS_mem, rfl⟩, rfl⟩, fun i ↦ ?_⟩
    have hSi_card : #(S i) = r := isTupleSized_iff.mp hℱ.sized hS_mem i
    have hrn : r ≤ n := by
      calc r = #(S i) := hSi_card.symm
        _ ≤ #(Finset.univ : Finset (Fin n)) := Finset.card_le_univ (S i)
        _ = n := Fintype.card_fin n
    have ha_le : (colexRankPNat n r (S i) : ℕ) ≤ n.choose r := colexRankPNat_le_choose hSi_card
    have hcard_init : #(colexInitSeg n r (colexRankPNat n r (S i))) =
        (colexRankPNat n r (S i) : ℕ) :=
      card_colexInitSeg_of_le ha_le
    have hlov_le : smoothLovasz r (colexRankPNat n r (S i) : ℝ) ≤
        (kruskalKatonaNat n r (colexRankPNat n r (S i)) : ℝ) := by
      have hbound := smoothLovasz_card_le_card_shadow hr
        (sized_colexInitSeg n r (colexRankPNat n r (S i)))
      rwa [hcard_init, ← kruskalKatonaNat_def] at hbound
    have hx_nonneg : 0 ≤ x i := nonneg_of_mem_latticeBox hxa i
    have hrank_nonneg : (0 : ℝ) ≤ (colexRankPNat n r (S i) : ℝ) := Nat.cast_nonneg _
    have hmono := (smoothLovasz_monotone_nonneg hr) (mem_Ici.mpr hx_nonneg)
      (mem_Ici.mpr hrank_nonneg) (mem_latticeBox.mp hxa i).2
    have hceil_le : ⌈smoothLovasz r (x i)⌉₊ ≤ kruskalKatonaNat n r (colexRankPNat n r (S i)) :=
      Nat.ceil_le.mpr (hmono.trans hlov_le)
    change (b i : ℕ) ≤ (kruskalKatonaPNat n r (colexRankPNat n r (S i)) : ℕ)
    rw [kruskalKatonaPNat_coe (by omega : 1 ≤ r) hrn]
    exact max_le (kruskalKatonaNat_pos (by omega : 1 ≤ r) hrn (colexRankPNat n r (S i)).pos)
      hceil_le
  exact mem_latticeBoxUnion.mpr ⟨b, hb_ranks, hb_box⟩

/-- For `2 ≤ r` and a colexicographically monotone `r`-uniform family `ℱ`, the Lebesgue measure
of `smoothLovasz r '' latticeBoxUnion (tupleColexRanks n r ℱ)` is at most `#(tupleShadow ℱ)` in
`ℝ≥0∞`. -/
theorem volume_smoothLovasz_image_latticeBoxUnion_le {n d r : ℕ} (hr : 2 ≤ r)
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : IsTupleColexMonotone ℱ r) :
    volume ((fun p : Fin d → ℝ ↦ fun i ↦ smoothLovasz r (p i)) ''
        latticeBoxUnion (tupleColexRanks n r ℱ)) ≤
      (#(tupleShadow ℱ) : ℝ≥0∞) := by
  refine (measure_mono (smoothLovasz_image_latticeBoxUnion_subset hr hℱ)).trans_eq ?_
  rw [volume_latticeBoxUnion, card_tupleColexRanks hℱ.sized.tupleShadow]

/-- For `2 ≤ r` and a colexicographically monotone `r`-uniform family `ℱ`, the real-valued
Lebesgue measure of `smoothLovasz r '' latticeBoxUnion (tupleColexRanks n r ℱ)` is at most
`(#(tupleShadow ℱ) : ℝ)`. -/
theorem volume_real_smoothLovasz_image_latticeBoxUnion_le {n d r : ℕ} (hr : 2 ≤ r)
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : IsTupleColexMonotone ℱ r) :
    volume.real ((fun p : Fin d → ℝ ↦ fun i ↦ smoothLovasz r (p i)) ''
        latticeBoxUnion (tupleColexRanks n r ℱ)) ≤
      (#(tupleShadow ℱ) : ℝ) := by
  have hle := ENNReal.toReal_mono (ENNReal.natCast_ne_top #(tupleShadow ℱ))
    (volume_smoothLovasz_image_latticeBoxUnion_le hr hℱ)
  simpa [Measure.real] using hle

end ShadowVolumeBridge

/-! ### 4. Discrete-Cube Family Characterization -/

section DiscreteCubeFamily

/-- If an `r`-uniform family `ℱ` on `Fin n` has colex-rank image equal to the discrete cube
`∏ _, Finset.Iic m` with `(m : ℕ) ≤ n.choose r`, then `ℱ` itself is the product of initial
segments `∏ _, colexInitSeg n r m`. -/
theorem eq_piFinset_colexInitSeg_of_tupleColexRanks_eq_piFinset_Iic {n d r : ℕ}
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : IsTupleSized ℱ r) {m : ℕ+}
    (hm : (m : ℕ) ≤ n.choose r)
    (hL : tupleColexRanks n r ℱ = Fintype.piFinset fun _ : Fin d ↦ Finset.Iic m) :
    ℱ = Fintype.piFinset fun _ : Fin d ↦ colexInitSeg n r m := by
  have hsub : ℱ ⊆ Fintype.piFinset fun _ : Fin d ↦ colexInitSeg n r m := by
    intro S hS
    rw [Fintype.mem_piFinset]
    intro i
    have hS_ranks : (fun j ↦ colexRankPNat n r (S j)) ∈
        Fintype.piFinset fun _ : Fin d ↦ Finset.Iic m := by
      rw [← hL, mem_tupleColexRanks]
      exact ⟨S, hS, rfl⟩
    rw [Fintype.mem_piFinset] at hS_ranks
    have hmem : colexRankPNat n r (S i) ∈ Finset.Iic m := hS_ranks i
    simp only [Finset.mem_Iic] at hmem
    exact (colexRankPNat_le_iff_mem_colexInitSeg (isTupleSized_iff.mp hℱ hS i)).mp
      (Subtype.coe_le_coe.mpr hmem)
  have hcard_ℱ : #ℱ = (m : ℕ) ^ d := by
    have hIic : Finset.Iic m = Finset.Icc (1 : ℕ+) m := by
      ext x; simp
    rw [← card_tupleColexRanks hℱ, hL, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hIic, PNat.card_Icc]
    simp
  have hcard_prod : #(Fintype.piFinset fun _ : Fin d ↦ colexInitSeg n r m) = (m : ℕ) ^ d := by
    rw [Fintype.card_piFinset, card_colexInitSeg_of_le hm, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  exact eq_of_subset_of_card_le hsub (by rw [hcard_ℱ, hcard_prod])

/-- The multidimensional shadow of a Cartesian product `Fintype.piFinset fun _ : Fin d ↦ 𝒜`
equals the Cartesian product `Fintype.piFinset fun _ : Fin d ↦ ∂ 𝒜`. -/
theorem tupleShadow_piFinset_eq {α : Type*} [DecidableEq α] (d : ℕ) (𝒜 : Finset (Finset α)) :
    tupleShadow (Fintype.piFinset fun _ : Fin d ↦ 𝒜) =
      Fintype.piFinset fun _ : Fin d ↦ ∂ 𝒜 := by
  ext S'
  rw [mem_tupleShadow_iff, Fintype.mem_piFinset]
  constructor
  · rintro ⟨S, hS, hx⟩ i
    rw [Fintype.mem_piFinset] at hS
    obtain ⟨x, hxmem, hS'i⟩ := hx i
    exact mem_shadow_iff.mpr ⟨S i, hS i, x, hxmem, hS'i.symm⟩
  · intro hS'
    have hex : ∀ i : Fin d, ∃ A ∈ 𝒜, ∃ x ∈ A, S' i = A.erase x := fun i ↦ by
      obtain ⟨A, hA, x, hx, heq⟩ := mem_shadow_iff.mp (hS' i)
      exact ⟨A, hA, x, hx, heq.symm⟩
    choose S hS x hx heq using hex
    exact ⟨S, Fintype.mem_piFinset.mpr hS, fun i ↦ ⟨x i, hx i, heq i⟩⟩

/-- For `(m : ℕ) ≤ n.choose r`, the multidimensional shadow of the product
`Fintype.piFinset fun _ : Fin d ↦ colexInitSeg n r m` has cardinality
`(kruskalKatonaNat n r m) ^ d`. -/
theorem card_tupleShadow_piFinset_colexInitSeg {n d r : ℕ} {m : ℕ+}
    (hm : (m : ℕ) ≤ n.choose r) :
    #(tupleShadow (Fintype.piFinset fun _ : Fin d ↦ colexInitSeg n r m)) =
      (kruskalKatonaNat n r m) ^ d := by
  have _ : (colexInitSeg n r m).Nonempty :=
    card_pos.mp (by rw [card_colexInitSeg_of_le hm]; exact m.pos)
  rw [tupleShadow_piFinset_eq d (colexInitSeg n r m), Fintype.card_piFinset, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← kruskalKatonaNat_def]

end DiscreteCubeFamily

end Papers.arxiv_1009_2375
