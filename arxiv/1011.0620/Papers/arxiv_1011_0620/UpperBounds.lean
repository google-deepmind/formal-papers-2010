module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manu Basavaraju, L. Sunil Chandran,
   Deepak Rajendraprasad, and Arunselvan Ramaswamy, "Rainbow Connection Number and Radius",
   arXiv:1011.0620, https://arxiv.org/abs/1011.0620. Original paper copyright (c) 2010
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1011_0620.DominationGrowth

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Upper Bounds on Rainbow Connection Number for Bridgeless Graphs

This module formalizes all upper bounds in Section 2 of Basavaraju, Chandran, Rajendraprasad, and
Ramaswamy, *Rainbow Connection Number and Radius* (`arXiv:1011.0620`, inside
`namespace Papers.arxiv_1011_0620`), on top of `Papers.arxiv_1011_0620.DominationGrowth`:

1. **General domination-growth iteration
   (`IsBridgeless.rainbowConnectionNumber_le_sum_min_iso`,
   `IsBridgeless.rainbowConnectionNumber_le_rad_mul_iso`)**:
   - Starting from any connected `k`-step dominating set `D^k` (`G.induce D^k` rainbow-connected),
     repeatedly applies `IsBridgeless.exists_domination_growth` down to `k = 0`
     (`D^0 = Set.univ`), yielding
     `G.rainbowConnectionNumber ≤ ∑ i ∈ Finset.Icc 1 G.radius.toNat, min (2 * i + 1) (iso G)`
     and `G.rainbowConnectionNumber ≤ G.radius.toNat * iso G`
     (plus `toNat` forms and `G.eccent u` forms).
2. **Radius bound (`IsBridgeless.rainbowConnectionNumber_le_rad_mul_add_two`)**:
   - Proves `G.rainbowConnectionNumber ≤ G.radius.toNat * (G.radius.toNat + 2)` by comparing
     `min (2 * i + 1) (iso G)` with `2 * i + 1` and evaluating
     `∑ i ∈ Finset.Icc 1 r, (2 * i + 1) = r * (r + 2)`.
3. **Chordality and chordal-graph bounds
   (`IsBridgeless.rainbowConnectionNumber_le_sum_min_chordality`,
   `IsBridgeless.rainbowConnectionNumber_le_rad_mul_chordality`,
   `IsBridgeless.rainbowConnectionNumber_le_three_mul_rad_of_isChordal`)**:
   - Uses `iso G ≤ chordality G` and `G.IsChordal ↔ chordality G ≤ 3` to establish
     `G.rainbowConnectionNumber ≤ ∑ i ∈ Finset.Icc 1 G.radius.toNat, min (2 * i + 1)
     (chordality G) ≤ G.radius.toNat * chordality G`, and
     `G.rainbowConnectionNumber ≤ 3 * G.radius.toNat` for bridgeless chordal graphs.
4. **Concrete witnesses (`cycleGraph_four_upperBound_witness`,
   `completeGraph_three_upperBound_witness`)**:
   - Verifies all upper bounds on `cycleGraph 4` (`rad = 2`, `iso = 4`, `rc = 2 ≤ 7 ≤ 8 = r*(r+2)`)
     and `⊤ : SimpleGraph (Fin 3)` (`IsChordal`, `rad = 1`, `rc = 1 ≤ 3 * 1`).

## Main declarations

- `IsBridgeless.rainbowConnectionNumber_le_sum_min_iso`
- `IsBridgeless.rainbowConnectionNumber_le_rad_mul_iso`
- `IsBridgeless.toNat_rainbowConnectionNumber_le_sum_min_iso`
- `IsBridgeless.toNat_rainbowConnectionNumber_le_rad_mul_iso`
- `IsBridgeless.rainbowConnectionNumber_le_sum_min_iso_of_eccent`
- `IsBridgeless.rainbowConnectionNumber_le_mul_add_two_of_eccent`
- `IsBridgeless.rainbowConnectionNumber_le_rad_mul_add_two`
- `IsBridgeless.toNat_rainbowConnectionNumber_le_rad_mul_add_two`
- `IsBridgeless.rainbowConnectionNumber_le_sum_min_chordality`
- `IsBridgeless.rainbowConnectionNumber_le_rad_mul_chordality`
- `IsBridgeless.toNat_rainbowConnectionNumber_le_rad_mul_chordality`
- `IsBridgeless.rainbowConnectionNumber_le_three_mul_rad_of_isChordal`
- `cycleGraph_four_upperBound_witness`
- `completeGraph_three_upperBound_witness`

## Source correspondence

Corresponds to `main.tex` (Section 2):
- Theorem 4 (upper-bound half):
  `IsBridgeless.rainbowConnectionNumber_le_sum_min_iso`,
  `IsBridgeless.rainbowConnectionNumber_le_rad_mul_iso`.
- Corollary 5 (upper-bound half):
  `IsBridgeless.rainbowConnectionNumber_le_rad_mul_add_two`.
- Corollary 7 (upper-bound half and chordal specialization):
  `IsBridgeless.rainbowConnectionNumber_le_sum_min_chordality`,
  `IsBridgeless.rainbowConnectionNumber_le_rad_mul_chordality`, and
  `IsBridgeless.rainbowConnectionNumber_le_three_mul_rad_of_isChordal`.
-/

@[expose] public section

namespace Papers.arxiv_1011_0620

open SimpleGraph

/-! ### 1. Iteration Helpers and Algebraic Identities -/

section Helpers

private lemma rainbowConnectionNumber_induce_univ_eq {V : Type*} (G : SimpleGraph V) :
    (G.induce (Set.univ : Set V)).rainbowConnectionNumber = G.rainbowConnectionNumber :=
  let e : G.induce (Set.univ : Set V) ≃g G :=
    { toEquiv := Equiv.Set.univ V
      map_rel_iff' := Iff.rfl }
  e.rainbowConnectionNumber_eq

private lemma sum_icc_two_mul_add_one (r : ℕ) :
    ∑ i ∈ Finset.Icc 1 r, (2 * i + 1) = r * (r + 2) := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot, ih]
    ring

private lemma exists_domination_growth_iter {V : Type*} {G : SimpleGraph V} [Finite V]
    (hbr : IsBridgeless G) :
    ∀ (k : ℕ) (Dk : Set V), G.IsConnectedStepDominatingSet k Dk →
      G.rainbowConnectionNumber ≤
        (G.induce Dk).rainbowConnectionNumber +
          ((∑ i ∈ Finset.Icc 1 k, min (2 * i + 1) (iso G) : ℕ) : ℕ∞)
  | 0, D0, hD0 => by
    have huniv : D0 = Set.univ := (G.isStepDominatingSet_zero_iff D0).mp hD0.2
    subst huniv
    rw [Finset.Icc_eq_empty_of_lt (by decide), Finset.sum_empty, Nat.cast_zero, add_zero,
      rainbowConnectionNumber_induce_univ_eq]
  | k + 1, Dk, hDk => by
    obtain ⟨D', _, hD', hrc'⟩ := hbr.exists_domination_growth (by omega) hDk
    have hih := exists_domination_growth_iter hbr k D' hD'
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    calc G.rainbowConnectionNumber
        ≤ (G.induce D').rainbowConnectionNumber +
            ((∑ i ∈ Finset.Icc 1 k, min (2 * i + 1) (iso G) : ℕ) : ℕ∞) := hih
      _ ≤ ((G.induce Dk).rainbowConnectionNumber +
            ((min (2 * (k + 1) + 1) (iso G) : ℕ) : ℕ∞)) +
            ((∑ i ∈ Finset.Icc 1 k, min (2 * i + 1) (iso G) : ℕ) : ℕ∞) :=
          add_le_add_left hrc' _
      _ = (G.induce Dk).rainbowConnectionNumber +
            ((∑ i ∈ Finset.Icc 1 (k + 1), min (2 * i + 1) (iso G) : ℕ) : ℕ∞) := by
          rw [hsplit, Finset.sum_insert hnot, Nat.cast_add, add_assoc]

end Helpers

/-! ### 2. General Bound in Terms of Radius and Isometric Cycle Number -/

section GeneralUpperBound

variable {V : Type*} {G : SimpleGraph V}

/-- Upper bound given a vertex `u` with eccentricity bound `G.eccent u ≤ k`: for a finite
bridgeless graph `G`,
`G.rainbowConnectionNumber ≤ ∑ i ∈ Finset.Icc 1 k, min (2 * i + 1) (iso G)`. -/
theorem IsBridgeless.rainbowConnectionNumber_le_sum_min_iso_of_eccent [Finite V]
    (hbr : IsBridgeless G) {u : V} {k : ℕ} (hk : G.eccent u ≤ k) :
    G.rainbowConnectionNumber ≤
      ((∑ i ∈ Finset.Icc 1 k, min (2 * i + 1) (iso G) : ℕ) : ℕ∞) := by
  have hDk := isConnectedStepDominatingSet_singleton_of_eccent_le hk
  have hrc := exists_domination_growth_iter hbr k {u} hDk
  have hzero : (G.induce ({u} : Set V)).rainbowConnectionNumber = 0 :=
    rainbowConnectionNumber_eq_zero_of_subsingleton _
  simpa [hzero] using hrc

/-- Theorem 4 (upper bound): for every finite bridgeless graph `G`,
`G.rainbowConnectionNumber ≤ ∑ i ∈ Finset.Icc 1 G.radius.toNat, min (2 * i + 1) (iso G)`. -/
theorem IsBridgeless.rainbowConnectionNumber_le_sum_min_iso [Finite V] (hbr : IsBridgeless G) :
    G.rainbowConnectionNumber ≤
      ((∑ i ∈ Finset.Icc 1 G.radius.toNat, min (2 * i + 1) (iso G) : ℕ) : ℕ∞) := by
  obtain ⟨u, hu_ctr, _⟩ := hbr.connected.exists_mem_center_toNat_eccent_eq
  have hu : G.eccent u ≤ G.radius.toNat := by
    change G.eccent u = G.radius at hu_ctr
    rw [hu_ctr, hbr.connected.coe_toNat_radius]
  exact hbr.rainbowConnectionNumber_le_sum_min_iso_of_eccent hu

/-- Corollary of Theorem 4 (`\le G.radius.toNat * iso G`): for every finite
bridgeless graph `G`, `G.rainbowConnectionNumber ≤ G.radius.toNat * iso G`. -/
theorem IsBridgeless.rainbowConnectionNumber_le_rad_mul_iso [Finite V] (hbr : IsBridgeless G) :
    G.rainbowConnectionNumber ≤ ((G.radius.toNat * iso G : ℕ) : ℕ∞) := by
  refine hbr.rainbowConnectionNumber_le_sum_min_iso.trans (Nat.cast_le.mpr ?_)
  calc ∑ i ∈ Finset.Icc 1 G.radius.toNat, min (2 * i + 1) (iso G)
      ≤ ∑ _i ∈ Finset.Icc 1 G.radius.toNat, iso G :=
        Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
    _ = G.radius.toNat * iso G := by simp

/-- Natural-number form of Theorem 4 (sum bound). -/
theorem IsBridgeless.toNat_rainbowConnectionNumber_le_sum_min_iso [Finite V]
    (hbr : IsBridgeless G) :
    G.rainbowConnectionNumber.toNat ≤
      ∑ i ∈ Finset.Icc 1 G.radius.toNat, min (2 * i + 1) (iso G) := by
  have hle := hbr.rainbowConnectionNumber_le_sum_min_iso
  rwa [← ENat.natCast_toNat hbr.rainbowConnectionNumber_ne_top, Nat.cast_le] at hle

/-- Natural-number form of Theorem 4 (`\le G.radius.toNat * iso G`). -/
theorem IsBridgeless.toNat_rainbowConnectionNumber_le_rad_mul_iso [Finite V]
    (hbr : IsBridgeless G) :
    G.rainbowConnectionNumber.toNat ≤ G.radius.toNat * iso G := by
  have hle := hbr.rainbowConnectionNumber_le_rad_mul_iso
  rwa [← ENat.natCast_toNat hbr.rainbowConnectionNumber_ne_top, Nat.cast_le] at hle

end GeneralUpperBound

/-! ### 3. Radius Bound (`r * (r + 2)`) -/

section RadiusUpperBound

variable {V : Type*} {G : SimpleGraph V}

/-- Upper bound for an arbitrary starting vertex of eccentricity at most `k`:
`G.rainbowConnectionNumber ≤ k * (k + 2)` for every finite bridgeless graph `G`. -/
theorem IsBridgeless.rainbowConnectionNumber_le_mul_add_two_of_eccent [Finite V]
    (hbr : IsBridgeless G) {u : V} {k : ℕ} (hk : G.eccent u ≤ k) :
    G.rainbowConnectionNumber ≤ ((k * (k + 2) : ℕ) : ℕ∞) := by
  refine (hbr.rainbowConnectionNumber_le_sum_min_iso_of_eccent hk).trans (Nat.cast_le.mpr ?_)
  calc ∑ i ∈ Finset.Icc 1 k, min (2 * i + 1) (iso G)
      ≤ ∑ i ∈ Finset.Icc 1 k, (2 * i + 1) :=
        Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
    _ = k * (k + 2) := sum_icc_two_mul_add_one k

/-- Corollary 5 (upper bound): for every finite bridgeless graph `G`,
`G.rainbowConnectionNumber ≤ G.radius.toNat * (G.radius.toNat + 2)`. -/
theorem IsBridgeless.rainbowConnectionNumber_le_rad_mul_add_two [Finite V]
    (hbr : IsBridgeless G) :
    G.rainbowConnectionNumber ≤ ((G.radius.toNat * (G.radius.toNat + 2) : ℕ) : ℕ∞) := by
  obtain ⟨u, hu_ctr, _⟩ := hbr.connected.exists_mem_center_toNat_eccent_eq
  have hu : G.eccent u ≤ G.radius.toNat := by
    change G.eccent u = G.radius at hu_ctr
    rw [hu_ctr, hbr.connected.coe_toNat_radius]
  exact hbr.rainbowConnectionNumber_le_mul_add_two_of_eccent hu

/-- Natural-number form of Corollary 5:
`G.rainbowConnectionNumber.toNat ≤ G.radius.toNat * (G.radius.toNat + 2)`. -/
theorem IsBridgeless.toNat_rainbowConnectionNumber_le_rad_mul_add_two [Finite V]
    (hbr : IsBridgeless G) :
    G.rainbowConnectionNumber.toNat ≤ G.radius.toNat * (G.radius.toNat + 2) := by
  have hle := hbr.rainbowConnectionNumber_le_rad_mul_add_two
  rwa [← ENat.natCast_toNat hbr.rainbowConnectionNumber_ne_top, Nat.cast_le] at hle

end RadiusUpperBound

/-! ### 4. Chordality and Chordal Graph Bounds -/

section ChordalityUpperBound

variable {V : Type*} {G : SimpleGraph V}

/-- Corollary 7 (sum bound): for every finite bridgeless graph `G`,
`G.rainbowConnectionNumber ≤ ∑ i ∈ Finset.Icc 1 G.radius.toNat, min (2 * i + 1) (chordality G)`.
-/
theorem IsBridgeless.rainbowConnectionNumber_le_sum_min_chordality [Finite V]
    (hbr : IsBridgeless G) :
    G.rainbowConnectionNumber ≤
      ((∑ i ∈ Finset.Icc 1 G.radius.toNat, min (2 * i + 1) (chordality G) : ℕ) : ℕ∞) := by
  refine hbr.rainbowConnectionNumber_le_sum_min_iso.trans (Nat.cast_le.mpr ?_)
  exact Finset.sum_le_sum fun i _ ↦ min_le_min_left (2 * i + 1) (iso_le_chordality G)

/-- Corollary 7 (product bound): for every finite bridgeless graph `G`,
`G.rainbowConnectionNumber ≤ G.radius.toNat * chordality G`. -/
theorem IsBridgeless.rainbowConnectionNumber_le_rad_mul_chordality [Finite V]
    (hbr : IsBridgeless G) :
    G.rainbowConnectionNumber ≤ ((G.radius.toNat * chordality G : ℕ) : ℕ∞) := by
  refine hbr.rainbowConnectionNumber_le_rad_mul_iso.trans (Nat.cast_le.mpr ?_)
  exact Nat.mul_le_mul_left G.radius.toNat (iso_le_chordality G)

/-- Natural-number form of Corollary 7 (`\le G.radius.toNat * chordality G`). -/
theorem IsBridgeless.toNat_rainbowConnectionNumber_le_rad_mul_chordality [Finite V]
    (hbr : IsBridgeless G) :
    G.rainbowConnectionNumber.toNat ≤ G.radius.toNat * chordality G := by
  have hle := hbr.rainbowConnectionNumber_le_rad_mul_chordality
  rwa [← ENat.natCast_toNat hbr.rainbowConnectionNumber_ne_top, Nat.cast_le] at hle

/-- Specialization of Corollary 7 to chordal graphs: every finite bridgeless chordal
graph satisfies `G.rainbowConnectionNumber ≤ 3 * G.radius.toNat`. -/
theorem IsBridgeless.rainbowConnectionNumber_le_three_mul_rad_of_isChordal [Finite V]
    (hbr : IsBridgeless G) (hch : G.IsChordal) :
    G.rainbowConnectionNumber ≤ ((3 * G.radius.toNat : ℕ) : ℕ∞) := by
  refine hbr.rainbowConnectionNumber_le_rad_mul_chordality.trans (Nat.cast_le.mpr ?_)
  have hle : chordality G ≤ 3 := (isChordal_iff_chordality_le_three G).mp hch
  rw [Nat.mul_comm 3 G.radius.toNat]
  exact Nat.mul_le_mul_left G.radius.toNat hle

end ChordalityUpperBound

/-! ### 5. Concrete Graph Witnesses -/

section Witnesses

/-- Concrete witness verifying the general, radius, and chordality upper bounds on `cycleGraph 4`
(`rad = 2`, `iso = 4`, `chordality = 4`). -/
theorem cycleGraph_four_upperBound_witness :
    let G := cycleGraph 4
    IsBridgeless G ∧
      G.radius.toNat = 2 ∧
      G.rainbowConnectionNumber ≤
        ((∑ i ∈ Finset.Icc 1 G.radius.toNat, min (2 * i + 1) (iso G) : ℕ) : ℕ∞) ∧
      G.rainbowConnectionNumber ≤ ((G.radius.toNat * (G.radius.toNat + 2) : ℕ) : ℕ∞) ∧
      G.rainbowConnectionNumber ≤ ((G.radius.toNat * chordality G : ℕ) : ℕ∞) := by
  intro G
  have hbr := isBridgeless_cycleGraph_four
  exact ⟨hbr, toNat_radius_cycleGraph (by decide), hbr.rainbowConnectionNumber_le_sum_min_iso,
    hbr.rainbowConnectionNumber_le_rad_mul_add_two,
    hbr.rainbowConnectionNumber_le_rad_mul_chordality⟩

/-- Concrete witness verifying the bridgeless chordal upper bound on `K₃`
(`IsBridgeless`, `IsChordal`, `rad = 1`, `rc = 1 ≤ 3 * rad`). -/
theorem completeGraph_three_upperBound_witness :
    let G := (⊤ : SimpleGraph (Fin 3))
    IsBridgeless G ∧ G.IsChordal ∧
      G.rainbowConnectionNumber ≤ ((3 * G.radius.toNat : ℕ) : ℕ∞) := by
  intro G
  have hbr : IsBridgeless G := by
    refine ⟨connected_top, fun e hbr ↦ ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := (hbr.reachable_iff_adj.mp (connected_top.preconnected u v)).ne
      obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by
        fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide
      have hadj1 : (G.deleteEdges {s(u, v)}).Adj u w := by
        refine deleteEdges_adj.mpr ⟨hwu.symm, fun h ↦ ?_⟩
        rcases Sym2.eq_iff.mp h with ⟨_, hvw⟩ | ⟨hvu, _⟩
        · exact hwv hvw
        · exact huv hvu
      have hadj2 : (G.deleteEdges {s(u, v)}).Adj w v := by
        refine deleteEdges_adj.mpr ⟨hwv, fun h ↦ ?_⟩
        rcases Sym2.eq_iff.mp h with ⟨hwu', _⟩ | ⟨_, hwu'⟩
        · exact hwu hwu'
        · exact huv hwu'.symm
      exact hbr (hadj1.reachable.trans hadj2.reachable)
  have hch : G.IsChordal := by
    intro u c hc hcl
    have hcard := hc.support_nodup.length_le_card
    rw [List.length_tail, c.length_support, Nat.add_sub_cancel, Fintype.card_fin] at hcard
    have h3 := hc.three_le_length
    omega
  exact ⟨hbr, hch, hbr.rainbowConnectionNumber_le_three_mul_rad_of_isChordal hch⟩

end Witnesses

end Papers.arxiv_1011_0620
