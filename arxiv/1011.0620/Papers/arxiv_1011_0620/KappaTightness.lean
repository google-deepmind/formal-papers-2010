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

public import Papers.arxiv_1011_0620.KappaTightExamples

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tightness of the Radius Bound for $\kappa$-Vertex-Connected Graphs

This module completes the formalization of Example 6 and Figure 2
from Basavaraju, Chandran, Rajendraprasad, and Ramaswamy, *Rainbow Connection Number and Radius*
(`arXiv:1011.0620`, `L231–303`), proving exact radius and rainbow connection number for
`kappaTightGraph r κ m`:

1. **Metric and radius (`rad_kappaTightGraph`)**:
   - Constructs shortcut-plus-layer walks showing `eccent (sharedVert ⟨0, hκ⟩) ≤ r`.
   - Defines the 1-Lipschitz layer potential `kappaLayerPotential` and proves `r ≤ eccent z` for
     every vertex `z`, yielding `(kappaTightGraph r κ m).radius.toNat = r` for `r ≥ 1`, `κ ≥ 1`,
     `m ≥ 1`.
2. **Rainbow connection tightness (`rainbowConnectionNumber_kappaTightGraph`)**:
   - Combines `IsBridgeless.rainbowConnectionNumber_le_rad_mul_add_two` with a pigeonhole
     argument on shortcut edge colorings across the `(r * (r + 2)) ^ r + 1` copies, splitting a
     rainbow walk between matching copies at `V_0` and extracting `∑ i : Fin r, (2 * (r - i) + 1)
     = r * (r + 2)` distinct edges.
3. **Main theorem and concrete witnesses**:
   - `exists_kappa_connected_tight_rad`: for every `κ ≥ 1` and `r ≥ 1`, there exists a finite
     `κ`-vertex-connected bridgeless graph `G` with `G.radius.toNat = r` and
     `G.rainbowConnectionNumber = r * (r + 2)`.
   - `singleCopy_X_three_two_figure_witness`: `kappaTightGraph 3 2 0` (`X_{3, 2}`) is
     `2`-vertex-connected with `eccent x_{0, 0} = 3`.
   - `kappaTightGraph_two_one_witness` (`κ = 2, r = 1, rc = 3`) and
     `kappaTightGraph_one_two_witness` (`κ = 1, r = 2, rc = 8`).

## Main declarations

- `kappaLayerPotential`, `kappaLayerPotential_def`, `kappaTight_layer_potential_lipschitz`
- `kappaTight_walk_cross_mem_shared`, `rad_kappaTightGraph`
- `rainbowConnectionNumber_kappaTightGraph`, `exists_kappa_connected_tight_rad`
- `singleCopy_X_three_two_figure_witness`, `kappaTightGraph_two_one_witness`,
  `kappaTightGraph_one_two_witness`

## Source correspondence

Corresponds to `main.tex` (Example 6, Figure 2, L231–303).
-/

public section

namespace Papers.arxiv_1011_0620

open SimpleGraph

/-! ### 1. Shortcut Walks, Layer Potential, and Radius -/

section Radius

private def kappaShortcutWalk {r κ m : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r) (p : Fin (m ^ r + 1)) :
    ∀ (k : ℕ), k ≤ r →
      (kappaTightGraph r κ m).Walk (sharedVert ⟨0, hκ⟩)
        (layerZeroVert hκ hr p (kappaLayerSum r k))
  | 0, _ =>
    Walk.nil.copy rfl (by rw [kappaLayerSum_zero, layerZeroVert_zero])
  | k + 1, hk =>
    (kappaShortcutWalk hκ hr p k (by omega)).concat (kappaTightAdj_shortcut hκ hr p ⟨k, hk⟩)

private lemma kappaShortcutWalk_length {r κ m : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r)
    (p : Fin (m ^ r + 1)) (k : ℕ) (hk : k ≤ r) :
    (kappaShortcutWalk hκ hr p k hk).length = k := by
  induction k with
  | zero => simp [kappaShortcutWalk]
  | succ k ih =>
    simp [kappaShortcutWalk, Walk.length_concat, ih (by omega)]

private lemma eq_tipVert_of_kappaLayer_top {r κ m : ℕ} (hr : 1 ≤ r)
    {p : Fin (m ^ r + 1)} {y : KappaTightVert r κ m}
    (hy : InCopy p y) (hl : kappaLayer y = r * (r + 1)) : y = tipVert p := by
  rcases y with j | ⟨q, ⟨⟨k, hk⟩, j⟩ | ⟨⟩⟩
  · change kappaLayer (sharedVert j : KappaTightVert r κ m) = r * (r + 1) at hl
    rw [kappaLayer_sharedVert] at hl
    nlinarith
  · change kappaLayer (midVert q ⟨k, hk⟩ j : KappaTightVert r κ m) = r * (r + 1) at hl
    rw [kappaLayer_midVert] at hl
    omega
  · change InCopy p (tipVert q : KappaTightVert r κ m) at hy
    rw [inCopy_tipVert] at hy
    subst hy
    rfl

private lemma eccent_sharedVert_zero_le {r κ m : ℕ} (hr : 1 ≤ r) (hκ : 1 ≤ κ) :
    (kappaTightGraph r κ m).eccent (sharedVert ⟨0, hκ⟩) ≤ r := by
  rw [eccent_le_iff]
  intro y
  let l := kappaLayer y
  have hl_top : l ≤ r * (r + 1) := kappaLayer_le_top y
  rcases Nat.eq_zero_or_pos l with hl0 | hl_pos
  · obtain ⟨j, rfl⟩ := eq_sharedVert_of_kappaLayer_zero hr hl0
    by_cases hj : j = ⟨0, hκ⟩
    · subst hj; simp
    · have hadj : (kappaTightGraph r κ m).Adj (sharedVert ⟨0, hκ⟩) (sharedVert j) := by
        rw [kappaTightGraph_adj, kappaTightAdj_iff]
        refine ⟨fun h ↦ hj (sharedVert_inj.mp h).symm, ⟨0, inCopy_sharedVert _ _,
          inCopy_sharedVert _ _⟩, .inl ?_⟩
        rw [kappaLayer_sharedVert, kappaLayer_sharedVert]
        omega
      exact hadj.toWalk.edist_le.trans (by
        rw [Adj.toWalk, Walk.length_cons, Walk.length_nil]
        exact_mod_cast hr)
  · obtain ⟨p, hy_copy⟩ := exists_inCopy y
    rcases eq_or_lt_of_le hl_top with htop | hlt
    · have hy_eq : y = tipVert p := eq_tipVert_of_kappaLayer_top hr hy_copy htop
      let hw := (kappaShortcutWalk hκ hr p r le_rfl).copy rfl
        (by rw [kappaLayerSum_self, layerZeroVert_top, ← hy_eq])
      exact hw.edist_le.trans (by
        dsimp only [hw]
        rw [Walk.length_copy, kappaShortcutWalk_length])
    · obtain ⟨i, hi_lo, hi_hi⟩ := kappaLayerSum_block_of_lt_top hlt
      rcases eq_or_lt_of_le hi_lo with heq_lo | hlt_lo
      · by_cases hy_eq : y = layerZeroVert hκ hr p (kappaLayerSum r i.1)
        · let hw := (kappaShortcutWalk hκ hr p i.1 i.isLt.le).copy rfl hy_eq.symm
          exact hw.edist_le.trans (by
            dsimp only [hw]
            rw [Walk.length_copy, kappaShortcutWalk_length]
            exact_mod_cast i.isLt.le)
        · have hadj : (kappaTightGraph r κ m).Adj
              (layerZeroVert hκ hr p (kappaLayerSum r i.1)) y := by
            rw [kappaTightGraph_adj, kappaTightAdj_iff]
            refine ⟨Ne.symm hy_eq, ⟨p, inCopy_layerZeroVert _ _ _ _, hy_copy⟩, .inl ?_⟩
            rw [kappaLayer_layerZeroVert hκ hr p (kappaLayerSum_le_top i.isLt.le)]
            change Int.natAbs ((kappaLayerSum r i.1 : ℤ) - l) ≤ 1
            omega
          let w := (kappaShortcutWalk hκ hr p i.1 i.isLt.le).append hadj.toWalk
          exact w.edist_le.trans (by
            dsimp only [w]
            rw [Walk.length_append, Adj.toWalk, Walk.length_cons, Walk.length_nil,
              kappaShortcutWalk_length]
            exact_mod_cast (by omega : i.1 + 1 ≤ r))
      · have hsum_2r1 : (i.1 + (l - kappaLayerSum r i.1)) +
            ((i.1 + 1) + (kappaLayerSum r (i.1 + 1) - l)) = 2 * r + 1 := by
          have hstep := kappaLayerSum_succ i.isLt
          omega
        rcases le_or_gt (i.1 + (l - kappaLayerSum r i.1)) r with hle | hgt
        · have hadj : (kappaTightGraph r κ m).Adj (layerZeroVert hκ hr p (l - 1)) y := by
            rw [kappaTightGraph_adj, kappaTightAdj_iff]
            have hl_eq : kappaLayer (layerZeroVert hκ hr p (l - 1) : KappaTightVert r κ m) =
                l - 1 := kappaLayer_layerZeroVert hκ hr p (by omega)
            refine ⟨fun h ↦ ?_, ⟨p, inCopy_layerZeroVert _ _ _ _, hy_copy⟩, .inl ?_⟩
            · have := congrArg kappaLayer h
              rw [hl_eq] at this
              change l - 1 = l at this
              omega
            · rw [hl_eq]
              change Int.natAbs (((l - 1 : ℕ) : ℤ) - l) ≤ 1
              omega
          let w1 := kappaShortcutWalk hκ hr p i.1 i.isLt.le
          let w2 := layerZeroWalkUp hκ hr p (kappaLayerSum r i.1) (l - 1) (by omega) (by omega)
          let w := (w1.append w2).append hadj.toWalk
          exact w.edist_le.trans (by
            dsimp only [w, w1, w2]
            rw [Walk.length_append, Walk.length_append, Adj.toWalk, Walk.length_cons,
              Walk.length_nil, kappaShortcutWalk_length, layerZeroWalkUp_length]
            exact_mod_cast (by omega : i.1 + (l - 1 - kappaLayerSum r i.1) + 1 ≤ r))
        · have hle2 : (i.1 + 1) + (kappaLayerSum r (i.1 + 1) - l) ≤ r := by omega
          have hadj : (kappaTightGraph r κ m).Adj (layerZeroVert hκ hr p (l + 1)) y := by
            rw [kappaTightGraph_adj, kappaTightAdj_iff]
            have hl_eq : kappaLayer (layerZeroVert hκ hr p (l + 1) : KappaTightVert r κ m) =
                l + 1 := kappaLayer_layerZeroVert hκ hr p hlt
            refine ⟨fun h ↦ ?_, ⟨p, inCopy_layerZeroVert _ _ _ _, hy_copy⟩, .inl ?_⟩
            · have := congrArg kappaLayer h
              rw [hl_eq] at this
              change l + 1 = l at this
              omega
            · rw [hl_eq]
              change Int.natAbs (((l + 1 : ℕ) : ℤ) - l) ≤ 1
              omega
          let w1 := kappaShortcutWalk hκ hr p (i.1 + 1) i.isLt
          let w2 := (layerZeroWalkUp hκ hr p (l + 1) (kappaLayerSum r (i.1 + 1)) hi_hi
            (kappaLayerSum_le_top i.isLt)).reverse
          let w := (w1.append w2).append hadj.toWalk
          exact w.edist_le.trans (by
            dsimp only [w, w1, w2]
            rw [Walk.length_append, Walk.length_append, Adj.toWalk, Walk.length_cons,
              Walk.length_nil, Walk.length_reverse, kappaShortcutWalk_length,
              layerZeroWalkUp_length]
            exact_mod_cast (by
              omega : (i.1 + 1) + (kappaLayerSum r (i.1 + 1) - (l + 1)) + 1 ≤ r))

/-- 1-Lipschitz layer potential `min_{i ≤ r} (i + |l - s(i)|)` on layer indices `l`. -/
@[expose] def kappaLayerPotential (r l : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin (r + 1))).inf' Finset.univ_nonempty fun i ↦
    i.1 + Int.natAbs ((l : ℤ) - kappaLayerSum r i.1)

/-- Definitional expansion of `kappaLayerPotential`. -/
lemma kappaLayerPotential_def (r l : ℕ) :
    kappaLayerPotential r l =
      (Finset.univ : Finset (Fin (r + 1))).inf' Finset.univ_nonempty fun i ↦
        i.1 + Int.natAbs ((l : ℤ) - kappaLayerSum r i.1) := rfl

private lemma kappaLayerPotential_zero (r : ℕ) : kappaLayerPotential r 0 = 0 := by
  rw [kappaLayerPotential_def]
  refine Nat.le_zero.mp ?_
  calc (Finset.univ : Finset (Fin (r + 1))).inf' Finset.univ_nonempty _
      ≤ (0 : Fin (r + 1)).1 + Int.natAbs ((0 : ℤ) - kappaLayerSum r (0 : Fin (r + 1)).1) :=
        Finset.inf'_le _ (Finset.mem_univ (0 : Fin (r + 1)))
    _ = 0 := by simp

private lemma sub_le_kappaLayerSum_sub {r i k : ℕ} (hik : i ≤ k) (hk : k ≤ r) :
    k - i ≤ kappaLayerSum r k - kappaLayerSum r i := by
  induction k with
  | zero =>
    have : i = 0 := by omega
    subst this; simp
  | succ j ih =>
    rcases eq_or_lt_of_le hik with rfl | hlt
    · simp
    · have hih := ih (by omega) (by omega)
      have hstep := kappaLayerSum_succ (r := r) (i := j) (by omega)
      have hmono := kappaLayerSum_mono (r := r) (i := i) (j := j) (by omega) (by omega)
      omega

private lemma kappaLayerPotential_layerSum {r k : ℕ} (hk : k ≤ r) :
    kappaLayerPotential r (kappaLayerSum r k) = k := by
  rw [kappaLayerPotential_def]
  refine le_antisymm ?_ ?_
  · calc (Finset.univ : Finset (Fin (r + 1))).inf' Finset.univ_nonempty _
        ≤ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (r + 1)).1 +
            Int.natAbs ((kappaLayerSum r k : ℤ) - kappaLayerSum r k) :=
          Finset.inf'_le _ (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (r + 1)))
      _ = k := by simp
  · rw [Finset.le_inf'_iff]
    intro i _
    rcases le_or_gt k i.1 with hki | hik
    · omega
    · have hsub := sub_le_kappaLayerSum_sub hik.le hk
      have hmono := kappaLayerSum_mono hik.le hk
      omega

private lemma kappaLayerPotential_step_lipschitz {r l₁ l₂ : ℕ}
    (hstep : Int.natAbs ((l₁ : ℤ) - l₂) ≤ 1) :
    Int.natAbs ((kappaLayerPotential r l₁ : ℤ) - kappaLayerPotential r l₂) ≤ 1 := by
  have hone : ∀ a b : ℕ, Int.natAbs ((a : ℤ) - b) ≤ 1 →
      kappaLayerPotential r a ≤ kappaLayerPotential r b + 1 := by
    intro a b hab
    rw [kappaLayerPotential_def, kappaLayerPotential_def]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty :
      (Finset.univ : Finset (Fin (r + 1))).Nonempty)
      (fun i : Fin (r + 1) ↦ i.1 + Int.natAbs ((b : ℤ) - kappaLayerSum r i.1))
    rw [hi]
    have hle := Finset.inf'_le
      (fun i : Fin (r + 1) ↦ i.1 + Int.natAbs ((a : ℤ) - kappaLayerSum r i.1))
      (Finset.mem_univ i)
    omega
  have h12 := hone l₁ l₂ hstep
  have h21 := hone l₂ l₁ (by omega)
  omega

/-- Every edge `{u, v}` of `kappaTightGraph r κ m` changes `kappaLayerPotential` by at most `1`. -/
theorem kappaTight_layer_potential_lipschitz {r κ m : ℕ} {u v : KappaTightVert r κ m}
    (hadj : (kappaTightGraph r κ m).Adj u v) :
    Int.natAbs ((kappaLayerPotential r (kappaLayer u) : ℤ) -
      kappaLayerPotential r (kappaLayer v)) ≤ 1 := by
  rw [kappaTightGraph_adj, kappaTightAdj_iff] at hadj
  rcases hadj.2.2 with hstep | ⟨hshort, _, _⟩
  · exact kappaLayerPotential_step_lipschitz hstep
  · rw [isShortcutLayers_iff] at hshort
    obtain ⟨i, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := hshort
    · rw [hu, hv, kappaLayerPotential_layerSum i.isLt.le,
        kappaLayerPotential_layerSum i.isLt]
      omega
    · rw [hu, hv, kappaLayerPotential_layerSum i.isLt,
        kappaLayerPotential_layerSum i.isLt.le]
      omega

private lemma kappaTight_walk_potential_le_length {r κ m : ℕ} {u v : KappaTightVert r κ m}
    (w : (kappaTightGraph r κ m).Walk u v) :
    Int.natAbs ((kappaLayerPotential r (kappaLayer u) : ℤ) -
      kappaLayerPotential r (kappaLayer v)) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab _ ih =>
    have hadj := kappaTight_layer_potential_lipschitz hab
    rw [Walk.length_cons]
    omega

/-- Every walk from copy `p` to a vertex outside copy `p` must pass through `V_0`. -/
theorem kappaTight_walk_cross_mem_shared {r κ m : ℕ} {p : Fin (m ^ r + 1)}
    {a b : KappaTightVert r κ m} (ha : InCopy p a) (hb : ¬ InCopy p b)
    (w : (kappaTightGraph r κ m).Walk a b) :
    ∃ v₀ ∈ w.support, kappaLayer v₀ = 0 := by
  induction w with
  | nil => exact absurd ha hb
  | @cons a c b hac q ih =>
    by_cases ha0 : kappaLayer a = 0
    · exact ⟨a, Walk.start_mem_support _, ha0⟩
    · have hadj := hac
      rw [kappaTightGraph_adj, kappaTightAdj_iff] at hadj
      obtain ⟨p', hp'a, hp'c⟩ := hadj.2.1
      have hp_eq : p' = p := inCopy_unique_of_kappaLayer_pos (Nat.pos_of_ne_zero ha0) hp'a ha
      subst hp_eq
      obtain ⟨v₀, hv₀_mem, hv₀_lay⟩ := ih hp'c hb
      exact ⟨v₀, List.mem_cons_of_mem _ hv₀_mem, hv₀_lay⟩

private lemma kappaTight_edist_layerZero_tipVert {r κ m : ℕ} (q : Fin (m ^ r + 1))
    {u : KappaTightVert r κ m} (hu : kappaLayer u = 0) :
    (r : ℕ∞) ≤ (kappaTightGraph r κ m).edist u (tipVert q) := by
  rw [edist_eq_sInf, le_sInf_iff]
  rintro d ⟨w, rfl⟩
  have hpot := kappaTight_walk_potential_le_length w
  rw [hu, kappaLayerPotential_zero, kappaLayer_tipVert, ← kappaLayerSum_self r,
    kappaLayerPotential_layerSum le_rfl] at hpot
  have hlen : r ≤ w.length := by omega
  exact Nat.cast_le.mpr hlen

/-- Exact radius `(kappaTightGraph r κ m).radius.toNat = r` for `1 ≤ r`, `1 ≤ κ`, and `1 ≤ m`. -/
theorem rad_kappaTightGraph {r κ m : ℕ} (hr : 1 ≤ r) (hκ : 1 ≤ κ) (hm : 1 ≤ m) :
    (kappaTightGraph r κ m).radius.toNat = r := by
  classical
  have hconn : (kappaTightGraph r κ m).Connected :=
    (isBridgeless_kappaTightGraph hκ hr).connected
  have hrad_le : (kappaTightGraph r κ m).radius.toNat ≤ r := by
    have hrad : (kappaTightGraph r κ m).radius ≤ (r : ℕ∞) :=
      iInf_le_of_le (sharedVert ⟨0, hκ⟩) (eccent_sharedVert_zero_le hr hκ)
    rwa [← hconn.coe_toNat_radius, Nat.cast_le] at hrad
  refine le_antisymm hrad_le ?_
  obtain ⟨z, hz_ctr, _⟩ := hconn.exists_mem_center_toNat_eccent_eq
  have hz : (kappaTightGraph r κ m).eccent z =
      ((kappaTightGraph r κ m).radius.toNat : ℕ∞) := by
    change (kappaTightGraph r κ m).eccent z = (kappaTightGraph r κ m).radius at hz_ctr
    rw [hz_ctr, hconn.coe_toNat_radius]
  have hz_ge : (r : ℕ∞) ≤ (kappaTightGraph r κ m).eccent z := by
    obtain ⟨p, hz_copy⟩ := exists_inCopy z
    have hcard : 2 ≤ m ^ r + 1 := Nat.succ_le_succ (Nat.one_le_pow _ _ hm)
    let q : Fin (m ^ r + 1) := if p.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hpq : p ≠ q := by
      intro heq
      have hval := congrArg Fin.val heq
      by_cases hp0 : p.1 = 0 <;> simp [q, hp0] at hval
    have hdist : (r : ℕ∞) ≤ (kappaTightGraph r κ m).edist z (tipVert q) := by
      rw [edist_eq_sInf, le_sInf_iff]
      rintro d ⟨w, rfl⟩
      have hnot : ¬ InCopy p (tipVert q : KappaTightVert r κ m) := by
        rw [inCopy_tipVert]; exact hpq.symm
      obtain ⟨v₀, hv₀_mem, hv₀_lay⟩ := kappaTight_walk_cross_mem_shared hz_copy hnot w
      have hw₂_len : (w.dropUntil v₀ hv₀_mem).length ≤ w.length := by
        have hlen := congrArg Walk.length (w.take_spec hv₀_mem)
        rw [Walk.length_append] at hlen
        omega
      have hw₂_ge :=
        (kappaTight_edist_layerZero_tipVert q hv₀_lay).trans (w.dropUntil v₀ hv₀_mem).edist_le
      rw [Nat.cast_le] at hw₂_ge
      exact Nat.cast_le.mpr (hw₂_ge.trans hw₂_len)
    exact hdist.trans edist_le_eccent
  rw [hz, Nat.cast_le] at hz_ge
  exact hz_ge

end Radius

/-! ### 2. Walk Splitting, Cut Property, and Rainbow Connection Tightness -/

section Tightness

private lemma kappaTight_walk_cross_split_layerZero {r κ m : ℕ} {p : Fin (m ^ r + 1)}
    {a b : KappaTightVert r κ m} (ha : InCopy p a) (hb : ¬ InCopy p b)
    (w : (kappaTightGraph r κ m).Walk a b) :
    ∃ (v₀ : KappaTightVert r κ m) (w₁ : (kappaTightGraph r κ m).Walk a v₀)
      (w₂ : (kappaTightGraph r κ m).Walk v₀ b),
      kappaLayer v₀ = 0 ∧ w₁.append w₂ = w ∧ ∀ z ∈ w₁.support, InCopy p z := by
  induction w with
  | nil => exact absurd ha hb
  | @cons a c b hac q ih =>
    by_cases ha0 : kappaLayer a = 0
    · refine ⟨a, Walk.nil, Walk.cons hac q, ha0, rfl, fun z hz ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ ha
    · have hadj := hac
      rw [kappaTightGraph_adj, kappaTightAdj_iff] at hadj
      obtain ⟨p', hp'a, hp'c⟩ := hadj.2.1
      have hp_eq : p' = p := inCopy_unique_of_kappaLayer_pos (Nat.pos_of_ne_zero ha0) hp'a ha
      subst hp_eq
      obtain ⟨v₀, w₁, w₂, hv₀, happ, hsupp⟩ := ih hp'c hb
      refine ⟨v₀, Walk.cons hac w₁, w₂, hv₀, ?_, fun z hz ↦ ?_⟩
      · exact congrArg (Walk.cons hac) happ
      · rw [Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h ↦ h ▸ ha) (hsupp z)

private lemma kappaTight_walk_to_layerZero_split {r κ m : ℕ} {p : Fin (m ^ r + 1)}
    {a b : KappaTightVert r κ m} (ha : InCopy p a) (hb : kappaLayer b = 0)
    (w : (kappaTightGraph r κ m).Walk a b) :
    ∃ (v₀ : KappaTightVert r κ m) (w₁ : (kappaTightGraph r κ m).Walk a v₀)
      (w₂ : (kappaTightGraph r κ m).Walk v₀ b),
      kappaLayer v₀ = 0 ∧ w₁.append w₂ = w ∧ ∀ z ∈ w₁.support, InCopy p z := by
  induction w with
  | nil =>
    refine ⟨_, Walk.nil, Walk.nil, hb, rfl, fun z hz ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ ha
  | @cons a c b hac q ih =>
    by_cases ha0 : kappaLayer a = 0
    · refine ⟨a, Walk.nil, Walk.cons hac q, ha0, rfl, fun z hz ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ ha
    · have hadj := hac
      rw [kappaTightGraph_adj, kappaTightAdj_iff] at hadj
      obtain ⟨p', hp'a, hp'c⟩ := hadj.2.1
      have hp_eq : p' = p := inCopy_unique_of_kappaLayer_pos (Nat.pos_of_ne_zero ha0) hp'a ha
      subst hp_eq
      obtain ⟨v₀, w₁, w₂, hv₀, happ, hsupp⟩ := ih hp'c hb
      refine ⟨v₀, Walk.cons hac w₁, w₂, hv₀, ?_, fun z hz ↦ ?_⟩
      · exact congrArg (Walk.cons hac) happ
      · rw [Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h ↦ h ▸ ha) (hsupp z)

private noncomputable def shortcutEdge {r κ m : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r)
    (j : Fin (m ^ r + 1)) (i : Fin r) : (kappaTightGraph r κ m).edgeSet :=
  ⟨s(layerZeroVert hκ hr j (kappaLayerSum r i.1),
      layerZeroVert hκ hr j (kappaLayerSum r (i.1 + 1))),
    kappaTightAdj_shortcut hκ hr j i⟩

private noncomputable def edgeMinLayer {r κ m : ℕ} : Sym2 (KappaTightVert r κ m) → ℕ :=
  Sym2.lift ⟨fun u v ↦ min (kappaLayer u) (kappaLayer v), fun _ _ ↦ min_comm _ _⟩

private noncomputable def edgeLayerSpan {r κ m : ℕ} : Sym2 (KappaTightVert r κ m) → ℕ :=
  Sym2.lift ⟨fun u v ↦ Int.natAbs ((kappaLayer u : ℤ) - kappaLayer v), fun _ _ ↦ by
    dsimp only; omega⟩

private lemma edgeMinLayer_mk {r κ m : ℕ} (u v : KappaTightVert r κ m) :
    edgeMinLayer s(u, v) = min (kappaLayer u) (kappaLayer v) := rfl

private lemma edgeLayerSpan_mk {r κ m : ℕ} (u v : KappaTightVert r κ m) :
    edgeLayerSpan s(u, v) = Int.natAbs ((kappaLayer u : ℤ) - kappaLayer v) := rfl

private lemma kappaTight_walk_mem_step_edge {r κ m : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r)
    {j : Fin (m ^ r + 1)} {a b : KappaTightVert r κ m}
    (w : (kappaTightGraph r κ m).Walk a b) (hw_in : ∀ z ∈ w.support, InCopy j z)
    (i : Fin r) {l : ℕ} (hl_lo : kappaLayerSum r i.1 ≤ l)
    (hl_hi : l + 1 ≤ kappaLayerSum r (i.1 + 1))
    (ha_hi : l + 1 ≤ kappaLayer a) (hb_lo : kappaLayer b ≤ l)
    (hnsc : (shortcutEdge (m := m) hκ hr j i).1 ∉ w.edges) :
    ∃ e : Sym2 (KappaTightVert r κ m), e ∈ w.edges ∧
      edgeMinLayer e = l ∧ edgeLayerSpan e = 1 ∧
      (∀ v ∈ e, InCopy j v) ∧ ∃ u ∈ e, 0 < kappaLayer u := by
  induction w with
  | nil => omega
  | @cons a c b hac q ih =>
    by_cases hc : l + 1 ≤ kappaLayer c
    · obtain ⟨e, he_mem, hmin, hspan, hall, u, hu_mem, hu_pos⟩ := ih
        (fun z hz ↦ hw_in z (List.mem_cons_of_mem _ hz)) hc hb_lo
        (fun h ↦ hnsc (List.mem_cons_of_mem _ h))
      exact ⟨e, List.mem_cons_of_mem _ he_mem, hmin, hspan, hall, u, hu_mem, hu_pos⟩
    · have ha_in : InCopy j a := hw_in a (Walk.start_mem_support _)
      have hc_in : InCopy j c := hw_in c (List.mem_cons_of_mem _ q.start_mem_support)
      have hadj := hac
      rw [kappaTightGraph_adj, kappaTightAdj_iff] at hadj
      rcases hadj.2.2 with hstep | ⟨hshort, hca, hcc⟩
      · refine ⟨s(a, c), List.mem_cons_self, ?_, ?_, ?_, a, Sym2.mem_mk_left a c, by omega⟩
        · rw [edgeMinLayer_mk]; omega
        · rw [edgeLayerSpan_mk]; omega
        · intro v hv
          rw [Sym2.mem_iff] at hv
          exact hv.elim (fun h ↦ h ▸ ha_in) (fun h ↦ h ▸ hc_in)
      · exfalso
        rw [isShortcutLayers_iff] at hshort
        obtain ⟨k, ⟨hka, hkc⟩ | ⟨hka, hkc⟩⟩ := hshort
        · have hlt := kappaLayerSum_lt_succ k.isLt
          omega
        · have hki : k = i := by
            by_contra hne
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · have hmono := kappaLayerSum_mono (r := r) (i := k.1 + 1) (j := i.1) hlt i.isLt.le
              omega
            · have hmono := kappaLayerSum_mono (r := r) (i := i.1 + 1) (j := k.1) hgt k.isLt.le
              omega
          subst hki
          have ha_eq := eq_layerZeroVert_of_inCopy hκ hr ha_in hka hca
          have hc_eq := eq_layerZeroVert_of_inCopy hκ hr hc_in hkc hcc
          apply hnsc
          rw [Walk.edges_cons, List.mem_cons]
          left
          dsimp only [shortcutEdge]
          rw [← ha_eq, ← hc_eq, Sym2.eq_swap]

/-- Exact rainbow connection number `r * (r + 2)` for `kappaTightGraph r κ (r * (r + 2))`
(`1 ≤ r`, `1 ≤ κ`). -/
theorem rainbowConnectionNumber_kappaTightGraph {r κ : ℕ} (hr : 1 ≤ r) (hκ : 1 ≤ κ) :
    let m := r * (r + 2)
    (kappaTightGraph r κ m).rainbowConnectionNumber = m := by
  intro m
  have hm_pos : 1 ≤ m := by dsimp only [m]; nlinarith
  have hbr := isBridgeless_kappaTightGraph (r := r) (κ := κ) (m := m) hκ hr
  have hrad := rad_kappaTightGraph (r := r) (κ := κ) (m := m) hr hκ hm_pos
  refine le_antisymm ?_ ?_
  · have hub := hbr.rainbowConnectionNumber_le_rad_mul_add_two
    rwa [hrad] at hub
  · rw [le_rainbowConnectionNumber_iff]
    intro k hk
    obtain ⟨c, hc⟩ := isKRainbowConnected_iff.mp hk
    rcases lt_or_ge k m with hkm | hmk
    · exfalso
      let scCol : Fin (m ^ r + 1) → Fin r → Fin k := fun j i ↦ c (shortcutEdge hκ hr j i)
      have hcard_lt : Fintype.card (Fin r → Fin k) < Fintype.card (Fin (m ^ r + 1)) := by
        simp only [Fintype.card_fun, Fintype.card_fin]
        exact Nat.lt_succ_of_le (Nat.pow_le_pow_left hkm.le r)
      obtain ⟨p, q, hpq_ne, hcol_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt scCol hcard_lt
      have htip_ne : (tipVert p : KappaTightVert r κ m) ≠ tipVert q := fun h ↦
        hpq_ne (tipVert_inj.mp h)
      obtain ⟨R, hR⟩ := isRainbowConnectedColoring_iff.mp hc htip_ne
      have hnot_p_q : ¬ InCopy p (tipVert q : KappaTightVert r κ m) := by
        rw [inCopy_tipVert]; exact hpq_ne.symm
      obtain ⟨v₁, R₁, R_mid, hv₁_lay, hR_app, hR₁_in⟩ :=
        kappaTight_walk_cross_split_layerZero (inCopy_tipVert p p |>.mpr rfl) hnot_p_q R
      obtain ⟨v₂, R₂', R_mid', hv₂_lay, hRmid_app, hR₂'_in⟩ :=
        kappaTight_walk_to_layerZero_split (inCopy_tipVert q q |>.mpr rfl) hv₁_lay R_mid.reverse
      let R₂ := R₂'.reverse
      have hR₂_in : ∀ z ∈ R₂.support, InCopy q z := fun z hz ↦
        hR₂'_in z (by simpa [R₂, Walk.support_reverse] using hz)
      have hR_edgeList :
          R.edgeList = R₁.edgeList ++ (R_mid'.reverse.edgeList ++ R₂.edgeList) := by
        have h1 : R.edgeList = R₁.edgeList ++ R_mid.edgeList := by
          rw [← hR_app, Walk.edgeList_append]
        have h2 : R_mid.edgeList = R_mid'.reverse.edgeList ++ R₂.edgeList := by
          have hr1 := congrArg Walk.edgeList hRmid_app
          rw [Walk.edgeList_append, Walk.edgeList_reverse] at hr1
          have hr2 := congrArg List.reverse hr1
          simpa [R₂, Walk.edgeList_reverse] using hr2.symm
        rw [h1, h2]
      have hR₁_mem : ∀ e ∈ R₁.edges, e ∈ R.edges := fun e he ↦ by
        rw [← Walk.edgeList_map_val, List.mem_map] at he ⊢
        obtain ⟨x, hx, rfl⟩ := he
        exact ⟨x, hR_edgeList ▸ List.mem_append_left _ hx, rfl⟩
      have hR₂_mem : ∀ e ∈ R₂.edges, e ∈ R.edges := fun e he ↦ by
        rw [← Walk.edgeList_map_val, List.mem_map] at he ⊢
        obtain ⟨x, hx, rfl⟩ := he
        exact ⟨x, hR_edgeList ▸ List.mem_append_right _ (List.mem_append_right _ hx), rfl⟩
      have hdisj_col : (R₁.edgeList.map (c ·)).Disjoint (R₂.edgeList.map (c ·)) := by
        have hnd := Walk.isRainbow_iff.mp hR
        rw [hR_edgeList, List.map_append, List.map_append, List.nodup_append] at hnd
        exact fun x hx1 hx2 ↦ hnd.2.2 x hx1 x (List.mem_append_right _ hx2) rfl
      classical
      have hsc_disj : ∀ i : Fin r, (shortcutEdge (m := m) hκ hr p i).1 ∈ R₁.edges →
          (shortcutEdge (m := m) hκ hr q i).1 ∉ R₂.edges := by
        intro i h1 h2
        have hc1 : c (shortcutEdge hκ hr p i) ∈ R₁.edgeList.map (c ·) :=
          List.mem_map_of_mem (Walk.mem_edgeList_iff.mpr h1)
        have hc2 : c (shortcutEdge hκ hr q i) ∈ R₂.edgeList.map (c ·) :=
          List.mem_map_of_mem (Walk.mem_edgeList_iff.mpr h2)
        have heq_c : c (shortcutEdge hκ hr p i) = c (shortcutEdge hκ hr q i) :=
          congrFun hcol_eq i
        exact hdisj_col hc1 (heq_c ▸ hc2)
      have hex_P : ∀ (i : Fin r) (l : ℕ), kappaLayerSum r i.1 ≤ l →
          l + 1 ≤ kappaLayerSum r (i.1 + 1) →
          (shortcutEdge (m := m) hκ hr p i).1 ∉ R₁.edges →
          ∃ e : Sym2 (KappaTightVert r κ m), e ∈ R₁.edges ∧
            edgeMinLayer e = l ∧ edgeLayerSpan e = 1 ∧
            (∀ v ∈ e, InCopy p v) ∧ ∃ u ∈ e, 0 < kappaLayer u := by
        intro i l hl_lo hl_hi hn
        refine kappaTight_walk_mem_step_edge hκ hr R₁ hR₁_in i hl_lo hl_hi ?_ ?_ hn
        · rw [kappaLayer_tipVert]; exact hl_hi.trans (kappaLayerSum_le_top i.isLt)
        · rw [hv₁_lay]; exact Nat.zero_le _
      have hex_Q : ∀ (i : Fin r) (l : ℕ), kappaLayerSum r i.1 ≤ l →
          l + 1 ≤ kappaLayerSum r (i.1 + 1) →
          (shortcutEdge (m := m) hκ hr q i).1 ∉ R₂.edges →
          ∃ e : Sym2 (KappaTightVert r κ m), e ∈ R₂.edges ∧
            edgeMinLayer e = l ∧ edgeLayerSpan e = 1 ∧
            (∀ v ∈ e, InCopy q v) ∧ ∃ u ∈ e, 0 < kappaLayer u := by
        intro i l hl_lo hl_hi hn
        obtain ⟨e, he_mem, hmin, hspan, hall, u, hu_mem, hu_pos⟩ :=
          kappaTight_walk_mem_step_edge hκ hr R₂.reverse
            (fun z hz ↦ hR₂_in z (by simpa [Walk.support_reverse] using hz)) i hl_lo hl_hi
            (by rw [kappaLayer_tipVert]; exact hl_hi.trans (kappaLayerSum_le_top i.isLt))
            (by rw [hv₂_lay]; exact Nat.zero_le _)
            (fun h ↦ hn (by simpa [Walk.edges_reverse] using h))
        exact ⟨e, by simpa [Walk.edges_reverse] using he_mem, hmin, hspan, hall, u, hu_mem,
          hu_pos⟩
      let hQ0 (i : Fin r) (h2 : (shortcutEdge (m := m) hκ hr q i).1 ∉ R₂.edges) :=
        hex_Q i (kappaLayerSum r i.1) le_rfl (by
          have := kappaLayerSum_succ i.isLt; omega) h2
      let hQstep (i : Fin r) (t : Fin (1 + 2 * (r - i.1))) (ht : t.1 ≠ 0)
          (h1 : (shortcutEdge (m := m) hκ hr p i).1 ∈ R₁.edges) :=
        hex_Q i (kappaLayerSum r i.1 + (t.1 - 1)) (by omega) (by
          have := kappaLayerSum_succ i.isLt; omega) (hsc_disj i h1)
      let hPstep (i : Fin r) (t : Fin (1 + 2 * (r - i.1))) (ht : t.1 ≠ 0)
          (h1 : (shortcutEdge (m := m) hκ hr p i).1 ∉ R₁.edges) :=
        hex_P i (kappaLayerSum r i.1 + (t.1 - 1)) (by omega) (by
          have := kappaLayerSum_succ i.isLt; omega) h1
      let branchEdge : (Σ i : Fin r, Fin (1 + 2 * (r - i.1))) →
          Sym2 (KappaTightVert r κ m) := fun ⟨i, t⟩ ↦
        if ht : t.1 = 0 then
          if h1 : (shortcutEdge (m := m) hκ hr p i).1 ∈ R₁.edges then
            (shortcutEdge hκ hr p i).1
          else if h2 : (shortcutEdge (m := m) hκ hr q i).1 ∈ R₂.edges then
            (shortcutEdge hκ hr q i).1
          else
            Classical.choose (hQ0 i h2)
        else
          if h1 : (shortcutEdge (m := m) hκ hr p i).1 ∈ R₁.edges then
            Classical.choose (hQstep i t ht h1)
          else
            Classical.choose (hPstep i t ht h1)
      have hbranch_mem_R : ∀ x, branchEdge x ∈ R.edges := by
        rintro ⟨i, t⟩
        dsimp only [branchEdge]
        split_ifs with ht h1 h2 h1'
        · exact hR₁_mem _ h1
        · exact hR₂_mem _ h2
        · exact hR₂_mem _ (Classical.choose_spec (hQ0 i h2)).1
        · exact hR₂_mem _ (Classical.choose_spec (hQstep i t ht h1')).1
        · exact hR₁_mem _ (Classical.choose_spec (hPstep i t ht h1')).1
      have hbranch_min : ∀ x : Σ i : Fin r, Fin (1 + 2 * (r - i.1)),
          kappaLayerSum r x.1.1 ≤ edgeMinLayer (branchEdge x) ∧
          edgeMinLayer (branchEdge x) < kappaLayerSum r (x.1.1 + 1) := by
        rintro ⟨i, t⟩
        have hstep := kappaLayerSum_succ i.isLt
        have hlt := kappaLayerSum_lt_succ i.isLt
        dsimp only [branchEdge]
        split_ifs with ht h1 h2 h1'
        · dsimp only [shortcutEdge]
          rw [edgeMinLayer_mk,
            kappaLayer_layerZeroVert hκ hr p (kappaLayerSum_le_top i.isLt.le),
            kappaLayer_layerZeroVert hκ hr p (kappaLayerSum_le_top i.isLt),
            min_eq_left hlt.le]
          exact ⟨le_rfl, hlt⟩
        · dsimp only [shortcutEdge]
          rw [edgeMinLayer_mk,
            kappaLayer_layerZeroVert hκ hr q (kappaLayerSum_le_top i.isLt.le),
            kappaLayer_layerZeroVert hκ hr q (kappaLayerSum_le_top i.isLt),
            min_eq_left hlt.le]
          exact ⟨le_rfl, hlt⟩
        · rw [(Classical.choose_spec (hQ0 i h2)).2.1]
          exact ⟨le_rfl, hlt⟩
        · rw [(Classical.choose_spec (hQstep i t ht h1')).2.1]
          exact ⟨by omega, by omega⟩
        · rw [(Classical.choose_spec (hPstep i t ht h1')).2.1]
          exact ⟨by omega, by omega⟩
      have hbranch_inj : Function.Injective branchEdge := by
        rintro ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ heq
        have hi_eq : i₁ = i₂ := by
          have hb1 := hbranch_min ⟨i₁, t₁⟩
          have hb2 := hbranch_min ⟨i₂, t₂⟩
          dsimp only at hb1 hb2
          rw [heq] at hb1
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hmono := kappaLayerSum_mono (r := r) (i := i₁.1 + 1) (j := i₂.1) hlt i₂.isLt.le
            omega
          · have hmono := kappaLayerSum_mono (r := r) (i := i₂.1 + 1) (j := i₁.1) hgt i₁.isLt.le
            omega
        subst hi_eq
        have hstep := kappaLayerSum_succ i₁.isLt
        have hi_lt : i₁.1 < r := i₁.isLt
        have hspan_sc : ∀ j : Fin (m ^ r + 1),
            2 ≤ edgeLayerSpan (shortcutEdge (m := m) hκ hr j i₁).1 := by
          intro j
          dsimp only [shortcutEdge]
          rw [edgeLayerSpan_mk,
            kappaLayer_layerZeroVert hκ hr j (kappaLayerSum_le_top i₁.isLt.le),
            kappaLayer_layerZeroVert hκ hr j (kappaLayerSum_le_top i₁.isLt), hstep]
          omega
        have ht_aux : ∀ (a b : Fin (1 + 2 * (r - i₁.1))),
            branchEdge ⟨i₁, a⟩ = branchEdge ⟨i₁, b⟩ → a.1 = 0 → b.1 ≠ 0 → False := by
          intro a b heq_ab ha0 hb0
          dsimp only [branchEdge] at heq_ab
          simp only [eq_true ha0, eq_false hb0, ↓reduceDIte] at heq_ab
          by_cases h1 : (shortcutEdge (m := m) hκ hr p i₁).1 ∈ R₁.edges
          · simp only [eq_true h1, ↓reduceDIte] at heq_ab
            have hsp := congrArg edgeLayerSpan heq_ab
            have h1s := hspan_sc p
            have h2s := (Classical.choose_spec (hQstep i₁ b hb0 h1)).2.2.1
            omega
          · simp only [eq_false h1, ↓reduceDIte] at heq_ab
            by_cases h2 : (shortcutEdge (m := m) hκ hr q i₁).1 ∈ R₂.edges
            · simp only [eq_true h2, ↓reduceDIte] at heq_ab
              have hsp := congrArg edgeLayerSpan heq_ab
              have h1s := hspan_sc q
              have h2s := (Classical.choose_spec (hPstep i₁ b hb0 h1)).2.2.1
              omega
            · simp only [eq_false h2, ↓reduceDIte] at heq_ab
              obtain ⟨_, _, _, hq_all, u, hu_mem, hu_pos⟩ :=
                Classical.choose_spec (hQ0 i₁ h2)
              obtain ⟨_, _, _, hp_all, _, _, _⟩ :=
                Classical.choose_spec (hPstep i₁ b hb0 h1)
              have hu_mem2 : u ∈ Classical.choose (hPstep i₁ b hb0 h1) := heq_ab ▸ hu_mem
              exact hpq_ne
                (inCopy_unique_of_kappaLayer_pos hu_pos (hp_all u hu_mem2) (hq_all u hu_mem))
        rcases Nat.eq_zero_or_pos t₁.1 with ht1 | ht1 <;>
          rcases Nat.eq_zero_or_pos t₂.1 with ht2 | ht2
        · exact congrArg (Sigma.mk i₁) (Fin.ext (ht1.trans ht2.symm))
        · exact (ht_aux t₁ t₂ heq ht1 ht2.ne').elim
        · exact (ht_aux t₂ t₁ heq.symm ht2 ht1.ne').elim
        · congr 1
          apply Fin.ext
          dsimp only [branchEdge] at heq
          simp only [eq_false ht1.ne', eq_false ht2.ne', ↓reduceDIte] at heq
          by_cases h1 : (shortcutEdge (m := m) hκ hr p i₁).1 ∈ R₁.edges
          · simp only [eq_true h1, ↓reduceDIte] at heq
            have hmin := congrArg edgeMinLayer heq
            have hmin1 := (Classical.choose_spec (hQstep i₁ t₁ ht1.ne' h1)).2.1
            have hmin2 := (Classical.choose_spec (hQstep i₁ t₂ ht2.ne' h1)).2.1
            omega
          · simp only [eq_false h1, ↓reduceDIte] at heq
            have hmin := congrArg edgeMinLayer heq
            have hmin1 := (Classical.choose_spec (hPstep i₁ t₁ ht1.ne' h1)).2.1
            have hmin2 := (Classical.choose_spec (hPstep i₁ t₂ ht2.ne' h1)).2.1
            omega
      let branchItems : (Σ i : Fin r, Fin (1 + 2 * (r - i.1))) →
          (kappaTightGraph r κ m).edgeSet := fun x ↦
        ⟨branchEdge x, R.edges_subset_edgeSet (hbranch_mem_R x)⟩
      have hitem_inj : Function.Injective branchItems := fun x y h ↦
        hbranch_inj (congrArg Subtype.val h)
      have hcard_univ :
          Fintype.card (Σ i : Fin r, Fin (1 + 2 * (r - i.1))) ≤ R.edgeList.length := by
        have hinj_finset : (Finset.univ.image branchItems).card ≤ R.edgeList.toFinset.card := by
          refine Finset.card_le_card fun e he ↦ ?_
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
          exact List.mem_toFinset.mpr (Walk.mem_edgeList_iff.mpr (hbranch_mem_R x))
        calc Fintype.card (Σ i : Fin r, Fin (1 + 2 * (r - i.1)))
            = (Finset.univ.image branchItems).card := by
              rw [Finset.card_image_of_injective _ hitem_inj, Finset.card_univ]
          _ ≤ R.edgeList.toFinset.card := hinj_finset
          _ ≤ R.edgeList.length := List.toFinset_card_le _
      have hm_eq : m = Fintype.card (Σ i : Fin r, Fin (1 + 2 * (r - i.1))) := by
        simp only [m, Fintype.card_sigma, Fintype.card_fin]
        calc r * (r + 2)
            = ∑ i : Fin r, (2 * (r - i.1) + 1) := (sum_fin_two_mul_sub_add_one r).symm
          _ = ∑ i : Fin r, (1 + 2 * (r - i.1)) := Finset.sum_congr rfl fun _ _ ↦ by ring
      have hR_len_le : R.length ≤ k := by
        simpa [Fintype.card_fin] using hR.length_le_card_of_fintype
      rw [Walk.length_edgeList] at hcard_univ
      omega
    · exact hmk

/-- Tightness of the `r * (r + 2)` bound for every vertex connectivity `κ ≥ 1` and radius `r ≥ 1`
(Example 6). -/
theorem exists_kappa_connected_tight_rad {κ r : ℕ} (hκ : 1 ≤ κ) (hr : 1 ≤ r) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsVertexConnected κ ∧ IsBridgeless G ∧ G.radius.toNat = r ∧
        G.rainbowConnectionNumber = ((r * (r + 2) : ℕ) : ℕ∞) :=
  ⟨KappaTightVert r κ (r * (r + 2)), inferInstance, kappaTightGraph r κ (r * (r + 2)),
    isVertexConnected_kappaTightGraph hκ hr, isBridgeless_kappaTightGraph hκ hr,
    rad_kappaTightGraph hr hκ (by nlinarith), rainbowConnectionNumber_kappaTightGraph hr hκ⟩

/-- Concrete witness for the single-copy graph `X_{3, 2}` (`kappaTightGraph 3 2 0`,
Figure 2): `2`-vertex-connected with `eccent x_{0, 0} = 3`. -/
theorem singleCopy_X_three_two_figure_witness :
    (kappaTightGraph 3 2 0).IsVertexConnected 2 ∧
      (kappaTightGraph 3 2 0).eccent (sharedVert ⟨0, by decide⟩) = 3 := by
  refine ⟨isVertexConnected_kappaTightGraph (by decide) (by decide), le_antisymm ?_ ?_⟩
  · exact eccent_sharedVert_zero_le (r := 3) (κ := 2) (m := 0) (by decide) (by decide)
  · exact (kappaTight_edist_layerZero_tipVert (r := 3) (κ := 2) (m := 0) 0
      (kappaLayer_sharedVert _)).trans edist_le_eccent

/-- Concrete witness for `(κ = 2, r = 1)`: `2`-vertex-connected bridgeless graph of radius `1`
and rainbow connection number `3`. -/
theorem kappaTightGraph_two_one_witness :
    let G := kappaTightGraph 1 2 3
    G.IsVertexConnected 2 ∧ IsBridgeless G ∧ G.radius.toNat = 1 ∧
      G.rainbowConnectionNumber = 3 := by
  intro G
  have hrc := rainbowConnectionNumber_kappaTightGraph (r := 1) (κ := 2) le_rfl (by decide)
  change (kappaTightGraph 1 2 3).rainbowConnectionNumber = 3 at hrc
  exact ⟨isVertexConnected_kappaTightGraph (by decide) le_rfl,
    isBridgeless_kappaTightGraph (by decide) le_rfl,
    rad_kappaTightGraph le_rfl (by decide) (by decide), hrc⟩

/-- Concrete witness for `(κ = 1, r = 2)`: `1`-vertex-connected bridgeless graph of radius `2`
and rainbow connection number `8`. -/
theorem kappaTightGraph_one_two_witness :
    let G := kappaTightGraph 2 1 8
    G.IsVertexConnected 1 ∧ IsBridgeless G ∧ G.radius.toNat = 2 ∧
      G.rainbowConnectionNumber = 8 := by
  intro G
  have hrc := rainbowConnectionNumber_kappaTightGraph (r := 2) (κ := 1) (by decide) le_rfl
  change (kappaTightGraph 2 1 8).rainbowConnectionNumber = 8 at hrc
  exact ⟨isVertexConnected_kappaTightGraph le_rfl (by decide),
    isBridgeless_kappaTightGraph le_rfl (by decide),
    rad_kappaTightGraph (by decide) le_rfl (by decide), hrc⟩

end Tightness

end Papers.arxiv_1011_0620
