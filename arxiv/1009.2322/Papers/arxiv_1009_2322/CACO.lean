module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Wun-Tat Chan, Francis Y. L. Chin,
   Xin Han, Ka-Cheong Lam, Hing-Fung Ting, Yong Zhang, "Deterministic Online Call Control in
   Cellular Networks and Triangle-Free Cellular Networks", arXiv:1009.2322,
   https://arxiv.org/abs/1009.2322. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2322.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2: Algorithm CACO and 7/3-Competitiveness in Cellular Networks

Formalization of the CACO algorithm and its `7/3`-competitiveness analysis in Section 2 of
*Deterministic Online Call Control in Cellular Networks and Triangle-Free Cellular Networks*
(`arXiv:1009.2322`, `main.tex:249-493`).

## Main definitions

- `colorPoolFreq`, `sharedPoolFreq`, `colorPoolAlg`: symmetric 4-way frequency partition
  algorithms (`|F_R| = |F_G| = |F_B| = p`, `|F_S| = q`).
- `cacoAlg`, `cacoCellularAlg`: Algorithm **CACO** (`main.tex:284-298`), obtained with
  `p = 2 * (ω / 7)` and `q = ω / 7` (ratio `2 : 2 : 2 : 1`).
- `IsSafe`, `IsDangerous`, `cacoCharge`: safe/dangerous cell classification (`O_i ≤ 2ω/3`) and
  amortized charge `B_i` (`main.tex:345-410`).

## Main results

- `caco_fact_one`: Fact 1 (`main.tex:340-343`) — `O_i ≤ R_i`, `A_i ≤ R_i`, and
  `A_i ≥ 2 * (ω / 7)` whenever `R_i ≥ 2 * (ω / 7)`.
- `caco_lemma_safe`, `caco_lemma_safe_mul_seven`: Lemma 2 (`\label{lem:safe}`,
  `main.tex:350-371`) — safe cells satisfy `3 * (ω / 7) * O_i ≤ ω * A_i`.
- `caco_fact_safe`: Fact 3 (`\label{fact:safe}`, `main.tex:373-390`) — every cell has at most 3
  dangerous neighbors and all neighbors of a dangerous cell are safe.
- `caco_fact_rejected_shared`: Fact 4 (`main.tex:396-400`) — if a cell rejects a request under
  CACO, then `A_S(C) + ∑_k A_S(C_k) ≥ ω / 7`.
- `caco_lemma_sum_charge_le`: Lemma 5 (`main.tex:412-426`) — `∑_i B_i ≤ ∑_i A_i`.
- `caco_competitive_general`, `caco_competitive_mul_seven`, `caco_asymptoticCompetitiveRatio_le`,
  `cacoCellular_competitive_mul_seven`, `cacoCellular_asymptoticCompetitiveRatio_le`: Theorem 6
  (`main.tex:432-493`) — CACO has competitive ratio at most `7/3` (exact when `7 ∣ ω`, and
  `ω / (3 * ⌊ω / 7⌋)` in general).
-/

public section

namespace Papers.arxiv_1009_2322

open scoped BigOperators ENNReal

section ColorPoolAlgorithm

/-- Color-dedicated frequency pool `F_c` of size `p` inside `Fin ω`:
`F_R = [0, p)`, `F_G = [p, 2p)`, `F_B = [2p, 3p)`. -/
def colorPoolFreq (ω p : ℕ) (c : CellColor) : Finset (Fin ω) :=
  match c with
  | .R => Finset.univ.filter fun f : Fin ω ↦ f.val < p
  | .G => Finset.univ.filter fun f : Fin ω ↦ p ≤ f.val ∧ f.val < 2 * p
  | .B => Finset.univ.filter fun f : Fin ω ↦ 2 * p ≤ f.val ∧ f.val < 3 * p

/-- Shared frequency pool `F_S = [3p, 3p + q)` of size `q` inside `Fin ω`. -/
def sharedPoolFreq (ω p q : ℕ) : Finset (Fin ω) :=
  Finset.univ.filter fun f : Fin ω ↦ 3 * p ≤ f.val ∧ f.val < 3 * p + q

/-- Membership in `colorPoolFreq`. -/
theorem mem_colorPoolFreq_iff {ω p : ℕ} {c : CellColor} {f : Fin ω} :
    f ∈ colorPoolFreq ω p c ↔
      match c with
      | .R => f.val < p
      | .G => p ≤ f.val ∧ f.val < 2 * p
      | .B => 2 * p ≤ f.val ∧ f.val < 3 * p := by
  cases c <;> simp [colorPoolFreq]

/-- Membership in `sharedPoolFreq`. -/
theorem mem_sharedPoolFreq_iff {ω p q : ℕ} {f : Fin ω} :
    f ∈ sharedPoolFreq ω p q ↔ 3 * p ≤ f.val ∧ f.val < 3 * p + q := by
  simp [sharedPoolFreq]

/-- Distinct color pools are disjoint. -/
theorem disjoint_colorPoolFreq {ω p : ℕ} {c₁ c₂ : CellColor} (h : c₁ ≠ c₂) :
    Disjoint (colorPoolFreq ω p c₁) (colorPoolFreq ω p c₂) := by
  rw [Finset.disjoint_left]
  intro f h1 h2
  rw [mem_colorPoolFreq_iff] at h1 h2
  cases c₁ <;> cases c₂ <;> simp_all <;> omega

/-- Every color pool is disjoint from the shared pool. -/
theorem disjoint_colorPoolFreq_sharedPoolFreq (ω p q : ℕ) (c : CellColor) :
    Disjoint (colorPoolFreq ω p c) (sharedPoolFreq ω p q) := by
  rw [Finset.disjoint_left]
  intro f h1 h2
  rw [mem_colorPoolFreq_iff] at h1
  rw [mem_sharedPoolFreq_iff] at h2
  cases c <;> omega

private theorem card_fin_interval {ω a b : ℕ} (hb : b ≤ ω) :
    ((Finset.univ : Finset (Fin ω)).filter fun f : Fin ω ↦ a ≤ f.val ∧ f.val < b).card =
      b - a := by
  have hbij :
      ((Finset.univ : Finset (Fin ω)).filter fun f : Fin ω ↦ a ≤ f.val ∧ f.val < b).card =
        (Finset.Ico a b).card := by
    refine Finset.card_bij (fun f _ ↦ f.val) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact Finset.mem_Ico.mpr hf
    · intro f₁ _ f₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

/-- When `3 * p ≤ ω`, each color pool `F_c` has cardinality `p`. -/
theorem card_colorPoolFreq {ω p : ℕ} (hp : 3 * p ≤ ω) (c : CellColor) :
    (colorPoolFreq ω p c).card = p := by
  cases c
  · have h : colorPoolFreq ω p .R =
        (Finset.univ : Finset (Fin ω)).filter fun f : Fin ω ↦ 0 ≤ f.val ∧ f.val < p := by
      ext f; simp [colorPoolFreq]
    rw [h, card_fin_interval (by omega), Nat.sub_zero]
  · unfold colorPoolFreq
    rw [card_fin_interval (by omega)]
    omega
  · unfold colorPoolFreq
    rw [card_fin_interval (by omega)]
    omega

/-- When `3 * p + q ≤ ω`, the shared pool `F_S` has cardinality `q`. -/
theorem card_sharedPoolFreq {ω p q : ℕ} (hpq : 3 * p + q ≤ ω) :
    (sharedPoolFreq ω p q).card = q := by
  unfold sharedPoolFreq
  rw [card_fin_interval hpq]
  omega

/-- Stateful step function for the symmetric color-partition + shared-pool algorithm
(Section 2, Algorithm CACO when `p = 2 * (ω / 7)` and `q = ω / 7`). -/
def colorPoolStep {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : G.Coloring CellColor) (ω p q : ℕ) (st : List (V × Fin ω)) (v : V) :
    Option (Fin ω) :=
  if h1 : ((colorPoolFreq ω p (col v)).filter (isAvailable G st v)).Nonempty then
    some (((colorPoolFreq ω p (col v)).filter (isAvailable G st v)).min' h1)
  else if h2 : ((sharedPoolFreq ω p q).filter (isAvailable G st v)).Nonempty then
    some (((sharedPoolFreq ω p q).filter (isAvailable G st v)).min' h2)
  else
    none

/-- `colorPoolStep` only assigns interference-free frequencies. -/
theorem colorPoolStep_available {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (col : G.Coloring CellColor) (ω p q : ℕ)
    (st : List (V × Fin ω)) (v : V) (c : Fin ω)
    (hc : colorPoolStep G col ω p q st v = some c) :
    isAvailable G st v c := by
  unfold colorPoolStep at hc
  split_ifs at hc with h1 h2
  · have hmem : c ∈ (colorPoolFreq ω p (col v)).filter (isAvailable G st v) := by
      rw [← Option.some.inj hc]
      exact Finset.min'_mem _ h1
    exact (Finset.mem_filter.mp hmem).2
  · have hmem : c ∈ (sharedPoolFreq ω p q).filter (isAvailable G st v) := by
      rw [← Option.some.inj hc]
      exact Finset.min'_mem _ h2
    exact (Finset.mem_filter.mp hmem).2

/-- The symmetric color-partition + shared-pool online algorithm `A(p, q)` on a 3-colored graph. -/
def colorPoolAlg {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : G.Coloring CellColor) (ω p q : ℕ) : OnlineAlg G ω :=
  OnlineAlg.ofStateful G ω (colorPoolStep G col ω p q) (colorPoolStep_available G col ω p q)

/-- Number of requests accepted by `colorPoolAlg` at cell `v` using its color pool `F_{col v}`. -/
def colorPoolCellColorCount {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : G.Coloring CellColor) (ω p q : ℕ) (σ : List V) (v : V) : ℕ :=
  ((colorPoolAlg G col ω p q).cellFreqs σ v ∩ colorPoolFreq ω p (col v)).card

/-- Number of requests accepted by `colorPoolAlg` at cell `v` using the shared pool `F_S`. -/
def colorPoolCellSharedCount {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : G.Coloring CellColor) (ω p q : ℕ) (σ : List V) (v : V) : ℕ :=
  ((colorPoolAlg G col ω p q).cellFreqs σ v ∩ sharedPoolFreq ω p q).card

/-- Color-pool count at `v` never exceeds `p`. -/
theorem colorPoolCellColorCount_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (col : G.Coloring CellColor) {ω p q : ℕ} (hp : 3 * p ≤ ω)
    (σ : List V) (v : V) :
    colorPoolCellColorCount G col ω p q σ v ≤ p := by
  unfold colorPoolCellColorCount
  calc
    _ ≤ (colorPoolFreq ω p (col v)).card := Finset.card_le_card Finset.inter_subset_right
    _ = p := card_colorPoolFreq hp (col v)

/-- Shared-pool count at `v` never exceeds `q`. -/
theorem colorPoolCellSharedCount_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (col : G.Coloring CellColor) {ω p q : ℕ} (hpq : 3 * p + q ≤ ω)
    (σ : List V) (v : V) :
    colorPoolCellSharedCount G col ω p q σ v ≤ q := by
  unfold colorPoolCellSharedCount
  calc
    _ ≤ (sharedPoolFreq ω p q).card := Finset.card_le_card Finset.inter_subset_right
    _ = q := card_sharedPoolFreq hpq

/-- If some shared frequency `f ∈ F_S` is unused at `v`, then `A_S(v) < q`. -/
theorem colorPoolCellSharedCount_lt_of_notMem {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (col : G.Coloring CellColor) {ω p q : ℕ} (hpq : 3 * p + q ≤ ω)
    (σ : List V) (v : V) {f : Fin ω} (hf : f ∈ sharedPoolFreq ω p q)
    (hnot : f ∉ (colorPoolAlg G col ω p q).cellFreqs σ v) :
    colorPoolCellSharedCount G col ω p q σ v < q := by
  unfold colorPoolCellSharedCount
  have hss : (colorPoolAlg G col ω p q).cellFreqs σ v ∩ sharedPoolFreq ω p q ⊂
      sharedPoolFreq ω p q := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.inter_subset_right, fun heq ↦ ?_⟩
    have hmem : f ∈ (colorPoolAlg G col ω p q).cellFreqs σ v ∩ sharedPoolFreq ω p q := heq.symm ▸ hf
    exact hnot (Finset.mem_inter.mp hmem).1
  have hlt := Finset.card_lt_card hss
  rwa [card_sharedPoolFreq hpq] at hlt

/-- If `v`'s frequencies are disjoint from `F_S`, then `A_S(v) = 0`. -/
theorem colorPoolCellSharedCount_eq_zero_of_disjoint {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (col : G.Coloring CellColor) (ω p q : ℕ)
    (σ : List V) (v : V)
    (hdisj : Disjoint ((colorPoolAlg G col ω p q).cellFreqs σ v) (sharedPoolFreq ω p q)) :
    colorPoolCellSharedCount G col ω p q σ v = 0 := by
  unfold colorPoolCellSharedCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro f hf
  rcases Finset.mem_inter.mp hf with ⟨hfv, hfsh⟩
  exact Finset.disjoint_left.mp hdisj hfv hfsh

/-- Every frequency assigned at cell `v` by `colorPoolAlg` lies in `F_{col v} ∪ F_S`. -/
theorem colorPoolAlg_cellFreqs_subset {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (col : G.Coloring CellColor) (ω p q : ℕ) (σ : List V) (v : V) :
    (colorPoolAlg G col ω p q).cellFreqs σ v ⊆
      colorPoolFreq ω p (col v) ∪ sharedPoolFreq ω p q := by
  intro c hc
  rw [colorPoolAlg, OnlineAlg.mem_cellFreqs_ofStateful_iff, mem_runState_iff] at hc
  rcases hc with ⟨i, hvi, hstep⟩
  dsimp only at hvi hstep
  rw [hvi] at hstep
  let st := runState (colorPoolStep G col ω p q) (σ.take i.val)
  change colorPoolStep G col ω p q st v = some c at hstep
  unfold colorPoolStep at hstep
  split_ifs at hstep with h1 h2
  · have hmem : c ∈ (colorPoolFreq ω p (col v)).filter (isAvailable G st v) := by
      rw [← Option.some.inj hstep]
      exact Finset.min'_mem _ h1
    exact Finset.mem_union_left _ (Finset.mem_filter.mp hmem).1
  · have hmem : c ∈ (sharedPoolFreq ω p q).filter (isAvailable G st v) := by
      rw [← Option.some.inj hstep]
      exact Finset.min'_mem _ h2
    exact Finset.mem_union_right _ (Finset.mem_filter.mp hmem).1

/-- No neighbor of `v` ever uses a frequency in `F_{col v}` under `colorPoolAlg`. -/
theorem colorPoolAlg_no_neighbor_in_colorPool {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (col : G.Coloring CellColor) (ω p q : ℕ) (σ : List V)
    {u v : V} (hadj : G.Adj u v) {c : Fin ω} (hc : c ∈ colorPoolFreq ω p (col v)) :
    (u, c) ∉ runState (colorPoolStep G col ω p q) σ := by
  intro hmem
  have hfreq : c ∈ (colorPoolAlg G col ω p q).cellFreqs σ u :=
    (OnlineAlg.mem_cellFreqs_ofStateful_iff ..).mpr hmem
  have hsub := colorPoolAlg_cellFreqs_subset G col ω p q σ u hfreq
  rcases Finset.mem_union.mp hsub with hcol | hsh
  · exact Finset.disjoint_left.mp (disjoint_colorPoolFreq (col.valid hadj)) hcol hc
  · exact Finset.disjoint_left.mp (disjoint_colorPoolFreq_sharedPoolFreq ω p q (col v)) hc hsh

/-- Frequency availability in `F_{col v}` depends only on `v` itself. -/
theorem colorPoolAlg_avail_color_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (col : G.Coloring CellColor) (ω p q : ℕ) (σ : List V)
    {v : V} {c : Fin ω} (hc : c ∈ colorPoolFreq ω p (col v)) :
    isAvailable G (runState (colorPoolStep G col ω p q) σ) v c ↔
      c ∉ (colorPoolAlg G col ω p q).cellFreqs σ v := by
  rw [isAvailable_iff]
  constructor
  · intro havail hmem
    have hst : (v, c) ∈ runState (colorPoolStep G col ω p q) σ :=
      (OnlineAlg.mem_cellFreqs_ofStateful_iff ..).mp hmem
    exact havail (v, c) hst (Or.inl rfl) rfl
  · intro hnotmem r hr hrel heq
    rcases r with ⟨u, f⟩
    dsimp only at hrel heq
    subst heq
    rcases hrel with rfl | hadj
    · exact hnotmem ((OnlineAlg.mem_cellFreqs_ofStateful_iff ..).mpr hr)
    · exact colorPoolAlg_no_neighbor_in_colorPool G col ω p q σ hadj hc hr

/-- Decomposition `A_i = A_c(C_i) + A_S(C_i)` (`main.tex:337`). -/
theorem colorPoolAlg_cellAccepted_eq_add {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (col : G.Coloring CellColor) (ω p q : ℕ) (σ : List V) (v : V) :
    (colorPoolAlg G col ω p q).cellAccepted σ v =
      colorPoolCellColorCount G col ω p q σ v + colorPoolCellSharedCount G col ω p q σ v := by
  rw [← (colorPoolAlg G col ω p q).card_cellFreqs_eq_cellAccepted σ v]
  unfold colorPoolCellColorCount colorPoolCellSharedCount
  have hunion :
      (colorPoolAlg G col ω p q).cellFreqs σ v =
        ((colorPoolAlg G col ω p q).cellFreqs σ v ∩ colorPoolFreq ω p (col v)) ∪
        ((colorPoolAlg G col ω p q).cellFreqs σ v ∩ sharedPoolFreq ω p q) := by
    ext c
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hc
      rcases Finset.mem_union.mp (colorPoolAlg_cellFreqs_subset G col ω p q σ v hc) with h1 | h2
      · exact Or.inl ⟨hc, h1⟩
      · exact Or.inr ⟨hc, h2⟩
    · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
  have hdisj : Disjoint
      ((colorPoolAlg G col ω p q).cellFreqs σ v ∩ colorPoolFreq ω p (col v))
      ((colorPoolAlg G col ω p q).cellFreqs σ v ∩ sharedPoolFreq ω p q) := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    exact Finset.disjoint_left.mp (disjoint_colorPoolFreq_sharedPoolFreq ω p q (col v))
      (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  rw [← Finset.card_union_of_disjoint hdisj, ← hunion]

/-- `colorPoolAlg` assigns a shared frequency at `v` only after all frequencies in `F_{col v}`
have been assigned to `v`. -/
theorem colorPoolAlg_color_full_of_shared_pos {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (col : G.Coloring CellColor) (ω p q : ℕ) (σ : List V) (v : V)
    (hsh : 0 < colorPoolCellSharedCount G col ω p q σ v) :
    colorPoolFreq ω p (col v) ⊆ (colorPoolAlg G col ω p q).cellFreqs σ v := by
  have hne : ((colorPoolAlg G col ω p q).cellFreqs σ v ∩ sharedPoolFreq ω p q).Nonempty :=
    Finset.card_pos.mp hsh
  rcases hne with ⟨c, hc⟩
  rcases Finset.mem_inter.mp hc with ⟨hcf, hcsh⟩
  rw [colorPoolAlg, OnlineAlg.mem_cellFreqs_ofStateful_iff, mem_runState_iff] at hcf
  rcases hcf with ⟨i, hvi, hstep⟩
  dsimp only at hvi hstep
  rw [hvi] at hstep
  let st := runState (colorPoolStep G col ω p q) (σ.take i.val)
  change colorPoolStep G col ω p q st v = some c at hstep
  unfold colorPoolStep at hstep
  split_ifs at hstep with h1 h2
  · exfalso
    have hmem : c ∈ (colorPoolFreq ω p (col v)).filter (isAvailable G st v) := by
      rw [← Option.some.inj hstep]
      exact Finset.min'_mem _ h1
    exact Finset.disjoint_left.mp (disjoint_colorPoolFreq_sharedPoolFreq ω p q (col v))
      (Finset.mem_filter.mp hmem).1 hcsh
  · intro f hf
    by_contra hnot
    have hnot_pre : f ∉ (colorPoolAlg G col ω p q).cellFreqs (σ.take i.val) v := by
      intro hpre
      have hst_pre : (v, f) ∈ st :=
        (OnlineAlg.mem_cellFreqs_ofStateful_iff ..).mp hpre
      have hst : (v, f) ∈ runState (colorPoolStep G col ω p q) σ := by
        have hsplit : σ = σ.take i.val ++ σ.drop i.val := (List.take_append_drop i.val σ).symm
        rw [hsplit]
        exact mem_runState_append_of_mem hst_pre
      exact hnot ((OnlineAlg.mem_cellFreqs_ofStateful_iff ..).mpr hst)
    have hav : isAvailable G st v f :=
      (colorPoolAlg_avail_color_iff G col ω p q (σ.take i.val) hf).mpr hnot_pre
    exact h1 ⟨f, Finset.mem_filter.mpr ⟨hf, hav⟩⟩

/-- If `A_i ≤ p`, then `A_S(C_i) = 0`. -/
theorem colorPoolAlg_shared_eq_zero_of_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (col : G.Coloring CellColor) {ω p q : ℕ} (hp : 3 * p ≤ ω)
    (σ : List V) (v : V) (hle : (colorPoolAlg G col ω p q).cellAccepted σ v ≤ p) :
    colorPoolCellSharedCount G col ω p q σ v = 0 := by
  by_contra hne
  have hpos : 0 < colorPoolCellSharedCount G col ω p q σ v := Nat.pos_of_ne_zero hne
  have hsub := colorPoolAlg_color_full_of_shared_pos G col ω p q σ v hpos
  have hcc : colorPoolCellColorCount G col ω p q σ v = p := by
    unfold colorPoolCellColorCount
    rw [Finset.inter_eq_right.mpr hsub, card_colorPoolFreq hp (col v)]
  have hadd := colorPoolAlg_cellAccepted_eq_add G col ω p q σ v
  omega

/-- If `p < A_i`, then `A_c(C_i) = p` and `A_i = p + A_S(C_i)`. -/
theorem colorPoolAlg_cellAccepted_of_gt {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (col : G.Coloring CellColor) {ω p q : ℕ} (hp : 3 * p ≤ ω)
    (σ : List V) (v : V) (hgt : p < (colorPoolAlg G col ω p q).cellAccepted σ v) :
    (colorPoolAlg G col ω p q).cellAccepted σ v =
      p + colorPoolCellSharedCount G col ω p q σ v := by
  have hadd := colorPoolAlg_cellAccepted_eq_add G col ω p q σ v
  have hcc_le : colorPoolCellColorCount G col ω p q σ v ≤ p := by
    unfold colorPoolCellColorCount
    calc
      ((colorPoolAlg G col ω p q).cellFreqs σ v ∩ colorPoolFreq ω p (col v)).card
          ≤ (colorPoolFreq ω p (col v)).card := Finset.card_le_card Finset.inter_subset_right
      _ = p := card_colorPoolFreq hp (col v)
  have hsh_pos : 0 < colorPoolCellSharedCount G col ω p q σ v := by omega
  have hsub := colorPoolAlg_color_full_of_shared_pos G col ω p q σ v hsh_pos
  have hcc : colorPoolCellColorCount G col ω p q σ v = p := by
    unfold colorPoolCellColorCount
    rw [Finset.inter_eq_right.mpr hsub, card_colorPoolFreq hp (col v)]
  omega

/-- Saturation property: `colorPoolAlg` accepts at least `min (R_v) p` requests at cell `v`. -/
theorem colorPoolAlg_min_le_cellColorCount {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (col : G.Coloring CellColor) {ω p q : ℕ} (hp : 3 * p ≤ ω)
    (σ : List V) (v : V) :
    min (cellRequestCount σ v) p ≤ colorPoolCellColorCount G col ω p q σ v := by
  induction σ using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    by_cases hav : a = v
    · subst hav
      have hcnt : cellRequestCount (l ++ [a]) a = cellRequestCount l a + 1 := by
        rw [cellRequestCount_append, cellRequestCount_singleton]
        simp
      rw [hcnt]
      by_cases hfull : p ≤ colorPoolCellColorCount G col ω p q l a
      · have hmono : colorPoolCellColorCount G col ω p q l a ≤
            colorPoolCellColorCount G col ω p q (l ++ [a]) a := by
          unfold colorPoolCellColorCount
          exact Finset.card_le_card
            (Finset.inter_subset_inter_right
              ((colorPoolAlg G col ω p q).cellFreqs_subset_append l [a] a))
        omega
      · have hlt : colorPoolCellColorCount G col ω p q l a < p := Nat.lt_of_not_ge hfull
        have hnot_sub : ¬ colorPoolFreq ω p (col a) ⊆ (colorPoolAlg G col ω p q).cellFreqs l a := by
          intro hsub
          unfold colorPoolCellColorCount at hlt
          rw [Finset.inter_eq_right.mpr hsub, card_colorPoolFreq hp (col a)] at hlt
          omega
        rcases Finset.not_subset.mp hnot_sub with ⟨f₀, hf₀_pool, hf₀_not⟩
        have hav_f₀ : isAvailable G (runState (colorPoolStep G col ω p q) l) a f₀ :=
          (colorPoolAlg_avail_color_iff G col ω p q l hf₀_pool).mpr hf₀_not
        have hne : ((colorPoolFreq ω p (col a)).filter
            (isAvailable G (runState (colorPoolStep G col ω p q) l) a)).Nonempty :=
          ⟨f₀, Finset.mem_filter.mpr ⟨hf₀_pool, hav_f₀⟩⟩
        let c := ((colorPoolFreq ω p (col a)).filter
            (isAvailable G (runState (colorPoolStep G col ω p q) l) a)).min' hne
        have hc_mem := Finset.min'_mem _ hne
        have hc_pool : c ∈ colorPoolFreq ω p (col a) := (Finset.mem_filter.mp hc_mem).1
        have hc_not : c ∉ (colorPoolAlg G col ω p q).cellFreqs l a :=
          (colorPoolAlg_avail_color_iff G col ω p q l hc_pool).mp (Finset.mem_filter.mp hc_mem).2
        have hstep : colorPoolStep G col ω p q (runState (colorPoolStep G col ω p q) l) a =
            some c := by
          rw [colorPoolStep]
          simp only [hne, ↓reduceDIte, c]
        have hset :
            (colorPoolAlg G col ω p q).cellFreqs (l ++ [a]) a =
              insert c ((colorPoolAlg G col ω p q).cellFreqs l a) := by
          ext f
          rw [colorPoolAlg, OnlineAlg.mem_cellFreqs_ofStateful_iff, runState_append_singleton,
            hstep, List.mem_cons, Finset.mem_insert, Prod.mk.injEq,
            OnlineAlg.mem_cellFreqs_ofStateful_iff]
          constructor
          · rintro (⟨_, hfc⟩ | hmem)
            · exact Or.inl hfc
            · exact Or.inr hmem
          · rintro (rfl | hmem)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr hmem
        have hinter :
            (colorPoolAlg G col ω p q).cellFreqs (l ++ [a]) a ∩ colorPoolFreq ω p (col a) =
              insert c ((colorPoolAlg G col ω p q).cellFreqs l a ∩ colorPoolFreq ω p (col a)) := by
          rw [hset, Finset.insert_inter_of_mem hc_pool]
        have hc_not_inter :
            c ∉ (colorPoolAlg G col ω p q).cellFreqs l a ∩ colorPoolFreq ω p (col a) := by
          intro hm
          exact hc_not (Finset.mem_inter.mp hm).1
        unfold colorPoolCellColorCount at ih ⊢
        rw [hinter, Finset.card_insert_of_notMem hc_not_inter]
        omega
    · have hcnt : cellRequestCount (l ++ [a]) v = cellRequestCount l v := by
        rw [cellRequestCount_append, cellRequestCount_singleton]
        simp [hav]
      rw [hcnt]
      have hmono : colorPoolCellColorCount G col ω p q l v ≤
          colorPoolCellColorCount G col ω p q (l ++ [a]) v := by
        unfold colorPoolCellColorCount
        exact Finset.card_le_card
          (Finset.inter_subset_inter_right
            ((colorPoolAlg G col ω p q).cellFreqs_subset_append l [a] v))
      exact le_trans ih hmono

/-- Saturation corollary: `min (R_v) p ≤ A_v`. -/
theorem colorPoolAlg_min_le_cellAccepted {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (col : G.Coloring CellColor) {ω p q : ℕ} (hp : 3 * p ≤ ω)
    (σ : List V) (v : V) :
    min (cellRequestCount σ v) p ≤ (colorPoolAlg G col ω p q).cellAccepted σ v := by
  have h1 := colorPoolAlg_min_le_cellColorCount G col (q := q) hp σ v
  have h2 := colorPoolAlg_cellAccepted_eq_add G col ω p q σ v
  omega

/-- Rejection characterization: if cell `v` rejects at least one request in `σ`, then all
frequencies in `F_{col v}` are assigned at `v`, and every frequency in `F_S` is assigned at `v`
or at some neighbor of `v`. -/
theorem colorPoolAlg_rejected_spec {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (col : G.Coloring CellColor) (ω p q : ℕ) (σ : List V) (v : V)
    (hrej : (colorPoolAlg G col ω p q).cellAccepted σ v < cellRequestCount σ v) :
    (∀ f ∈ colorPoolFreq ω p (col v), f ∈ (colorPoolAlg G col ω p q).cellFreqs σ v) ∧
    (∀ f ∈ sharedPoolFreq ω p q,
      f ∈ (colorPoolAlg G col ω p q).cellFreqs σ v ∨
        ∃ u : V, G.Adj u v ∧ f ∈ (colorPoolAlg G col ω p q).cellFreqs σ u) := by
  rcases (colorPoolAlg G col ω p q).exists_none_of_cellAccepted_lt_requestCount σ v hrej with
    ⟨i, hvi, hnone⟩
  let st := runState (colorPoolStep G col ω p q) (σ.take i.val)
  have hstep : colorPoolStep G col ω p q st v = none := by
    rw [colorPoolAlg, OnlineAlg.run_ofStateful, hvi] at hnone
    exact hnone
  unfold colorPoolStep at hstep
  have h1 : ¬ ((colorPoolFreq ω p (col v)).filter (isAvailable G st v)).Nonempty := by
    intro hne
    simp only [hne, ↓reduceDIte] at hstep
    exact Option.some_ne_none _ hstep
  have h2 : ¬ ((sharedPoolFreq ω p q).filter (isAvailable G st v)).Nonempty := by
    intro hne
    simp only [h1, hne, ↓reduceDIte] at hstep
    exact Option.some_ne_none _ hstep
  have hmono : ∀ u c, (u, c) ∈ st →
      c ∈ (colorPoolAlg G col ω p q).cellFreqs σ u := by
    intro u c hmem
    rw [colorPoolAlg, OnlineAlg.mem_cellFreqs_ofStateful_iff]
    have hsplit : σ = σ.take i.val ++ σ.drop i.val := (List.take_append_drop i.val σ).symm
    rw [hsplit]
    exact mem_runState_append_of_mem hmem
  constructor
  · intro f hf
    by_contra hnot
    have hnot_pre : f ∉ (colorPoolAlg G col ω p q).cellFreqs (σ.take i.val) v := by
      intro hpre
      exact hnot (hmono v f ((OnlineAlg.mem_cellFreqs_ofStateful_iff ..).mp hpre))
    have hav := (colorPoolAlg_avail_color_iff G col ω p q (σ.take i.val) hf).mpr hnot_pre
    exact h1 ⟨f, Finset.mem_filter.mpr ⟨hf, hav⟩⟩
  · intro f hf
    have hnot_av : ¬ isAvailable G st v f := by
      intro hav
      exact h2 ⟨f, Finset.mem_filter.mpr ⟨hf, hav⟩⟩
    rw [isAvailable_iff] at hnot_av
    push Not at hnot_av
    rcases hnot_av with ⟨⟨u, c⟩, hmem, hrel, rfl⟩
    rcases hrel with rfl | hadj
    · exact Or.inl (hmono u c hmem)
    · exact Or.inr ⟨u, hadj, hmono u c hmem⟩

end ColorPoolAlgorithm

section CACO

/-- Algorithm **CACO** on an induced cellular network `triGrid.induce S` with bandwidth `ω`
(`main.tex:270-298`), using color pools of size `2 * (ω / 7)` and shared pool of size `ω / 7`. -/
def cacoAlg (S : Set (ℤ × ℤ)) (ω : ℕ) : OnlineAlg (triGrid.induce S) ω :=
  colorPoolAlg (triGrid.induce S) (inducedColor S) ω (2 * (ω / 7)) (ω / 7)

/-- On `triGrid.induce S`, `cacoAlg S ω` coincides with `colorPoolAlg` at pool sizes
`p = 2 * (ω / 7)` and `q = ω / 7`. -/
theorem cacoAlg_eq_colorPoolAlg (S : Set (ℤ × ℤ)) (ω : ℕ) :
    cacoAlg S ω = colorPoolAlg (triGrid.induce S) (inducedColor S) ω (2 * (ω / 7)) (ω / 7) := by
  unfold cacoAlg
  rfl

/-- Algorithm **CACO** directly on the full cellular network `triGrid` (`main.tex:270-298`). -/
def cacoCellularAlg (ω : ℕ) : OnlineAlg triGrid ω :=
  colorPoolAlg triGrid triColor ω (2 * (ω / 7)) (ω / 7)

/-- On `triGrid`, `cacoCellularAlg ω` coincides with `colorPoolAlg` at pool sizes
`p = 2 * (ω / 7)` and `q = ω / 7`. -/
theorem cacoCellularAlg_eq_colorPoolAlg (ω : ℕ) :
    cacoCellularAlg ω = colorPoolAlg triGrid triColor ω (2 * (ω / 7)) (ω / 7) := by
  unfold cacoCellularAlg
  rfl

/-- Number of shared-pool (`F_S`) frequencies assigned by CACO at cell `v`. -/
def cacoSharedCount (S : Set (ℤ × ℤ)) (ω : ℕ) (σ : List S) (v : S) : ℕ :=
  colorPoolCellSharedCount (triGrid.induce S) (inducedColor S) ω (2 * (ω / 7)) (ω / 7) σ v

/-- A cell `v` is *safe* with respect to offline assignment `opt` if `O_v ≤ 2ω / 3`,
i.e., `3 * O_v ≤ 2 * ω` (`main.tex:345-348`). -/
def IsSafe {V : Type*} [DecidableEq V] (ω : ℕ) (σ : List V)
    (opt : Fin σ.length → Option (Fin ω)) (v : V) : Prop :=
  3 * cellAcceptedCount σ opt v ≤ 2 * ω

/-- A cell `v` is *dangerous* with respect to offline assignment `opt` if `O_v > 2ω / 3`,
i.e., `2 * ω < 3 * O_v` (`main.tex:345-348`). -/
def IsDangerous {V : Type*} [DecidableEq V] (ω : ℕ) (σ : List V)
    (opt : Fin σ.length → Option (Fin ω)) (v : V) : Prop :=
  2 * ω < 3 * cellAcceptedCount σ opt v

/-- Characterization of `IsSafe`: `3 * O_v ≤ 2 * ω`. -/
theorem isSafe_iff {V : Type*} [DecidableEq V] {ω : ℕ} {σ : List V}
    {opt : Fin σ.length → Option (Fin ω)} {v : V} :
    IsSafe ω σ opt v ↔ 3 * cellAcceptedCount σ opt v ≤ 2 * ω := by
  unfold IsSafe
  rfl

/-- Characterization of `IsDangerous`: `2 * ω < 3 * O_v`. -/
theorem isDangerous_iff {V : Type*} [DecidableEq V] {ω : ℕ} {σ : List V}
    {opt : Fin σ.length → Option (Fin ω)} {v : V} :
    IsDangerous ω σ opt v ↔ 2 * ω < 3 * cellAcceptedCount σ opt v := by
  unfold IsDangerous
  rfl

instance instDecidableIsSafe {V : Type*} [DecidableEq V] (ω : ℕ) (σ : List V)
    (opt : Fin σ.length → Option (Fin ω)) (v : V) : Decidable (IsSafe ω σ opt v) :=
  inferInstanceAs (Decidable (3 * cellAcceptedCount σ opt v ≤ 2 * ω))

instance instDecidableIsDangerous {V : Type*} [DecidableEq V] (ω : ℕ) (σ : List V)
    (opt : Fin σ.length → Option (Fin ω)) (v : V) : Decidable (IsDangerous ω σ opt v) :=
  inferInstanceAs (Decidable (2 * ω < 3 * cellAcceptedCount σ opt v))

/-- **Fact 1** (`main.tex:340-343`): For every cell `v`, `O_v ≤ R_v`, `A_v ≤ R_v`, and
`A_v ≥ 2 * (ω / 7)` whenever `R_v ≥ 2 * (ω / 7)`. -/
theorem caco_fact_one (S : Set (ℤ × ℤ)) (ω : ℕ) (σ : List S)
    (opt : Fin σ.length → Option (Fin ω)) (v : S) :
    cellAcceptedCount σ opt v ≤ cellRequestCount σ v ∧
    (cacoAlg S ω).cellAccepted σ v ≤ cellRequestCount σ v ∧
    (2 * (ω / 7) ≤ cellRequestCount σ v → 2 * (ω / 7) ≤ (cacoAlg S ω).cellAccepted σ v) := by
  refine ⟨cellAcceptedCount_le_requestCount σ opt v,
    (cacoAlg S ω).cellAccepted_le_requestCount σ v, ?_⟩
  intro hge
  have hmin := colorPoolAlg_min_le_cellAccepted (triGrid.induce S) (inducedColor S)
    (ω := ω) (p := 2 * (ω / 7)) (q := ω / 7) (by omega) σ v
  exact le_trans (le_min hge le_rfl) hmin

/-- **Lemma 2** (`\label{lem:safe}`, `main.tex:350-371`): If cell `v` is safe, then
`3 * (ω / 7) * O_v ≤ ω * A_v` (so `A_v ≥ 3 O_v / 7` when `7 ∣ ω`). -/
theorem caco_lemma_safe (S : Set (ℤ × ℤ)) (ω : ℕ) (σ : List S)
    (opt : Fin σ.length → Option (Fin ω)) (v : S)
    (hsafe : IsSafe ω σ opt v) :
    3 * (ω / 7) * cellAcceptedCount σ opt v ≤ ω * (cacoAlg S ω).cellAccepted σ v := by
  have hmin : min (cellRequestCount σ v) (2 * (ω / 7)) ≤ (cacoAlg S ω).cellAccepted σ v :=
    colorPoolAlg_min_le_cellAccepted (triGrid.induce S) (inducedColor S)
      (ω := ω) (p := 2 * (ω / 7)) (q := ω / 7) (by omega) σ v
  have hO_le_R := cellAcceptedCount_le_requestCount σ opt v
  by_cases hR : cellRequestCount σ v ≤ 2 * (ω / 7)
  · have hA_ge_R : cellRequestCount σ v ≤ (cacoAlg S ω).cellAccepted σ v := by
      rw [min_eq_left hR] at hmin
      exact hmin
    have hO_le_A : cellAcceptedCount σ opt v ≤ (cacoAlg S ω).cellAccepted σ v :=
      le_trans hO_le_R hA_ge_R
    have hcoeff : 3 * (ω / 7) ≤ ω := by omega
    exact Nat.mul_le_mul hcoeff hO_le_A
  · have hA_ge : 2 * (ω / 7) ≤ (cacoAlg S ω).cellAccepted σ v := by
      rw [min_eq_right (by omega)] at hmin
      exact hmin
    unfold IsSafe at hsafe
    calc
      3 * (ω / 7) * cellAcceptedCount σ opt v
          = (ω / 7) * (3 * cellAcceptedCount σ opt v) := by ring
      _ ≤ (ω / 7) * (2 * ω) := Nat.mul_le_mul_left _ hsafe
      _ = ω * (2 * (ω / 7)) := by ring
      _ ≤ ω * (cacoAlg S ω).cellAccepted σ v := Nat.mul_le_mul_left _ hA_ge

/-- Specialized **Lemma 2** when `ω = 7 * k` (`k ≥ 1`): `3 * O_v ≤ 7 * A_v`. -/
theorem caco_lemma_safe_mul_seven (S : Set (ℤ × ℤ)) {k : ℕ} (hk : 0 < k) (σ : List S)
    (opt : Fin σ.length → Option (Fin (7 * k))) (v : S)
    (hsafe : IsSafe (7 * k) σ opt v) :
    3 * cellAcceptedCount σ opt v ≤ 7 * (cacoAlg S (7 * k)).cellAccepted σ v := by
  have h := caco_lemma_safe S (7 * k) σ opt v hsafe
  have hdiv : 7 * k / 7 = k := Nat.mul_div_right k (by omega)
  rw [hdiv] at h
  have hmul : k * (3 * cellAcceptedCount σ opt v) ≤
      k * (7 * (cacoAlg S (7 * k)).cellAccepted σ v) := by
    linarith
  exact Nat.le_of_mul_le_mul_left hmul hk

/-- **Fact 3** (`\label{fact:safe}`, `main.tex:373-390`):
1. Every cell has at most 3 dangerous neighboring cells.
2. All neighboring cells around a dangerous cell are safe. -/
theorem caco_fact_safe (S : Set (ℤ × ℤ)) (ω : ℕ) (σ : List S)
    {opt : Fin σ.length → Option (Fin ω)} (hopt : IsValidAssignment (triGrid.induce S) ω σ opt)
    (v : S) :
    ((inducedNeighbors S v).filter (IsDangerous ω σ opt)).card ≤ 3 ∧
    (IsDangerous ω σ opt v → ∀ u : S, (triGrid.induce S).Adj v u → IsSafe ω σ opt u) := by
  have hno_adj_dang : ∀ a b : S, (triGrid.induce S).Adj a b →
      IsDangerous ω σ opt a → ¬ IsDangerous ω σ opt b := by
    intro a b hab ha hb
    have hsum := cellAcceptedCount_add_le_bandwidth_of_adj hopt hab
    unfold IsDangerous at ha hb
    omega
  constructor
  · refine induced_indep_neighbors_card_le_three S v
      ((inducedNeighbors S v).filter (IsDangerous ω σ opt))
      (Finset.filter_subset _ _) ?_
    intro a ha b hb hab
    exact hno_adj_dang a b hab (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  · intro hv u hvu
    have hnot := hno_adj_dang v u hvu hv
    unfold IsDangerous at hnot
    unfold IsSafe
    omega

/-- **Fact 4** (`main.tex:396-400`): If cell `v` cannot satisfy a request according to CACO, then
`A_S(v) + ∑_{u ∈ N(v)} A_S(u) ≥ ω / 7`. -/
theorem caco_fact_rejected_shared (S : Set (ℤ × ℤ)) (ω : ℕ) (σ : List S) (v : S)
    (hrej : (cacoAlg S ω).cellAccepted σ v < cellRequestCount σ v) :
    ω / 7 ≤ cacoSharedCount S ω σ v + ∑ u ∈ inducedNeighbors S v, cacoSharedCount S ω σ u := by
  have hspec := colorPoolAlg_rejected_spec (triGrid.induce S) (inducedColor S) ω
    (2 * (ω / 7)) (ω / 7) σ v hrej
  have hcov : sharedPoolFreq ω (2 * (ω / 7)) (ω / 7) ⊆
      ((cacoAlg S ω).cellFreqs σ v ∩ sharedPoolFreq ω (2 * (ω / 7)) (ω / 7)) ∪
      (inducedNeighbors S v).biUnion (fun u ↦
        (cacoAlg S ω).cellFreqs σ u ∩ sharedPoolFreq ω (2 * (ω / 7)) (ω / 7)) := by
    intro f hf
    rcases hspec.2 f hf with hv | ⟨u, huv, hu⟩
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hf⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      exact ⟨u, (mem_inducedNeighbors_iff S v u).mpr huv.symm, Finset.mem_inter.mpr ⟨hu, hf⟩⟩
  have hcard_sh : (sharedPoolFreq ω (2 * (ω / 7)) (ω / 7)).card = ω / 7 :=
    card_sharedPoolFreq (by omega)
  calc
    ω / 7 = (sharedPoolFreq ω (2 * (ω / 7)) (ω / 7)).card := hcard_sh.symm
    _ ≤ (((cacoAlg S ω).cellFreqs σ v ∩ sharedPoolFreq ω (2 * (ω / 7)) (ω / 7)) ∪
        (inducedNeighbors S v).biUnion (fun u ↦
          (cacoAlg S ω).cellFreqs σ u ∩ sharedPoolFreq ω (2 * (ω / 7)) (ω / 7))).card :=
      Finset.card_le_card hcov
    _ ≤ cacoSharedCount S ω σ v +
        ((inducedNeighbors S v).biUnion (fun u ↦
          (cacoAlg S ω).cellFreqs σ u ∩ sharedPoolFreq ω (2 * (ω / 7)) (ω / 7))).card :=
      Finset.card_union_le _ _
    _ ≤ cacoSharedCount S ω σ v + ∑ u ∈ inducedNeighbors S v, cacoSharedCount S ω σ u :=
      Nat.add_le_add_left (Finset.card_biUnion_le) _

/-- Scaling constant `α = 3 * ⌊ω / 7⌋ / ω` in `ℚ` (equals `3/7` whenever `7 ∣ ω` and `ω > 0`). -/
def cacoAlpha (ω : ℕ) : ℚ :=
  (3 * (ω / 7 : ℕ) : ℚ) / (ω : ℚ)

/-- Amortized charge `B_v` for CACO (`main.tex:405-410`):
`B_v = α * O_v` if `v` is safe, and `B_v = A_v + (∑_{u ∈ N(v)} (A_u - α * O_u)) / 3`
if `v` is dangerous. -/
noncomputable def cacoCharge (S : Set (ℤ × ℤ)) (ω : ℕ) (σ : List S)
    (opt : Fin σ.length → Option (Fin ω)) (v : S) : ℚ :=
  if IsSafe ω σ opt v then
    cacoAlpha ω * (cellAcceptedCount σ opt v : ℚ)
  else
    ((cacoAlg S ω).cellAccepted σ v : ℚ) +
      (∑ u ∈ inducedNeighbors S v,
        (((cacoAlg S ω).cellAccepted σ u : ℚ) -
          cacoAlpha ω * (cellAcceptedCount σ opt u : ℚ))) / 3

/-- Safe surplus `A_u - α * O_u` is nonnegative for every safe cell `u`. -/
theorem caco_safe_surplus_nonneg (S : Set (ℤ × ℤ)) {ω : ℕ} (hω : 0 < ω) (σ : List S)
    (opt : Fin σ.length → Option (Fin ω)) (u : S) (hsafe : IsSafe ω σ opt u) :
    0 ≤ ((cacoAlg S ω).cellAccepted σ u : ℚ) - cacoAlpha ω * (cellAcceptedCount σ opt u : ℚ) := by
  have h := caco_lemma_safe S ω σ opt u hsafe
  have hωq : (0 : ℚ) < (ω : ℚ) := Nat.cast_pos.mpr hω
  have hq : (3 * (ω / 7 : ℕ) : ℚ) * (cellAcceptedCount σ opt u : ℚ) ≤
      (ω : ℚ) * ((cacoAlg S ω).cellAccepted σ u : ℚ) := by
    exact_mod_cast h
  unfold cacoAlpha
  rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hωq]
  linarith

/-- **Lemma 5** (`main.tex:412-426`): For any finite cell set `U` covering `σ`,
`∑_{v ∈ U} B_v ≤ ∑_{v ∈ U} A_v`. -/
theorem caco_lemma_sum_charge_le (S : Set (ℤ × ℤ)) {ω : ℕ} (hω : 0 < ω) (σ : List S)
    {opt : Fin σ.length → Option (Fin ω)} (hopt : IsValidAssignment (triGrid.induce S) ω σ opt)
    (U : Finset S) (hU : ∀ v ∈ σ, v ∈ U) :
    ∑ v ∈ U, cacoCharge S ω σ opt v ≤ ∑ v ∈ U, ((cacoAlg S ω).cellAccepted σ v : ℚ) := by
  let surplus : S → ℚ := fun u ↦
    ((cacoAlg S ω).cellAccepted σ u : ℚ) - cacoAlpha ω * (cellAcceptedCount σ opt u : ℚ)
  have hsurp_zero : ∀ u : S, u ∉ U → surplus u = 0 := by
    intro u hu
    have hnot : u ∉ σ := fun hmem ↦ hu (hU u hmem)
    have hA0 : (cacoAlg S ω).cellAccepted σ u = 0 :=
      (cacoAlg S ω).cellAccepted_eq_zero_of_notMem hnot
    have hO0 : cellAcceptedCount σ opt u = 0 := cellAcceptedCount_eq_zero_of_notMem hnot
    simp [surplus, hA0, hO0]
  let USafe := U.filter (IsSafe ω σ opt)
  let UDang := U.filter (fun v ↦ ¬ IsSafe ω σ opt v)
  have hsplit_B :
      ∑ v ∈ U, cacoCharge S ω σ opt v =
        ∑ v ∈ USafe, cacoAlpha ω * (cellAcceptedCount σ opt v : ℚ) +
        ∑ v ∈ UDang, (((cacoAlg S ω).cellAccepted σ v : ℚ) +
          (∑ u ∈ inducedNeighbors S v, surplus u) / 3) := by
    rw [← Finset.sum_filter_add_sum_filter_not U (IsSafe ω σ opt)]
    congr 1
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      simp [cacoCharge, (Finset.mem_filter.mp hv).2]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      simp [cacoCharge, (Finset.mem_filter.mp hv).2, surplus]
  have hsplit_A :
      ∑ v ∈ U, ((cacoAlg S ω).cellAccepted σ v : ℚ) =
        ∑ v ∈ USafe, ((cacoAlg S ω).cellAccepted σ v : ℚ) +
        ∑ v ∈ UDang, ((cacoAlg S ω).cellAccepted σ v : ℚ) := by
    rw [← Finset.sum_filter_add_sum_filter_not U (IsSafe ω σ opt)]
  have hdang_iff : ∀ v : S, ¬ IsSafe ω σ opt v ↔ IsDangerous ω σ opt v := by
    intro v
    unfold IsSafe IsDangerous
    omega
  have hdouble :
      ∑ v ∈ UDang, (∑ u ∈ inducedNeighbors S v, surplus u) / 3 ≤
        ∑ u ∈ USafe, surplus u := by
    rw [← Finset.sum_div]
    have hinner :
        ∑ v ∈ UDang, ∑ u ∈ inducedNeighbors S v, surplus u =
          ∑ u ∈ USafe, ∑ v ∈ UDang,
            if (triGrid.induce S).Adj v u then surplus u else 0 := by
      have h1 :
          ∑ v ∈ UDang, ∑ u ∈ inducedNeighbors S v, surplus u =
            ∑ v ∈ UDang, ∑ u ∈ USafe,
              if (triGrid.induce S).Adj v u then surplus u else 0 := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvd : IsDangerous ω σ opt v := (hdang_iff v).mp (Finset.mem_filter.mp hv).2
        rw [← Finset.sum_filter]
        have hsub :
            (inducedNeighbors S v).filter (· ∈ U) =
              USafe.filter (fun u ↦ (triGrid.induce S).Adj v u) := by
          ext u
          simp only [Finset.mem_filter, mem_inducedNeighbors_iff, USafe]
          constructor
          · rintro ⟨hadj, huU⟩
            exact ⟨⟨huU, (caco_fact_safe S ω σ hopt v).2 hvd u hadj⟩, hadj⟩
          · rintro ⟨⟨huU, _⟩, hadj⟩
            exact ⟨hadj, huU⟩
        rw [← hsub]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro u hu hu_not
        have huU : u ∉ U := fun hmem ↦ hu_not (Finset.mem_filter.mpr ⟨hu, hmem⟩)
        exact hsurp_zero u huU
      rw [h1, Finset.sum_comm]
    rw [hinner, div_le_iff₀ (by norm_num : (0 : ℚ) < 3), Finset.sum_mul]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have husafe : IsSafe ω σ opt u := (Finset.mem_filter.mp hu).2
    have hsurp_nn : 0 ≤ surplus u := caco_safe_surplus_nonneg S hω σ opt u husafe
    have hcard_le : (UDang.filter (fun v ↦ (triGrid.induce S).Adj v u)).card ≤ 3 := by
      have hsub : UDang.filter (fun v ↦ (triGrid.induce S).Adj v u) ⊆
          (inducedNeighbors S u).filter (IsDangerous ω σ opt) := by
        intro v hv
        simp only [Finset.mem_filter, UDang, mem_inducedNeighbors_iff] at hv ⊢
        exact ⟨hv.2.symm, (hdang_iff v).mp hv.1.2⟩
      exact le_trans (Finset.card_le_card hsub) (caco_fact_safe S ω σ hopt u).1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_q : ((UDang.filter (fun v ↦ (triGrid.induce S).Adj v u)).card : ℚ) ≤ 3 := by
      exact_mod_cast hcard_le
    nlinarith
  rw [hsplit_B, hsplit_A, Finset.sum_add_distrib]
  have hsafe_eq :
      ∑ u ∈ USafe, cacoAlpha ω * (cellAcceptedCount σ opt u : ℚ) + ∑ u ∈ USafe, surplus u =
        ∑ u ∈ USafe, ((cacoAlg S ω).cellAccepted σ u : ℚ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [surplus]
  linarith

/-- Pointwise lower bound `α * O_v ≤ B_v` for every cell `v` (`main.tex:442-489`). -/
theorem caco_charge_ge (S : Set (ℤ × ℤ)) {ω : ℕ} (hω : 7 ≤ ω) (σ : List S)
    {opt : Fin σ.length → Option (Fin ω)} (hopt : IsValidAssignment (triGrid.induce S) ω σ opt)
    (v : S) :
    cacoAlpha ω * (cellAcceptedCount σ opt v : ℚ) ≤ cacoCharge S ω σ opt v := by
  have hω_pos : 0 < ω := by omega
  have hωq : (0 : ℚ) < (ω : ℚ) := Nat.cast_pos.mpr hω_pos
  by_cases hsafe : IsSafe ω σ opt v
  · simp [cacoCharge, hsafe]
  · have hdang : IsDangerous ω σ opt v := by
      unfold IsSafe at hsafe
      unfold IsDangerous
      omega
    have hO_le_ω : cellAcceptedCount σ opt v ≤ ω := cellAcceptedCount_le_bandwidth hopt v
    have hA_le_3k : (cacoAlg S ω).cellAccepted σ v ≤ 3 * (ω / 7) := by
      have hadd := colorPoolAlg_cellAccepted_eq_add (triGrid.induce S) (inducedColor S) ω
        (2 * (ω / 7)) (ω / 7) σ v
      have hcc : colorPoolCellColorCount (triGrid.induce S) (inducedColor S) ω
          (2 * (ω / 7)) (ω / 7) σ v ≤ 2 * (ω / 7) := by
        unfold colorPoolCellColorCount
        calc
          _ ≤ (colorPoolFreq ω (2 * (ω / 7)) (inducedColor S v)).card :=
            Finset.card_le_card Finset.inter_subset_right
          _ = 2 * (ω / 7) := card_colorPoolFreq (by omega) _
      have hsh : cacoSharedCount S ω σ v ≤ ω / 7 := by
        unfold cacoSharedCount colorPoolCellSharedCount
        calc
          _ ≤ (sharedPoolFreq ω (2 * (ω / 7)) (ω / 7)).card :=
            Finset.card_le_card Finset.inter_subset_right
          _ = ω / 7 := card_sharedPoolFreq (by omega)
      change (cacoAlg S ω).cellAccepted σ v = _ + cacoSharedCount S ω σ v at hadd
      omega
    have hR_ge_O := cellAcceptedCount_le_requestCount σ opt v
    have hrej : (cacoAlg S ω).cellAccepted σ v < cellRequestCount σ v := by
      unfold IsDangerous at hdang
      omega
    have hfact4 := caco_fact_rejected_shared S ω σ v hrej
    have hspec := colorPoolAlg_rejected_spec (triGrid.induce S) (inducedColor S) ω
      (2 * (ω / 7)) (ω / 7) σ v hrej
    have hAv_eq : (cacoAlg S ω).cellAccepted σ v = 2 * (ω / 7) + cacoSharedCount S ω σ v := by
      have hadd := colorPoolAlg_cellAccepted_eq_add (triGrid.induce S) (inducedColor S) ω
        (2 * (ω / 7)) (ω / 7) σ v
      have hsub : colorPoolFreq ω (2 * (ω / 7)) (inducedColor S v) ⊆
          (colorPoolAlg (triGrid.induce S) (inducedColor S) ω (2 * (ω / 7)) (ω / 7)).cellFreqs
            σ v := fun f hf ↦ hspec.1 f hf
      have hcc : colorPoolCellColorCount (triGrid.induce S) (inducedColor S) ω
          (2 * (ω / 7)) (ω / 7) σ v = 2 * (ω / 7) := by
        unfold colorPoolCellColorCount
        rw [Finset.inter_eq_right.mpr hsub, card_colorPoolFreq (by omega) _]
      change (cacoAlg S ω).cellAccepted σ v = _ + cacoSharedCount S ω σ v at hadd
      omega
    have hnbr_safe : ∀ u ∈ inducedNeighbors S v, IsSafe ω σ opt u := fun u hu ↦
      (caco_fact_safe S ω σ hopt v).2 hdang u ((mem_inducedNeighbors_iff S v u).mp hu)
    have hnbr_surp_nn : ∀ u ∈ inducedNeighbors S v,
        0 ≤ ((cacoAlg S ω).cellAccepted σ u : ℚ) -
          cacoAlpha ω * (cellAcceptedCount σ opt u : ℚ) :=
      fun u hu ↦ caco_safe_surplus_nonneg S hω_pos σ opt u (hnbr_safe u hu)
    let M := (inducedNeighbors S v).filter (fun u ↦ 2 * (ω / 7) < (cacoAlg S ω).cellAccepted σ u)
    have hsh_sum_M :
        ∑ u ∈ inducedNeighbors S v, cacoSharedCount S ω σ u =
          ∑ u ∈ M, cacoSharedCount S ω σ u := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro u hu huM
      have hle : (cacoAlg S ω).cellAccepted σ u ≤ 2 * (ω / 7) := by
        simp only [M, Finset.mem_filter, hu, true_and] at huM
        omega
      exact colorPoolAlg_shared_eq_zero_of_le (triGrid.induce S) (inducedColor S)
        (by omega) σ u hle
    have hB_unfold :
        cacoCharge S ω σ opt v =
          ((cacoAlg S ω).cellAccepted σ v : ℚ) +
            (∑ u ∈ inducedNeighbors S v,
              (((cacoAlg S ω).cellAccepted σ u : ℚ) -
                cacoAlpha ω * (cellAcceptedCount σ opt u : ℚ))) / 3 := by
      simp [cacoCharge, hsafe]
    rw [hB_unfold]
    by_cases hM_empty : M = ∅
    · rw [hM_empty, Finset.sum_empty] at hsh_sum_M
      have hsh_v : ω / 7 ≤ cacoSharedCount S ω σ v := by omega
      have hAv_ge : 3 * (ω / 7) ≤ (cacoAlg S ω).cellAccepted σ v := by omega
      have hsum_nn : 0 ≤ ∑ u ∈ inducedNeighbors S v,
          (((cacoAlg S ω).cellAccepted σ u : ℚ) -
            cacoAlpha ω * (cellAcceptedCount σ opt u : ℚ)) :=
        Finset.sum_nonneg hnbr_surp_nn
      have hgoal1 : cacoAlpha ω * (cellAcceptedCount σ opt v : ℚ) ≤ (3 * (ω / 7 : ℕ) : ℚ) := by
        unfold cacoAlpha
        rw [div_mul_eq_mul_div, div_le_iff₀ hωq]
        have hO_q : (cellAcceptedCount σ opt v : ℚ) ≤ (ω : ℚ) := by exact_mod_cast hO_le_ω
        have h3k_nn : (0 : ℚ) ≤ (3 * (ω / 7 : ℕ) : ℚ) := by positivity
        nlinarith
      have hAv_q : (3 * (ω / 7 : ℕ) : ℚ) ≤ ((cacoAlg S ω).cellAccepted σ v : ℚ) := by
        exact_mod_cast hAv_ge
      linarith
    · have hM_ne : M.Nonempty := Finset.nonempty_iff_ne_empty.mpr hM_empty
      have hsum_ge_M :
          ∑ u ∈ M, (((cacoAlg S ω).cellAccepted σ u : ℚ) -
              cacoAlpha ω * (cellAcceptedCount σ opt u : ℚ)) ≤
            ∑ u ∈ inducedNeighbors S v,
              (((cacoAlg S ω).cellAccepted σ u : ℚ) -
                cacoAlpha ω * (cellAcceptedCount σ opt u : ℚ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun u hu _ ↦ hnbr_surp_nn u hu)
      have hM_eq :
          ∑ u ∈ M, (((cacoAlg S ω).cellAccepted σ u : ℚ) -
              cacoAlpha ω * (cellAcceptedCount σ opt u : ℚ)) =
            ∑ u ∈ M, ((2 * (ω / 7 : ℕ) : ℚ) -
              cacoAlpha ω * (cellAcceptedCount σ opt u : ℚ)) +
            ∑ u ∈ M, (cacoSharedCount S ω σ u : ℚ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hgt : 2 * (ω / 7) < (cacoAlg S ω).cellAccepted σ u := (Finset.mem_filter.mp hu).2
        have hu_eq := colorPoolAlg_cellAccepted_of_gt (triGrid.induce S) (inducedColor S)
          (by omega) σ u hgt
        have hu_q : ((cacoAlg S ω).cellAccepted σ u : ℚ) =
            (2 * (ω / 7 : ℕ) : ℚ) + (cacoSharedCount S ω σ u : ℚ) := by
          exact_mod_cast hu_eq
        linarith
      have hterm_ge : ∀ u ∈ M,
          (2 * (ω / 7 : ℕ) : ℚ) - cacoAlpha ω * ((ω : ℚ) - (cellAcceptedCount σ opt v : ℚ)) ≤
            (2 * (ω / 7 : ℕ) : ℚ) - cacoAlpha ω * (cellAcceptedCount σ opt u : ℚ) := by
        intro u hu
        have hadj : (triGrid.induce S).Adj v u :=
          (mem_inducedNeighbors_iff S v u).mp (Finset.mem_filter.mp hu).1
        have hsum_O : cellAcceptedCount σ opt v + cellAcceptedCount σ opt u ≤ ω :=
          cellAcceptedCount_add_le_bandwidth_of_adj hopt hadj
        have hOu_le : (cellAcceptedCount σ opt u : ℚ) ≤
            (ω : ℚ) - (cellAcceptedCount σ opt v : ℚ) := by
          have : (cellAcceptedCount σ opt v : ℚ) + (cellAcceptedCount σ opt u : ℚ) ≤ (ω : ℚ) := by
            exact_mod_cast hsum_O
          linarith
        have hα_nn : 0 ≤ cacoAlpha ω := by
          unfold cacoAlpha
          positivity
        nlinarith
      have hbase_nn :
          0 ≤ (2 * (ω / 7 : ℕ) : ℚ) -
            cacoAlpha ω * ((ω : ℚ) - (cellAcceptedCount σ opt v : ℚ)) := by
        unfold cacoAlpha
        have hOv_gt : 2 * (ω : ℚ) < 3 * (cellAcceptedCount σ opt v : ℚ) := by
          unfold IsDangerous at hdang
          exact_mod_cast hdang
        have h1 : (ω : ℚ) - (cellAcceptedCount σ opt v : ℚ) < (ω : ℚ) / 3 := by linarith
        have hmul_eq : (3 * (ω / 7 : ℕ) : ℚ) / (ω : ℚ) * ((ω : ℚ) / 3) = (ω / 7 : ℕ) := by
          field_simp [ne_of_gt hωq]
        have hmul_le : (3 * (ω / 7 : ℕ) : ℚ) / (ω : ℚ) *
            ((ω : ℚ) - (cellAcceptedCount σ opt v : ℚ)) ≤ (ω / 7 : ℕ) := by
          have hcoeff_nn : 0 ≤ (3 * (ω / 7 : ℕ) : ℚ) / (ω : ℚ) := by positivity
          calc
            _ ≤ (3 * (ω / 7 : ℕ) : ℚ) / (ω : ℚ) * ((ω : ℚ) / 3) :=
              mul_le_mul_of_nonneg_left (le_of_lt h1) hcoeff_nn
            _ = (ω / 7 : ℕ) := hmul_eq
        linarith
      have hsum_terms_ge :
          (2 * (ω / 7 : ℕ) : ℚ) - cacoAlpha ω * ((ω : ℚ) - (cellAcceptedCount σ opt v : ℚ)) ≤
            ∑ u ∈ M, ((2 * (ω / 7 : ℕ) : ℚ) -
              cacoAlpha ω * (cellAcceptedCount σ opt u : ℚ)) := by
        have h1 :
            (M.card : ℚ) * ((2 * (ω / 7 : ℕ) : ℚ) -
              cacoAlpha ω * ((ω : ℚ) - (cellAcceptedCount σ opt v : ℚ))) ≤
            ∑ u ∈ M, ((2 * (ω / 7 : ℕ) : ℚ) -
              cacoAlpha ω * (cellAcceptedCount σ opt u : ℚ)) := by
          calc
            _ = ∑ _u ∈ M, ((2 * (ω / 7 : ℕ) : ℚ) -
                cacoAlpha ω * ((ω : ℚ) - (cellAcceptedCount σ opt v : ℚ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := Finset.sum_le_sum hterm_ge
        have hcard_ge1 : (1 : ℚ) ≤ (M.card : ℚ) := by
          have : 1 ≤ M.card := Finset.one_le_card.mpr hM_ne
          exact_mod_cast this
        nlinarith
      have hsh_q :
          ((ω / 7 : ℕ) : ℚ) ≤
            (cacoSharedCount S ω σ v : ℚ) + ∑ u ∈ M, (cacoSharedCount S ω σ u : ℚ) := by
        rw [hsh_sum_M] at hfact4
        exact_mod_cast hfact4
      have hAv_q :
          ((cacoAlg S ω).cellAccepted σ v : ℚ) =
            (2 * (ω / 7 : ℕ) : ℚ) + (cacoSharedCount S ω σ v : ℚ) := by
        exact_mod_cast hAv_eq
      have hsh_v_nn : (0 : ℚ) ≤ (cacoSharedCount S ω σ v : ℚ) := by positivity
      have hB_ge :
          (2 * (ω / 7 : ℕ) : ℚ) +
            (((ω / 7 : ℕ) : ℚ) + (2 * (ω / 7 : ℕ) : ℚ) -
              cacoAlpha ω * ((ω : ℚ) - (cellAcceptedCount σ opt v : ℚ))) / 3 ≤
          ((cacoAlg S ω).cellAccepted σ v : ℚ) +
            (∑ u ∈ inducedNeighbors S v,
              (((cacoAlg S ω).cellAccepted σ u : ℚ) -
                cacoAlpha ω * (cellAcceptedCount σ opt u : ℚ))) / 3 := by
        linarith
      have hα_ω : cacoAlpha ω * (ω : ℚ) = 3 * ((ω / 7 : ℕ) : ℚ) := by
        unfold cacoAlpha
        field_simp [ne_of_gt hωq]
      have htarget :
          cacoAlpha ω * (cellAcceptedCount σ opt v : ℚ) ≤
            (2 * (ω / 7 : ℕ) : ℚ) +
              (((ω / 7 : ℕ) : ℚ) + (2 * (ω / 7 : ℕ) : ℚ) -
                cacoAlpha ω * ((ω : ℚ) - (cellAcceptedCount σ opt v : ℚ))) / 3 := by
        have hO_q : (cellAcceptedCount σ opt v : ℚ) ≤ (ω : ℚ) := by exact_mod_cast hO_le_ω
        have hα_O_le : cacoAlpha ω * (cellAcceptedCount σ opt v : ℚ) ≤
            3 * ((ω / 7 : ℕ) : ℚ) := by
          have hα_nn : 0 ≤ cacoAlpha ω := by unfold cacoAlpha; positivity
          calc
            cacoAlpha ω * (cellAcceptedCount σ opt v : ℚ) ≤ cacoAlpha ω * (ω : ℚ) :=
              mul_le_mul_of_nonneg_left hO_q hα_nn
            _ = 3 * ((ω / 7 : ℕ) : ℚ) := hα_ω
        have hsub : cacoAlpha ω * ((ω : ℚ) - (cellAcceptedCount σ opt v : ℚ)) =
            3 * ((ω / 7 : ℕ) : ℚ) - cacoAlpha ω * (cellAcceptedCount σ opt v : ℚ) := by
          linarith [mul_sub (cacoAlpha ω) (ω : ℚ) (cellAcceptedCount σ opt v : ℚ)]
        linarith
      exact le_trans htarget hB_ge

/-- **Theorem 6 (general bandwidth `ω ≥ 7`)** (`main.tex:432-493`):
For any induced cellular network `S`, bandwidth `ω ≥ 7`, and request sequence `σ`,
`3 * (ω / 7) * O(σ) ≤ ω * A_CACO(σ)`. -/
theorem caco_competitive_general (S : Set (ℤ × ℤ)) {ω : ℕ} (hω : 7 ≤ ω) (σ : List S) :
    3 * (ω / 7) * optCount (triGrid.induce S) ω σ ≤ ω * (cacoAlg S ω).accepted σ := by
  rcases exists_opt_assignment (triGrid.induce S) ω σ with ⟨opt, hopt, hopt_eq⟩
  let U := σ.toFinset
  have hU : ∀ v ∈ σ, v ∈ U := fun v hv ↦ List.mem_toFinset.mpr hv
  have hsum_O : ∑ v ∈ U, cellAcceptedCount σ opt v = optCount (triGrid.induce S) ω σ := by
    rw [sum_cellAcceptedCount σ opt U hU, hopt_eq]
  have hsum_A : ∑ v ∈ U, (cacoAlg S ω).cellAccepted σ v = (cacoAlg S ω).accepted σ :=
    (cacoAlg S ω).sum_cellAccepted σ U hU
  have hle1 :
      ∑ v ∈ U, cacoAlpha ω * (cellAcceptedCount σ opt v : ℚ) ≤
        ∑ v ∈ U, cacoCharge S ω σ opt v :=
    Finset.sum_le_sum fun v _ ↦ caco_charge_ge S hω σ hopt v
  have hle2 := caco_lemma_sum_charge_le S (by omega) σ hopt U hU
  have hle :
      cacoAlpha ω * (optCount (triGrid.induce S) ω σ : ℚ) ≤
        ((cacoAlg S ω).accepted σ : ℚ) := by
    have h1 : ∑ v ∈ U, cacoAlpha ω * (cellAcceptedCount σ opt v : ℚ) =
        cacoAlpha ω * (optCount (triGrid.induce S) ω σ : ℚ) := by
      rw [← Finset.mul_sum, ← Nat.cast_sum, hsum_O]
    have h2 : ∑ v ∈ U, ((cacoAlg S ω).cellAccepted σ v : ℚ) =
        ((cacoAlg S ω).accepted σ : ℚ) := by
      rw [← Nat.cast_sum, hsum_A]
    linarith
  have hωq : (0 : ℚ) < (ω : ℚ) := Nat.cast_pos.mpr (by omega)
  unfold cacoAlpha at hle
  rw [div_mul_eq_mul_div, div_le_iff₀ hωq] at hle
  have hq : ((3 * (ω / 7) * optCount (triGrid.induce S) ω σ : ℕ) : ℚ) ≤
      ((ω * (cacoAlg S ω).accepted σ : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast hq

/-- **Theorem 6 (bandwidth multiple of 7)** (`main.tex:432-493`):
For `ω = 7 * k` (`k ≥ 1`), CACO satisfies `3 * O(σ) ≤ 7 * A_CACO(σ)` on every request sequence. -/
theorem caco_competitive_mul_seven (S : Set (ℤ × ℤ)) {k : ℕ} (hk : 0 < k) (σ : List S) :
    3 * optCount (triGrid.induce S) (7 * k) σ ≤ 7 * (cacoAlg S (7 * k)).accepted σ := by
  have h := caco_competitive_general S (ω := 7 * k) (by omega) σ
  have hdiv : 7 * k / 7 = k := Nat.mul_div_right k (by omega)
  rw [hdiv] at h
  have hmul : k * (3 * optCount (triGrid.induce S) (7 * k) σ) ≤
      k * (7 * (cacoAlg S (7 * k)).accepted σ) := by
    linarith
  exact Nat.le_of_mul_le_mul_left hmul hk

/-- **Theorem 6 (asymptotic competitive ratio on induced cellular networks)** (`main.tex:432-493`):
For any induced cellular network `S` and `ω = 7 * k` (`k ≥ 1`), `R_CACO^∞ ≤ 7 / 3`. -/
theorem caco_asymptoticCompetitiveRatio_le (S : Set (ℤ × ℤ)) {k : ℕ} (hk : 0 < k) :
    asymptoticCompetitiveRatio (triGrid.induce S) (7 * k) (cacoAlg S (7 * k)) ≤
      (7 : ℝ≥0∞) / 3 :=
  asymptoticCompetitiveRatio_le_of_mul_le (p := 3) (q := 7) (by omega)
    (caco_competitive_mul_seven S hk)

/-- **Theorem 6 (general-bandwidth asymptotic competitive ratio)** (`main.tex:432-493`):
For arbitrary `ω ≥ 7`, `R_CACO^∞ ≤ ω / (3 * ⌊ω / 7⌋)`. -/
theorem caco_asymptoticCompetitiveRatio_le_general (S : Set (ℤ × ℤ)) {ω : ℕ} (hω : 7 ≤ ω) :
    asymptoticCompetitiveRatio (triGrid.induce S) ω (cacoAlg S ω) ≤
      (ω : ℝ≥0∞) / ((3 * (ω / 7) : ℕ) : ℝ≥0∞) :=
  asymptoticCompetitiveRatio_le_of_mul_le (p := 3 * (ω / 7)) (q := ω) (by omega)
    (caco_competitive_general S hω)

private def toUnivCell (x : ℤ × ℤ) : (Set.univ : Set (ℤ × ℤ)) := ⟨x, trivial⟩

private theorem runState_cacoCellular_eq (ω : ℕ) (σ : List (ℤ × ℤ)) :
    runState (colorPoolStep (triGrid.induce Set.univ) (inducedColor Set.univ) ω
        (2 * (ω / 7)) (ω / 7)) (σ.map toUnivCell) =
      (runState (colorPoolStep triGrid triColor ω (2 * (ω / 7)) (ω / 7)) σ).map
        (fun p ↦ (toUnivCell p.1, p.2)) := by
  induction σ using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.map_append, List.map_singleton, runState_append_singleton,
      runState_append_singleton, ih]
    let st := runState (colorPoolStep triGrid triColor ω (2 * (ω / 7)) (ω / 7)) l
    let st' := st.map (fun p ↦ (toUnivCell p.1, p.2))
    have hav : ∀ c : Fin ω,
        isAvailable (triGrid.induce Set.univ) st' (toUnivCell a) c ↔
        isAvailable triGrid st a c := by
      intro c
      rw [isAvailable_iff, isAvailable_iff]
      constructor
      · intro h p hp hrel
        refine h (toUnivCell p.1, p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩) ?_
        rcases hrel with heq | hadj
        · exact Or.inl (Subtype.ext heq)
        · exact Or.inr hadj
      · intro h q hq hrel
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        refine h p hp ?_
        rcases hrel with heq | hadj
        · exact Or.inl (congrArg Subtype.val heq)
        · exact Or.inr hadj
    have hstep_eq :
        colorPoolStep (triGrid.induce Set.univ) (inducedColor Set.univ) ω (2 * (ω / 7)) (ω / 7)
          st' (toUnivCell a) =
        colorPoolStep triGrid triColor ω (2 * (ω / 7)) (ω / 7) st a := by
      unfold colorPoolStep
      have hf1 :
          (colorPoolFreq ω (2 * (ω / 7)) (inducedColor Set.univ (toUnivCell a))).filter
            (isAvailable (triGrid.induce Set.univ) st' (toUnivCell a)) =
          (colorPoolFreq ω (2 * (ω / 7)) (triColor a)).filter (isAvailable triGrid st a) := by
        ext f
        simp only [Finset.mem_filter, inducedColor_apply, toUnivCell]
        exact and_congr_right fun _ ↦ hav f
      have hf2 :
          (sharedPoolFreq ω (2 * (ω / 7)) (ω / 7)).filter
            (isAvailable (triGrid.induce Set.univ) st' (toUnivCell a)) =
          (sharedPoolFreq ω (2 * (ω / 7)) (ω / 7)).filter (isAvailable triGrid st a) := by
        ext f
        simp only [Finset.mem_filter]
        exact and_congr_right fun _ ↦ hav f
      simp only [hf1, hf2]
    change (match colorPoolStep (triGrid.induce Set.univ) (inducedColor Set.univ) ω
          (2 * (ω / 7)) (ω / 7) st' (toUnivCell a) with
        | none => st'
        | some c => (toUnivCell a, c) :: st') =
      (match colorPoolStep triGrid triColor ω (2 * (ω / 7)) (ω / 7) st a with
        | none => st
        | some c => (a, c) :: st).map (fun p : (ℤ × ℤ) × Fin ω ↦ (toUnivCell p.1, p.2))
    rw [hstep_eq]
    cases colorPoolStep triGrid triColor ω (2 * (ω / 7)) (ω / 7) st a <;> rfl

/-- **Theorem 6 on the full cellular network `triGrid`** (`main.tex:432-493`):
For `ω = 7 * k` (`k ≥ 1`), `3 * O(σ) ≤ 7 * A_CACO(σ)` on every request sequence `σ` in `triGrid`. -/
theorem cacoCellular_competitive_mul_seven {k : ℕ} (hk : 0 < k) (σ : List (ℤ × ℤ)) :
    3 * optCount triGrid (7 * k) σ ≤ 7 * (cacoCellularAlg (7 * k)).accepted σ := by
  have h := caco_competitive_mul_seven Set.univ hk (σ.map toUnivCell)
  have hopt_le : optCount triGrid (7 * k) σ ≤
      optCount (triGrid.induce Set.univ) (7 * k) (σ.map toUnivCell) := by
    rcases exists_opt_assignment triGrid (7 * k) σ with ⟨opt, hopt, hopt_eq⟩
    rw [← hopt_eq]
    let opt' : Fin (σ.map toUnivCell).length → Option (Fin (7 * k)) :=
      fun i ↦ opt ⟨i.val, by simpa using i.isLt⟩
    have hvalid' : IsValidAssignment (triGrid.induce Set.univ) (7 * k) (σ.map toUnivCell) opt' := by
      rw [isValidAssignment_iff]
      intro i j c hi hj hrel
      have hrel0 : σ[i.val]'(by simpa using i.isLt) = σ[j.val]'(by simpa using j.isLt) ∨
          triGrid.Adj (σ[i.val]'(by simpa using i.isLt)) (σ[j.val]'(by simpa using j.isLt)) := by
        rcases hrel with heq | hadj
        · left
          have := congrArg Subtype.val heq
          simpa [toUnivCell] using this
        · right
          simpa [toUnivCell] using hadj
      have hij := (isValidAssignment_iff.mp hopt) ⟨i.val, by simpa using i.isLt⟩
        ⟨j.val, by simpa using j.isLt⟩ c hi hj hrel0
      exact Fin.ext (congrArg (Fin.val : Fin σ.length → ℕ) hij)
    have hacc_eq : acceptedCount opt' = acceptedCount opt := by
      rw [acceptedCount_eq_card, acceptedCount_eq_card]
      refine Finset.card_bij (fun i _ ↦ ⟨i.val, by simpa using i.isLt⟩) ?_ ?_ ?_
      · intro i hi
        simpa [opt'] using hi
      · intro i₁ _ i₂ _ heq
        exact Fin.ext (congrArg (Fin.val : Fin σ.length → ℕ) heq)
      · intro j hj
        refine ⟨⟨j.val, by simp⟩, ?_, Fin.ext rfl⟩
        simpa [opt'] using hj
    rw [← hacc_eq]
    exact acceptedCount_le_optCount hvalid'
  have halg_eq : (cacoAlg Set.univ (7 * k)).accepted (σ.map toUnivCell) =
      (cacoCellularAlg (7 * k)).accepted σ := by
    let U := σ.toFinset
    have hU : ∀ x ∈ σ, x ∈ U := fun x hx ↦ List.mem_toFinset.mpr hx
    let emb : ℤ × ℤ ↪ (Set.univ : Set (ℤ × ℤ)) :=
      ⟨toUnivCell, fun _ _ h ↦ congrArg Subtype.val h⟩
    have hU' : ∀ v ∈ σ.map toUnivCell, v ∈ U.map emb := by
      intro v hv
      rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
      exact Finset.mem_map.mpr ⟨x, hU x hx, rfl⟩
    rw [← (cacoAlg Set.univ (7 * k)).sum_cellAccepted (σ.map toUnivCell) (U.map emb) hU',
      ← (cacoCellularAlg (7 * k)).sum_cellAccepted σ U hU, Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change (cacoAlg Set.univ (7 * k)).cellAccepted (σ.map toUnivCell) (toUnivCell x) =
      (cacoCellularAlg (7 * k)).cellAccepted σ x
    rw [← (cacoAlg Set.univ (7 * k)).card_cellFreqs_eq_cellAccepted _ _,
      ← (cacoCellularAlg (7 * k)).card_cellFreqs_eq_cellAccepted _ _]
    congr 1
    ext f
    rw [cacoAlg, cacoCellularAlg, colorPoolAlg, colorPoolAlg,
      OnlineAlg.mem_cellFreqs_ofStateful_iff, OnlineAlg.mem_cellFreqs_ofStateful_iff,
      runState_cacoCellular_eq, List.mem_map]
    constructor
    · rintro ⟨⟨y, g⟩, hy, hpair⟩
      simp only [Prod.mk.injEq] at hpair
      have hyx : y = x := congrArg Subtype.val hpair.1
      subst hyx
      rw [← hpair.2]
      exact hy
    · intro hx
      exact ⟨(x, f), hx, rfl⟩
  omega

/-- **Theorem 6 on the full cellular network `triGrid`** (`main.tex:432-493`):
For `ω = 7 * k` (`k ≥ 1`),
`asymptoticCompetitiveRatio triGrid (7 * k) (cacoCellularAlg (7 * k)) ≤ 7/3`. -/
theorem cacoCellular_asymptoticCompetitiveRatio_le {k : ℕ} (hk : 0 < k) :
    asymptoticCompetitiveRatio triGrid (7 * k) (cacoCellularAlg (7 * k)) ≤ (7 : ℝ≥0∞) / 3 :=
  asymptoticCompetitiveRatio_le_of_mul_le (p := 3) (q := 7) (by omega)
    (cacoCellular_competitive_mul_seven hk)

end CACO

end Papers.arxiv_1009_2322

end
