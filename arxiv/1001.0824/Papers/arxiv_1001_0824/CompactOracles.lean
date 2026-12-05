module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelesh Khanna Surender Baswana,
   "Approximate Shortest Paths Avoiding a Failed Vertex: Optimal Size Data Structures for
   Unweighted Graph", arXiv:1001.0824, https://arxiv.org/abs/1001.0824. Original paper copyright
   (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0824.SpecialVertices
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Antitone Compression & Compact $O(n / \epsilon)$ Single-Source Distance/Witness Oracles

This module provides reusable Section 4/5 infrastructure for Khanna and Baswana
(`arXiv:1001.0824`):

- **Antitone compression** (`half_le_log_one_add`, `natLog_two_le_two_mul_log`,
  `exists_compressed_antitone`): compresses any antitone sequence in $[1, M]$ into at most
  $1 + \lfloor \log_{1+\epsilon} M \rfloor$ representatives within factor $1 + \epsilon$.
- **Unweighted component helpers** (`liftUWalk`, `projUWalk`, `edistAvoid_induce_comp_eq`,
  `tree_dist_le_edistAvoid`, `edistAvoid_via_ancestor_le`).
- **Compact single-source distance oracle** (`EpsDistOracle`, `theorem_sssp_eps_dist`):
  $O(n / \epsilon)$-space, $O(1)$-query-time $(1+\epsilon)$-approximate avoiding distance oracle
  used on each truncated cluster graph $\mathbf{G}_i(w, \epsilon)$ in Section 5.
- **Compact single-source witness oracle** (`EpsWitnessOracle`, `theorem_sssp_eps_witness`):
  $O(n / \epsilon)$-space, $O(1)$-query-time oracle returning a $(1+\epsilon)$-nearest
  vertex $w \in A$ avoiding $x$ together with an upper-bounding $(1+\epsilon)$-approximate
  distance, used for $\mathbf{N}_i$ in Section 5.
-/

open scoped ENNReal BigOperators

public section

namespace Papers.arxiv_1001_0824

private theorem enat_add_ne_top {a b : ℕ∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a + b ≠ ⊤ := by
  intro h
  rw [ENat.add_eq_top] at h
  exact h.elim ha hb

private theorem enat_add_one_sub_one (a : ℕ∞) : a + 1 - 1 = a := by
  cases a with
  | top => simp
  | coe n =>
    have h1 : ((n : ℕ∞) + 1) = ((n + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    rw [h1]
    exact_mod_cast Nat.add_sub_cancel n 1

/-! ### Logarithmic Compression for Antitone Sequences -/

section AntitoneCompression

/-- Elementary lower bound $\ln(1 + \epsilon) \ge \epsilon / 2$ for $0 < \epsilon \le 1$. -/
theorem half_le_log_one_add {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ε / 2 ≤ Real.log (1 + ε) := by
  have h1p : 0 < 1 + ε := by linarith
  have hexp : 1 + (-(ε / (1 + ε))) ≤ Real.exp (-(ε / (1 + ε))) := by
    have := Real.add_one_le_exp (-(ε / (1 + ε)))
    linarith
  have hinv : 1 / (1 + ε) = 1 + (-(ε / (1 + ε))) := by
    field_simp
    ring
  rw [← hinv, Real.exp_neg, ← one_div] at hexp
  have hle : Real.exp (ε / (1 + ε)) ≤ 1 + ε := by
    have hpos : 0 < Real.exp (ε / (1 + ε)) := Real.exp_pos _
    exact (one_div_le_one_div h1p hpos).mp hexp
  have hlog : ε / (1 + ε) ≤ Real.log (1 + ε) := by
    rw [Real.le_log_iff_exp_le h1p]
    exact hle
  have hhalf : ε / 2 ≤ ε / (1 + ε) := by
    rw [div_le_div_iff₀ (by norm_num) h1p]
    nlinarith
  exact hhalf.trans hlog

/-- Bound $\lfloor \log_2 n \rfloor \le 2 \ln n$ for all $n \ge 1$. -/
theorem natLog_two_le_two_mul_log {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  by_cases hn1 : n = 1
  · subst hn1; simp
  · have hn2 : 2 ≤ n := by omega
    have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h1 : Real.log ((2 : ℝ) ^ (Nat.log 2 n)) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at h1
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := half_le_log_one_add (ε := 1) (by norm_num) le_rfl
      norm_num at this
      exact this
    have hk0 : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Bucketing compression lemma: any antitone function `f : Fin k → ℕ` taking values in `[1, M]`
(`1 ≤ M`) admits a subset `I : Finset (Fin k)` of size at most
`⌊Real.log M / Real.log (1 + ε)⌋₊ + 1` such that every `j : Fin k` is covered by some `i ∈ I`
with `i ≤ j` and `(f i : ℝ) ≤ (1 + ε) * (f j : ℝ)`. -/
theorem exists_compressed_antitone {k M : ℕ} (hM : 1 ≤ M) {f : Fin k → ℕ}
    (hf_anti : Antitone f) (hf_range : ∀ i : Fin k, 1 ≤ f i ∧ f i ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ I : Finset (Fin k),
      I.card ≤ Nat.floor (Real.log (M : ℝ) / Real.log (1 + ε)) + 1 ∧
      ∀ j : Fin k, ∃ i ∈ I, i ≤ j ∧ (f i : ℝ) ≤ (1 + ε) * (f j : ℝ) := by
  classical
  have _ := hf_anti
  have _ := hM
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  let B : Fin k → ℕ := fun i ↦ Nat.floor (Real.log (f i : ℝ) / Real.log (1 + ε))
  let Bimg : Finset ℕ := Finset.univ.image B
  have hBimg_sub :
      Bimg ⊆ Finset.range (Nat.floor (Real.log (M : ℝ) / Real.log (1 + ε)) + 1) := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.floor_mono ?_
    refine div_le_div_of_nonneg_right ?_ hlog_pos.le
    exact Real.log_le_log (by exact_mod_cast (hf_range i).1) (by exact_mod_cast (hf_range i).2)
  have hrep : ∀ b ∈ Bimg, ∃ i : Fin k, B i = b ∧ ∀ j : Fin k, B j = b → i ≤ j := by
    intro b hb
    let S := Finset.univ.filter fun i : Fin k ↦ B i = b
    have hSne : S.Nonempty := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hb
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i, hiS, himin⟩ := S.exists_min_image id hSne
    exact ⟨i, (Finset.mem_filter.mp hiS).2, fun j hj ↦
      himin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩
  let I : Finset (Fin k) := Bimg.attach.image fun b ↦ Classical.choose (hrep b.1 b.2)
  refine ⟨I, ?_, ?_⟩
  · calc
      I.card ≤ Bimg.attach.card := Finset.card_image_le
      _ = Bimg.card := Finset.card_attach
      _ ≤ (Finset.range (Nat.floor (Real.log (M : ℝ) / Real.log (1 + ε)) + 1)).card :=
        Finset.card_le_card hBimg_sub
      _ = Nat.floor (Real.log (M : ℝ) / Real.log (1 + ε)) + 1 := Finset.card_range _
  · intro j
    have hbj : B j ∈ Bimg := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    let i := Classical.choose (hrep (B j) hbj)
    have hisp := Classical.choose_spec (hrep (B j) hbj)
    have hiI : i ∈ I := Finset.mem_image.mpr ⟨⟨B j, hbj⟩, Finset.mem_attach _ _, rfl⟩
    have hij : i ≤ j := hisp.2 j rfl
    have hfi_pos : (0 : ℝ) < (f i : ℝ) := by exact_mod_cast (hf_range i).1
    have hfj_pos : (0 : ℝ) < (f j : ℝ) := by exact_mod_cast (hf_range j).1
    have hlog_fj_nonneg : 0 ≤ Real.log (f j : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (hf_range j).1)
    have h1 : Real.log (f i : ℝ) / Real.log (1 + ε) < (B i : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : (B j : ℝ) ≤ Real.log (f j : ℝ) / Real.log (1 + ε) :=
      Nat.floor_le (div_nonneg hlog_fj_nonneg hlog_pos.le)
    rw [hisp.1] at h1
    have h3 : Real.log (f i : ℝ) / Real.log (1 + ε) <
        Real.log (f j : ℝ) / Real.log (1 + ε) + 1 := by linarith
    have h4 : Real.log (f i : ℝ) < Real.log (f j : ℝ) + Real.log (1 + ε) := by
      have := (mul_lt_mul_iff_left₀ hlog_pos).mpr h3
      have hmul1 : Real.log (1 + ε) * (Real.log (f i : ℝ) / Real.log (1 + ε)) =
          Real.log (f i : ℝ) := mul_div_cancel₀ _ hlog_pos.ne'
      have hmul2 : Real.log (1 + ε) * (Real.log (f j : ℝ) / Real.log (1 + ε) + 1) =
          Real.log (f j : ℝ) + Real.log (1 + ε) := by
        rw [mul_add, mul_div_cancel₀ _ hlog_pos.ne', mul_one]
      linarith
    have h5 : Real.log (f i : ℝ) < Real.log ((1 + ε) * (f j : ℝ)) := by
      rw [Real.log_mul (by linarith) hfj_pos.ne']
      linarith
    have h6 : (f i : ℝ) < (1 + ε) * (f j : ℝ) := by
      have := Real.exp_lt_exp.mpr h5
      rwa [Real.exp_log hfi_pos, Real.exp_log (mul_pos (by linarith) hfj_pos)] at this
    exact ⟨i, hiI, hij, h6.le⟩

end AntitoneCompression

/-! ### Component Walk Helpers (Unweighted Induced Component) -/

section UnweightedCompHelpers

variable {V : Type*}

private theorem adj_of_induce_u {G : SimpleGraph V} {S : Set V} {a b : S}
    (h : (G.induce S).Adj a b) : G.Adj a.1 b.1 :=
  h

private theorem induce_adj_of_u {G : SimpleGraph V} {S : Set V} {a b : S}
    (h : G.Adj a.1 b.1) : (G.induce S).Adj a b :=
  h

/-- Lift a walk in `G.induce {v | G.Reachable r v}` back to a walk in `G`. -/
def liftUWalk {G : SimpleGraph V} {r : V} :
    ∀ {a b : ({v : V | G.Reachable r v} : Set V)},
      (G.induce {v : V | G.Reachable r v}).Walk a b → G.Walk a.1 b.1
  | _, _, .nil => SimpleGraph.Walk.nil
  | _, _, .cons hab q => SimpleGraph.Walk.cons (adj_of_induce_u hab) (liftUWalk q)

/-- Support of `liftUWalk` is the mapped support. -/
theorem liftUWalk_support {G : SimpleGraph V} {r : V} :
    ∀ {a b : ({v : V | G.Reachable r v} : Set V)}
      (q : (G.induce {v : V | G.Reachable r v}).Walk a b),
      (liftUWalk q).support = q.support.map Subtype.val
  | _, _, .nil => rfl
  | _, _, .cons _ q => by
    dsimp only [liftUWalk]
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons]
    congr 1
    exact liftUWalk_support q

/-- Length of `liftUWalk` equals the original walk length. -/
theorem liftUWalk_length {G : SimpleGraph V} {r : V} :
    ∀ {a b : ({v : V | G.Reachable r v} : Set V)}
      (q : (G.induce {v : V | G.Reachable r v}).Walk a b),
      (liftUWalk q).length = q.length
  | _, _, .nil => rfl
  | _, _, .cons _ q => by
    dsimp only [liftUWalk]
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]
    congr 1
    exact liftUWalk_length q

/-- Project a walk in `G` starting in `r`'s connected component into `G.induce`. -/
def projUWalk {G : SimpleGraph V} {r : V} :
    ∀ {a b : V} (ha : G.Reachable r a) (p : G.Walk a b),
      (G.induce {v : V | G.Reachable r v}).Walk
        (⟨a, ha⟩ : ({v : V | G.Reachable r v} : Set V))
        (⟨b, ha.trans p.reachable⟩ : ({v : V | G.Reachable r v} : Set V))
  | _, _, _, .nil => SimpleGraph.Walk.nil
  | a, _, ha, .cons (v := m) hab q =>
    SimpleGraph.Walk.cons
      (induce_adj_of_u (S := {v : V | G.Reachable r v})
        (a := ⟨a, ha⟩) (b := ⟨m, ha.trans (SimpleGraph.Adj.reachable hab)⟩) hab)
      (projUWalk (ha.trans (SimpleGraph.Adj.reachable hab)) q)

/-- Support of `projUWalk` projects back to the original support. -/
theorem projUWalk_support {G : SimpleGraph V} {r : V} :
    ∀ {a b : V} (ha : G.Reachable r a) (p : G.Walk a b),
      (projUWalk ha p).support.map Subtype.val = p.support
  | _, _, _, .nil => rfl
  | _, _, ha, .cons hab q => by
    dsimp only [projUWalk]
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons]
    congr 1
    exact projUWalk_support (ha.trans (SimpleGraph.Adj.reachable hab)) q

/-- Length of `projUWalk` equals the original walk length. -/
theorem projUWalk_length {G : SimpleGraph V} {r : V} :
    ∀ {a b : V} (ha : G.Reachable r a) (p : G.Walk a b),
      (projUWalk ha p).length = p.length
  | _, _, _, .nil => rfl
  | _, _, ha, .cons hab q => by
    dsimp only [projUWalk]
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]
    congr 1
    exact projUWalk_length (ha.trans (SimpleGraph.Adj.reachable hab)) q

/-- Avoiding unweighted distance in `G.induce {u | G.Reachable r u}` agrees with `edistAvoid G`. -/
theorem edistAvoid_induce_comp_eq {G : SimpleGraph V} {r v x : V}
    (hv : G.Reachable r v) (hx : G.Reachable r x) :
    edistAvoid (G.induce {u : V | G.Reachable r u}) ⟨x, hx⟩
      ⟨r, SimpleGraph.Reachable.refl r⟩ ⟨v, hv⟩ = edistAvoid G x r v := by
  refine le_antisymm ?_ ?_
  · refine le_edistAvoid fun p hpx ↦ ?_
    have hpxR : (⟨x, hx⟩ : ({u : V | G.Reachable r u} : Set V)) ∉
        (projUWalk (SimpleGraph.Reachable.refl r) p).support := by
      intro hmem
      apply hpx
      rw [← projUWalk_support (SimpleGraph.Reachable.refl r) p]
      exact List.mem_map.mpr ⟨⟨x, hx⟩, hmem, rfl⟩
    have hle := edistAvoid_le (projUWalk (SimpleGraph.Reachable.refl r) p) hpxR
    rwa [projUWalk_length] at hle
  · refine le_edistAvoid fun q hqx ↦ ?_
    have hqxG : x ∉ (liftUWalk q).support := by
      rw [liftUWalk_support]
      intro hmem
      obtain ⟨y, hyq, hyx⟩ := List.mem_map.mp hmem
      exact hqx ((Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hyq)
    have hle := edistAvoid_le (liftUWalk q) hqxG
    rwa [liftUWalk_length] at hle

/-- In a BFS shortest-path tree `T`, `T.dist r v ≤ edistAvoid G x r v`. -/
theorem tree_dist_le_edistAvoid {G T : SimpleGraph V} {r x v : V}
    (hBFS : IsShortestPathTree G (fun _ _ ↦ 1) r T) :
    (T.dist r v : ℕ∞) ≤ edistAvoid G x r v := by
  have h1 : (T.dist r v : ℝ≥0∞) = wdist G (fun _ _ ↦ 1) r v := by
    rw [← hBFS.dist_eq v, walkWeight_mapLe, walkWeight_one,
      hBFS.isTree.uniquePath_length_eq_dist r v]
    simp
  have h2 : wdist G (fun _ _ ↦ 1) r v ≤ wdistAvoid G (fun _ _ ↦ 1) x r v :=
    wdist_le_wdistAvoid G (fun _ _ ↦ 1) x r v
  rw [← h1, ← toENNReal_edistAvoid_eq_wdistAvoid_one] at h2
  have h3 : ENat.toENNReal (T.dist r v : ℕ∞) ≤ ENat.toENNReal (edistAvoid G x r v) := by
    simpa using h2
  exact ENat.toENNReal_le.mp h3

/-- If `u` is an ancestor of `v` and `x` does not lie in `T_r(u)`, then
`edistAvoid G x r u + T.dist u v ≤ edistAvoid G x r v + 2 * T.dist u v` and
`edistAvoid G x r v ≠ ⊤ ↔ edistAvoid G x r u ≠ ⊤`. -/
theorem edistAvoid_via_ancestor_le {G T : SimpleGraph V} {r x u v : V}
    (hBFS : IsShortestPathTree G (fun _ _ ↦ 1) r T)
    (huv : hBFS.isTree.IsAncestor r u v) (hx_out : x ∉ hBFS.isTree.sector r u) :
    edistAvoid G x r u + (T.dist u v : ℕ∞) ≤ edistAvoid G x r v + 2 * (T.dist u v : ℕ∞) ∧
      (edistAvoid G x r v ≠ ⊤ ↔ edistAvoid G x r u ≠ ⊤) := by
  have huv_dist : wdist G (fun _ _ ↦ 1) u v = (T.dist u v : ℝ≥0∞) := by
    rw [← (hBFS.dist_eq_of_isAncestor huv).1, walkWeight_mapLe, walkWeight_one,
      hBFS.isTree.uniquePath_length_eq_dist u v]
    simp
  have huv_avoid : edistAvoid G x u v = (T.dist u v : ℕ∞) := by
    have h1 := hBFS.wdistAvoid_eq_of_isAncestor_not_mem_sector huv hx_out
    rw [← toENNReal_edistAvoid_eq_wdistAvoid_one, huv_dist] at h1
    exact ENat.toENNReal_inj.mp (by simpa using h1)
  have hvu_avoid : edistAvoid G x v u = (T.dist u v : ℕ∞) := by
    rw [edistAvoid_comm, huv_avoid]
  have hbound : edistAvoid G x r u + (T.dist u v : ℕ∞) ≤
      edistAvoid G x r v + 2 * (T.dist u v : ℕ∞) := by
    calc
      edistAvoid G x r u + (T.dist u v : ℕ∞)
          ≤ (edistAvoid G x r v + edistAvoid G x v u) + (T.dist u v : ℕ∞) :=
            add_le_add (edistAvoid_triangle G x r v u) le_rfl
      _ = edistAvoid G x r v + 2 * (T.dist u v : ℕ∞) := by
            rw [hvu_avoid, add_assoc, two_mul]
  refine ⟨hbound, ?_⟩
  constructor
  · intro hv_fin
    have htop_ne : edistAvoid G x r v + 2 * (T.dist u v : ℕ∞) ≠ ⊤ := by
      have h1 : (2 * (T.dist u v : ℕ∞)) ≠ ⊤ := by
        have : (2 * (T.dist u v : ℕ∞)) = ((2 * T.dist u v : ℕ) : ℕ∞) := by push_cast; rfl
        rw [this]
        exact ENat.natCast_ne_top _
      exact enat_add_ne_top hv_fin h1
    exact ne_top_of_le_ne_top htop_ne (le_self_add.trans hbound)
  · intro hu_fin
    have htri := edistAvoid_triangle G x r u v
    rw [huv_avoid] at htri
    exact ne_top_of_le_ne_top (enat_add_ne_top hu_fin (ENat.natCast_ne_top _)) htri

end UnweightedCompHelpers

/-! ### Compact $O(n / \epsilon)$ Single-Source Distance & Witness Oracles (for Section 5) -/

section CompactSingleSourceOracles

variable {V : Type*}

/-- Concrete $O(n / \epsilon)$-space, $O(1)$-query-time single-source $(1+\epsilon)$-approximate
distance oracle avoiding a failed vertex (no $\log n$ factor, used on each truncated cluster
graph $\mathbf{G}_i(w, \epsilon)$ in Section 5). -/
structure EpsDistOracle [Fintype V] (G : SimpleGraph V) (r : V) (ε : ℝ) where
  /-- Internal special-vertex parameter $\epsilon' = \min(\epsilon, 1) / 4$. -/
  eps' : ℝ
  /-- `0 < eps' < 1`. -/
  eps'_bounds : 0 < eps' ∧ eps' < 1
  /-- Fintype on `r`'s connected component. -/
  compFintype : Fintype ({v : V | G.Reachable r v} : Set V)
  /-- BFS tree on `r`'s connected component. -/
  compTree : SimpleGraph ({v : V | G.Reachable r v} : Set V)
  /-- Shortest-path tree certificate. -/
  compBFS : IsShortestPathTree (G.induce {v : V | G.Reachable r v}) (fun _ _ ↦ 1)
    ⟨r, SimpleGraph.Reachable.refl r⟩ compTree
  /-- Stored `edistAvoid G (parent v) r v` for each non-root vertex `v` (`n` words). -/
  parentAvoidDist : ({v : V | G.Reachable r v} : Set V) → ℕ∞
  /-- Exact `edistAvoid G x r u` table of length `level(u)` for each special vertex `u ∈ S`. -/
  specialDist : ∀ u : ({v : V | G.Reachable r v} : Set V),
    Fin (compTree.dist ⟨r, SimpleGraph.Reachable.refl r⟩ u) → ℕ∞
  /-- Total words stored: `4n` (levels, `S(v)`, `parentAvoidDist`, LCA/LA) plus
  $\sum_{u \in S} \mathrm{level}(u) \le (8 / \min(\epsilon, 1)) n$. -/
  spaceWords : ℕ :=
    let _ := compFintype
    4 * Fintype.card V +
      ∑ u ∈ (Set.toFinite
          (specialSet compBFS.isTree ⟨r, SimpleGraph.Reachable.refl r⟩ eps')).toFinset,
        compTree.dist ⟨r, SimpleGraph.Reachable.refl r⟩ u
  /-- Concrete space-formula witness. -/
  spaceWords_eq : spaceWords =
    let _ := compFintype
    4 * Fintype.card V +
      ∑ u ∈ (Set.toFinite
          (specialSet compBFS.isTree ⟨r, SimpleGraph.Reachable.refl r⟩ eps')).toFinset,
        compTree.dist ⟨r, SimpleGraph.Reachable.refl r⟩ u

/-- $O(1)$-time query answering for `EpsDistOracle`. -/
noncomputable def EpsDistOracle.queryDist [Fintype V] {G : SimpleGraph V} {r : V} {ε : ℝ}
    (O : EpsDistOracle G r ε) (v x : V) : ℕ∞ := by
  classical
  let _ := O.compFintype
  let rR : ({v : V | G.Reachable r v} : Set V) := ⟨r, SimpleGraph.Reachable.refl r⟩
  exact if hv : G.Reachable r v then
    if hx : G.Reachable r x then
      let vR : ({v : V | G.Reachable r v} : Set V) := ⟨v, hv⟩
      let xR : ({v : V | G.Reachable r v} : Set V) := ⟨x, hx⟩
      if hxv : O.compBFS.isTree.IsAncestor rR xR vR then
        if hne : xR = vR then ⊤
        else if xR = rR then ⊤
        else if vR ∈ specialSet O.compBFS.isTree rR O.eps' then
          have hlt : O.compTree.dist rR xR < O.compTree.dist rR vR := by
            have := O.compBFS.isTree.vertexLength_lt_of_isAncestor_ne hxv hne
            rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this; exact this
          O.specialDist vR ⟨O.compTree.dist rR xR, hlt⟩
        else
          let u := nearestSpecial O.compBFS.isTree rR O.eps' vR
          if hxu : O.compBFS.isTree.IsAncestor rR xR u ∧ xR ≠ u then
            have hlt : O.compTree.dist rR xR < O.compTree.dist rR u := by
              have := O.compBFS.isTree.vertexLength_lt_of_isAncestor_ne hxu.1 hxu.2
              rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this; exact this
            O.specialDist u ⟨O.compTree.dist rR xR, hlt⟩ + (O.compTree.dist u vR : ℕ∞)
          else
            let c := childToward O.compBFS.isTree rR xR vR
            O.parentAvoidDist c + (O.compTree.dist c vR : ℕ∞)
      else (O.compTree.dist rR vR : ℕ∞)
    else (O.compTree.dist rR ⟨v, hv⟩ : ℕ∞)
  else ⊤

/-- Existence of a concrete $O(n / \min(\epsilon, 1))$-space (`≤ (12 / min ε 1) * n` words),
$O(1)$-query-time single-source $(1+\epsilon)$-approximate avoiding distance oracle for any
finite unweighted graph `G`, source `r`, and `ε > 0`. -/
theorem theorem_sssp_eps_dist [Fintype V] (G : SimpleGraph V) (r : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ O : EpsDistOracle G r ε,
      (O.spaceWords : ℝ) ≤ (12 / min ε 1) * (Fintype.card V : ℝ) ∧
      ∀ v x : V,
        edistAvoid G x r v ≤ O.queryDist v x ∧
        (O.queryDist v x = ⊤ ↔ edistAvoid G x r v = ⊤) ∧
        (∀ d q : ℕ, edistAvoid G x r v = (d : ℕ∞) → O.queryDist v x = (q : ℕ∞) →
          (q : ℝ) ≤ (1 + ε) * (d : ℝ)) := by
  classical
  set δ := min ε 1
  have hδ0 : 0 < δ := lt_min hε zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right ε 1
  have hδε : δ ≤ ε := min_le_left ε 1
  set ε' := δ / 4
  have hε'0 : 0 < ε' := by dsimp only [ε']; linarith
  have hε'1 : ε' < 1 := by dsimp only [ε']; linarith
  have h4ε' : 4 * ε' ≤ ε := by dsimp only [ε']; linarith
  let R := ({v : V | G.Reachable r v} : Set V)
  let GR := G.induce {v : V | G.Reachable r v}
  let rR : R := ⟨r, SimpleGraph.Reachable.refl r⟩
  let instR : Fintype R := Fintype.ofFinite R
  have hw1 : IsPosWeight GR (fun _ _ ↦ (1 : NNReal)) :=
    ⟨fun {_ _} _ ↦ zero_lt_one, fun _ _ ↦ rfl⟩
  have hconnR : GR.Connected := by
    have : Nonempty R := ⟨rR⟩
    refine ⟨fun a b ↦ ?_⟩
    have hreach : ∀ u : R, GR.Reachable rR u := fun u ↦ by
      obtain ⟨p⟩ := u.2; exact ⟨projUWalk (SimpleGraph.Reachable.refl r) p⟩
    exact (hreach a).symm.trans (hreach b)
  obtain ⟨TR, hBFS⟩ := exists_isShortestPathTree hconnR hw1 rR
  let : Fintype R := instR
  let O : EpsDistOracle G r ε :=
    { eps' := ε'
      eps'_bounds := ⟨hε'0, hε'1⟩
      compFintype := instR
      compTree := TR
      compBFS := hBFS
      parentAvoidDist := fun c ↦ edistAvoid GR (hBFS.isTree.treeParent rR c) rR c
      specialDist := fun u k ↦ edistAvoid GR (ancestorAtDepth hBFS.isTree rR u k.1) rR u
      spaceWords_eq := rfl }
  refine ⟨O, ?_, ?_⟩
  · -- Space bound: `4n + ∑_{u ∈ S} level(u) ≤ 4n + (8 / δ) n ≤ (12 / δ) n`.
    rw [O.spaceWords_eq]
    dsimp only [O]
    have hnR_le : (Fintype.card R : ℝ) ≤ (Fintype.card V : ℝ) :=
      Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
    have hsum := sum_level_specialSet_le hBFS.isTree rR hε'0
    have heq : (2 / ε') * (Fintype.card R : ℝ) = (8 / δ) * (Fintype.card R : ℝ) := by
      dsimp only [ε']; field_simp; ring
    have h4 : (4 : ℝ) * (Fintype.card V : ℝ) ≤ (4 / δ) * (Fintype.card V : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ0]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
    have h8 : (8 / δ) * (Fintype.card R : ℝ) ≤ (8 / δ) * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_left hnR_le (by positivity)
    push_cast
    have h12 : (4 / δ) * (Fintype.card V : ℝ) + (8 / δ) * (Fintype.card V : ℝ) =
        (12 / δ) * (Fintype.card V : ℝ) := by ring
    linarith
  · -- Query correctness for every `v, x : V`.
    intro v x
    unfold EpsDistOracle.queryDist
    dsimp only [O]
    split_ifs with hv hx hxv hne hxr hvS hxu
    · have heq : x = v := congrArg Subtype.val hne
      subst heq; simp [edistAvoid_eq_top_right]
    · have heq : x = r := congrArg Subtype.val hxr
      subst heq; simp [edistAvoid_eq_top_left]
    · have hw_eq := edistAvoid_induce_comp_eq hv hx
      have hlt : TR.dist rR ⟨x, hx⟩ < TR.dist rR ⟨v, hv⟩ := by
        have := hBFS.isTree.vertexLength_lt_of_isAncestor_ne hxv hne
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this; exact this
      have hx_eq : ancestorAtDepth hBFS.isTree rR ⟨v, hv⟩ (TR.dist rR ⟨x, hx⟩) = ⟨x, hx⟩ := by
        have h1 := ancestorAtDepth_isAncestor hBFS.isTree rR ⟨v, hv⟩ (TR.dist rR ⟨x, hx⟩)
        have h2 := dist_ancestorAtDepth hBFS.isTree (le_of_lt hlt)
        exact hBFS.isTree.isAncestor_antisymm
          (isAncestor_of_isAncestor_of_dist_le hBFS.isTree h1 hxv (by omega))
          (isAncestor_of_isAncestor_of_dist_le hBFS.isTree hxv h1 (by omega))
      rw [hx_eq, hw_eq]
      refine ⟨le_rfl, Iff.rfl, fun d q hd hq ↦ ?_⟩
      have hdq : q = d := ENat.natCast_inj.mp (hq.symm.trans hd)
      rw [hdq]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
    · -- `vR ∉ S`, `xR ≺ u = S(vR)`.
      have hw_eq := edistAvoid_induce_comp_eq hv hx
      set u := nearestSpecial hBFS.isTree rR ε' ⟨v, hv⟩
      have huv : hBFS.isTree.IsAncestor rR u ⟨v, hv⟩ :=
        nearestSpecial_isAncestor hBFS.isTree rR ε' _
      have hlt : TR.dist rR ⟨x, hx⟩ < TR.dist rR u := by
        have := hBFS.isTree.vertexLength_lt_of_isAncestor_ne hxu.1 hxu.2
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this; exact this
      have hx_eq : ancestorAtDepth hBFS.isTree rR u (TR.dist rR ⟨x, hx⟩) = ⟨x, hx⟩ := by
        have h1 := ancestorAtDepth_isAncestor hBFS.isTree rR u (TR.dist rR ⟨x, hx⟩)
        have h2 := dist_ancestorAtDepth hBFS.isTree (le_of_lt hlt)
        exact hBFS.isTree.isAncestor_antisymm
          (isAncestor_of_isAncestor_of_dist_le hBFS.isTree h1 hxu.1 (by omega))
          (isAncestor_of_isAncestor_of_dist_le hBFS.isTree hxu.1 h1 (by omega))
      rw [hx_eq]
      have hx_out_u : (⟨x, hx⟩ : R) ∉ hBFS.isTree.sector rR u := fun hux ↦
        hxu.2 (hBFS.isTree.isAncestor_antisymm hxu.1 hux)
      have hvia := edistAvoid_via_ancestor_le hBFS huv hx_out_u
      have huv_avoid : edistAvoid GR ⟨x, hx⟩ u ⟨v, hv⟩ = (TR.dist u ⟨v, hv⟩ : ℕ∞) := by
        have h1 := hBFS.wdistAvoid_eq_of_isAncestor_not_mem_sector huv hx_out_u
        have h2 : wdist GR (fun _ _ ↦ 1) u ⟨v, hv⟩ = (TR.dist u ⟨v, hv⟩ : ℝ≥0∞) := by
          rw [← (hBFS.dist_eq_of_isAncestor huv).1, walkWeight_mapLe, walkWeight_one,
            hBFS.isTree.uniquePath_length_eq_dist u ⟨v, hv⟩]; simp
        rw [← toENNReal_edistAvoid_eq_wdistAvoid_one, h2] at h1
        exact ENat.toENNReal_inj.mp (by simpa using h1)
      have hlo : edistAvoid G x r v ≤
          edistAvoid GR ⟨x, hx⟩ rR u + (TR.dist u ⟨v, hv⟩ : ℕ∞) := by
        rw [← hw_eq, ← huv_avoid]; exact edistAvoid_triangle GR ⟨x, hx⟩ rR u ⟨v, hv⟩
      refine ⟨hlo, ?_, fun d q hd hq ↦ ?_⟩
      · rw [← hw_eq, ENat.add_eq_top]
        constructor
        · rintro (htop | htop)
          · by_contra hfin; exact (hvia.2.mp hfin) htop
          · exact (ENat.natCast_ne_top _ htop).elim
        · intro htop
          left
          by_contra hfin
          exact (hvia.2.mpr hfin) htop
      · have hle := hvia.1
        rw [hq, hw_eq, hd] at hle
        have hnat : q ≤ d + 2 * TR.dist u ⟨v, hv⟩ := by exact_mod_cast hle
        have hprop1 := lemma_prop1 hBFS.isTree rR hε'0 hε'1 hvS
        have htr_le : (TR.dist rR ⟨v, hv⟩ : ℝ) ≤ (d : ℝ) := by
          have h1 := tree_dist_le_edistAvoid (x := ⟨x, hx⟩) hBFS (v := ⟨v, hv⟩)
          rw [hw_eq, hd] at h1; exact_mod_cast h1
        have h2frac : 2 * ε' / (1 + ε') ≤ 2 * ε' := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have hqr : (q : ℝ) ≤ (d : ℝ) + 2 * (TR.dist u ⟨v, hv⟩ : ℝ) := by exact_mod_cast hnat
        have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        have huz_le : (TR.dist u ⟨v, hv⟩ : ℝ) ≤ 2 * ε' * (d : ℝ) :=
          hprop1.trans ((mul_le_mul_of_nonneg_left htr_le (by positivity)).trans
            (mul_le_mul_of_nonneg_right h2frac hd0))
        nlinarith
    · -- `vR ∉ S`, `S(vR) ⪯ xR ≺ vR`.
      have hw_eq := edistAvoid_induce_comp_eq hv hx
      set u := nearestSpecial hBFS.isTree rR ε' ⟨v, hv⟩
      set c := childToward hBFS.isTree rR ⟨x, hx⟩ ⟨v, hv⟩
      have hxc := isChild_childToward hBFS.isTree hxv hne
      have hcv : hBFS.isTree.IsAncestor rR c ⟨v, hv⟩ := childToward_isAncestor hBFS.isTree
      have hpar_c : hBFS.isTree.treeParent rR c = ⟨x, hx⟩ :=
        hBFS.isTree.isAncestor_treeParent_of_isChild hxc
      rw [hpar_c]
      have hx_out_c : (⟨x, hx⟩ : R) ∉ hBFS.isTree.sector rR c :=
        hBFS.isTree.notMem_sector_of_isChild hxc
      have hvia := edistAvoid_via_ancestor_le hBFS hcv hx_out_c
      have hcv_avoid : edistAvoid GR ⟨x, hx⟩ c ⟨v, hv⟩ = (TR.dist c ⟨v, hv⟩ : ℕ∞) := by
        have h1 := hBFS.wdistAvoid_eq_of_isAncestor_not_mem_sector hcv hx_out_c
        have h2 : wdist GR (fun _ _ ↦ 1) c ⟨v, hv⟩ = (TR.dist c ⟨v, hv⟩ : ℝ≥0∞) := by
          rw [← (hBFS.dist_eq_of_isAncestor hcv).1, walkWeight_mapLe, walkWeight_one,
            hBFS.isTree.uniquePath_length_eq_dist c ⟨v, hv⟩]; simp
        rw [← toENNReal_edistAvoid_eq_wdistAvoid_one, h2] at h1
        exact ENat.toENNReal_inj.mp (by simpa using h1)
      have hlo : edistAvoid G x r v ≤
          edistAvoid GR ⟨x, hx⟩ rR c + (TR.dist c ⟨v, hv⟩ : ℕ∞) := by
        rw [← hw_eq, ← hcv_avoid]; exact edistAvoid_triangle GR ⟨x, hx⟩ rR c ⟨v, hv⟩
      have hux_le : TR.dist rR u ≤ TR.dist rR ⟨x, hx⟩ := by
        by_contra hgt
        push Not at hgt
        exact hxu ⟨isAncestor_of_isAncestor_of_dist_le hBFS.isTree hxv
          (nearestSpecial_isAncestor hBFS.isTree rR ε' ⟨v, hv⟩) (le_of_lt hgt),
          fun h ↦ by rw [h] at hgt; omega⟩
      have hcv_le_uv : TR.dist c ⟨v, hv⟩ ≤ TR.dist u ⟨v, hv⟩ := by
        have hhapp_c := congrArg SimpleGraph.Walk.length
          (hBFS.isTree.uniquePath_append_of_mem_support hcv)
        have hhapp_u := congrArg SimpleGraph.Walk.length
          (hBFS.isTree.uniquePath_append_of_mem_support
            (nearestSpecial_isAncestor hBFS.isTree rR ε' ⟨v, hv⟩))
        rw [SimpleGraph.Walk.length_append, hBFS.isTree.uniquePath_length_eq_dist rR c,
          hBFS.isTree.uniquePath_length_eq_dist c ⟨v, hv⟩,
          hBFS.isTree.uniquePath_length_eq_dist rR ⟨v, hv⟩] at hhapp_c
        rw [SimpleGraph.Walk.length_append, hBFS.isTree.uniquePath_length_eq_dist rR u,
          hBFS.isTree.uniquePath_length_eq_dist u ⟨v, hv⟩,
          hBFS.isTree.uniquePath_length_eq_dist rR ⟨v, hv⟩] at hhapp_u
        have hdc := (hBFS.isTree.isChild_iff_adj_and_dist_eq.mp hxc).2
        dsimp only [rR, c] at *
        omega
      refine ⟨hlo, ?_, fun d q hd hq ↦ ?_⟩
      · rw [← hw_eq, ENat.add_eq_top]
        constructor
        · rintro (htop | htop)
          · by_contra hfin; exact (hvia.2.mp hfin) htop
          · exact (ENat.natCast_ne_top _ htop).elim
        · intro htop
          left
          by_contra hfin
          exact (hvia.2.mpr hfin) htop
      · have hle := hvia.1
        rw [hq, hw_eq, hd] at hle
        have hnat : q ≤ d + 2 * TR.dist c ⟨v, hv⟩ := by exact_mod_cast hle
        have hprop1 := lemma_prop1 hBFS.isTree rR hε'0 hε'1 hvS
        have htr_le : (TR.dist rR ⟨v, hv⟩ : ℝ) ≤ (d : ℝ) := by
          have h1 := tree_dist_le_edistAvoid (x := ⟨x, hx⟩) hBFS (v := ⟨v, hv⟩)
          rw [hw_eq, hd] at h1; exact_mod_cast h1
        have h2frac : 2 * ε' / (1 + ε') ≤ 2 * ε' := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have hqr : (q : ℝ) ≤ (d : ℝ) + 2 * (TR.dist c ⟨v, hv⟩ : ℝ) := by exact_mod_cast hnat
        have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        have hcv_r : (TR.dist c ⟨v, hv⟩ : ℝ) ≤ 2 * ε' * (d : ℝ) :=
          (Nat.cast_le.mpr hcv_le_uv).trans
            (hprop1.trans ((mul_le_mul_of_nonneg_left htr_le (by positivity)).trans
              (mul_le_mul_of_nonneg_right h2frac hd0)))
        nlinarith
    · -- `xR` not ancestor of `vR`: exact tree distance.
      have hw_eq := edistAvoid_induce_comp_eq hv hx
      have heq : edistAvoid G x r v = (TR.dist rR ⟨v, hv⟩ : ℕ∞) := by
        rw [← hw_eq]
        have h1 := hBFS.wdistAvoid_eq_of_not_isAncestor hxv
        rw [← toENNReal_edistAvoid_eq_wdistAvoid_one, ← hBFS.dist_eq ⟨v, hv⟩,
          walkWeight_mapLe, walkWeight_one,
          hBFS.isTree.uniquePath_length_eq_dist rR ⟨v, hv⟩] at h1
        exact ENat.toENNReal_inj.mp (by simpa using h1)
      rw [heq]
      refine ⟨le_rfl, Iff.rfl, fun d q hd hq ↦ ?_⟩
      have hdq : q = d := ENat.natCast_inj.mp (hq.symm.trans hd)
      rw [hdq]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
    · -- `v` reachable, `x` unreachable: exact distance.
      have heq : edistAvoid G x r v = (TR.dist rR ⟨v, hv⟩ : ℕ∞) := by
        refine le_antisymm ?_ ?_
        · let hwalk := liftUWalk ((hBFS.isTree.uniquePath rR ⟨v, hv⟩).mapLe hBFS.le)
          have hav : x ∉ hwalk.support := by
            rw [liftUWalk_support]
            intro hmem
            obtain ⟨y, _, hyx⟩ := List.mem_map.mp hmem
            exact hx (hyx ▸ y.2)
          have hlen : hwalk.length = TR.dist rR ⟨v, hv⟩ := by
            rw [liftUWalk_length, SimpleGraph.Walk.length_mapLe,
              hBFS.isTree.uniquePath_length_eq_dist rR ⟨v, hv⟩]
          rw [← hlen]; exact edistAvoid_le hwalk hav
        · refine le_edistAvoid fun q _ ↦ ?_
          have h1 : (TR.dist rR ⟨v, hv⟩ : ℝ≥0∞) = wdist GR (fun _ _ ↦ 1) rR ⟨v, hv⟩ := by
            rw [← hBFS.dist_eq ⟨v, hv⟩, walkWeight_mapLe, walkWeight_one,
              hBFS.isTree.uniquePath_length_eq_dist rR ⟨v, hv⟩]; simp
          have hqR := wdist_le (fun _ _ ↦ (1 : NNReal))
            (projUWalk (SimpleGraph.Reachable.refl r) q)
          rw [← h1, walkWeight_one, projUWalk_length] at hqR
          exact_mod_cast hqR
      rw [heq]
      refine ⟨le_rfl, Iff.rfl, fun d q hd hq ↦ ?_⟩
      have hdq : q = d := ENat.natCast_inj.mp (hq.symm.trans hd)
      rw [hdq]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
    · -- `v` unreachable: `⊤`.
      have htop : edistAvoid G x r v = ⊤ := by
        by_contra hfin
        obtain ⟨p, _, _⟩ := exists_path_length_eq_edistAvoid hfin
        exact hv ⟨p.1⟩
      simp [htop]

/-- Super-source graph $G_A$ on `Option V`: connects `none` to every `some a` (`a ∈ A`) and keeps
all original edges of `G` on `some u, some v`. -/
def superSourceGraph (G : SimpleGraph V) (A : Set V) : SimpleGraph (Option V) where
  Adj u v :=
    match u, v with
    | none, some a => a ∈ A
    | some a, none => a ∈ A
    | some x, some y => G.Adj x y
    | none, none => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | none => exact h
    | some a => exact G.loopless.irrefl a h⟩

/-- Any walk in `superSourceGraph G A` avoiding both `none` and `some x` projects to a walk of the
same length in `G` avoiding `x`. -/
private theorem projSuperWalk {G : SimpleGraph V} {A : Set V} {x : V}
    {a0 b0 : Option V} (r : (superSourceGraph G A).Walk a0 b0)
    (hrn : (none : Option V) ∉ r.support) (hrx : (some x : Option V) ∉ r.support)
    (a b : V) (ha : a0 = some a) (hb : b0 = some b) :
    ∃ p : G.Walk a b, x ∉ p.support ∧ p.length = r.length := by
  induction r generalizing a b with
  | nil =>
    have hab : a = b := Option.some.inj (ha.symm.trans hb)
    subst hab
    refine ⟨SimpleGraph.Walk.nil, ?_, rfl⟩
    intro hmem
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
    exact hrx (by rw [ha, hmem]; simp)
  | @cons a0 b0 c0 hab r' ih =>
    cases b0 with
    | none =>
      exfalso
      apply hrn
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]
      exact Or.inr r'.start_mem_support
    | some m =>
      have hrn' : (none : Option V) ∉ r'.support := fun h ↦ hrn (by simp [h])
      have hrx' : (some x : Option V) ∉ r'.support := fun h ↦ hrx (by simp [h])
      obtain ⟨p', hp'x, hp'l⟩ := ih hrn' hrx' m b rfl hb
      have ham : G.Adj a m := by rw [ha] at hab; exact hab
      refine ⟨SimpleGraph.Walk.cons ham p', ?_, by simp [hp'l]⟩
      intro hmem
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
      rcases hmem with rfl | h2
      · apply hrx
        rw [SimpleGraph.Walk.support_cons, List.mem_cons]
        exact Or.inl ha.symm
      · exact hp'x h2

/-- Concrete $O(n / \epsilon)$-space, $O(1)$-query-time witness oracle $\mathbf{N}_i$ for
Section 5: given a vertex subset `A`, answers queries `(v, x)` by returning a vertex `w ∈ A`
(with `w ≠ x`) together with an upper-bounding $(1 + \epsilon)$-approximate avoiding distance to
`A`. -/
structure EpsWitnessOracle [Fintype V] (G : SimpleGraph V) (A : Set V) (ε : ℝ) where
  /-- Underlying `EpsDistOracle` on `superSourceGraph G A` rooted at `none` with accuracy
  `ε / 2`. -/
  distOracle : EpsDistOracle (superSourceGraph G A) none (ε / 2)
  /-- Witness vertex `w ∈ A` realizing `parentAvoidDist c` for each `c` in `none`'s component. -/
  parentWitness :
    ({u : Option V | (superSourceGraph G A).Reachable none u} : Set (Option V)) → Option V
  /-- Witness vertex `w ∈ A` realizing `specialDist u k` for each special vertex `u` and ancestor
  depth `k`. -/
  specialWitness :
    ∀ u : ({u : Option V | (superSourceGraph G A).Reachable none u} : Set (Option V)),
      Fin (distOracle.compTree.dist ⟨none, SimpleGraph.Reachable.refl none⟩ u) → Option V
  /-- Witness vertex `w ∈ A` realizing the BFS tree distance `dist(none, v)` (`n` words). -/
  treeWitness : V → Option V
  /-- Total words: `2 * distOracle.spaceWords + 2 * n` (storing 1 witness word per distance entry
  plus membership flag for `A` and `treeWitness`). -/
  spaceWords : ℕ := 2 * distOracle.spaceWords + 2 * Fintype.card V
  /-- Space-formula certificate. -/
  spaceWords_eq : spaceWords = 2 * distOracle.spaceWords + 2 * Fintype.card V

/-- $O(1)$-time witness query for `EpsWitnessOracle`. -/
noncomputable def EpsWitnessOracle.queryWitness [Fintype V] {G : SimpleGraph V} {A : Set V}
    {ε : ℝ} (O : EpsWitnessOracle G A ε) (v x : V) : Option V := by
  classical
  let _ := O.distOracle.compFintype
  let GA := superSourceGraph G A
  let rA : ({u : Option V | GA.Reachable none u} : Set (Option V)) :=
    ⟨none, SimpleGraph.Reachable.refl none⟩
  exact if hxv : x = v then none
  else if v ∈ A then some v
  else if hv : GA.Reachable none (some v) then
    if hx : GA.Reachable none (some x) then
      let vR : ({u : Option V | GA.Reachable none u} : Set (Option V)) := ⟨some v, hv⟩
      let xR : ({u : Option V | GA.Reachable none u} : Set (Option V)) := ⟨some x, hx⟩
      if hxv_anc : O.distOracle.compBFS.isTree.IsAncestor rA xR vR then
        have hne : xR ≠ vR := fun h ↦
          hxv (Option.some.inj (congrArg Subtype.val h))
        if vR ∈ specialSet O.distOracle.compBFS.isTree rA O.distOracle.eps' then
          have hlt : O.distOracle.compTree.dist rA xR < O.distOracle.compTree.dist rA vR := by
            have := O.distOracle.compBFS.isTree.vertexLength_lt_of_isAncestor_ne hxv_anc hne
            rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this; exact this
          O.specialWitness vR ⟨O.distOracle.compTree.dist rA xR, hlt⟩
        else
          let u := nearestSpecial O.distOracle.compBFS.isTree rA O.distOracle.eps' vR
          if hxu : O.distOracle.compBFS.isTree.IsAncestor rA xR u ∧ xR ≠ u then
            have hlt : O.distOracle.compTree.dist rA xR < O.distOracle.compTree.dist rA u := by
              have := O.distOracle.compBFS.isTree.vertexLength_lt_of_isAncestor_ne hxu.1 hxu.2
              rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this; exact this
            O.specialWitness u ⟨O.distOracle.compTree.dist rA xR, hlt⟩
          else
            let c := childToward O.distOracle.compBFS.isTree rA xR vR
            O.parentWitness c
      else O.treeWitness v
    else O.treeWitness v
  else none

/-- $O(1)$-time $(1+\epsilon)$-approximate avoiding distance to `A` accompanying
`EpsWitnessOracle.queryWitness`. -/
noncomputable def EpsWitnessOracle.queryDist [Fintype V] {G : SimpleGraph V} {A : Set V}
    {ε : ℝ} (O : EpsWitnessOracle G A ε) (v x : V) : ℕ∞ := by
  classical
  exact if x = v then ⊤
  else if v ∈ A then 0
  else O.distOracle.queryDist (some v) (some x) - 1

/-- Relates avoiding distance in `superSourceGraph G A` to `edistAvoidToSet G x v A + 1`. -/
private theorem edistAvoid_superSource_eq [Finite V] (G : SimpleGraph V) (A : Set V)
    {v x : V} (hvx : x ≠ v) :
    edistAvoid (superSourceGraph G A) (some x) none (some v) =
      edistAvoidToSet G x v A + 1 := by
  classical
  have _ := hvx
  let GA := superSourceGraph G A
  refine le_antisymm ?_ ?_
  · have hle_each : ∀ a ∈ A,
        edistAvoid GA (some x) none (some v) ≤ edistAvoid G x v a + 1 := by
      intro a ha
      rw [edistAvoid_comm G]
      by_cases hfin : edistAvoid G x a v = ⊤
      · rw [hfin]; simp
      · obtain ⟨p, hpx, hplen⟩ := exists_path_length_eq_edistAvoid hfin
        let liftG : ∀ {u w : V}, G.Walk u w → GA.Walk (some u) (some w) := fun q ↦
          q.map ⟨some, fun h ↦ h⟩
        have hlift_supp : ∀ {u w : V} (q : G.Walk u w),
            (liftG q).support = q.support.map some := fun q ↦ SimpleGraph.Walk.support_map _ q
        have hlift_len : ∀ {u w : V} (q : G.Walk u w), (liftG q).length = q.length :=
          fun q ↦ SimpleGraph.Walk.length_map _ q
        have hadj : GA.Adj none (some a) := ha
        let qA : GA.Walk none (some v) := SimpleGraph.Walk.cons hadj (liftG p.1)
        have hqA_av : (some x : Option V) ∉ qA.support := by
          rw [SimpleGraph.Walk.support_cons, List.mem_cons, hlift_supp]
          rintro (h1 | h2)
          · cases h1
          · obtain ⟨y, hyp, hyx⟩ := List.mem_map.mp h2
            exact hpx (Option.some.inj hyx ▸ hyp)
        have h1 := edistAvoid_le qA hqA_av
        rw [SimpleGraph.Walk.length_cons, hlift_len, Nat.cast_add, Nat.cast_one, hplen] at h1
        exact h1
    have hinf : edistAvoid GA (some x) none (some v) ≤
        ⨅ a ∈ A, (edistAvoid G x v a + 1) :=
      le_iInf fun a ↦ le_iInf fun ha ↦ hle_each a ha
    rwa [← edistAvoidToSet_add] at hinf
  · refine le_edistAvoid fun q hqx ↦ ?_
    suffices ∀ (n : ℕ) (q : GA.Walk none (some v)),
        q.length ≤ n → (some x : Option V) ∉ q.support →
        edistAvoidToSet G x v A + 1 ≤ (q.length : ℕ∞) from
      this q.length q le_rfl hqx
    intro n
    induction n with
    | zero =>
      intro q hlen _
      cases q with
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro q hlen hqx
      cases q with
      | @cons _ m _ hnm q' =>
        cases m with
        | none => exact hnm.elim
        | some a =>
          have haA : a ∈ A := hnm
          have hq'x : (some x : Option V) ∉ q'.support := fun h ↦ hqx (by simp [h])
          by_cases hnone : (none : Option V) ∈ q'.support
          · have hdrop_le : (q'.dropUntil none hnone).length ≤ q'.length := by
              have hspec := congrArg SimpleGraph.Walk.length (q'.take_spec hnone)
              rw [SimpleGraph.Walk.length_append] at hspec
              omega
            have hdrop_len : (q'.dropUntil none hnone).length ≤ n := by
              simp only [SimpleGraph.Walk.length_cons] at hlen; omega
            have hdrop_x : (some x : Option V) ∉ (q'.dropUntil none hnone).support := fun h ↦
              hq'x (SimpleGraph.Walk.support_dropUntil_subset_support q' hnone h)
            have hih := ih (q'.dropUntil none hnone) hdrop_len hdrop_x
            have hle_q : (q'.dropUntil none hnone).length ≤
                (SimpleGraph.Walk.cons hnm q').length := by
              simp only [SimpleGraph.Walk.length_cons]; omega
            exact hih.trans (by exact_mod_cast hle_q)
          · obtain ⟨p, hpx, hplen⟩ := projSuperWalk q' hnone hq'x a v rfl rfl
            have h1 : edistAvoidToSet G x v A ≤ edistAvoid G x v a :=
              edistAvoidToSet_le_of_mem haA
            have h2 : edistAvoid G x v a ≤ (p.length : ℕ∞) := by
              rw [edistAvoid_comm]; exact edistAvoid_le p hpx
            calc
              edistAvoidToSet G x v A + 1 ≤ (p.length : ℕ∞) + 1 :=
                add_le_add (h1.trans h2) le_rfl
              _ = ((SimpleGraph.Walk.cons hnm q').length : ℕ∞) := by
                rw [SimpleGraph.Walk.length_cons, hplen, Nat.cast_add, Nat.cast_one]

/-- Existence of a concrete $O(n / \min(\epsilon, 1))$-space, $O(1)$-query-time
$(1+\epsilon)$-approximate nearest-vertex witness and distance oracle $\mathbf{N}_i$ for
Section 5. -/
theorem theorem_sssp_eps_witness [Fintype V] (G : SimpleGraph V) (A : Set V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ O : EpsWitnessOracle G A ε,
      (O.spaceWords : ℝ) ≤ (100 / min ε 1) * (Fintype.card V : ℝ) + 100 / min ε 1 ∧
      ∀ v x : V,
        (O.queryWitness v x = none ↔ edistAvoidToSet G x v A = ⊤) ∧
        (O.queryDist v x = ⊤ ↔ edistAvoidToSet G x v A = ⊤) ∧
        (∀ w : V, O.queryWitness v x = some w →
          w ∈ A ∧ w ≠ x ∧
          edistAvoid G x v w ≤ O.queryDist v x ∧
          (∀ d : ℕ, edistAvoidToSet G x v A = (d : ℕ∞) →
            ∃ q : ℕ, O.queryDist v x = (q : ℕ∞) ∧ (q : ℝ) ≤ (1 + ε) * (d : ℝ))) := by
  classical
  let GA := superSourceGraph G A
  let R := ({u : Option V | GA.Reachable none u} : Set (Option V))
  let rA : R := ⟨none, SimpleGraph.Reachable.refl none⟩
  have hex_wit : ∀ (v x : V), x ≠ v → edistAvoid GA (some x) none (some v) ≠ ⊤ →
      ∃ w ∈ A, w ≠ x ∧
        edistAvoid G x v w + 1 = edistAvoid GA (some x) none (some v) := by
    intro v x hvx hfin
    rw [edistAvoid_superSource_eq G A hvx] at hfin ⊢
    have hfin_set : edistAvoidToSet G x v A ≠ ⊤ := fun h ↦ hfin (by simp [h])
    let Af : Finset V := (Set.toFinite A).toFinset
    have hAne : Af.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hAe : A = ∅ := by
        ext a; simp only [Set.mem_empty_iff_false, iff_false]
        intro ha; exact Finset.notMem_empty a (hempty ▸ (Set.toFinite A).mem_toFinset.mpr ha)
      rw [hAe, edistAvoidToSet_empty] at hfin_set
      exact hfin_set rfl
    obtain ⟨w, hwAf, hwmin⟩ := Af.exists_min_image (fun a ↦ edistAvoid G x v a) hAne
    have hwA : w ∈ A := (Set.toFinite A).mem_toFinset.mp hwAf
    have hweq : edistAvoid G x v w = edistAvoidToSet G x v A := by
      refine le_antisymm ?_ (edistAvoidToSet_le_of_mem hwA)
      exact le_edistAvoidToSet fun a ha ↦ hwmin a ((Set.toFinite A).mem_toFinset.mpr ha)
    have hwx : w ≠ x := by
      intro h
      rw [h, edistAvoid_eq_top_right] at hweq
      exact hfin_set hweq.symm
    exact ⟨w, hwA, hwx, by rw [hweq]⟩
  have hpos_of_not_mem : ∀ (v x : V) (d : ℕ), v ∉ A →
      edistAvoidToSet G x v A = (d : ℕ∞) → 1 ≤ d := by
    intro v x d hvA hd
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0] at hd
    let Af := (Set.toFinite A).toFinset
    have hAne : Af.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      have hAe : A = ∅ := by
        ext a; simp only [Set.mem_empty_iff_false, iff_false]
        intro ha; exact Finset.notMem_empty a (he ▸ (Set.toFinite A).mem_toFinset.mpr ha)
      rw [hAe, edistAvoidToSet_empty] at hd
      simp at hd
    obtain ⟨a, ha, hmin⟩ := Af.exists_min_image (fun a ↦ edistAvoid G x v a) hAne
    have ha0 : edistAvoid G x v a = 0 :=
      le_antisymm (by
        have hle := le_edistAvoidToSet fun b hb ↦ hmin b ((Set.toFinite A).mem_toFinset.mpr hb)
        rw [hd] at hle; exact_mod_cast hle) zero_le
    obtain ⟨p, _, hplen⟩ := exists_path_length_eq_edistAvoid (by rw [ha0]; simp)
    have hpl0 : p.1.length = 0 := by rw [ha0] at hplen; exact_mod_cast hplen
    cases hp : p.1 with
    | nil => exact hvA ((Set.toFinite A).mem_toFinset.mp ha)
    | cons _ _ => rw [hp] at hpl0; simp at hpl0
  set δ := min (ε / 2) 1
  have hδ0 : 0 < δ := lt_min (by linarith) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ 1
  set ε' := δ / 4
  have hε'0 : 0 < ε' := by dsimp only [ε']; linarith
  have hε'1 : ε' < 1 := by dsimp only [ε']; linarith
  let GAR := GA.induce {u : Option V | GA.Reachable none u}
  let instRA : Fintype R := Fintype.ofFinite R
  have hw1 : IsPosWeight GAR (fun _ _ ↦ (1 : NNReal)) :=
    ⟨fun {_ _} _ ↦ zero_lt_one, fun _ _ ↦ rfl⟩
  have hconnRA : GAR.Connected := by
    have : Nonempty R := ⟨rA⟩
    refine ⟨fun a b ↦ ?_⟩
    have hreach : ∀ u : R, GAR.Reachable rA u := fun u ↦ by
      obtain ⟨p⟩ := u.2; exact ⟨projUWalk (SimpleGraph.Reachable.refl none) p⟩
    exact (hreach a).symm.trans (hreach b)
  obtain ⟨TRA, hBFSA⟩ := exists_isShortestPathTree hconnRA hw1 rA
  let : Fintype R := instRA
  let OD' : EpsDistOracle GA none (ε / 2) :=
    { eps' := ε'
      eps'_bounds := ⟨hε'0, hε'1⟩
      compFintype := instRA
      compTree := TRA
      compBFS := hBFSA
      parentAvoidDist := fun c ↦ edistAvoid GAR (hBFSA.isTree.treeParent rA c) rA c
      specialDist := fun u k ↦ edistAvoid GAR (ancestorAtDepth hBFSA.isTree rA u k.1) rA u
      spaceWords_eq := rfl }
  let parWit' : R → Option V := fun c ↦
    match c.1, (hBFSA.isTree.treeParent rA c).1 with
    | some v, some x =>
      if h : x ≠ v ∧ edistAvoid GA (some x) none (some v) ≠ ⊤ then
        some (Classical.choose (hex_wit v x h.1 h.2))
      else none
    | _, _ => none
  let specWit' : ∀ u : R, Fin (TRA.dist rA u) → Option V := fun u k ↦
    match u.1, (ancestorAtDepth hBFSA.isTree rA u k.1).1 with
    | some v, some x =>
      if h : x ≠ v ∧ edistAvoid GA (some x) none (some v) ≠ ⊤ then
        some (Classical.choose (hex_wit v x h.1 h.2))
      else none
    | _, _ => none
  let treeWit'' : V → Option V := fun v ↦
    if hv : GA.Reachable none (some v) then
      (childToward hBFSA.isTree rA rA ⟨some v, hv⟩).1
    else none
  let O : EpsWitnessOracle G A ε :=
    { distOracle := OD'
      parentWitness := parWit'
      specialWitness := specWit'
      treeWitness := treeWit''
      spaceWords_eq := rfl }
  have hwit_lift : ∀ (v x : V) (hv : GA.Reachable none (some v))
      (hx : GA.Reachable none (some x)) (u : R) (u0 : V) (hu0 : u.1 = some u0)
      (huv : hBFSA.isTree.IsAncestor rA u ⟨some v, hv⟩)
      (hx_out : (⟨some x, hx⟩ : R) ∉ hBFSA.isTree.sector rA u)
      (w : V), edistAvoid G x u0 w + 1 = edistAvoid GA (some x) none (some u0) →
      edistAvoid G x v w + 1 ≤
        edistAvoid GAR ⟨some x, hx⟩ rA u + (TRA.dist u ⟨some v, hv⟩ : ℕ∞) := by
    intro v x hv hx u u0 hu0 huv hx_out w hweq
    have hu_ne_r : u ≠ rA := fun h ↦ by rw [h] at hu0; cases hu0
    have hr_not_sec : rA ∉ hBFSA.isTree.sector rA u := not_mem_sector_root hBFSA.isTree hu_ne_r
    let q := liftUWalk ((hBFSA.isTree.uniquePath u ⟨some v, hv⟩).mapLe hBFSA.le)
    have hqn : (none : Option V) ∉ q.support := by
      rw [liftUWalk_support]
      intro hmem; obtain ⟨y, hyq, hyn⟩ := List.mem_map.mp hmem
      rw [SimpleGraph.Walk.support_mapLe_eq_support] at hyq
      have hsec := mem_sector_of_mem_uniquePath hBFSA.isTree huv hyq
      have hy_eq : y = rA := Subtype.ext hyn
      exact hr_not_sec (hy_eq ▸ hsec)
    have hqx : (some x : Option V) ∉ q.support := by
      rw [liftUWalk_support]
      intro hmem; obtain ⟨y, hyq, hyx⟩ := List.mem_map.mp hmem
      rw [SimpleGraph.Walk.support_mapLe_eq_support] at hyq
      have hsec := mem_sector_of_mem_uniquePath hBFSA.isTree huv hyq
      have hy_eq : y = ⟨some x, hx⟩ := Subtype.ext hyx
      exact hx_out (hy_eq ▸ hsec)
    obtain ⟨puv, hpuv_x, hpuv_len⟩ := projSuperWalk q hqn hqx u0 v hu0 rfl
    have hpuv_d : puv.length = TRA.dist u ⟨some v, hv⟩ := by
      rw [hpuv_len, liftUWalk_length, SimpleGraph.Walk.length_mapLe,
        hBFSA.isTree.uniquePath_length_eq_dist u ⟨some v, hv⟩]
    have hvu0 : edistAvoid G x v u0 ≤ (TRA.dist u ⟨some v, hv⟩ : ℕ∞) := by
      rw [edistAvoid_comm, ← hpuv_d]; exact edistAvoid_le puv hpuv_x
    have hu_eq : edistAvoid GAR ⟨some x, hx⟩ rA u = edistAvoid GA (some x) none (some u0) := by
      have huR : u = ⟨some u0, hu0 ▸ u.2⟩ := Subtype.ext hu0
      rw [huR]
      exact edistAvoid_induce_comp_eq (hu0 ▸ u.2) hx
    calc
      edistAvoid G x v w + 1 ≤ (edistAvoid G x v u0 + edistAvoid G x u0 w) + 1 :=
        add_le_add (edistAvoid_triangle G x v u0 w) le_rfl
      _ = (edistAvoid G x u0 w + 1) + edistAvoid G x v u0 := by ac_rfl
      _ ≤ edistAvoid GAR ⟨some x, hx⟩ rA u + (TRA.dist u ⟨some v, hv⟩ : ℕ∞) := by
        rw [hweq, ← hu_eq]; exact add_le_add le_rfl hvu0
  have hshift : ∀ {d q : ℕ}, 1 ≤ d → ((q + 1 : ℕ) : ℝ) ≤ (1 + ε / 2) * ((d + 1 : ℕ) : ℝ) →
      (q : ℝ) ≤ (1 + ε) * (d : ℝ) := by
    intro d q hd1 hle
    have hdr : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    push_cast at hle
    nlinarith
  have hsub_of_add_le : ∀ {a b : ℕ∞}, a + 1 ≤ b → b ≠ ⊤ →
      a ≤ b - 1 ∧ ∃ q : ℕ, b - 1 = (q : ℕ∞) ∧ b = ((q + 1 : ℕ) : ℕ∞) := by
    intro a b hle hb
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hb
    rw [← hn] at hle ⊢
    have ha_ne : a ≠ ⊤ := fun ht ↦ by rw [ht] at hle; exact ENat.natCast_ne_top n (top_unique hle)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp ha_ne
    rw [← hm] at hle ⊢
    have hmn : m + 1 ≤ n := by exact_mod_cast hle
    refine ⟨?_, n - 1, ?_, ?_⟩
    · have hsub : (n : ℕ∞) - 1 = ((n - 1 : ℕ) : ℕ∞) := by exact_mod_cast rfl
      rw [hsub]; exact_mod_cast (by omega : m ≤ n - 1)
    · exact_mod_cast rfl
    · exact_mod_cast (by omega : n = n - 1 + 1)
  refine ⟨O, ?_, ?_⟩
  · -- Space bound: `≤ (100 / min ε 1) * n + 100 / min ε 1`.
    rw [O.spaceWords_eq]
    dsimp only [O]
    rw [OD'.spaceWords_eq]
    dsimp only [OD']
    have hcard_opt : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
    have hnR_le : (Fintype.card R : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by
      have h1 : Fintype.card R ≤ Fintype.card (Option V) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      rw [hcard_opt] at h1
      exact_mod_cast h1
    have hsum := sum_level_specialSet_le hBFSA.isTree rA hε'0
    have hδ_ge : min ε 1 / 2 ≤ δ := by
      dsimp only [δ]
      rcases le_total ε 1 with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]
      · rw [min_eq_right h]
        rcases le_total (ε / 2) 1 with h2 | h2
        · rw [min_eq_left h2]; linarith
        · rw [min_eq_right h2]; norm_num
    have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
    have hmin_le1 : min ε 1 ≤ 1 := min_le_right ε 1
    have heq_sum : (2 / ε') * (Fintype.card R : ℝ) = (8 / δ) * (Fintype.card R : ℝ) := by
      dsimp only [ε']; field_simp; ring
    have h8_le : (8 / δ) * (Fintype.card R : ℝ) ≤
        (16 / min ε 1) * ((Fintype.card V : ℝ) + 1) := by
      have h1 : 8 / δ ≤ 16 / min ε 1 := by
        rw [div_le_div_iff₀ hδ0 hmin_pos]; linarith
      exact mul_le_mul h1 hnR_le (Nat.cast_nonneg _) (by positivity)
    have h1_le_inv : (1 : ℝ) ≤ 1 / min ε 1 := by rw [le_div_iff₀ hmin_pos]; linarith
    push_cast
    rw [hcard_opt]
    push_cast
    have hV0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    have hmulV : (Fintype.card V : ℝ) ≤ (1 / min ε 1) * (Fintype.card V : ℝ) := by nlinarith
    have h16 : (16 / min ε 1) = 16 * (1 / min ε 1) := by ring
    have h100 : (100 / min ε 1) = 100 * (1 / min ε 1) := by ring
    have hbound1 : 2 * (4 * ((Fintype.card V : ℝ) + 1) +
        (16 / min ε 1) * ((Fintype.card V : ℝ) + 1)) + 2 * (Fintype.card V : ℝ) ≤
        (100 / min ε 1) * (Fintype.card V : ℝ) + 100 / min ε 1 := by
      rw [h16, h100]
      nlinarith
    linarith
  · -- Witness and distance query correctness for all `v, x : V`.
    intro v x
    unfold EpsWitnessOracle.queryWitness EpsWitnessOracle.queryDist EpsDistOracle.queryDist
    dsimp only [O, OD']
    by_cases hxv : x = v
    · subst hxv
      simp [edistAvoidToSet_self]
    by_cases hvA : v ∈ A
    · simp only [hxv, hvA, ↓reduceDIte, ↓reduceIte]
      have h0 : edistAvoidToSet G x v A = 0 := by
        refine le_antisymm ?_ zero_le
        exact (edistAvoidToSet_le_of_mem hvA).trans (by rw [edistAvoid_self_of_ne G (Ne.symm hxv)])
      refine ⟨by simp [h0], by simp [h0], fun w hw ↦ ?_⟩
      obtain rfl := Option.some.inj hw
      refine ⟨hvA, Ne.symm hxv, by rw [edistAvoid_self_of_ne G (Ne.symm hxv)], fun d _ ↦ ?_⟩
      exact ⟨0, rfl, by simp only [CharP.cast_eq_zero]; positivity⟩
    simp only [hxv, hvA, ↓reduceDIte, ↓reduceIte]
    by_cases hv : (superSourceGraph G A).Reachable none (some v)
    · simp only [hv, ↓reduceDIte]
      -- Shared exact-witness handler when `xR` is not an ancestor of `vR` (or `x` unreachable).
      have htree_case : ∀ (hno_x : ∀ y ∈ (hBFSA.isTree.uniquePath
          (childToward hBFSA.isTree rA rA ⟨some v, hv⟩) ⟨some v, hv⟩).support, y.1 ≠ some x),
          edistAvoid GA (some x) none (some v) = (TRA.dist rA ⟨some v, hv⟩ : ℕ∞) →
          (treeWit'' v = none ↔ edistAvoidToSet G x v A = ⊤) ∧
          ((TRA.dist rA ⟨some v, hv⟩ : ℕ∞) - 1 = ⊤ ↔ edistAvoidToSet G x v A = ⊤) ∧
          ∀ w : V, treeWit'' v = some w → w ∈ A ∧ w ≠ x ∧
            edistAvoid G x v w ≤ (TRA.dist rA ⟨some v, hv⟩ : ℕ∞) - 1 ∧
            ∀ d : ℕ, edistAvoidToSet G x v A = (d : ℕ∞) →
              ∃ q : ℕ, (TRA.dist rA ⟨some v, hv⟩ : ℕ∞) - 1 = (q : ℕ∞) ∧
                (q : ℝ) ≤ (1 + ε) * (d : ℝ) := by
        intro hno_x heq_GA
        dsimp only [treeWit'', GA]
        simp only [hv, ↓reduceDIte]
        set c := childToward hBFSA.isTree rA rA ⟨some v, hv⟩
        have hrc : hBFSA.isTree.IsChild rA rA c :=
          isChild_childToward hBFSA.isTree (hBFSA.isTree.isAncestor_root rA ⟨some v, hv⟩)
            (fun h ↦ by have := congrArg Subtype.val h; cases this)
        have hcv : hBFSA.isTree.IsAncestor rA c ⟨some v, hv⟩ :=
          childToward_isAncestor hBFSA.isTree
        have hc_ne_r : c ≠ rA := hrc.ne.symm
        cases hc_val : c.1 with
        | none => exact (hc_ne_r (Subtype.ext hc_val)).elim
        | some w0 =>
          have hw0A : w0 ∈ A := by
            have hadj : GAR.Adj rA c := hBFSA.le hrc.adj
            have hGA : GA.Adj none (some w0) := by
              have : GA.Adj rA.1 c.1 := hadj; rwa [hc_val] at this
            exact hGA
          let q := liftUWalk ((hBFSA.isTree.uniquePath c ⟨some v, hv⟩).mapLe hBFSA.le)
          have hqn : (none : Option V) ∉ q.support := by
            rw [liftUWalk_support]
            intro hmem; obtain ⟨y, hyq, hyn⟩ := List.mem_map.mp hmem
            rw [SimpleGraph.Walk.support_mapLe_eq_support] at hyq
            have hsec := mem_sector_of_mem_uniquePath hBFSA.isTree hcv hyq
            have hy_eq : y = rA := Subtype.ext hyn
            exact not_mem_sector_root hBFSA.isTree hc_ne_r (hy_eq ▸ hsec)
          have hqx : (some x : Option V) ∉ q.support := by
            rw [liftUWalk_support]
            intro hmem; obtain ⟨y, hyq, hyx⟩ := List.mem_map.mp hmem
            rw [SimpleGraph.Walk.support_mapLe_eq_support] at hyq
            exact hno_x y hyq hyx
          obtain ⟨pwv, hpwv_x, hpwv_len'⟩ := projSuperWalk q hqn hqx w0 v hc_val rfl
          have hpwv_len : pwv.length + 1 = TRA.dist rA ⟨some v, hv⟩ := by
            have hhapp := congrArg SimpleGraph.Walk.length
              (hBFSA.isTree.uniquePath_append_of_mem_support hcv)
            rw [SimpleGraph.Walk.length_append, hBFSA.isTree.uniquePath_length_eq_dist rA c,
              hBFSA.isTree.uniquePath_length_eq_dist c ⟨some v, hv⟩,
              hBFSA.isTree.uniquePath_length_eq_dist rA ⟨some v, hv⟩] at hhapp
            have hdc : TRA.dist rA c = 1 := by
              have := (hBFSA.isTree.isChild_iff_adj_and_dist_eq.mp hrc).2
              rwa [SimpleGraph.dist_self, zero_add] at this
            rw [hpwv_len', liftUWalk_length, SimpleGraph.Walk.length_mapLe,
              hBFSA.isTree.uniquePath_length_eq_dist c ⟨some v, hv⟩]
            omega
          have hw0x : w0 ≠ x := fun h ↦ hpwv_x (h ▸ pwv.start_mem_support)
          have hD : (TRA.dist rA ⟨some v, hv⟩ : ℕ∞) - 1 = edistAvoidToSet G x v A := by
            rw [← heq_GA, edistAvoid_superSource_eq G A hxv, enat_add_one_sub_one]
          rw [hD]
          have hfin_set : edistAvoidToSet G x v A ≠ ⊤ :=
            ne_top_of_le_ne_top (ENat.natCast_ne_top _)
              ((edistAvoidToSet_le_of_mem hw0A).trans
                (by rw [edistAvoid_comm]; exact edistAvoid_le pwv hpwv_x))
          refine ⟨by simp [hfin_set], Iff.rfl, fun w hw ↦ ?_⟩
          obtain rfl := Option.some.inj hw
          have hle_set : edistAvoid G x v w0 ≤ edistAvoidToSet G x v A := by
            have h1 : edistAvoid G x v w0 + 1 ≤ (TRA.dist rA ⟨some v, hv⟩ : ℕ∞) := by
              rw [← hpwv_len, Nat.cast_add, Nat.cast_one]
              exact add_le_add (by rw [edistAvoid_comm]; exact edistAvoid_le pwv hpwv_x) le_rfl
            rw [← heq_GA, edistAvoid_superSource_eq G A hxv] at h1
            have hsub := tsub_le_tsub_right h1 1
            simpa [enat_add_one_sub_one] using hsub
          refine ⟨hw0A, hw0x, hle_set, fun d hd ↦ ?_⟩
          exact ⟨d, hd, by nlinarith [Nat.cast_nonneg (α := ℝ) d]⟩
      by_cases hx : (superSourceGraph G A).Reachable none (some x)
      · simp only [hx, ↓reduceDIte]
        have hne_R : (⟨some x, hx⟩ : R) ≠ ⟨some v, hv⟩ := fun h ↦
          hxv (Option.some.inj (congrArg Subtype.val h))
        have hxr_R : (⟨some x, hx⟩ : R) ≠ ⟨none, SimpleGraph.Reachable.refl none⟩ := fun h ↦ by
          have := congrArg Subtype.val h; cases this
        by_cases hxv_anc : hBFSA.isTree.IsAncestor
            ⟨none, SimpleGraph.Reachable.refl none⟩ ⟨some x, hx⟩ ⟨some v, hv⟩
        · simp only [hxv_anc, hne_R, hxr_R, ↓reduceDIte, ↓reduceIte]
          by_cases hvS : (⟨some v, hv⟩ : R) ∈
              specialSet hBFSA.isTree ⟨none, SimpleGraph.Reachable.refl none⟩ ε'
          · -- `vR ∈ S`, `xR ≺ vR`.
            simp only [hvS, ↓reduceIte]
            have hw_eq := edistAvoid_induce_comp_eq hv hx
            have hlt : TRA.dist rA ⟨some x, hx⟩ < TRA.dist rA ⟨some v, hv⟩ := by
              have := hBFSA.isTree.vertexLength_lt_of_isAncestor_ne hxv_anc hne_R
              rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this; exact this
            have hx_eq : ancestorAtDepth hBFSA.isTree rA ⟨some v, hv⟩
                (TRA.dist rA ⟨some x, hx⟩) = ⟨some x, hx⟩ := by
              have h1 := ancestorAtDepth_isAncestor hBFSA.isTree rA ⟨some v, hv⟩
                (TRA.dist rA ⟨some x, hx⟩)
              have h2 := dist_ancestorAtDepth hBFSA.isTree (le_of_lt hlt)
              exact hBFSA.isTree.isAncestor_antisymm
                (isAncestor_of_isAncestor_of_dist_le hBFSA.isTree h1 hxv_anc (by omega))
                (isAncestor_of_isAncestor_of_dist_le hBFSA.isTree hxv_anc h1 (by omega))
            have hD : edistAvoid GAR (ancestorAtDepth hBFSA.isTree rA ⟨some v, hv⟩
                (TRA.dist rA ⟨some x, hx⟩)) rA ⟨some v, hv⟩ - 1 = edistAvoidToSet G x v A := by
              rw [hx_eq, hw_eq, edistAvoid_superSource_eq G A hxv, enat_add_one_sub_one]
            rw [hD]
            dsimp only [specWit']
            rw [hx_eq]
            dsimp only
            split_ifs with hfin_c
            · have hsp := Classical.choose_spec (hex_wit v x hfin_c.1 hfin_c.2)
              have hfin_set : edistAvoidToSet G x v A ≠ ⊤ := by
                rw [edistAvoid_superSource_eq G A hxv] at hfin_c
                exact fun h ↦ hfin_c.2 (by simp [h])
              refine ⟨by simp [hfin_set], Iff.rfl, fun w hw ↦ ?_⟩
              obtain rfl := Option.some.inj hw
              have hweq : edistAvoid G x v (Classical.choose (hex_wit v x hfin_c.1 hfin_c.2)) =
                  edistAvoidToSet G x v A := by
                have h1 : edistAvoid G x v (Classical.choose (hex_wit v x hfin_c.1 hfin_c.2)) + 1 =
                    edistAvoidToSet G x v A + 1 :=
                  hsp.2.2.trans (edistAvoid_superSource_eq G A hxv)
                have := congrArg (· - 1) h1
                simpa [enat_add_one_sub_one] using this
              refine ⟨hsp.1, hsp.2.1, le_of_eq hweq, fun d hd ↦ ?_⟩
              exact ⟨d, hd, by nlinarith [Nat.cast_nonneg (α := ℝ) d]⟩
            · have htop : edistAvoidToSet G x v A = ⊤ := by
                by_contra hfin
                apply hfin_c
                refine ⟨hxv, ?_⟩
                rw [edistAvoid_superSource_eq G A hxv]
                exact enat_add_ne_top hfin (ENat.natCast_ne_top 1)
              simp [htop]
          · -- `vR ∉ S`.
            simp only [hvS, ↓reduceIte]
            have hw_eq := edistAvoid_induce_comp_eq hv hx
            set u := nearestSpecial hBFSA.isTree rA ε' ⟨some v, hv⟩
            have hanc_wit : ∀ (a : R) (a0 : V) (ha_val : a.1 = some a0)
                (hav : hBFSA.isTree.IsAncestor rA a ⟨some v, hv⟩)
                (hxa0 : x ≠ a0) (hx_out : (⟨some x, hx⟩ : R) ∉ hBFSA.isTree.sector rA a)
                (ha_le : TRA.dist a ⟨some v, hv⟩ ≤ TRA.dist u ⟨some v, hv⟩),
                ((if h : x ≠ a0 ∧ edistAvoid GA (some x) none (some a0) ≠ ⊤ then
                    some (Classical.choose (hex_wit a0 x h.1 h.2)) else none) = none ↔
                  edistAvoidToSet G x v A = ⊤) ∧
                (edistAvoid GAR ⟨some x, hx⟩ rA a + (TRA.dist a ⟨some v, hv⟩ : ℕ∞) - 1 = ⊤ ↔
                  edistAvoidToSet G x v A = ⊤) ∧
                ∀ w : V, (if h : x ≠ a0 ∧ edistAvoid GA (some x) none (some a0) ≠ ⊤ then
                    some (Classical.choose (hex_wit a0 x h.1 h.2)) else none) = some w →
                  w ∈ A ∧ w ≠ x ∧
                  edistAvoid G x v w ≤
                    edistAvoid GAR ⟨some x, hx⟩ rA a + (TRA.dist a ⟨some v, hv⟩ : ℕ∞) - 1 ∧
                  ∀ d : ℕ, edistAvoidToSet G x v A = (d : ℕ∞) →
                    ∃ q : ℕ, edistAvoid GAR ⟨some x, hx⟩ rA a +
                        (TRA.dist a ⟨some v, hv⟩ : ℕ∞) - 1 = (q : ℕ∞) ∧
                      (q : ℝ) ≤ (1 + ε) * (d : ℝ) := by
              intro a a0 ha_val hav hxa0 hx_out ha_le
              have hvia := edistAvoid_via_ancestor_le hBFSA hav hx_out
              have ha_eq : edistAvoid GAR ⟨some x, hx⟩ rA a =
                  edistAvoid GA (some x) none (some a0) := by
                have haR : a = ⟨some a0, ha_val ▸ a.2⟩ := Subtype.ext ha_val
                rw [haR]; exact edistAvoid_induce_comp_eq (ha_val ▸ a.2) hx
              split_ifs with hfin_a
              · have hsp := Classical.choose_spec (hex_wit a0 x hfin_a.1 hfin_a.2)
                have hD_fin : edistAvoid GAR ⟨some x, hx⟩ rA a +
                    (TRA.dist a ⟨some v, hv⟩ : ℕ∞) ≠ ⊤ :=
                  enat_add_ne_top (by rw [ha_eq]; exact hfin_a.2) (ENat.natCast_ne_top _)
                have hfin_vR : edistAvoid GAR ⟨some x, hx⟩ rA ⟨some v, hv⟩ ≠ ⊤ :=
                  hvia.2.mpr (by rw [ha_eq]; exact hfin_a.2)
                have hfin_set : edistAvoidToSet G x v A ≠ ⊤ := by
                  rw [hw_eq, edistAvoid_superSource_eq G A hxv] at hfin_vR
                  exact fun h ↦ hfin_vR (by simp [h])
                have hlift := hwit_lift v x hv hx a a0 ha_val hav hx_out _ hsp.2.2
                obtain ⟨hw_le, q, hq_sub, hq_add⟩ := hsub_of_add_le hlift hD_fin
                refine ⟨by simp [hfin_set], by simp [hq_sub, hfin_set], fun w hw ↦ ?_⟩
                obtain rfl := Option.some.inj hw
                refine ⟨hsp.1, hsp.2.1, hw_le, fun d hd ↦ ?_⟩
                refine ⟨q, hq_sub, ?_⟩
                have hd1 : 1 ≤ d := hpos_of_not_mem v x d hvA hd
                have hbound := hvia.1
                rw [hq_add, hw_eq, edistAvoid_superSource_eq G A hxv, hd] at hbound
                have hnat : q + 1 ≤ d + 1 + 2 * TRA.dist a ⟨some v, hv⟩ := by exact_mod_cast hbound
                have hprop1 := lemma_prop1 hBFSA.isTree rA hε'0 hε'1 hvS
                have htr_le : (TRA.dist rA ⟨some v, hv⟩ : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
                  have h1 := tree_dist_le_edistAvoid (x := ⟨some x, hx⟩) hBFSA (v := ⟨some v, hv⟩)
                  rw [hw_eq, edistAvoid_superSource_eq G A hxv, hd] at h1
                  exact_mod_cast h1
                have h2frac : 2 * ε' / (1 + ε') ≤ 2 * ε' := by
                  rw [div_le_iff₀ (by linarith)]; nlinarith
                have ha_r : (TRA.dist a ⟨some v, hv⟩ : ℝ) ≤ 2 * ε' * ((d + 1 : ℕ) : ℝ) :=
                  (Nat.cast_le.mpr ha_le).trans
                    (hprop1.trans ((mul_le_mul_of_nonneg_left htr_le (by positivity)).trans
                      (mul_le_mul_of_nonneg_right h2frac (by positivity))))
                have h4 : 4 * ε' ≤ ε / 2 := by
                  dsimp only [ε', δ]; linarith [min_le_left (ε / 2) 1]
                have hq1_le : ((q + 1 : ℕ) : ℝ) ≤ (1 + ε / 2) * ((d + 1 : ℕ) : ℝ) := by
                  have hnr : ((q + 1 : ℕ) : ℝ) ≤
                      ((d + 1 : ℕ) : ℝ) + 2 * (TRA.dist a ⟨some v, hv⟩ : ℝ) := by
                    exact_mod_cast hnat
                  nlinarith
                exact hshift hd1 hq1_le
              · have ha_top : edistAvoid GAR ⟨some x, hx⟩ rA a = ⊤ := by
                  rw [ha_eq]
                  by_contra hfin
                  exact hfin_a ⟨hxa0, hfin⟩
                have htop : edistAvoidToSet G x v A = ⊤ := by
                  by_contra hfin
                  apply hfin_a
                  refine ⟨hxa0, ?_⟩
                  rw [← ha_eq]
                  refine hvia.2.mp ?_
                  rw [hw_eq, edistAvoid_superSource_eq G A hxv]
                  exact enat_add_ne_top hfin (ENat.natCast_ne_top 1)
                simp [ha_top, htop]
            by_cases hxu : hBFSA.isTree.IsAncestor
                ⟨none, SimpleGraph.Reachable.refl none⟩ ⟨some x, hx⟩
                (nearestSpecial hBFSA.isTree ⟨none, SimpleGraph.Reachable.refl none⟩ ε'
                  ⟨some v, hv⟩) ∧
                ⟨some x, hx⟩ ≠
                  nearestSpecial hBFSA.isTree ⟨none, SimpleGraph.Reachable.refl none⟩ ε'
                    ⟨some v, hv⟩
            · -- `xR ≺ u = S(vR)`.
              have hxu_t : (hBFSA.isTree.IsAncestor
                  ⟨none, SimpleGraph.Reachable.refl none⟩ ⟨some x, hx⟩
                  (nearestSpecial hBFSA.isTree ⟨none, SimpleGraph.Reachable.refl none⟩ ε'
                    ⟨some v, hv⟩) ∧
                  ⟨some x, hx⟩ ≠
                    nearestSpecial hBFSA.isTree ⟨none, SimpleGraph.Reachable.refl none⟩ ε'
                      ⟨some v, hv⟩) ↔ True := iff_true_intro hxu
              simp only [hxu_t, ↓reduceDIte]
              have hxu_u : hBFSA.isTree.IsAncestor rA ⟨some x, hx⟩ u ∧ ⟨some x, hx⟩ ≠ u := hxu
              have huv : hBFSA.isTree.IsAncestor rA u ⟨some v, hv⟩ :=
                nearestSpecial_isAncestor hBFSA.isTree rA ε' _
              have hu_ne_r : u ≠ rA := fun h ↦
                hxu_u.2 (hBFSA.isTree.isAncestor_antisymm hxu_u.1
                  (h.symm ▸ hBFSA.isTree.isAncestor_root rA ⟨some x, hx⟩))
              cases hu_val : u.1 with
              | none => exact (hu_ne_r (Subtype.ext hu_val)).elim
              | some u0 =>
                have hlt : TRA.dist rA ⟨some x, hx⟩ < TRA.dist rA u := by
                  have := hBFSA.isTree.vertexLength_lt_of_isAncestor_ne hxu_u.1 hxu_u.2
                  rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this
                  exact this
                have hx_eq : ancestorAtDepth hBFSA.isTree rA u (TRA.dist rA ⟨some x, hx⟩) =
                    ⟨some x, hx⟩ := by
                  have h1 := ancestorAtDepth_isAncestor hBFSA.isTree rA u
                    (TRA.dist rA ⟨some x, hx⟩)
                  have h2 := dist_ancestorAtDepth hBFSA.isTree (le_of_lt hlt)
                  exact hBFSA.isTree.isAncestor_antisymm
                    (isAncestor_of_isAncestor_of_dist_le hBFSA.isTree h1 hxu_u.1 (by omega))
                    (isAncestor_of_isAncestor_of_dist_le hBFSA.isTree hxu_u.1 h1 (by omega))
                have hxu0 : x ≠ u0 := fun h ↦ hxu_u.2 (Subtype.ext (by simp [hu_val, h]))
                have hx_out_u : (⟨some x, hx⟩ : R) ∉ hBFSA.isTree.sector rA u := fun hux ↦
                  hxu_u.2 (hBFSA.isTree.isAncestor_antisymm hxu_u.1 hux)
                change (specWit' u ⟨TRA.dist rA ⟨some x, hx⟩, _⟩ = none ↔ _) ∧ _
                dsimp only [specWit']
                rw [hu_val, hx_eq]
                exact hanc_wit u u0 hu_val huv hxu0 hx_out_u le_rfl
            · -- `S(vR) ⪯ xR ≺ vR`.
              have hxu_f : (hBFSA.isTree.IsAncestor
                  ⟨none, SimpleGraph.Reachable.refl none⟩ ⟨some x, hx⟩
                  (nearestSpecial hBFSA.isTree ⟨none, SimpleGraph.Reachable.refl none⟩ ε'
                    ⟨some v, hv⟩) ∧
                  ⟨some x, hx⟩ ≠
                    nearestSpecial hBFSA.isTree ⟨none, SimpleGraph.Reachable.refl none⟩ ε'
                      ⟨some v, hv⟩) ↔ False := iff_false_intro hxu
              simp only [hxu_f, ↓reduceDIte]
              set c := childToward hBFSA.isTree rA ⟨some x, hx⟩ ⟨some v, hv⟩
              have hxc : hBFSA.isTree.IsChild rA ⟨some x, hx⟩ c :=
                isChild_childToward hBFSA.isTree hxv_anc hne_R
              have hcv : hBFSA.isTree.IsAncestor rA c ⟨some v, hv⟩ :=
                childToward_isAncestor hBFSA.isTree
              have hpar_c : hBFSA.isTree.treeParent rA c = ⟨some x, hx⟩ :=
                hBFSA.isTree.isAncestor_treeParent_of_isChild hxc
              have hc_ne_r : c ≠ rA := hxc.ne_root
              cases hc_val : c.1 with
              | none => exact (hc_ne_r (Subtype.ext hc_val)).elim
              | some c0 =>
                have hxc0 : x ≠ c0 := fun h ↦ hxc.ne (Subtype.ext (by simp [hc_val, h]))
                have hx_out_c : (⟨some x, hx⟩ : R) ∉ hBFSA.isTree.sector rA c :=
                  hBFSA.isTree.notMem_sector_of_isChild hxc
                have hux_le : TRA.dist rA u ≤ TRA.dist rA ⟨some x, hx⟩ := by
                  by_contra hgt; push Not at hgt
                  exact hxu ⟨isAncestor_of_isAncestor_of_dist_le hBFSA.isTree hxv_anc
                    (nearestSpecial_isAncestor hBFSA.isTree rA ε' ⟨some v, hv⟩) (le_of_lt hgt),
                    fun h ↦ by dsimp only [u, rA] at hgt; rw [h] at hgt; omega⟩
                have hcv_le_uv : TRA.dist c ⟨some v, hv⟩ ≤ TRA.dist u ⟨some v, hv⟩ := by
                  have hhapp_c := congrArg SimpleGraph.Walk.length
                    (hBFSA.isTree.uniquePath_append_of_mem_support hcv)
                  have hhapp_u := congrArg SimpleGraph.Walk.length
                    (hBFSA.isTree.uniquePath_append_of_mem_support
                      (nearestSpecial_isAncestor hBFSA.isTree rA ε' ⟨some v, hv⟩))
                  rw [SimpleGraph.Walk.length_append, hBFSA.isTree.uniquePath_length_eq_dist rA c,
                    hBFSA.isTree.uniquePath_length_eq_dist c ⟨some v, hv⟩,
                    hBFSA.isTree.uniquePath_length_eq_dist rA ⟨some v, hv⟩] at hhapp_c
                  rw [SimpleGraph.Walk.length_append, hBFSA.isTree.uniquePath_length_eq_dist rA u,
                    hBFSA.isTree.uniquePath_length_eq_dist u ⟨some v, hv⟩,
                    hBFSA.isTree.uniquePath_length_eq_dist rA ⟨some v, hv⟩] at hhapp_u
                  have hdc := (hBFSA.isTree.isChild_iff_adj_and_dist_eq.mp hxc).2
                  dsimp only [rA, c] at *
                  omega
                change (parWit' c = none ↔ _) ∧ _
                dsimp only [parWit']
                rw [hc_val, hpar_c]
                exact hanc_wit c c0 hc_val hcv hxc0 hx_out_c hcv_le_uv
        · -- `xR` is NOT an ancestor of `vR`.
          simp only [hxv_anc, ↓reduceDIte]
          refine htree_case (fun y hy hyx ↦ ?_) ?_
          · have happ := hBFSA.isTree.uniquePath_append_of_mem_support
              (childToward_isAncestor hBFSA.isTree (r := rA) (x := rA) (v := ⟨some v, hv⟩))
            have hanc : hBFSA.isTree.IsAncestor rA y ⟨some v, hv⟩ := by
              change y ∈ (hBFSA.isTree.uniquePath rA ⟨some v, hv⟩).support
              rw [← happ, SimpleGraph.Walk.mem_support_append_iff]
              exact Or.inr hy
            have hy_eq : y = ⟨some x, hx⟩ := Subtype.ext hyx
            exact hxv_anc (hy_eq ▸ hanc)
          · rw [← edistAvoid_induce_comp_eq hv hx]
            have h1 := hBFSA.wdistAvoid_eq_of_not_isAncestor hxv_anc
            rw [← toENNReal_edistAvoid_eq_wdistAvoid_one, ← hBFSA.dist_eq ⟨some v, hv⟩,
              walkWeight_mapLe, walkWeight_one,
              hBFSA.isTree.uniquePath_length_eq_dist rA ⟨some v, hv⟩] at h1
            exact ENat.toENNReal_inj.mp (by simpa using h1)
      · -- `v` reachable in `GA`, `x` unreachable in `GA`.
        simp only [hx, ↓reduceDIte]
        refine htree_case (fun y _ hyx ↦ hx (hyx ▸ y.2)) ?_
        refine le_antisymm ?_ ?_
        · let q := liftUWalk ((hBFSA.isTree.uniquePath rA ⟨some v, hv⟩).mapLe hBFSA.le)
          have hqx : (some x : Option V) ∉ q.support := by
            rw [liftUWalk_support]
            intro hmem; obtain ⟨y, _, hyx⟩ := List.mem_map.mp hmem
            exact hx (hyx ▸ y.2)
          have h1 := edistAvoid_le q hqx
          rwa [liftUWalk_length, SimpleGraph.Walk.length_mapLe,
            hBFSA.isTree.uniquePath_length_eq_dist rA ⟨some v, hv⟩] at h1
        · refine le_edistAvoid fun r _ ↦ ?_
          have h1 : (TRA.dist rA ⟨some v, hv⟩ : ℝ≥0∞) =
              wdist GAR (fun _ _ ↦ 1) rA ⟨some v, hv⟩ := by
            rw [← hBFSA.dist_eq ⟨some v, hv⟩, walkWeight_mapLe, walkWeight_one,
              hBFSA.isTree.uniquePath_length_eq_dist rA ⟨some v, hv⟩]; simp
          have hqR := wdist_le (fun _ _ ↦ (1 : NNReal))
            (projUWalk (SimpleGraph.Reachable.refl none) r)
          rw [← h1, walkWeight_one, projUWalk_length] at hqR
          exact_mod_cast hqR
    · -- `some v` unreachable from `none` in `GA`: `edistAvoidToSet = ⊤`.
      simp only [hv, ↓reduceDIte]
      have htop : edistAvoidToSet G x v A = ⊤ := by
        by_contra hfin
        have h1 : edistAvoid GA (some x) none (some v) ≠ ⊤ := by
          rw [edistAvoid_superSource_eq G A hxv]
          exact enat_add_ne_top hfin (ENat.natCast_ne_top 1)
        obtain ⟨q, _, _⟩ := exists_path_length_eq_edistAvoid h1
        exact hv ⟨q.1⟩
      simp [htop]

end CompactSingleSourceOracles

end Papers.arxiv_1001_0824

end
