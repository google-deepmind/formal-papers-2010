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

public import Papers.arxiv_1011_0620.Prelims

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod

/-!
# Cycle-Chain Graph $H_{r, \zeta}$

This module constructs and analyzes the cycle-chain building-block graph $H_{r, \zeta}$ from
Figure 1 of Basavaraju, Chandran, Rajendraprasad, and Ramaswamy,
*Rainbow Connection Number and Radius* (`arXiv:1011.0620`, inside
`namespace Papers.arxiv_1011_0620`), used in the tight examples for Theorem 4,
Corollary 5, and Corollary 7:

1. **Definition (`cycleDetourLen`, `CycleChainVert`, `cycleChainGraph`)**:
   - Backbone spine vertices `spine k` (`0 ≤ k ≤ r`, with $x_r = \mathrm{spine}\ r$ as center $u$
     and $x_0 = \mathrm{spine}\ 0$ as $v$) and internally disjoint detour paths $P_{i+1}$ of length
     `min (2 * (i + 1)) (ζ - 1)` between `spine i` and `spine (i + 1)`.
2. **Structural and metric properties**:
   - `cycleChainGraph_isBridgeless`: every edge lies on a fundamental cycle.
   - `cycleChainGraph_eccent_center_le`, `cycleChainGraph_edist_spine_zero_last`: center $u = x_r$
     has eccentricity $r$ attained at $v = x_0$ when `3 ≤ ζ ≤ 2 * r + 1`.
   - `cycleChainGraph_cycle_length_le`: every chordless cycle has length at most `ζ`.
   - `cycleChainGraph_exists_isometric_cycle`: when `1 ≤ r` and `3 ≤ ζ ≤ 2 * r + 1`, the last
     fundamental cycle has length `ζ` and is isometric (`Subgraph.IsIsometric`).
   - `cycleChainGraph_walk_mem_spine_or_detour_edge`: cut property forcing every walk from $v$ to
     $u$ to use either the $i$-th spine edge or every edge of detour $P_{i+1}$.

## Main declarations

- `cycleDetourLen`, `cycleDetourLen_def`, `two_le_cycleDetourLen`
- `CycleChainVert`, `cycleChainAdj`, `cycleChainGraph`
- `cycleChainBlockVert`, `cycleChainGraph_isBridgeless`
- `cycleChainGraph_eccent_center_le`, `cycleChainGraph_edist_spine_zero_last`
- `cycleChainGraph_cycle_length_le`, `cycleChainGraph_exists_isometric_cycle`
- `cycleChainGraph_walk_mem_spine_or_detour_edge`, `sum_icc_eq_sum_cycleDetourLen`

## Source correspondence

Corresponds to `main.tex` (Figure 1 and proof
of Theorem 4).
-/

@[expose] public section

namespace Papers.arxiv_1011_0620

open SimpleGraph

/-! ### 1. Cycle-Chain Vertices, Detours, and Graph $H_{r, \zeta}$ -/

section CycleChainDef

/-- Length of the detour path $P_{i+1}$ (`0 ≤ i < r`) in $H_{r, \zeta}$:
`min (2 * (i + 1)) (ζ - 1)`. -/
def cycleDetourLen (ζ i : ℕ) : ℕ :=
  min (2 * (i + 1)) (ζ - 1)

lemma cycleDetourLen_def (ζ i : ℕ) :
    cycleDetourLen ζ i = min (2 * (i + 1)) (ζ - 1) := rfl

lemma two_le_cycleDetourLen {ζ : ℕ} (hζ : 3 ≤ ζ) (i : ℕ) : 2 ≤ cycleDetourLen ζ i :=
  le_min (by omega) (by omega)

/-- Vertex type of the cycle-chain graph $H_{r, \zeta}$: spine vertices `spine k` (`0 ≤ k ≤ r`,
with `spine (Fin.last r)` corresponding to center $u = x_r$ and `spine 0` to $v = x_0$), together
with internal detour vertices `detour i t` for `0 ≤ i < r` and `0 ≤ t < cycleDetourLen ζ i - 1`. -/
inductive CycleChainVert (r ζ : ℕ) : Type
  | spine : Fin (r + 1) → CycleChainVert r ζ
  | detour : (i : Fin r) → Fin (cycleDetourLen ζ i.1 - 1) → CycleChainVert r ζ
  deriving DecidableEq

/-- Finite typeclass instance for `CycleChainVert r ζ`. -/
instance instFintypeCycleChainVert (r ζ : ℕ) : Fintype (CycleChainVert r ζ) :=
  Fintype.ofEquiv (Fin (r + 1) ⊕ Σ i : Fin r, Fin (cycleDetourLen ζ i.1 - 1))
    { toFun
        | .inl k => .spine k
        | .inr ⟨i, t⟩ => .detour i t
      invFun
        | .spine k => .inl k
        | .detour i t => .inr ⟨i, t⟩
      left_inv x := by rcases x with k | ⟨i, t⟩ <;> rfl
      right_inv x := by cases x <;> rfl }

/-- Canonical vertex along the `i`-th cycle (`0 ≤ i < r`), indexed by `p ≤ cycleDetourLen ζ i`:
`p = 0` is `spine i.castSucc`, `p = cycleDetourLen ζ i` is `spine i.succ`, and intermediate
`0 < p < L` are `detour i ⟨p - 1, _⟩`. -/
def cycleChainBlockVert {r ζ : ℕ} (_hζ : 3 ≤ ζ) (i : Fin r) (p : ℕ) :
    CycleChainVert r ζ :=
  if _ : p = 0 then .spine i.castSucc
  else if h : p - 1 < cycleDetourLen ζ i.1 - 1 then .detour i ⟨p - 1, h⟩
  else .spine i.succ

lemma cycleChainBlockVert_zero {r ζ : ℕ} (hζ : 3 ≤ ζ) (i : Fin r) :
    cycleChainBlockVert hζ i 0 = .spine i.castSucc := rfl

lemma cycleChainBlockVert_mid {r ζ : ℕ} (hζ : 3 ≤ ζ) (i : Fin r) {p : ℕ}
    (hp0 : 0 < p) (hpL : p < cycleDetourLen ζ i.1) :
    cycleChainBlockVert hζ i p = .detour i ⟨p - 1, by omega⟩ := by
  simp only [cycleChainBlockVert, show p ≠ 0 by omega, ↓reduceDIte,
    show p - 1 < cycleDetourLen ζ i.1 - 1 by omega]

lemma cycleChainBlockVert_end {r ζ : ℕ} (hζ : 3 ≤ ζ) (i : Fin r) :
    cycleChainBlockVert hζ i (cycleDetourLen ζ i.1) = .spine i.succ := by
  have h2 := two_le_cycleDetourLen hζ i.1
  simp [cycleChainBlockVert, show cycleDetourLen ζ i.1 ≠ 0 by omega]

lemma cycleChainBlockVert_injOn {r ζ : ℕ} (hζ : 3 ≤ ζ) (i : Fin r) :
    Set.InjOn (cycleChainBlockVert hζ i) {p | p ≤ cycleDetourLen ζ i.1} := by
  intro p hp q hq heq
  change p ≤ cycleDetourLen ζ i.1 at hp
  change q ≤ cycleDetourLen ζ i.1 at hq
  have h2 := two_le_cycleDetourLen hζ i.1
  rcases eq_or_lt_of_le (Nat.zero_le p) with rfl | hp0 <;>
    rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq0
  · rfl
  · rw [cycleChainBlockVert_zero] at heq
    rcases lt_or_eq_of_le hq with hql | rfl
    · rw [cycleChainBlockVert_mid hζ i hq0 hql] at heq; injection heq
    · rw [cycleChainBlockVert_end] at heq
      have hval := congrArg Fin.val (CycleChainVert.spine.inj heq)
      simp at hval
  · rw [cycleChainBlockVert_zero] at heq
    rcases lt_or_eq_of_le hp with hpl | rfl
    · rw [cycleChainBlockVert_mid hζ i hp0 hpl] at heq; injection heq
    · rw [cycleChainBlockVert_end] at heq
      have hval := congrArg Fin.val (CycleChainVert.spine.inj heq)
      simp at hval
  · rcases lt_or_eq_of_le hp with hpl | rfl <;> rcases lt_or_eq_of_le hq with hql | rfl
    · rw [cycleChainBlockVert_mid hζ i hp0 hpl, cycleChainBlockVert_mid hζ i hq0 hql] at heq
      have hdet :
          (⟨p - 1, by omega⟩ : Fin (cycleDetourLen ζ i.1 - 1)) = ⟨q - 1, by omega⟩ := by
        injection heq with _ hfin
      have hval := congrArg Fin.val hdet
      dsimp only at hval
      omega
    · rw [cycleChainBlockVert_mid hζ i hp0 hpl, cycleChainBlockVert_end] at heq; injection heq
    · rw [cycleChainBlockVert_end, cycleChainBlockVert_mid hζ i hq0 hql] at heq; injection heq
    · rfl

/-- Symmetric adjacency relation defining $H_{r, \zeta}$. -/
def cycleChainAdj {r ζ : ℕ} : CycleChainVert r ζ → CycleChainVert r ζ → Prop
  | .spine a, .spine b => (a.1 + 1 = b.1) ∨ (b.1 + 1 = a.1)
  | .spine a, .detour i t =>
    (a.1 = i.1 ∧ t.1 = 0) ∨ (a.1 = i.1 + 1 ∧ t.1 + 1 = cycleDetourLen ζ i.1 - 1)
  | .detour i t, .spine a =>
    (a.1 = i.1 ∧ t.1 = 0) ∨ (a.1 = i.1 + 1 ∧ t.1 + 1 = cycleDetourLen ζ i.1 - 1)
  | .detour i₁ t₁, .detour i₂ t₂ =>
    i₁ = i₂ ∧ ((t₁.1 + 1 = t₂.1) ∨ (t₂.1 + 1 = t₁.1))

/-- The graph $H_{r, \zeta}$ from Figure 1 on `CycleChainVert r ζ`. -/
def cycleChainGraph (r ζ : ℕ) : SimpleGraph (CycleChainVert r ζ) where
  Adj := cycleChainAdj
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b <;> dsimp only [cycleChainAdj] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun a h ↦ by
    cases a <;> dsimp only [cycleChainAdj] at h <;> omega⟩

lemma cycleChainGraph_adj_def (r ζ : ℕ) (a b : CycleChainVert r ζ) :
    (cycleChainGraph r ζ).Adj a b = cycleChainAdj a b := rfl

lemma cycleChainGraph_spine_adj (r ζ : ℕ) (i : Fin r) :
    (cycleChainGraph r ζ).Adj (.spine i.castSucc) (.spine i.succ) := by
  rw [cycleChainGraph_adj_def]
  dsimp only [cycleChainAdj]
  exact .inl rfl

lemma cycleChainGraph_block_step_adj {r ζ : ℕ} (hζ : 3 ≤ ζ) (i : Fin r) {p : ℕ}
    (hp : p < cycleDetourLen ζ i.1) :
    (cycleChainGraph r ζ).Adj
      (cycleChainBlockVert hζ i p) (cycleChainBlockVert hζ i (p + 1)) := by
  have h2 := two_le_cycleDetourLen hζ i.1
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · rw [cycleChainBlockVert_zero, cycleChainBlockVert_mid hζ i (by decide) (by omega)]
    rw [cycleChainGraph_adj_def]
    exact .inl ⟨rfl, rfl⟩
  · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hp) with hp1 | hp1
    · rw [cycleChainBlockVert_mid hζ i hp0 hp, cycleChainBlockVert_mid hζ i (by omega) hp1]
      rw [cycleChainGraph_adj_def]
      refine ⟨rfl, .inl (by dsimp only; omega)⟩
    · have hp_end : p + 1 = cycleDetourLen ζ i.1 := hp1
      rw [cycleChainBlockVert_mid hζ i hp0 hp, hp_end, cycleChainBlockVert_end]
      rw [cycleChainGraph_adj_def]
      refine .inr ⟨rfl, by dsimp only; omega⟩

end CycleChainDef

/-! ### 2. Fundamental Detour Cycles and Bridgelessness -/

section CycleChainBridgeless

private def cycleChainDetourWalk {r ζ : ℕ} (hζ : 3 ≤ ζ) (i : Fin r) :
    ∀ p ≤ cycleDetourLen ζ i.1,
      (cycleChainGraph r ζ).Walk (.spine i.castSucc) (cycleChainBlockVert hζ i p)
  | 0, _ => Walk.nil
  | p + 1, hp =>
    (cycleChainDetourWalk hζ i p (Nat.le_of_lt hp)).concat
      (cycleChainGraph_block_step_adj hζ i hp)

private lemma cycleChainDetourWalk_length {r ζ : ℕ} (hζ : 3 ≤ ζ) (i : Fin r)
    (p : ℕ) (hp : p ≤ cycleDetourLen ζ i.1) :
    (cycleChainDetourWalk hζ i p hp).length = p := by
  induction p with
  | zero => rfl
  | succ p ih => simp [cycleChainDetourWalk, ih (Nat.le_of_lt hp)]

private lemma cycleChainDetourWalk_getVert {r ζ : ℕ} (hζ : 3 ≤ ζ) (i : Fin r)
    {p : ℕ} (hp : p ≤ cycleDetourLen ζ i.1) {k : ℕ} (hk : k ≤ p) :
    (cycleChainDetourWalk hζ i p hp).getVert k = cycleChainBlockVert hζ i k := by
  induction p with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    rfl
  | succ p ih =>
    have hconcat : ∀ {a b c : CycleChainVert r ζ} (q : (cycleChainGraph r ζ).Walk a b)
        (hbc : (cycleChainGraph r ζ).Adj b c) {m : ℕ}, m ≤ q.length →
        (q.concat hbc).getVert m = q.getVert m := by
      intro a b c q hbc m hm
      rw [Walk.concat_eq_append, Walk.getVert_append]
      split_ifs with hlt
      · rfl
      · have hmq : m = q.length := by omega
        subst hmq; simp
    rcases lt_or_eq_of_le hk with hlt | rfl
    · rw [cycleChainDetourWalk, hconcat _ _ (by
        rw [cycleChainDetourWalk_length]; exact Nat.le_of_lt_succ hlt)]
      exact ih (Nat.le_of_lt hp) (Nat.le_of_lt_succ hlt)
    · rw [cycleChainDetourWalk, Walk.concat_eq_append, Walk.getVert_append]
      simp [cycleChainDetourWalk_length hζ i p (Nat.le_of_lt hp)]

private lemma cycleChainDetourWalk_isPath {r ζ : ℕ} (hζ : 3 ≤ ζ) (i : Fin r)
    (p : ℕ) (hp : p ≤ cycleDetourLen ζ i.1) :
    (cycleChainDetourWalk hζ i p hp).IsPath := by
  rw [Walk.isPath_def]
  have hmap : (cycleChainDetourWalk hζ i p hp).support =
      (List.range (p + 1)).map (cycleChainBlockVert hζ i) := by
    apply List.ext_getElem
    · rw [Walk.length_support, cycleChainDetourWalk_length, List.length_map, List.length_range]
    · intro k hk1 hk2
      rw [Walk.length_support, cycleChainDetourWalk_length] at hk1
      have hkp : k ≤ (cycleChainDetourWalk hζ i p hp).length := by
        rw [cycleChainDetourWalk_length]; exact Nat.le_of_lt_succ hk1
      have hkp' : k ≤ p := by rw [cycleChainDetourWalk_length] at hkp; exact hkp
      rw [← (cycleChainDetourWalk hζ i p hp).getVert_eq_support_getElem hkp,
        cycleChainDetourWalk_getVert hζ i hp hkp', List.getElem_map, List.getElem_range]
  rw [hmap]
  refine (List.nodup_map_iff_inj_on List.nodup_range).mpr fun a ha b hb hab ↦ ?_
  simp only [List.mem_range] at ha hb
  exact cycleChainBlockVert_injOn hζ i ((Nat.le_of_lt_succ ha).trans hp)
    ((Nat.le_of_lt_succ hb).trans hp) hab

private lemma cycleChainDetourWalk_notMem_spine_edge {r ζ : ℕ} (hζ : 3 ≤ ζ) (i : Fin r)
    (p : ℕ) (hp : p ≤ cycleDetourLen ζ i.1) :
    s(.spine i.castSucc, .spine i.succ) ∉ (cycleChainDetourWalk hζ i p hp).edges := by
  have h2 := two_le_cycleDetourLen hζ i.1
  intro hmem
  obtain ⟨k, hk, heq⟩ := (cycleChainDetourWalk hζ i p hp).mk_mem_edges_iff_exists.mp hmem
  rw [cycleChainDetourWalk_length] at hk
  rw [cycleChainDetourWalk_getVert hζ i hp (Nat.le_of_lt hk),
    cycleChainDetourWalk_getVert hζ i hp (Nat.succ_le_of_lt hk), Sym2.eq_iff] at heq
  have hLmem : cycleDetourLen ζ i.1 ∈ {q | q ≤ cycleDetourLen ζ i.1} :=
    Set.mem_ofPred_eq.mpr le_rfl
  rcases heq with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hk0 : k = 0 := cycleChainBlockVert_injOn hζ i ((Nat.le_of_lt hk).trans hp)
      (Nat.zero_le _) (h0.trans (cycleChainBlockVert_zero hζ i).symm)
    have hkL : k + 1 = cycleDetourLen ζ i.1 :=
      cycleChainBlockVert_injOn hζ i ((Nat.succ_le_of_lt hk).trans hp) hLmem
        (h1.trans (cycleChainBlockVert_end hζ i).symm)
    omega
  · have hkL : k = cycleDetourLen ζ i.1 :=
      cycleChainBlockVert_injOn hζ i ((Nat.le_of_lt hk).trans hp) hLmem
        (h0.trans (cycleChainBlockVert_end hζ i).symm)
    omega

private def cycleChainDetourFull {r ζ : ℕ} (hζ : 3 ≤ ζ) (i : Fin r) :
    (cycleChainGraph r ζ).Walk (.spine i.castSucc) (.spine i.succ) :=
  (cycleChainDetourWalk hζ i (cycleDetourLen ζ i.1) le_rfl).copy rfl (cycleChainBlockVert_end hζ i)

private lemma cycleChainDetourFull_length {r ζ : ℕ} (hζ : 3 ≤ ζ) (i : Fin r) :
    (cycleChainDetourFull hζ i).length = cycleDetourLen ζ i.1 := by
  simp [cycleChainDetourFull, cycleChainDetourWalk_length]

private lemma cycleChainDetourFull_isCycle {r ζ : ℕ} (hζ : 3 ≤ ζ) (i : Fin r) :
    (Walk.cons (cycleChainGraph_spine_adj r ζ i).symm (cycleChainDetourFull hζ i)).IsCycle := by
  have hp : (cycleChainDetourFull hζ i).IsPath := by
    rw [cycleChainDetourFull, Walk.isPath_copy]
    exact cycleChainDetourWalk_isPath hζ i _ le_rfl
  refine (Walk.cons_isCycle_iff _ (cycleChainGraph_spine_adj r ζ i).symm).mpr ⟨hp, ?_⟩
  rw [Sym2.eq_swap]
  simpa [cycleChainDetourFull] using cycleChainDetourWalk_notMem_spine_edge hζ i _ le_rfl

private lemma cycleChainDetourFull_mem_edges_step {r ζ : ℕ} (hζ : 3 ≤ ζ) (i : Fin r)
    {p : ℕ} (hp : p < cycleDetourLen ζ i.1) :
    s(cycleChainBlockVert hζ i p, cycleChainBlockVert hζ i (p + 1)) ∈
      (cycleChainDetourFull hζ i).edges := by
  rw [cycleChainDetourFull, Walk.edges_copy, Walk.mk_mem_edges_iff_exists]
  refine ⟨p, by rw [cycleChainDetourWalk_length]; exact hp, ?_⟩
  rw [cycleChainDetourWalk_getVert hζ i le_rfl hp.le,
    cycleChainDetourWalk_getVert hζ i le_rfl (Nat.succ_le_of_lt hp)]

/-- Every edge of $H_{r, \zeta}$ lies on a fundamental cycle `spine i - spine (i+1) - detour`,
so $H_{r, \zeta}$ is bridgeless when `3 ≤ ζ`. -/
theorem cycleChainGraph_isBridgeless {r ζ : ℕ} (hζ : 3 ≤ ζ) :
    IsBridgeless (cycleChainGraph r ζ) := by
  have : Nonempty (CycleChainVert r ζ) := ⟨.spine 0⟩
  have walk_detour_all : ∀ (i : Fin r) (p : ℕ) (hp : p ≤ cycleDetourLen ζ i.1),
      (cycleChainGraph r ζ).Reachable (.spine i.castSucc) (cycleChainBlockVert hζ i p) :=
    fun i p hp ↦ ⟨cycleChainDetourWalk hζ i p hp⟩
  have hspine_reach : ∀ k : Fin (r + 1),
      (cycleChainGraph r ζ).Reachable (.spine 0) (.spine k) := by
    intro k
    induction k using Fin.induction with
    | zero => exact Reachable.refl _
    | succ i ih => exact ih.trans (cycleChainGraph_spine_adj r ζ i).reachable
  have hconn : (cycleChainGraph r ζ).Connected := by
    refine ⟨fun x y ↦ ?_⟩
    have hreach : ∀ z : CycleChainVert r ζ, (cycleChainGraph r ζ).Reachable (.spine 0) z := by
      intro z
      cases z with
      | spine k => exact hspine_reach k
      | detour i t =>
        have hp : t.1 + 1 < cycleDetourLen ζ i.1 := by have := t.isLt; omega
        have hm : cycleChainBlockVert hζ i (t.1 + 1) = .detour i t := by
          rw [cycleChainBlockVert_mid hζ i (p := t.1 + 1) (by omega) hp]
          exact congrArg (CycleChainVert.detour i) (Fin.ext (by dsimp only; omega))
        exact hm ▸ (hspine_reach i.castSucc).trans (walk_detour_all i (t.1 + 1) hp.le)
    exact (hreach x).symm.trans (hreach y)
  refine ⟨hconn, fun e hbr ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : (cycleChainGraph r ζ).Adj u v :=
      hbr.reachable_iff_adj.mp (hconn.preconnected u v)
    have hcycle_of_detour : ∀ (i : Fin r) {a b : CycleChainVert r ζ},
        s(a, b) = s(u, v) →
        s(a, b) ∈ (Walk.cons (cycleChainGraph_spine_adj r ζ i).symm
          (cycleChainDetourFull hζ i)).edges → False := fun i a b heq hmem ↦
      hbr.notMem_edges_of_isCycle (cycleChainDetourFull_isCycle hζ i) (heq ▸ hmem)
    have hfull_mem_spine : ∀ (i : Fin r),
        s(.spine i.castSucc, .spine i.succ) ∈
          (Walk.cons (cycleChainGraph_spine_adj r ζ i).symm (cycleChainDetourFull hζ i)).edges :=
      fun i ↦ by simp [Sym2.eq_swap]
    rw [cycleChainGraph_adj_def] at hadj
    cases u with
    | spine a =>
      cases v with
      | spine b =>
        dsimp only [cycleChainAdj] at hadj
        rcases hadj with hab | hba
        · let i : Fin r := ⟨a.1, by omega⟩
          exact hcycle_of_detour i (congrArg₂ Sym2.mk (congrArg CycleChainVert.spine (Fin.ext rfl))
            (congrArg CycleChainVert.spine (Fin.ext hab))) (hfull_mem_spine i)
        · let i : Fin r := ⟨b.1, by omega⟩
          exact hcycle_of_detour i ((congrArg₂ Sym2.mk (congrArg CycleChainVert.spine (Fin.ext rfl))
            (congrArg CycleChainVert.spine (Fin.ext hba))).trans Sym2.eq_swap)
            (hfull_mem_spine i)
      | detour i t =>
        dsimp only [cycleChainAdj] at hadj
        have h2 := two_le_cycleDetourLen hζ i.1
        rcases hadj with ⟨hai, ht0⟩ | ⟨hai, htL⟩
        · have hmem := cycleChainDetourFull_mem_edges_step hζ i (p := 0) (by omega)
          rw [cycleChainBlockVert_zero, cycleChainBlockVert_mid hζ i (by decide) (by omega)] at hmem
          exact hcycle_of_detour i (congrArg₂ Sym2.mk
            (congrArg CycleChainVert.spine (Fin.ext hai.symm))
            (congrArg (CycleChainVert.detour i) (Fin.ext ht0.symm))) (List.mem_cons_of_mem _ hmem)
        · have hmem := cycleChainDetourFull_mem_edges_step hζ i (p := cycleDetourLen ζ i.1 - 1)
            (by omega)
          have hmid := cycleChainBlockVert_mid hζ i (p := cycleDetourLen ζ i.1 - 1)
            (by omega) (by omega)
          have hend : cycleChainBlockVert hζ i (cycleDetourLen ζ i.1 - 1 + 1) = .spine i.succ := by
            rw [show cycleDetourLen ζ i.1 - 1 + 1 = cycleDetourLen ζ i.1 by omega]
            exact cycleChainBlockVert_end hζ i
          rw [hmid, hend] at hmem
          exact hcycle_of_detour i (congrArg₂ Sym2.mk
            (congrArg (CycleChainVert.detour i) (Fin.ext (by dsimp only; omega)))
            (congrArg CycleChainVert.spine (Fin.ext hai.symm)) |>.trans Sym2.eq_swap)
            (List.mem_cons_of_mem _ hmem)
    | detour i t =>
      cases v with
      | spine a =>
        dsimp only [cycleChainAdj] at hadj
        have h2 := two_le_cycleDetourLen hζ i.1
        rcases hadj with ⟨hai, ht0⟩ | ⟨hai, htL⟩
        · have hmem := cycleChainDetourFull_mem_edges_step hζ i (p := 0) (by omega)
          rw [cycleChainBlockVert_zero, cycleChainBlockVert_mid hζ i (by decide) (by omega)] at hmem
          exact hcycle_of_detour i (congrArg₂ Sym2.mk
            (congrArg CycleChainVert.spine (Fin.ext hai.symm))
            (congrArg (CycleChainVert.detour i) (Fin.ext ht0.symm)) |>.trans Sym2.eq_swap)
            (List.mem_cons_of_mem _ hmem)
        · have hmem := cycleChainDetourFull_mem_edges_step hζ i (p := cycleDetourLen ζ i.1 - 1)
            (by omega)
          have hmid := cycleChainBlockVert_mid hζ i (p := cycleDetourLen ζ i.1 - 1)
            (by omega) (by omega)
          have hend : cycleChainBlockVert hζ i (cycleDetourLen ζ i.1 - 1 + 1) = .spine i.succ := by
            rw [show cycleDetourLen ζ i.1 - 1 + 1 = cycleDetourLen ζ i.1 by omega]
            exact cycleChainBlockVert_end hζ i
          rw [hmid, hend] at hmem
          exact hcycle_of_detour i (congrArg₂ Sym2.mk
            (congrArg (CycleChainVert.detour i) (Fin.ext (by dsimp only; omega)))
            (congrArg CycleChainVert.spine (Fin.ext hai.symm))) (List.mem_cons_of_mem _ hmem)
      | detour i' t' =>
        dsimp only [cycleChainAdj] at hadj
        obtain ⟨rfl, ht⟩ := hadj
        have h2 := two_le_cycleDetourLen hζ i.1
        rcases ht with ht1 | ht2
        · have hmem := cycleChainDetourFull_mem_edges_step hζ i (p := t.1 + 1) (by omega)
          rw [cycleChainBlockVert_mid hζ i (p := t.1 + 1) (by omega) (by omega),
            cycleChainBlockVert_mid hζ i (p := t.1 + 1 + 1) (by omega) (by omega)] at hmem
          exact hcycle_of_detour i (congrArg₂ Sym2.mk
            (congrArg (CycleChainVert.detour i) (Fin.ext (by dsimp only; omega)))
            (congrArg (CycleChainVert.detour i) (Fin.ext (by dsimp only; omega))))
            (List.mem_cons_of_mem _ hmem)
        · have hmem := cycleChainDetourFull_mem_edges_step hζ i (p := t'.1 + 1) (by omega)
          rw [cycleChainBlockVert_mid hζ i (p := t'.1 + 1) (by omega) (by omega),
            cycleChainBlockVert_mid hζ i (p := t'.1 + 1 + 1) (by omega) (by omega)] at hmem
          exact hcycle_of_detour i (congrArg₂ Sym2.mk
            (congrArg (CycleChainVert.detour i) (Fin.ext (by dsimp only; omega)))
            (congrArg (CycleChainVert.detour i) (Fin.ext (by dsimp only; omega)))
            |>.trans Sym2.eq_swap) (List.mem_cons_of_mem _ hmem)

end CycleChainBridgeless

/-! ### 3. Eccentricity of Center `u = x_r` and Exact Distance to `v = x_0` -/

section CycleChainMetric

private def cycleChainSpineWalkUp {r ζ : ℕ} :
    ∀ k : ℕ, (hk : k ≤ r) →
      (cycleChainGraph r ζ).Walk (.spine ⟨k, Nat.lt_succ_of_le hk⟩) (.spine (Fin.last r))
  | k, hk =>
    if h : k = r then
      Walk.nil.copy rfl (by simp [h, Fin.last])
    else
      have hlt : k < r := Nat.lt_of_le_of_ne hk h
      let i : Fin r := ⟨k, hlt⟩
      (Walk.cons (cycleChainGraph_spine_adj r ζ i) (cycleChainSpineWalkUp (k + 1) hlt)).copy
        rfl rfl
termination_by k => r - k

private lemma cycleChainSpineWalkUp_length {r ζ : ℕ} (k : ℕ) (hk : k ≤ r) :
    (cycleChainSpineWalkUp (r := r) (ζ := ζ) k hk).length = r - k := by
  rw [cycleChainSpineWalkUp]
  split_ifs with h
  · simp [h]
  · have hlt : k < r := Nat.lt_of_le_of_ne hk h
    rw [Walk.length_copy, Walk.length_cons, cycleChainSpineWalkUp_length (k + 1) hlt]
    omega
termination_by r - k

private def cycleChainLayer {r ζ : ℕ} : CycleChainVert r ζ → ℕ
  | .spine a => r - a.1
  | .detour i t => min (r - i.1 + t.1 + 1) (r - (i.1 + 1) + (cycleDetourLen ζ i.1 - 1 - t.1))

private lemma cycleChainLayer_lipschitz {r ζ : ℕ} {x y : CycleChainVert r ζ}
    (hadj : (cycleChainGraph r ζ).Adj x y) :
    cycleChainLayer y ≤ cycleChainLayer x + 1 ∧ cycleChainLayer x ≤ cycleChainLayer y + 1 := by
  rw [cycleChainGraph_adj_def] at hadj
  cases x with
  | spine a =>
    cases y with
    | spine b =>
      dsimp only [cycleChainAdj] at hadj; dsimp only [cycleChainLayer]
      have := a.isLt; have := b.isLt; omega
    | detour i t =>
      dsimp only [cycleChainAdj] at hadj; dsimp only [cycleChainLayer]
      have := a.isLt; have := i.isLt; have := t.isLt
      rcases hadj with ⟨hai, ht0⟩ | ⟨ha, htL⟩ <;> omega
  | detour i t =>
    cases y with
    | spine a =>
      dsimp only [cycleChainAdj] at hadj; dsimp only [cycleChainLayer]
      have := a.isLt; have := i.isLt; have := t.isLt
      rcases hadj with ⟨hai, ht0⟩ | ⟨ha, htL⟩ <;> omega
    | detour i' t' =>
      dsimp only [cycleChainAdj] at hadj; obtain ⟨rfl, ht⟩ := hadj
      dsimp only [cycleChainLayer]
      have := i.isLt; have := t.isLt; have := t'.isLt; omega

private lemma cycleChainLayer_le_walk_length {r ζ : ℕ} {x y : CycleChainVert r ζ}
    (p : (cycleChainGraph r ζ).Walk x y) :
    cycleChainLayer y ≤ cycleChainLayer x + p.length := by
  induction p with
  | nil => omega
  | cons hadj q ih =>
    have hstep := (cycleChainLayer_lipschitz hadj).1
    rw [Walk.length_cons]; omega

/-- In $H_{r, \zeta}$, every vertex has extended distance at most `r` from `spine (Fin.last r)`
when `3 ≤ ζ ≤ 2 * r + 1`. -/
theorem cycleChainGraph_eccent_center_le {r ζ : ℕ} (hζ : 3 ≤ ζ) (hζ_le : ζ ≤ 2 * r + 1) :
    (cycleChainGraph r ζ).eccent (.spine (Fin.last r)) ≤ r := by
  rw [eccent_le_iff]
  intro x
  cases x with
  | spine a =>
    have ha : a.1 ≤ r := Nat.lt_succ_iff.mp a.isLt
    let hw := (cycleChainSpineWalkUp (r := r) (ζ := ζ) a.1 ha).copy
      (congrArg CycleChainVert.spine (Fin.ext rfl)) rfl
    rw [edist_comm]
    refine hw.edist_le.trans ?_
    have hlen : hw.length = r - a.1 := by simp [hw, cycleChainSpineWalkUp_length]
    rw [hlen, Nat.cast_le]; omega
  | detour i t =>
    have h2 := two_le_cycleDetourLen hζ i.1
    have ht_lt : t.1 < cycleDetourLen ζ i.1 - 1 := t.isLt
    have ht1 : t.1 + 1 < cycleDetourLen ζ i.1 := by omega
    have hmid_eq : cycleChainBlockVert hζ i (t.1 + 1) = .detour i t := by
      rw [cycleChainBlockVert_mid hζ i (p := t.1 + 1) (by omega) ht1]
      exact congrArg (CycleChainVert.detour i) (Fin.ext (by dsimp only; omega))
    let hw1 : (cycleChainGraph r ζ).Walk (.spine i.castSucc) (.detour i t) :=
      (cycleChainDetourWalk hζ i (t.1 + 1) ht1.le).copy rfl hmid_eq
    have hw1_len : hw1.length = t.1 + 1 := by simp [hw1, cycleChainDetourWalk_length]
    have hmem_t : .detour i t ∈ (cycleChainDetourFull hζ i).support := by
      have hget : (cycleChainDetourFull hζ i).getVert (t.1 + 1) = .detour i t := by
        simp only [cycleChainDetourFull, Walk.getVert_copy]
        rw [cycleChainDetourWalk_getVert hζ i le_rfl ht1.le, hmid_eq]
      exact hget ▸ (cycleChainDetourFull hζ i).getVert_mem_support (t.1 + 1)
    let hw2 := ((cycleChainDetourFull hζ i).dropUntil (.detour i t) hmem_t).reverse
    have hdrop_len : hw2.length ≤ cycleDetourLen ζ i.1 - (t.1 + 1) := by
      have hw_back : (cycleChainDetourFull hζ i).getVert (t.1 + 1) = .detour i t := by
        simp only [cycleChainDetourFull, Walk.getVert_copy]
        rw [cycleChainDetourWalk_getVert hζ i le_rfl ht1.le, hmid_eq]
      have hp_full : (cycleChainDetourFull hζ i).IsPath := by
        rw [cycleChainDetourFull, Walk.isPath_copy]
        exact cycleChainDetourWalk_isPath hζ i _ le_rfl
      have hlen_full : (cycleChainDetourFull hζ i).length = cycleDetourLen ζ i.1 :=
        cycleChainDetourFull_length hζ i
      have hsum := congrArg Walk.length ((cycleChainDetourFull hζ i).take_spec hmem_t)
      rw [Walk.length_append, hlen_full] at hsum
      have hget_take : (cycleChainDetourFull hζ i).getVert
          ((cycleChainDetourFull hζ i).takeUntil (.detour i t) hmem_t).length = .detour i t := by
        rw [← (cycleChainDetourFull hζ i).getVert_takeUntil hmem_t le_rfl]
        exact Walk.getVert_length _
      have hinj := hp_full.getVert_injOn
        (Set.mem_ofPred_eq.mpr ((cycleChainDetourFull hζ i).length_takeUntil_le_length hmem_t))
        (Set.mem_ofPred_eq.mpr (by rw [hlen_full]; exact ht1.le))
        (hget_take.trans hw_back.symm)
      rw [hinj] at hsum
      simp only [hw2, Walk.length_reverse]
      omega
    let hs_i := cycleChainSpineWalkUp (r := r) (ζ := ζ) i.1 i.isLt.le
    let hs_i1 := cycleChainSpineWalkUp (r := r) (ζ := ζ) (i.1 + 1) i.isLt
    have hlen_si : hs_i.length = r - i.1 := cycleChainSpineWalkUp_length i.1 i.isLt.le
    have hlen_si1 : hs_i1.length = r - (i.1 + 1) := cycleChainSpineWalkUp_length (i.1 + 1) i.isLt
    have hlen_1 : (hs_i.reverse.append hw1).length = r - i.1 + (t.1 + 1) := by
      rw [Walk.length_append, Walk.length_reverse, hlen_si, hw1_len]
    have hlen_2 : (hs_i1.reverse.append hw2).length ≤
        r - (i.1 + 1) + (cycleDetourLen ζ i.1 - (t.1 + 1)) := by
      rw [Walk.length_append, Walk.length_reverse, hlen_si1]; omega
    have hdet : cycleDetourLen ζ i.1 ≤ min (2 * (i.1 + 1)) (2 * r) :=
      min_le_min le_rfl (by omega)
    have hi_lt : i.1 < r := i.isLt
    have hcase1 : cycleDetourLen ζ i.1 ≤ 2 * (i.1 + 1) := hdet.trans (min_le_left _ _)
    have hcase2 : cycleDetourLen ζ i.1 ≤ 2 * r := hdet.trans (min_le_right _ _)
    rcases le_or_gt (r - i.1 + (t.1 + 1))
        (r - (i.1 + 1) + (cycleDetourLen ζ i.1 - (t.1 + 1))) with hle | hgt
    · exact ((hs_i.reverse.append hw1).copy rfl rfl).edist_le.trans (by
        rw [Walk.length_copy, hlen_1, Nat.cast_le]; omega)
    · exact ((hs_i1.reverse.append hw2).copy rfl rfl).edist_le.trans (by
        rw [Walk.length_copy, Nat.cast_le]; exact hlen_2.trans (by omega))

/-- Exact distance from `spine (Fin.last r)` to `spine 0` in $H_{r, \zeta}$ is `r`. -/
theorem cycleChainGraph_edist_spine_zero_last {r ζ : ℕ} (hζ : 3 ≤ ζ)
    (hζ_le : ζ ≤ 2 * r + 1) :
    (cycleChainGraph r ζ).edist (.spine (Fin.last r)) (.spine 0) = r := by
  refine le_antisymm ?_ ?_
  · exact edist_le_eccent.trans (cycleChainGraph_eccent_center_le hζ hζ_le)
  · rw [edist_eq_sInf, le_sInf_iff]
    rintro d ⟨p, rfl⟩
    rw [Nat.cast_le]
    have hlay := cycleChainLayer_le_walk_length p
    simp only [cycleChainLayer, Fin.val_last, Fin.val_zero, Nat.sub_self, Nat.sub_zero,
      zero_add] at hlay
    exact hlay

/-- Sum formula `∑ i ∈ Finset.Icc 1 r, min (2 * i + 1) ζ = ∑ i : Fin r, (1 + cycleDetourLen ζ i.1)`.
-/
lemma sum_icc_eq_sum_cycleDetourLen {r ζ : ℕ} (hζ : 1 ≤ ζ) :
    ∑ i ∈ Finset.Icc 1 r, min (2 * i + 1) ζ = ∑ i : Fin r, (1 + cycleDetourLen ζ i.1) := by
  have hterm : ∀ i : ℕ, min (2 * (i + 1) + 1) ζ = 1 + cycleDetourLen ζ i := fun i ↦ by
    rw [cycleDetourLen_def]; omega
  induction r with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, add_comm (∑ i : Fin k, _)]
    congr 1
    exact hterm k

end CycleChainMetric

/-! ### 4. Chordality Bound, Isometric Cycle Realization, and Detour-Cut Property -/

section CycleChainCyclesAndCuts

private lemma cycleChain_walk_cross_block_mem_spine {r ζ : ℕ}
    (i : Fin r) {a b : CycleChainVert r ζ} (p : (cycleChainGraph r ζ).Walk a b)
    (ha : ∃ t, a = .detour i t) (hb : ∀ t, b ≠ .detour i t) :
    CycleChainVert.spine i.castSucc ∈ p.support ∨
      CycleChainVert.spine i.succ ∈ p.support := by
  induction p with
  | nil => rcases ha with ⟨t, rfl⟩; exact (hb t rfl).elim
  | @cons a c b hac q ih =>
    rcases ha with ⟨t, rfl⟩
    cases c with
    | spine k =>
      rw [cycleChainGraph_adj_def] at hac; dsimp only [cycleChainAdj] at hac
      rcases hac with ⟨hk, _⟩ | ⟨hk, _⟩
      · exact .inl (List.mem_cons_of_mem _ ((Fin.ext hk : k = i.castSucc) ▸ q.start_mem_support))
      · exact .inr (List.mem_cons_of_mem _ ((Fin.ext hk : k = i.succ) ▸ q.start_mem_support))
    | detour i' t' =>
      rw [cycleChainGraph_adj_def] at hac; dsimp only [cycleChainAdj] at hac
      obtain ⟨rfl, _⟩ := hac
      rcases ih ⟨t', rfl⟩ hb with hm | hm
      · exact .inl (List.mem_cons_of_mem _ hm)
      · exact .inr (List.mem_cons_of_mem _ hm)

private lemma cycleChainGraph_cycle_has_detour {r ζ : ℕ} {u : CycleChainVert r ζ}
    (c : (cycleChainGraph r ζ).Walk u u) (hc : c.IsCycle) :
    ∃ i t, CycleChainVert.detour i t ∈ c.support := by
  by_contra! hno
  have hwalk : ∀ {a b : CycleChainVert r ζ} (p : (cycleChainGraph r ζ).Walk a b),
      (∀ i t, CycleChainVert.detour i t ∉ p.support) →
      ∀ (ka kb : Fin (r + 1)), a = .spine ka → b = .spine kb →
      ∃ p₀ : (pathGraph (r + 1)).Walk ka kb,
        p₀.support.map CycleChainVert.spine = p.support ∧
          p₀.edges.map (Sym2.map CycleChainVert.spine) = p.edges := by
    intro a b p
    induction p with
    | nil =>
      intro _ ka kb ha hb
      subst ha
      obtain rfl : ka = kb := CycleChainVert.spine.inj hb
      exact ⟨Walk.nil, rfl, rfl⟩
    | @cons a x b hax q ih =>
      intro hno' ka kb ha hb
      subst ha hb
      have hqno : ∀ i t, CycleChainVert.detour i t ∉ q.support := fun i t h ↦
        hno' i t (List.mem_cons_of_mem _ h)
      cases x with
      | detour i t => exact (hno' i t (List.mem_cons_of_mem _ q.start_mem_support)).elim
      | spine kx =>
        have hadj_p : (pathGraph (r + 1)).Adj ka kx := by
          rw [cycleChainGraph_adj_def] at hax; dsimp only [cycleChainAdj] at hax
          rw [pathGraph_adj]; rcases hax with h | h <;> omega
        obtain ⟨q₀, hsup, hedg⟩ := ih hqno kx kb rfl rfl
        exact ⟨Walk.cons hadj_p q₀, by simp [hsup], by simp [hedg]⟩
  cases hu : u with
  | detour i t => exact hno i t (hu ▸ c.start_mem_support)
  | spine ku =>
    subst hu
    obtain ⟨c₀, hsup, hedg⟩ := hwalk c hno ku ku rfl rfl
    have hsp_inj : Function.Injective (CycleChainVert.spine : Fin (r + 1) → CycleChainVert r ζ) :=
      fun _ _ h ↦ CycleChainVert.spine.inj h
    have hc₀ : c₀.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [← List.nodup_map_iff (Sym2.map.injective hsp_inj), hedg]
        exact hc.isTrail.edges_nodup
      · intro hnil
        have hlen : c.edges.length = 0 := by rw [← hedg, hnil, Walk.edges_nil]; rfl
        rw [Walk.length_edges] at hlen
        have := hc.three_le_length
        omega
      · rw [← List.nodup_map_iff hsp_inj, List.map_tail, hsup]
        exact hc.support_nodup
    exact isAcyclic_pathGraph (r + 1) c₀ hc₀

private lemma cycleChain_walk_detour_in_block {r ζ : ℕ} {a b : CycleChainVert r ζ}
    (i : Fin r) (p : (cycleChainGraph r ζ).Walk a b)
    (ha : ∃ t, a = .detour i t)
    (hns : CycleChainVert.spine i.castSucc ∉ p.support ∧ CycleChainVert.spine i.succ ∉ p.support) :
    ∀ x ∈ p.support, ∃ t, x = CycleChainVert.detour i t := by
  induction p with
  | nil =>
    intro x hx
    simp only [Walk.support_nil, List.mem_singleton] at hx
    rwa [hx]
  | @cons a c b hac q ih =>
    rcases ha with ⟨t, rfl⟩
    have hc_not_s1 : c ≠ .spine i.castSucc := fun h ↦
      hns.1 (List.mem_cons_of_mem _ (h ▸ q.start_mem_support))
    have hc_not_s2 : c ≠ .spine i.succ := fun h ↦
      hns.2 (List.mem_cons_of_mem _ (h ▸ q.start_mem_support))
    have hc_det : ∃ t', c = .detour i t' := by
      cases c with
      | spine k =>
        rw [cycleChainGraph_adj_def] at hac; dsimp only [cycleChainAdj] at hac
        rcases hac with ⟨hk, _⟩ | ⟨hk, _⟩
        · exact (hc_not_s1 (congrArg CycleChainVert.spine (Fin.ext hk))).elim
        · exact (hc_not_s2 (congrArg CycleChainVert.spine (Fin.ext hk))).elim
      | detour i' t' =>
        rw [cycleChainGraph_adj_def] at hac; dsimp only [cycleChainAdj] at hac
        obtain ⟨rfl, _⟩ := hac
        exact ⟨t', rfl⟩
    intro x hx
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨t, rfl⟩
    · exact ih hc_det ⟨fun h ↦ hns.1 (List.mem_cons_of_mem _ h),
        fun h ↦ hns.2 (List.mem_cons_of_mem _ h)⟩ x hx

/-- Every chordless cycle in $H_{r, \zeta}$ has length at most `ζ`. -/
theorem cycleChainGraph_cycle_length_le {r ζ : ℕ} (hζ : 3 ≤ ζ) {u : CycleChainVert r ζ}
    (c : (cycleChainGraph r ζ).Walk u u) (hc : c.IsCycle) (hcl : c.IsChordless) :
    c.length ≤ ζ := by
  by_contra! hgt
  obtain ⟨i, t, hdet⟩ := cycleChainGraph_cycle_has_detour c hc
  let c' := c.rotate (.detour i t) hdet
  have hc' : c'.IsCycle := hc.rotate hdet
  have hlen' : c'.length = c.length := c.length_rotate (.detour i t) hdet
  have hcl' : c'.IsChordless := by
    rw [Walk.isChordless_iff_forall_mem_edges] at hcl ⊢
    intro x y hx hy hadj
    rw [Walk.mem_support_rotate_iff] at hx hy
    exact (c.rotate_edges (.detour i t) hdet).perm.mem_iff.mpr (hcl hx hy hadj)
  have hs₁_ne_det : (CycleChainVert.spine i.castSucc : CycleChainVert r ζ) ≠ .detour i t := by
    intro h; injection h
  have hs₂_ne_det : (CycleChainVert.spine i.succ : CycleChainVert r ζ) ≠ .detour i t := by
    intro h; injection h
  have hs12_ne : (CycleChainVert.spine i.castSucc : CycleChainVert r ζ) ≠ .spine i.succ := by
    intro h; have := congrArg Fin.val (CycleChainVert.spine.inj h); simp at this
  by_cases hboth : CycleChainVert.spine i.castSucc ∈ c'.support ∧
      CycleChainVert.spine i.succ ∈ c'.support
  · obtain ⟨hs1, hs2⟩ := hboth
    let s₁ : CycleChainVert r ζ := .spine i.castSucc
    let s₂ : CycleChainVert r ζ := .spine i.succ
    let c'' := c'.rotate s₁ hs1
    have hc'' : c''.IsCycle := hc'.rotate hs1
    have hlen'' : c''.length = c'.length := c'.length_rotate s₁ hs1
    have hdet'' : CycleChainVert.detour i t ∈ c''.support :=
      (c'.mem_support_rotate_iff s₁ hs1).mpr c'.start_mem_support
    have hs2'' : s₂ ∈ c''.support := (c'.mem_support_rotate_iff s₁ hs1).mpr hs2
    have hcl'' : c''.IsChordless := by
      rw [Walk.isChordless_iff_forall_mem_edges] at hcl' ⊢
      intro x y hx hy hadj
      rw [Walk.mem_support_rotate_iff] at hx hy
      exact (c'.rotate_edges s₁ hs1).perm.mem_iff.mpr (hcl' hx hy hadj)
    have hmem_edge'' : s(s₁, s₂) ∈ c''.edges :=
      hcl''.mem_edges c''.start_mem_support hs2'' (cycleChainGraph_spine_adj r ζ i)
    have hw_exists : ∃ (w : (cycleChainGraph r ζ).Walk s₁ s₂),
        w.IsPath ∧ w.length + 1 = c''.length ∧ CycleChainVert.detour i t ∈ w.support := by
      cases hcc : c'' with
      | nil => exact (hc''.not_nil (hcc ▸ Walk.Nil.nil)).elim
      | @cons _ b _ hsb w₀ =>
        have hc''_cyc := hcc ▸ hc''
        have hw₀_path : w₀.IsPath := ((Walk.cons_isCycle_iff w₀ hsb).mp hc''_cyc).1
        rw [hcc, Walk.edges_cons, List.mem_cons] at hmem_edge''
        rcases hmem_edge'' with heq | hmem_w₀
        · rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨_, hs21⟩
          · subst hb
            refine ⟨w₀.reverse, hw₀_path.reverse, ?_, ?_⟩
            · rw [Walk.length_reverse, Walk.length_cons]
            · rw [Walk.support_reverse, List.mem_reverse]
              rw [hcc, Walk.support_cons, List.mem_cons] at hdet''
              exact hdet''.resolve_left (Ne.symm hs₁_ne_det)
          · exact (hs12_ne hs21.symm).elim
        · have hw₀_rev_cons : ∃ (b' : CycleChainVert r ζ) (h1b : (cycleChainGraph r ζ).Adj s₁ b')
              (w' : (cycleChainGraph r ζ).Walk b' b), w₀.reverse = Walk.cons h1b w' := by
            cases hr_eq : w₀.reverse with
            | nil =>
              have : s(s₁, s₂) ∈ ([] : List (Sym2 (CycleChainVert r ζ))) := by
                rw [← Walk.edges_nil (G := cycleChainGraph r ζ) (u := s₁), ← hr_eq,
                  Walk.edges_reverse, List.mem_reverse]
                exact hmem_w₀
              simp at this
            | @cons _ b' _ h1b w' => exact ⟨b', h1b, w', rfl⟩
          obtain ⟨b', h1b, w', hr_rev_eq⟩ := hw₀_rev_cons
          have hw'_path_cons : (Walk.cons h1b w').IsPath := hr_rev_eq ▸ hw₀_path.reverse
          have hb'_eq : b' = s₂ := by
            have hmem_rev : s(s₁, s₂) ∈ (Walk.cons h1b w').edges := by
              rw [← hr_rev_eq, Walk.edges_reverse, List.mem_reverse]; exact hmem_w₀
            rw [Walk.edges_cons, List.mem_cons] at hmem_rev
            rcases hmem_rev with heq | hmem_w'
            · rcases Sym2.eq_iff.mp heq with ⟨_, hb'⟩ | ⟨_, hs21⟩
              · exact hb'.symm
              · exact (hs12_ne hs21.symm).elim
            · exfalso
              have hs1_in_w' : s₁ ∈ w'.support :=
                Walk.fst_mem_support_of_mem_edges w' hmem_w'
              exact ((Walk.cons_isPath_iff h1b w').mp hw'_path_cons).2 hs1_in_w'
          subst hb'_eq
          have hw_rev : (Walk.cons hsb w'.reverse).IsPath := by
            refine (Walk.cons_isPath_iff hsb w'.reverse).mpr
              ⟨hw'_path_cons.of_cons.reverse, fun hmem ↦ ?_⟩
            rw [Walk.support_reverse, List.mem_reverse] at hmem
            have hnodup_w₀ : w₀.support.Nodup := hw₀_path.support_nodup
            have hnodup_rev : (Walk.cons h1b w').support.Nodup := by
              rw [← hr_rev_eq, Walk.support_reverse, List.nodup_reverse]
              exact hnodup_w₀
            exact ((Walk.cons_isPath_iff h1b w').mp hw'_path_cons).2 hmem
          refine ⟨Walk.cons hsb w'.reverse, hw_rev, ?_, ?_⟩
          · have hlen_rev : (Walk.cons h1b w').length = w₀.length := by
              rw [← hr_rev_eq, Walk.length_reverse]
            simp only [Walk.length_cons, Walk.length_reverse] at hlen_rev ⊢
            omega
          · rw [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse]
            rw [hcc, Walk.support_cons, List.mem_cons] at hdet''
            rcases hdet'' with hdet_eq | hdet_w₀
            · exact (hs₁_ne_det hdet_eq.symm).elim
            · have hdet_rev : CycleChainVert.detour i t ∈ (Walk.cons h1b w').support := by
                rw [← hr_rev_eq, Walk.support_reverse, List.mem_reverse]; exact hdet_w₀
              rw [Walk.support_cons, List.mem_cons] at hdet_rev
              rcases hdet_rev with hdet_eq | hdet_w'
              · exact (hs₁_ne_det hdet_eq.symm).elim
              · exact .inr hdet_w'
    obtain ⟨w, hw_path, hw_len, hw_det⟩ := hw_exists
    let q₁ := w.takeUntil (.detour i t) hw_det
    let q₂ := w.dropUntil (.detour i t) hw_det
    have hq₁_path : q₁.IsPath := hw_path.takeUntil hw_det
    have hq₂_path : q₂.IsPath := hw_path.dropUntil hw_det
    have hdrop_mem_ne : ∀ {a b : CycleChainVert r ζ} (p : (cycleChainGraph r ζ).Walk a b),
        p.IsPath → a ≠ b → b ∉ p.dropLast.support := by
      intro a b p hp hab hmem
      have hnp : ¬ p.Nil := Walk.not_nil_of_ne hab
      rw [Walk.mem_support_iff_exists_getVert] at hmem
      obtain ⟨k, hget, hk⟩ := hmem
      rw [Walk.length_dropLast] at hk
      have hlen_p : 0 < p.length := Walk.not_nil_iff_lt_length.mp hnp
      rw [p.getVert_dropLast (by omega : k < p.length)] at hget
      have hinj := hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; exact le_rfl) (hget.trans p.getVert_length.symm)
      omega
    have hsup_dropLast : ∀ {a b : CycleChainVert r ζ} (p : (cycleChainGraph r ζ).Walk a b),
        ¬ p.Nil → ∀ x ∈ p.support, x ≠ b → x ∈ p.dropLast.support := by
      intro a b p hnp x hx hxb
      rw [Walk.mem_support_iff_exists_getVert] at hx ⊢
      obtain ⟨k, hget, hk⟩ := hx
      rw [Walk.length_dropLast]
      by_cases hkl : k = p.length
      · subst hkl; rw [p.getVert_length] at hget; exact (hxb hget.symm).elim
      · have hlen_p : 0 < p.length := Walk.not_nil_iff_lt_length.mp hnp
        refine ⟨k, ?_, by omega⟩
        rw [p.getVert_dropLast (by omega), hget]
    have hq_support_split : q₁.support ++ q₂.support.tail = w.support := by
      have := congrArg Walk.support (w.take_spec hw_det)
      rwa [Walk.support_append] at this
    have hs1_not_q2 : s₁ ∉ q₂.support := fun h ↦ by
      have h1 : s₁ ∈ q₁.support := q₁.start_mem_support
      have h2 : s₁ ∈ q₂.support.tail := by
        cases hsp : q₂.support with
        | nil => exact absurd hsp (Walk.support_ne_nil q₂)
        | cons a l =>
          have ha : a = .detour i t := by simpa [hsp] using q₂.head_support
          rw [hsp, List.mem_cons] at h
          exact h.resolve_left fun heq ↦ hs₁_ne_det (heq.trans ha)
      have hnd := hw_path.support_nodup
      rw [← hq_support_split, List.nodup_append] at hnd
      exact hnd.2.2 s₁ h1 s₁ h2 rfl
    have hs2_not_q1 : s₂ ∉ q₁.support := fun h ↦ by
      have h1 : s₂ ∈ q₁.support := h
      have h2 : s₂ ∈ q₂.support.tail := by
        cases hsp : q₂.support with
        | nil => exact absurd hsp (Walk.support_ne_nil q₂)
        | cons a l =>
          have ha : a = .detour i t := by simpa [hsp] using q₂.head_support
          have hmem2 : s₂ ∈ q₂.support := q₂.end_mem_support
          rw [hsp, List.mem_cons] at hmem2
          exact hmem2.resolve_left fun heq ↦ hs₂_ne_det (heq.trans ha)
      have hnd := hw_path.support_nodup
      rw [← hq_support_split, List.nodup_append] at hnd
      exact hnd.2.2 s₂ h1 s₂ h2 rfl
    have hq1_det : ∀ x ∈ q₁.support, x ≠ s₁ → ∃ t', x = CycleChainVert.detour i t' := by
      intro x hx hx1
      have hq1r_np : ¬ q₁.reverse.Nil := Walk.not_nil_of_ne hs₁_ne_det.symm
      have hx_dl : x ∈ q₁.reverse.dropLast.support :=
        hsup_dropLast q₁.reverse hq1r_np x (by simpa using hx) hx1
      refine cycleChain_walk_detour_in_block i q₁.reverse.dropLast ⟨t, rfl⟩ ⟨?_, ?_⟩ x hx_dl
      · exact hdrop_mem_ne q₁.reverse hq₁_path.reverse hs₁_ne_det.symm
      · exact fun hm ↦ hs2_not_q1 (by
          have : s₂ ∈ q₁.reverse.support :=
            q₁.reverse.isSubwalk_rfl.dropLast.support_subset hm
          simpa using this)
    have hq2_det : ∀ x ∈ q₂.support, x ≠ s₂ → ∃ t', x = CycleChainVert.detour i t' := by
      intro x hx hx2
      have hq2_np : ¬ q₂.Nil := Walk.not_nil_of_ne hs₂_ne_det.symm
      have hx_dl : x ∈ q₂.dropLast.support := hsup_dropLast q₂ hq2_np x hx hx2
      refine cycleChain_walk_detour_in_block i q₂.dropLast ⟨t, rfl⟩ ⟨?_, ?_⟩ x hx_dl
      · exact fun hm ↦ hs1_not_q2 (q₂.isSubwalk_rfl.dropLast.support_subset hm)
      · exact hdrop_mem_ne q₂ hq₂_path hs₂_ne_det.symm
    have hw_verts : ∀ x ∈ w.support.tail.dropLast, ∃ t', x = CycleChainVert.detour i t' := by
      intro x hx
      have hx_w : x ∈ w.support := List.mem_of_mem_tail (List.dropLast_subset _ hx)
      have hx1 : x ≠ s₁ := by
        intro rfl
        have hnd := hw_path.support_nodup
        cases hsp : w.support with
        | nil => exact absurd hsp (Walk.support_ne_nil w)
        | cons a l =>
          have ha : a = s₁ := by simpa [hsp] using w.head_support
          rw [hsp, List.nodup_cons] at hnd
          rw [hsp, List.tail_cons] at hx
          exact hnd.1 (ha ▸ List.dropLast_subset _ hx)
      have hx2 : x ≠ s₂ := by
        intro rfl
        have hnd := hw_path.support_nodup
        have hx_dl : s₂ ∈ w.support.dropLast := by
          have : w.support.tail.dropLast = w.support.dropLast.tail := by
            cases hsp : w.support with
            | nil => exact absurd hsp (Walk.support_ne_nil w)
            | cons a l => cases l <;> simp
          rw [this] at hx
          exact List.mem_of_mem_tail hx
        have hlast_eq : w.support.getLast (Walk.support_ne_nil w) = s₂ := w.getLast_support
        have hsupp_eq : w.support = w.support.dropLast ++ [s₂] := by
          conv_lhs => rw [← List.dropLast_concat_getLast (Walk.support_ne_nil w), hlast_eq]
        rw [hsupp_eq, List.nodup_append] at hnd
        exact hnd.2.2 s₂ hx_dl s₂ (by simp) rfl
      rw [← hq_support_split, List.mem_append] at hx_w
      rcases hx_w with h1 | h2
      · exact hq1_det x h1 hx1
      · exact hq2_det x (List.mem_of_mem_tail h2) hx2
    let f : CycleChainVert r ζ → Option (Fin (cycleDetourLen ζ i.1 - 1))
      | .detour i' t' => if h : i' = i then some (h ▸ t') else none
      | .spine _ => none
    have hnd_f : (none :: (w.support.tail.dropLast).map f).Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp only [List.mem_map, not_exists, not_and]
        intro x hx hfx
        obtain ⟨tx, rfl⟩ := hw_verts x hx
        simp [f] at hfx
      · refine (List.nodup_map_iff_inj_on
            (hw_path.support_nodup.tail.sublist (List.dropLast_sublist _))).mpr ?_
        intro a ha b hb hab
        obtain ⟨ta, rfl⟩ := hw_verts a ha
        obtain ⟨tb, rfl⟩ := hw_verts b hb
        simp only [f, ↓reduceDIte, Option.some.injEq] at hab
        exact congrArg (CycleChainVert.detour i) hab
    have h2L := two_le_cycleDetourLen hζ i.1
    have hcard := hnd_f.length_le_card
    rw [List.length_cons, List.length_map, List.length_dropLast, List.length_tail,
      Walk.length_support, Nat.add_sub_cancel, Fintype.card_option, Fintype.card_fin] at hcard
    have hw_pos : 1 ≤ w.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hs12_ne)
    have hdet_le : cycleDetourLen ζ i.1 ≤ ζ - 1 := by rw [cycleDetourLen_def]; omega
    omega
  · have hall : ∀ x ∈ c'.support, x ≠ .spine i.castSucc → x ≠ .spine i.succ →
        ∃ t', x = CycleChainVert.detour i t' := by
      intro x hx hx1 hx2
      let p₁ := c'.takeUntil x hx
      let p₂ := c'.dropUntil x hx
      by_contra! hnot_det
      have hsp1 := cycleChain_walk_cross_block_mem_spine i p₁ ⟨t, rfl⟩ hnot_det
      have hsp2 := cycleChain_walk_cross_block_mem_spine i p₂.reverse ⟨t, rfl⟩ hnot_det
      have hsp2_mem : CycleChainVert.spine i.castSucc ∈ p₂.support ∨
          CycleChainVert.spine i.succ ∈ p₂.support := by
        simpa [Walk.support_reverse, List.mem_reverse] using hsp2
      have hnodup_split : ∀ z ∈ p₁.support, z ∈ p₂.support → z ≠ x → z ≠ .detour i t → False := by
        intro z hz1 hz2 hzx hzd
        have hsub : p₁.support ++ p₂.support.tail = c'.support := by
          have := congrArg Walk.support (c'.take_spec hx)
          rwa [Walk.support_append] at this
        have hzt1 : z ∈ p₁.support.tail := by
          cases hsp : p₁.support with
          | nil => simp [hsp] at hz1
          | cons a l =>
            have ha : a = .detour i t := by simpa [hsp] using p₁.head_support
            rw [hsp, List.mem_cons] at hz1
            exact hz1.resolve_left fun h ↦ hzd (h.trans ha)
        have hzt2 : z ∈ p₂.support.tail := by
          cases hsp : p₂.support with
          | nil => simp [hsp] at hz2
          | cons a l =>
            have ha : a = x := by simpa [hsp] using p₂.head_support
            rw [hsp, List.mem_cons] at hz2
            exact hz2.resolve_left fun h ↦ hzx (h.trans ha)
        have htail_eq : c'.support.tail = p₁.support.tail ++ p₂.support.tail := by
          cases hsp : p₁.support with
          | nil => exact absurd hsp (Walk.support_ne_nil p₁)
          | cons a l =>
            have : (p₁.support ++ p₂.support.tail).tail = l ++ p₂.support.tail := by simp [hsp]
            rw [hsub] at this
            simpa [hsp] using this
        have hnd := hc'.support_nodup
        rw [htail_eq, List.nodup_append] at hnd
        exact hnd.2.2 z hzt1 z hzt2 rfl
      rcases hsp1 with h1a | h1b <;> rcases hsp2_mem with h2a | h2b
      · exact hnodup_split _ h1a h2a hx1.symm hs₁_ne_det
      · exact hboth ⟨c'.support_takeUntil_subset_support hx h1a,
          c'.support_dropUntil_subset_support hx h2b⟩
      · exact hboth ⟨c'.support_dropUntil_subset_support hx h2a,
          c'.support_takeUntil_subset_support hx h1b⟩
      · exact hnodup_split _ h1b h2b hx2.symm hs₂_ne_det
    have h2L := two_le_cycleDetourLen hζ i.1
    let f : CycleChainVert r ζ → Option (Fin (cycleDetourLen ζ i.1 - 1))
      | .detour i' t' => if h : i' = i then some (h ▸ t') else none
      | .spine _ => none
    have hnodup_f : (c'.support.tail.map f).Nodup := by
      refine (List.nodup_map_iff_inj_on hc'.support_nodup).mpr ?_
      intro a ha b hb hab
      have ha' := List.mem_of_mem_tail ha
      have hb' := List.mem_of_mem_tail hb
      by_cases ha1 : a = .spine i.castSucc
      · subst ha1
        by_cases hb1 : b = .spine i.castSucc
        · exact hb1.symm
        · by_cases hb2 : b = .spine i.succ
          · subst hb2; exact (hboth ⟨ha', hb'⟩).elim
          · obtain ⟨tb, rfl⟩ := hall b hb' hb1 hb2; simp [f] at hab
      · by_cases ha2 : a = .spine i.succ
        · subst ha2
          by_cases hb1 : b = .spine i.castSucc
          · subst hb1; exact (hboth ⟨hb', ha'⟩).elim
          · by_cases hb2 : b = .spine i.succ
            · exact hb2.symm
            · obtain ⟨tb, rfl⟩ := hall b hb' hb1 hb2; simp [f] at hab
        · obtain ⟨ta, rfl⟩ := hall a ha' ha1 ha2
          by_cases hb1 : b = .spine i.castSucc
          · subst hb1; simp [f] at hab
          · by_cases hb2 : b = .spine i.succ
            · subst hb2; simp [f] at hab
            · obtain ⟨tb, rfl⟩ := hall b hb' hb1 hb2
              simp only [f, ↓reduceDIte, Option.some.injEq] at hab
              exact congrArg (CycleChainVert.detour i) hab
    have hcard := hnodup_f.length_le_card
    rw [List.length_map, List.length_tail, Walk.length_support, Nat.add_sub_cancel,
      Fintype.card_option, Fintype.card_fin, hlen'] at hcard
    have hdet_le : cycleDetourLen ζ i.1 ≤ ζ - 1 := by rw [cycleDetourLen_def]; omega
    omega

private lemma cycleChainDetourFull_isIsometric {r ζ : ℕ} (hζ : 3 ≤ ζ) (i : Fin r) :
    (Walk.cons (cycleChainGraph_spine_adj r ζ i).symm
      (cycleChainDetourFull hζ i)).toSubgraph.IsIsometric := by
  let c := Walk.cons (cycleChainGraph_spine_adj r ζ i).symm (cycleChainDetourFull hζ i)
  have hs1 : CycleChainVert.spine i.castSucc ∈ c.support := by
    simp [c, Walk.support_cons]
  have hs2 : CycleChainVert.spine i.succ ∈ c.support := c.start_mem_support
  have hmem_edge : s(CycleChainVert.spine i.castSucc, CycleChainVert.spine i.succ) ∈ c.edges := by
    simp [c, Sym2.eq_swap]
  have hdet_mem : ∀ t : Fin (cycleDetourLen ζ i.1 - 1),
      CycleChainVert.detour i t ∈ c.support := fun t ↦ by
    have h2 := two_le_cycleDetourLen hζ i.1
    have ht1 : t.1 + 1 < cycleDetourLen ζ i.1 := by have := t.isLt; omega
    have hget : (cycleChainDetourFull hζ i).getVert (t.1 + 1) = .detour i t := by
      simp only [cycleChainDetourFull, Walk.getVert_copy]
      rw [cycleChainDetourWalk_getVert hζ i le_rfl ht1.le,
        cycleChainBlockVert_mid hζ i (p := t.1 + 1) (by omega) ht1]
      exact congrArg (CycleChainVert.detour i) (Fin.ext (by dsimp only; omega))
    exact List.mem_cons_of_mem _ (hget ▸ (cycleChainDetourFull hζ i).getVert_mem_support (t.1 + 1))
  let s1 : c.toSubgraph.verts := ⟨.spine i.castSucc, c.mem_verts_toSubgraph.mpr hs1⟩
  let s2 : c.toSubgraph.verts := ⟨.spine i.succ, c.mem_verts_toSubgraph.mpr hs2⟩
  let proj : CycleChainVert r ζ → c.toSubgraph.verts
    | .spine k => if k.1 ≤ i.1 then s1 else s2
    | .detour i' t' =>
      if h : i' = i then
        ⟨.detour i' t', c.mem_verts_toSubgraph.mpr
          ((by cases h; rfl : CycleChainVert.detour i' t' =
            CycleChainVert.detour i (h ▸ t')) ▸ hdet_mem (h ▸ t'))⟩
      else if i'.1 < i.1 then s1 else s2
  have hproj_self : ∀ v : c.toSubgraph.verts, proj v.1 = v := by
    rintro ⟨v, hv⟩
    rw [c.mem_verts_toSubgraph] at hv
    have hv' : v = .spine i.succ ∨ v ∈ (cycleChainDetourFull hζ i).support := by
      simpa [c] using hv
    cases v with
    | spine k =>
      rcases hv' with hsp | hsup
      · have hval := congrArg Fin.val (CycleChainVert.spine.inj hsp)
        simp only [Fin.val_succ] at hval
        refine Subtype.ext ?_
        simp only [proj, s2, show ¬ k.1 ≤ i.1 by omega, ↓reduceIte]
        exact congrArg CycleChainVert.spine (Fin.ext (by simp [hval]))
      · rw [Walk.mem_support_iff_exists_getVert] at hsup
        obtain ⟨m, hget, hm⟩ := hsup
        rw [cycleChainDetourFull_length] at hm
        simp only [cycleChainDetourFull, Walk.getVert_copy] at hget
        rw [cycleChainDetourWalk_getVert hζ i le_rfl hm] at hget
        have h2 := two_le_cycleDetourLen hζ i.1
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm0
        · rw [cycleChainBlockVert_zero] at hget
          have hval := congrArg Fin.val (CycleChainVert.spine.inj hget.symm)
          simp only [Fin.val_castSucc] at hval
          refine Subtype.ext ?_
          simp only [proj, s1, show k.1 ≤ i.1 by omega, ↓reduceIte]
          exact congrArg CycleChainVert.spine (Fin.ext (by simp [hval]))
        · rcases lt_or_eq_of_le hm with hml | rfl
          · rw [cycleChainBlockVert_mid hζ i hm0 hml] at hget; injection hget
          · rw [cycleChainBlockVert_end] at hget
            have hval := congrArg Fin.val (CycleChainVert.spine.inj hget.symm)
            simp only [Fin.val_succ] at hval
            refine Subtype.ext ?_
            simp only [proj, s2, show ¬ k.1 ≤ i.1 by omega, ↓reduceIte]
            exact congrArg CycleChainVert.spine (Fin.ext (by simp [hval]))
    | detour i' t' =>
      rcases hv' with hsp | hsup
      · injection hsp
      · rw [Walk.mem_support_iff_exists_getVert] at hsup
        obtain ⟨m, hget, hm⟩ := hsup
        rw [cycleChainDetourFull_length] at hm
        simp only [cycleChainDetourFull, Walk.getVert_copy] at hget
        rw [cycleChainDetourWalk_getVert hζ i le_rfl hm] at hget
        have h2 := two_le_cycleDetourLen hζ i.1
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm0
        · rw [cycleChainBlockVert_zero] at hget; injection hget
        · rcases lt_or_eq_of_le hm with hml | rfl
          · rw [cycleChainBlockVert_mid hζ i hm0 hml] at hget
            have hii : i' = i := by injection hget.symm
            exact Subtype.ext (by simp [proj, hii])
          · rw [cycleChainBlockVert_end] at hget; injection hget
  have hadj_c_of_detour : ∀ {a b : CycleChainVert r ζ},
      (cycleChainGraph r ζ).Adj a b →
      proj a = proj b ∨ c.toSubgraph.coe.Adj (proj a) (proj b) := by
    have hadj_of_full : ∀ (p : ℕ) (hp : p < cycleDetourLen ζ i.1),
        c.toSubgraph.Adj (cycleChainBlockVert hζ i p) (cycleChainBlockVert hζ i (p + 1)) := by
      intro p hp
      rw [Walk.adj_toSubgraph_iff_mem_edges]
      exact List.mem_cons_of_mem _ (cycleChainDetourFull_mem_edges_step hζ i hp)
    intro a b hab
    rw [cycleChainGraph_adj_def] at hab
    cases a with
    | spine ka =>
      cases b with
      | spine kb =>
        dsimp only [cycleChainAdj] at hab
        dsimp only [proj]
        rcases le_or_gt ka.1 i.1 with hka | hka <;> rcases le_or_gt kb.1 i.1 with hkb | hkb
        · left; simp [hka, hkb]
        · right
          have h1 : ka.1 = i.1 := by omega
          have h2 : kb.1 = i.1 + 1 := by omega
          simp only [hka, ↓reduceIte, show ¬ kb.1 ≤ i.1 by omega]
          change c.toSubgraph.Adj (.spine i.castSucc) (.spine i.succ)
          rwa [Walk.adj_toSubgraph_iff_mem_edges]
        · right
          have h1 : kb.1 = i.1 := by omega
          have h2 : ka.1 = i.1 + 1 := by omega
          simp only [show ¬ ka.1 ≤ i.1 by omega, ↓reduceIte, hkb]
          change c.toSubgraph.Adj (.spine i.succ) (.spine i.castSucc)
          rw [Walk.adj_toSubgraph_iff_mem_edges, Sym2.eq_swap]
          exact hmem_edge
        · left; simp [show ¬ ka.1 ≤ i.1 by omega, show ¬ kb.1 ≤ i.1 by omega]
      | detour i' t' =>
        dsimp only [cycleChainAdj] at hab
        dsimp only [proj]
        by_cases hii : i' = i
        · subst hii
          have h2 := two_le_cycleDetourLen hζ i'.1
          rcases hab with ⟨ha, ht0⟩ | ⟨ha, htL⟩
          · right
            simp only [show ka.1 ≤ i'.1 by omega, ↓reduceIte, ↓reduceDIte]
            have hstep := hadj_of_full 0 (by omega)
            rw [cycleChainBlockVert_zero, cycleChainBlockVert_mid hζ i' (by decide) (by omega)]
              at hstep
            have hteq : (⟨0, by omega⟩ : Fin (cycleDetourLen ζ i'.1 - 1)) = t' :=
              Fin.ext ht0.symm
            exact hteq ▸ hstep
          · right
            simp only [show ¬ ka.1 ≤ i'.1 by omega, ↓reduceIte, ↓reduceDIte]
            have hstep := hadj_of_full (cycleDetourLen ζ i'.1 - 1) (by omega)
            rw [cycleChainBlockVert_mid hζ i' (by omega) (by omega),
              show cycleDetourLen ζ i'.1 - 1 + 1 = cycleDetourLen ζ i'.1 by omega,
              cycleChainBlockVert_end] at hstep
            have hteq : (⟨cycleDetourLen ζ i'.1 - 1 - 1, by omega⟩ :
                Fin (cycleDetourLen ζ i'.1 - 1)) = t' := Fin.ext (by dsimp only; omega)
            exact (hteq ▸ hstep).symm
        · left
          have hne : i'.1 ≠ i.1 := fun h ↦ hii (Fin.ext h)
          rcases hab with ⟨ha, _⟩ | ⟨ha, _⟩
          · by_cases hlt : i'.1 < i.1
            · simp [show ka.1 ≤ i.1 by omega, hii, hlt]
            · simp [show ¬ ka.1 ≤ i.1 by omega, hii, hlt]
          · by_cases hlt : i'.1 < i.1
            · simp [show ka.1 ≤ i.1 by omega, hii, hlt]
            · simp [show ¬ ka.1 ≤ i.1 by omega, hii, hlt]
    | detour i' t' =>
      cases b with
      | spine kb =>
        dsimp only [cycleChainAdj] at hab
        dsimp only [proj]
        by_cases hii : i' = i
        · subst hii
          have h2 := two_le_cycleDetourLen hζ i'.1
          rcases hab with ⟨hb, ht0⟩ | ⟨hb, htL⟩
          · right
            simp only [show kb.1 ≤ i'.1 by omega, ↓reduceIte, ↓reduceDIte]
            have hstep := hadj_of_full 0 (by omega)
            rw [cycleChainBlockVert_zero, cycleChainBlockVert_mid hζ i' (by decide) (by omega)]
              at hstep
            have hteq : (⟨0, by omega⟩ : Fin (cycleDetourLen ζ i'.1 - 1)) = t' :=
              Fin.ext ht0.symm
            exact (hteq ▸ hstep).symm
          · right
            simp only [show ¬ kb.1 ≤ i'.1 by omega, ↓reduceIte, ↓reduceDIte]
            have hstep := hadj_of_full (cycleDetourLen ζ i'.1 - 1) (by omega)
            rw [cycleChainBlockVert_mid hζ i' (by omega) (by omega),
              show cycleDetourLen ζ i'.1 - 1 + 1 = cycleDetourLen ζ i'.1 by omega,
              cycleChainBlockVert_end] at hstep
            have hteq : (⟨cycleDetourLen ζ i'.1 - 1 - 1, by omega⟩ :
                Fin (cycleDetourLen ζ i'.1 - 1)) = t' := Fin.ext (by dsimp only; omega)
            exact hteq ▸ hstep
        · left
          have hne : i'.1 ≠ i.1 := fun h ↦ hii (Fin.ext h)
          rcases hab with ⟨hb, _⟩ | ⟨hb, _⟩
          · by_cases hlt : i'.1 < i.1
            · simp [show kb.1 ≤ i.1 by omega, hii, hlt]
            · simp [show ¬ kb.1 ≤ i.1 by omega, hii, hlt]
          · by_cases hlt : i'.1 < i.1
            · simp [show kb.1 ≤ i.1 by omega, hii, hlt]
            · simp [show ¬ kb.1 ≤ i.1 by omega, hii, hlt]
      | detour i'' t'' =>
        dsimp only [cycleChainAdj] at hab
        obtain ⟨rfl, ht⟩ := hab
        dsimp only [proj]
        by_cases hii : i' = i
        · subst hii
          right
          simp only [↓reduceDIte]
          change c.toSubgraph.Adj (.detour i' t') (.detour i' t'')
          have h2 := two_le_cycleDetourLen hζ i'.1
          rcases ht with ht1 | ht2
          · have hstep := hadj_of_full (t'.1 + 1) (by have := t''.isLt; omega)
            rw [cycleChainBlockVert_mid hζ i' (p := t'.1 + 1) (by omega) (by omega),
              cycleChainBlockVert_mid hζ i' (p := t'.1 + 1 + 1) (by omega)
                (by have := t''.isLt; omega)] at hstep
            have hf1 : (⟨t'.1 + 1 - 1, t'.isLt⟩ : Fin (cycleDetourLen ζ i'.1 - 1)) = t' :=
              Fin.ext (by dsimp only; omega)
            have hf2 : (⟨t'.1 + 1 + 1 - 1, by have := t''.isLt; omega⟩ :
                Fin (cycleDetourLen ζ i'.1 - 1)) = t'' := Fin.ext (by dsimp only; omega)
            exact hf1 ▸ hf2 ▸ hstep
          · have hstep := hadj_of_full (t''.1 + 1) (by have := t'.isLt; omega)
            rw [cycleChainBlockVert_mid hζ i' (p := t''.1 + 1) (by omega) (by omega),
              cycleChainBlockVert_mid hζ i' (p := t''.1 + 1 + 1) (by omega)
                (by have := t'.isLt; omega)] at hstep
            have hf1 : (⟨t''.1 + 1 - 1, t''.isLt⟩ : Fin (cycleDetourLen ζ i'.1 - 1)) = t'' :=
              Fin.ext (by dsimp only; omega)
            have hf2 : (⟨t''.1 + 1 + 1 - 1, by have := t'.isLt; omega⟩ :
                Fin (cycleDetourLen ζ i'.1 - 1)) = t' := Fin.ext (by dsimp only; omega)
            exact (hf1 ▸ hf2 ▸ hstep).symm
        · left; simp [hii]
  have hwalk_proj : ∀ {x y : CycleChainVert r ζ} (p : (cycleChainGraph r ζ).Walk x y),
      ∃ q : c.toSubgraph.coe.Walk (proj x) (proj y), q.length ≤ p.length := by
    intro x y p
    induction p with
    | nil => exact ⟨Walk.nil, le_rfl⟩
    | cons hadj _ ih =>
      obtain ⟨q, hq⟩ := ih
      rcases hadj_c_of_detour hadj with heq | hadj'
      · exact ⟨q.copy heq.symm rfl, by rw [Walk.length_copy, Walk.length_cons]; omega⟩
      · exact ⟨Walk.cons hadj' q, by rw [Walk.length_cons, Walk.length_cons]; omega⟩
  rw [Subgraph.isIsometric_iff]
  intro a b
  refine le_antisymm ?_ ((Subgraph.hom c.toSubgraph).edist_le a b)
  conv_rhs => rw [edist_eq_sInf]
  rw [le_sInf_iff]
  rintro d ⟨p, rfl⟩
  obtain ⟨q, hq⟩ := hwalk_proj p
  let q' : c.toSubgraph.coe.Walk a b := q.copy (hproj_self a) (hproj_self b)
  exact q'.edist_le.trans (Nat.cast_le.mpr (by simpa [q'] using hq))

/-- When `1 ≤ r` and `3 ≤ ζ ≤ 2 * r + 1`, the last fundamental cycle in $H_{r, \zeta}$ is an
isometric cycle of length `ζ`. -/
theorem cycleChainGraph_exists_isometric_cycle {r ζ : ℕ} (hr : 1 ≤ r) (hζ : 3 ≤ ζ)
    (hζ_le : ζ ≤ 2 * r + 1) :
    ∃ (u : CycleChainVert r ζ) (c : (cycleChainGraph r ζ).Walk u u),
      c.IsCycle ∧ c.toSubgraph.IsIsometric ∧ c.length = ζ := by
  let i : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hlen_det : cycleDetourLen ζ i.1 = ζ - 1 := by
    rw [cycleDetourLen_def]
    have hi : i.1 + 1 = r := by dsimp only [i]; omega
    rw [hi]
    exact min_eq_right (by omega)
  let c := Walk.cons (cycleChainGraph_spine_adj r ζ i).symm (cycleChainDetourFull hζ i)
  refine ⟨.spine i.succ, c, cycleChainDetourFull_isCycle hζ i,
    cycleChainDetourFull_isIsometric hζ i, ?_⟩
  simp only [c, Walk.length_cons, cycleChainDetourFull_length, hlen_det]
  omega

/-- Cut predicate separating `.spine 0` from `.spine (Fin.last r)` across block `i` at step `p`.
-/
private def cycleChainBlockCut {r ζ : ℕ} (i : Fin r) (p : ℕ) (x : CycleChainVert r ζ) : Prop :=
  match x with
  | .spine a => a.1 ≤ i.1
  | .detour i' t => i'.1 < i.1 ∨ (i' = i ∧ t.1 < p)

/-- For every `i : Fin r`, any walk from `spine 0` to `spine (Fin.last r)` in $H_{r, \zeta}$
either traverses the `i`-th spine edge or traverses every step edge of the `i`-th detour path. -/
theorem cycleChainGraph_walk_mem_spine_or_detour_edge {r ζ : ℕ} (hζ : 3 ≤ ζ)
    (w : (cycleChainGraph r ζ).Walk (.spine 0) (.spine (Fin.last r)))
    (i : Fin r) (hnot_sp : s(.spine i.castSucc, .spine i.succ) ∉ w.edges)
    {p : ℕ} (hp : p < cycleDetourLen ζ i.1) :
    s(cycleChainBlockVert hζ i p, cycleChainBlockVert hζ i (p + 1)) ∈ w.edges := by
  have h2 := two_le_cycleDetourLen hζ i.1
  have hstep_cut : ∀ {x y : CycleChainVert r ζ},
      (cycleChainGraph r ζ).Adj x y →
      cycleChainBlockCut i p x → ¬ cycleChainBlockCut i p y →
      s(x, y) = s(.spine i.castSucc, .spine i.succ) ∨
        s(x, y) = s(cycleChainBlockVert hζ i p, cycleChainBlockVert hζ i (p + 1)) := by
    intro x y hadj hx hy
    rw [cycleChainGraph_adj_def] at hadj
    cases x with
    | spine a =>
      cases y with
      | spine b =>
        dsimp only [cycleChainAdj] at hadj
        dsimp only [cycleChainBlockCut] at hx hy
        left
        have ha : a.1 = i.1 := by omega
        have hb : b.1 = i.1 + 1 := by omega
        exact congrArg₂ Sym2.mk (congrArg CycleChainVert.spine (Fin.ext ha))
          (congrArg CycleChainVert.spine (Fin.ext hb))
      | detour i' t =>
        dsimp only [cycleChainAdj] at hadj
        dsimp only [cycleChainBlockCut] at hx hy
        right
        push Not at hy
        rcases hadj with ⟨hai, ht0⟩ | ⟨hai, htL⟩
        · have hii : i' = i := Fin.ext (by omega)
          subst hii
          have hp0 : p = 0 := by omega
          subst hp0
          rw [cycleChainBlockVert_zero, cycleChainBlockVert_mid hζ i' (by decide) (by omega)]
          exact congrArg₂ Sym2.mk (congrArg CycleChainVert.spine (Fin.ext hai))
            (congrArg (CycleChainVert.detour i') (Fin.ext (by dsimp only; omega)))
        · exfalso
          omega
    | detour i' t' =>
      cases y with
      | spine b =>
        dsimp only [cycleChainAdj] at hadj
        dsimp only [cycleChainBlockCut] at hx hy
        right
        rcases hadj with ⟨hbi, ht0⟩ | ⟨hbi, htL⟩
        · exfalso
          rcases hx with hi' | ⟨rfl, _⟩ <;> omega
        · have hii : i' = i := Fin.ext (by
            rcases hx with hi' | ⟨rfl, _⟩ <;> omega)
          subst hii
          have hpL : p = cycleDetourLen ζ i'.1 - 1 := by
            rcases hx with hi' | ⟨_, htp⟩ <;> omega
          subst hpL
          rw [cycleChainBlockVert_mid hζ i' (by omega) (by omega),
            show cycleDetourLen ζ i'.1 - 1 + 1 = cycleDetourLen ζ i'.1 by omega,
            cycleChainBlockVert_end]
          exact congrArg₂ Sym2.mk
            (congrArg (CycleChainVert.detour i') (Fin.ext (by dsimp only; omega)))
            (congrArg CycleChainVert.spine (Fin.ext hbi))
      | detour i'' t'' =>
        dsimp only [cycleChainAdj] at hadj
        obtain ⟨rfl, ht⟩ := hadj
        dsimp only [cycleChainBlockCut] at hx hy
        right
        push Not at hy
        have hii : i' = i := by
          rcases hx with hlt | ⟨rfl, _⟩
          · omega
          · rfl
        subst hii
        have htp : t'.1 < p := hx.resolve_left (fun h ↦ by omega) |>.2
        have hp_le_t'' : p ≤ t''.1 := hy.2 rfl
        have ht1 : t'.1 + 1 = t''.1 := by omega
        have hp_eq : p = t'.1 + 1 := by omega
        subst hp_eq
        have hp0 : 0 < t'.1 + 1 := by omega
        rw [cycleChainBlockVert_mid hζ i' hp0 hp,
          cycleChainBlockVert_mid hζ i' (by omega) (by have := t''.isLt; omega)]
        exact congrArg₂ Sym2.mk
          (congrArg (CycleChainVert.detour i') (Fin.ext (by dsimp only; omega)))
          (congrArg (CycleChainVert.detour i') (Fin.ext (by dsimp only; omega)))
  suffices aux : ∀ {a b : CycleChainVert r ζ} (q : (cycleChainGraph r ζ).Walk a b),
      cycleChainBlockCut i p a → ¬ cycleChainBlockCut i p b →
      s(.spine i.castSucc, .spine i.succ) ∉ q.edges →
      s(cycleChainBlockVert hζ i p, cycleChainBlockVert hζ i (p + 1)) ∈ q.edges from
    aux w (by simp [cycleChainBlockCut]) (by simp [cycleChainBlockCut, i.isLt.not_ge]) hnot_sp
  intro a b q
  induction q with
  | nil => intro ha hb _; exact (hb ha).elim
  | @cons a c b hac q' ih =>
    intro ha hb hns
    rw [Walk.edges_cons, List.mem_cons, not_or] at hns
    by_cases hc : cycleChainBlockCut i p c
    · exact List.mem_cons_of_mem _ (ih hc hb hns.2)
    · rcases hstep_cut hac ha hc with hsp | hdet
      · exact (hns.1 hsp.symm).elim
      · rw [Walk.edges_cons, List.mem_cons]; exact .inl hdet.symm

end CycleChainCyclesAndCuts

end Papers.arxiv_1011_0620
