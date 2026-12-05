module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnan Kumar, Nafeesa Begum J, V.
   Sumathy, "A Novel Approach towards Cost Effective Region-Based Group Key Agreement Protocol
   for Secure Group Communication", arXiv:1007.0087, https://arxiv.org/abs/1007.0087. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1007_0087.Protocol
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analytical Performance Analysis (`arXiv:1007.0087`, Section V, Tables 1 & 2)

This module formalizes the exact memory, communication, and computation cost formulas of Section V
of `arXiv:1007.0087` (Tables 1 and 2, `paper.md:356-450`), connects them structurally to the
underlying `GDHState` and `TGDHTree` data structures, proves exact compositional additivity and
sharp dominance criteria for RBGKA relative to GDH and TGDH, and verifies all quantitative
percentage benchmarks reported for `N = 1024` and `N = 512`.

## Main definitions

- `Papers.arxiv_1007_0087.MemoryCost`: per-node secret-key and public-key-value storage counts
  (Table 1, `paper.md:363-373`).
- `Papers.arxiv_1007_0087.OpCost`: protocol rounds, unicast size, broadcast size, and serial
  exponentiations for dynamic Join and Leave events (Table 2, `paper.md:389-406`).
- `Papers.arxiv_1007_0087.gdhMemoryCost`, `tgdhMemoryCostPerLevel`, `tgdhMemoryCostAvg`,
  `rbgkaMemberMemoryCost`, `rbgkaGatewayMemoryCost`: Table 1 cost functions.
- `Papers.arxiv_1007_0087.gdhJoinCost`, `gdhLeaveCost`, `tgdhJoinCost`, `tgdhLeaveCost`,
  `rbgkaMemberJoinCost`, `rbgkaMemberLeaveCost`, `rbgkaGatewayJoinCost`,
  `rbgkaGatewayLeaveCost`: Table 2 cost functions.

## Main results

- `Papers.arxiv_1007_0087.tgdhMemory_pubKeys_eq_nonRootCount`,
  `tgdhMemory_avg_keys_eq_perfect_keyPathLength`, `gdhJoin_unicast_eq_tupleLength`,
  `tgdhLeave_broadcast_eq_nonRootCount`: structural derivations of Table 1 and Table 2 from
  `GDHState` and `TGDHTree`.
- `Papers.arxiv_1007_0087.rbgkaGateway_memory_eq_add`, `rbgkaGateway_join_eq_add`,
  `rbgkaGateway_leave_eq_add`: exact additive decomposition of Gateway RBGKA costs into
  subgroup GDH(`X`) plus outer TGDH(`Y`, `H`).
- `Papers.arxiv_1007_0087.rbgkaGateway_pubKeys_lt_gdh_iff`,
  `rbgkaGateway_join_broadcast_lt_gdh_iff`, `rbgka_leave_broadcast_lt_gdh_and_tgdh`,
  `rbgkaGateway_comp_lt_gdh_iff`: sharp necessary and sufficient dominance conditions (with exact
  boundary witnesses at `X = 2` and `(X, Y) = (3, 3)`).
- `Papers.arxiv_1007_0087.benchmark_N1024_memory_member`,
  `benchmark_N1024_memory_gateway`, `benchmark_N512_comm_join`, `benchmark_N512_comm_leave`,
  `benchmark_N512_comp_join_and_leave`: exact integer-ratio verifications of the Section V
  benchmarks (`paper.md:381,414,428,436-438`).
-/

public section

namespace Papers.arxiv_1007_0087

/-! ## Table 1 & Table 2 Cost Structures -/

/-- Per-member memory cost record from Table 1 (`paper.md:363-373`). -/
@[ext]
structure MemoryCost where
  /-- Number of secret/group keys maintained by the node. -/
  keys : ℕ
  /-- Number of public/blinded key values maintained by the node. -/
  publicKeyValues : ℕ
  deriving DecidableEq, Repr

/-- Per-operation communication and computation cost record from Table 2 (`paper.md:389-406`). -/
@[ext]
structure OpCost where
  /-- Number of protocol rounds. -/
  rounds : ℕ
  /-- Number of key values sent by unicast. -/
  unicastSize : ℕ
  /-- Number of key values sent by broadcast. -/
  broadcastSize : ℕ
  /-- Number of serial modular exponentiations. -/
  serialExps : ℕ
  deriving DecidableEq, Repr

/-! ## Table 1: Memory Cost Functions (`paper.md:363-373`) -/

/-- GDH memory cost for a group of `N` members: `2` keys and `N + 1` public key values. -/
@[expose, simps]
def gdhMemoryCost (N : ℕ) : MemoryCost :=
  ⟨2, N + 1⟩

/-- TGDH memory cost for a member at node `⟨L, V⟩` in a group of `N` members: `L + 1` keys and
`2N - 2` public (blinded) key values. -/
@[expose, simps]
def tgdhMemoryCostPerLevel (N L : ℕ) : MemoryCost :=
  ⟨L + 1, 2 * N - 2⟩

/-- TGDH average/balanced memory cost for a group of `N` members: `⌊log₂ N⌋ + 1` keys and
`2N - 2` public key values. -/
@[expose, simps]
def tgdhMemoryCostAvg (N : ℕ) : MemoryCost :=
  ⟨Nat.log 2 N + 1, 2 * N - 2⟩

/-- RBGKA regular subgroup member memory cost (subgroup size `X`): `2` keys and `X + 1` public
key values. -/
@[expose, simps]
def rbgkaMemberMemoryCost (X : ℕ) : MemoryCost :=
  ⟨2, X + 1⟩

/-- RBGKA Gateway / Group Controller memory cost (subgroup size `X`, `Y` subgroups, outer tree
level `L`, where `M = L + 1` per `paper.md:412`): `2 + M` keys and `X + 2Y - 1` public key
values. -/
@[expose, simps]
def rbgkaGatewayMemoryCost (X Y L : ℕ) : MemoryCost :=
  ⟨2 + (L + 1), X + 2 * Y - 1⟩

/-! ## Table 2: Communication & Computation Cost Functions (`paper.md:389-406`) -/

/-- GDH Join cost for a group of `N` members: `(2, N + 1, N + 1, 2N + 1)`. -/
@[expose, simps]
def gdhJoinCost (N : ℕ) : OpCost :=
  ⟨2, N + 1, N + 1, 2 * N + 1⟩

/-- GDH Leave cost for a group of `N` members: `(1, 0, N - 1, N - 1)`. -/
@[expose, simps]
def gdhLeaveCost (N : ℕ) : OpCost :=
  ⟨1, 0, N - 1, N - 1⟩

/-- TGDH Join cost for a group of `N` members and tree height `H`: `(2, 0, 2N + 2, 3H)`. -/
@[expose, simps]
def tgdhJoinCost (N H : ℕ) : OpCost :=
  ⟨2, 0, 2 * N + 2, 3 * H⟩

/-- TGDH Leave cost for a group of `N` members and tree height `H`: `(1, 0, 2N - 4, 3H)`. -/
@[expose, simps]
def tgdhLeaveCost (N H : ℕ) : OpCost :=
  ⟨1, 0, 2 * N - 4, 3 * H⟩

/-- RBGKA regular subgroup member Join cost (subgroup size `X`): `(2, X + 1, X + 1, 2X + 1)`. -/
@[expose, simps]
def rbgkaMemberJoinCost (X : ℕ) : OpCost :=
  ⟨2, X + 1, X + 1, 2 * X + 1⟩

/-- RBGKA regular subgroup member Leave cost (subgroup size `X`): `(1, 0, X - 1, X - 1)`. -/
@[expose, simps]
def rbgkaMemberLeaveCost (X : ℕ) : OpCost :=
  ⟨1, 0, X - 1, X - 1⟩

/-- RBGKA Gateway / Group Controller Join cost (subgroup size `X`, `Y` subgroups, outer tree
height `H`): `(2, X + 1, X + 2Y + 3, 2X + 3H + 1)`. -/
@[expose, simps]
def rbgkaGatewayJoinCost (X Y H : ℕ) : OpCost :=
  ⟨2, X + 1, X + 2 * Y + 3, 2 * X + 3 * H + 1⟩

/-- RBGKA Gateway / Group Controller Leave cost (subgroup size `X`, `Y` subgroups, outer tree
height `H`): `(1, 0, X + 2Y - 5, X + 3H - 1)`. -/
@[expose, simps]
def rbgkaGatewayLeaveCost (X Y H : ℕ) : OpCost :=
  ⟨1, 0, X + 2 * Y - 5, X + 3 * H - 1⟩

/-! ## Structural Bridges from `GDHState` & `TGDHTree` to Tables 1 & 2 -/

/-- Table 1's TGDH public-key memory `2N - 2` equals the exact number of non-root blinded keys
in any `N`-leaf `TGDHTree`. -/
theorem tgdhMemory_pubKeys_eq_nonRootCount {α : Type*} (t : TGDHTree α) (L : ℕ) :
    (tgdhMemoryCostPerLevel t.leafCount L).publicKeyValues = t.nonRootCount := by
  simp [tgdhMemoryCostPerLevel, TGDHTree.nonRootCount_eq]

/-- Table 1's TGDH per-node secret key count `L + 1` equals the key-path length of any leaf at
level `L`. -/
theorem tgdhMemory_perLevel_keys_eq_keyPathLength {α : Type*} (t : TGDHTree α)
    (path : List Bool) :
    (tgdhMemoryCostPerLevel t.leafCount path.length).keys = TGDHTree.keyPathLength path := by
  rfl

/-- Table 1's TGDH balanced average secret key count `⌊log₂ N⌋ + 1` equals the exact key-path
length of every leaf in a perfectly balanced binary tree of `N = 2 ^ h` leaves. -/
theorem tgdhMemory_avg_keys_eq_perfect_keyPathLength {α : Type*} {h : ℕ} {t : TGDHTree α}
    (hp : TGDHTree.IsPerfect h t) {path : List Bool} (hv : t.ValidLeafPath path) :
    (tgdhMemoryCostAvg t.leafCount).keys = TGDHTree.keyPathLength path :=
  (hp.keyPathLength_eq_log hv).symm

/-- Table 2's GDH Join unicast size `N + 1` equals the exact length of `s.unicastJoinTuple`. -/
theorem gdhJoin_unicast_eq_tupleLength {p : ℕ} {g : ZMod p} (s : GDHState p g) :
    (gdhJoinCost s.size).unicastSize = s.unicastJoinTuple.length := by
  simp [gdhJoinCost]

/-- Table 2's GDH Leave broadcast size `N - 1` equals the exact length of
`s.nonControllerBroadcast`. -/
theorem gdhLeave_broadcast_eq_nonCtrl {p : ℕ} {g : ZMod p} (s : GDHState p g) :
    (gdhLeaveCost s.size).broadcastSize = s.nonControllerBroadcast.length := by
  simp [gdhLeaveCost]

/-- Table 2's TGDH Leave broadcast size `2N - 4` equals the exact number of non-root blinded keys
remaining in `t.leaveAt path` after removing a leaf from an `N`-leaf tree. -/
theorem tgdhLeave_broadcast_eq_nonRootCount {α : Type*} {t : TGDHTree α} {path : List Bool}
    (hne : path ≠ []) (hv : t.ValidLeafPath path) (H : ℕ) :
    (tgdhLeaveCost t.leafCount H).broadcastSize = (t.leaveAt path hne hv).nonRootCount := by
  simp [tgdhLeaveCost, TGDHTree.leaveAt_nonRootCount hne hv]

/-! ## Exact Additive Decomposition of RBGKA Gateway Costs -/

/-- **Table 1 Compositional Identity**: RBGKA Gateway memory cost is the exact sum of subgroup
GDH(`X`) memory cost and outer TGDH(`Y`, `L`) memory cost whenever `Y ≥ 1`. -/
theorem rbgkaGateway_memory_eq_add (X Y L : ℕ) (hY : 1 ≤ Y) :
    (rbgkaGatewayMemoryCost X Y L).keys =
      (gdhMemoryCost X).keys + (tgdhMemoryCostPerLevel Y L).keys ∧
    (rbgkaGatewayMemoryCost X Y L).publicKeyValues =
      (gdhMemoryCost X).publicKeyValues + (tgdhMemoryCostPerLevel Y L).publicKeyValues := by
  dsimp only [rbgkaGatewayMemoryCost, gdhMemoryCost, tgdhMemoryCostPerLevel]
  exact ⟨rfl, by omega⟩

/-- **Table 2 Join Compositional Identity**: RBGKA Gateway Join unicast, broadcast, and serial
exponentiation costs are the exact sums of subgroup GDH(`X`) Join and outer TGDH(`Y`, `H`) Join
costs, while rounds equal `max 2 2 = 2`. -/
theorem rbgkaGateway_join_eq_add (X Y H : ℕ) :
    (rbgkaGatewayJoinCost X Y H).unicastSize =
      (gdhJoinCost X).unicastSize + (tgdhJoinCost Y H).unicastSize ∧
    (rbgkaGatewayJoinCost X Y H).broadcastSize =
      (gdhJoinCost X).broadcastSize + (tgdhJoinCost Y H).broadcastSize ∧
    (rbgkaGatewayJoinCost X Y H).serialExps =
      (gdhJoinCost X).serialExps + (tgdhJoinCost Y H).serialExps := by
  dsimp only [rbgkaGatewayJoinCost, gdhJoinCost, tgdhJoinCost]
  exact ⟨by omega, by omega, by omega⟩

/-- **Table 2 Leave Compositional Identity**: RBGKA Gateway Leave unicast, broadcast, and serial
exponentiation costs are the exact sums of subgroup GDH(`X`) Leave and outer TGDH(`Y`, `H`) Leave
costs whenever `X ≥ 1` and `Y ≥ 2`. -/
theorem rbgkaGateway_leave_eq_add (X Y H : ℕ) (hX : 1 ≤ X) (hY : 2 ≤ Y) :
    (rbgkaGatewayLeaveCost X Y H).unicastSize =
      (gdhLeaveCost X).unicastSize + (tgdhLeaveCost Y H).unicastSize ∧
    (rbgkaGatewayLeaveCost X Y H).broadcastSize =
      (gdhLeaveCost X).broadcastSize + (tgdhLeaveCost Y H).broadcastSize ∧
    (rbgkaGatewayLeaveCost X Y H).serialExps =
      (gdhLeaveCost X).serialExps + (tgdhLeaveCost Y H).serialExps := by
  dsimp only [rbgkaGatewayLeaveCost, gdhLeaveCost, tgdhLeaveCost]
  exact ⟨rfl, by omega, by omega⟩

/-! ## General Dominance, Sharp Boundaries & AM-GM Optimality (`N = X * Y`) -/

/-- Regular subgroup member public-key memory strictly beats both GDH and TGDH whenever
`X ≥ 2` and `Y ≥ 2` (`N = X * Y`), and strictly beats GDH already for `X ≥ 1, Y ≥ 2`. -/
theorem rbgkaMember_pubKeys_lt_gdh_and_tgdh (X Y : ℕ) (hX : 1 ≤ X) (hY : 2 ≤ Y) :
    (rbgkaMemberMemoryCost X).publicKeyValues < (gdhMemoryCost (X * Y)).publicKeyValues ∧
    (2 ≤ X →
      (rbgkaMemberMemoryCost X).publicKeyValues < (tgdhMemoryCostAvg (X * Y)).publicKeyValues) := by
  simp only [rbgkaMemberMemoryCost, gdhMemoryCost, tgdhMemoryCostAvg]
  refine ⟨by nlinarith, fun hX2 ↦ ?_⟩
  have hXY : 4 ≤ X * Y := by nlinarith
  have h2 : 2 ≤ 2 * (X * Y) := by omega
  zify [h2]
  nlinarith

/-- **Sharp Memory Dominance Criterion (Gateway vs GDH)**: for `N = X * Y` with `X ≥ 1, Y ≥ 1`,
RBGKA Gateway public-key memory `X + 2Y - 1` is strictly less than GDH's `X * Y + 1` if and only
if `X ≥ 3` and `Y ≥ 2`. -/
theorem rbgkaGateway_pubKeys_lt_gdh_iff (X Y L : ℕ) (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    (rbgkaGatewayMemoryCost X Y L).publicKeyValues < (gdhMemoryCost (X * Y)).publicKeyValues ↔
      3 ≤ X ∧ 2 ≤ Y := by
  simp only [rbgkaGatewayMemoryCost, gdhMemoryCost]
  constructor
  · intro hlt
    constructor <;> by_contra hle
    · have hX2 : X ≤ 2 := by omega
      interval_cases X <;> omega
    · have hY1 : Y = 1 := by omega
      subst hY1; omega
  · rintro ⟨hX3, hY2⟩
    have h1 : 1 ≤ X + 2 * Y := by omega
    zify [h1]
    nlinarith

/-- Sharpness witness for `rbgkaGateway_pubKeys_lt_gdh_iff`: at subgroup size `X = 2`, Gateway
public-key memory equals GDH public-key memory (`2Y + 1 = 2Y + 1`) for every `Y ≥ 1`. -/
theorem rbgkaGateway_pubKeys_eq_gdh_at_two (Y L : ℕ) (hY : 1 ≤ Y) :
    (rbgkaGatewayMemoryCost 2 Y L).publicKeyValues = (gdhMemoryCost (2 * Y)).publicKeyValues := by
  simp only [rbgkaGatewayMemoryCost, gdhMemoryCost]
  omega

/-- RBGKA Gateway public-key memory strictly beats TGDH for all `X ≥ 2, Y ≥ 2` (`N = X * Y`). -/
theorem rbgkaGateway_pubKeys_lt_tgdh (X Y L : ℕ) (hX : 2 ≤ X) (hY : 2 ≤ Y) :
    (rbgkaGatewayMemoryCost X Y L).publicKeyValues <
      (tgdhMemoryCostAvg (X * Y)).publicKeyValues := by
  simp only [rbgkaGatewayMemoryCost, tgdhMemoryCostAvg]
  have h1 : 1 ≤ X + 2 * Y := by omega
  have h2 : 2 ≤ 2 * (X * Y) := by nlinarith
  zify [h1, h2]
  nlinarith

/-- **AM-GM Optimality Bound for Gateway Memory & Broadcast**: for any balanced factorization
`N = X * Y`, `8 * N ≤ (X + 2 * Y) ^ 2` (with minimum attained near `X ≈ √(2N)`). -/
theorem rbgkaGateway_am_gm_bound (X Y : ℕ) :
    8 * (X * Y) ≤ (X + 2 * Y) ^ 2 := by
  have h : (X : ℤ) ^ 2 + 4 * (Y : ℤ) ^ 2 - 4 * (X : ℤ) * (Y : ℤ) =
      ((X : ℤ) - 2 * (Y : ℤ)) ^ 2 := by ring
  have hsq : (0 : ℤ) ≤ ((X : ℤ) - 2 * (Y : ℤ)) ^ 2 := sq_nonneg _
  zify
  nlinarith

/-- Under Algorithm 1's subgroup bound `X < 100` (`paper.md:116`), every regular subgroup member's
public-key memory (`≤ 100`), join broadcast (`≤ 100`), leave broadcast (`≤ 98`), join serial
exponentiations (`≤ 199`), and leave serial exponentiations (`≤ 98`) are uniformly `O(1)`
independent of the total group size `N`. -/
theorem rbgkaMember_costs_uniformly_bounded_of_alg1 {X : ℕ} (hX : X < 100) :
    (rbgkaMemberMemoryCost X).publicKeyValues ≤ 100 ∧
    (rbgkaMemberJoinCost X).broadcastSize ≤ 100 ∧
    (rbgkaMemberLeaveCost X).broadcastSize ≤ 98 ∧
    (rbgkaMemberJoinCost X).serialExps ≤ 199 ∧
    (rbgkaMemberLeaveCost X).serialExps ≤ 98 := by
  simp only [rbgkaMemberMemoryCost, rbgkaMemberJoinCost, rbgkaMemberLeaveCost]
  omega

/-- Regular subgroup member Join communication strictly beats GDH (both unicast and broadcast) for
`X ≥ 1, Y ≥ 2` and strictly beats TGDH broadcast for all `X ≥ 1, Y ≥ 1`. -/
theorem rbgkaMember_join_comm_lt (X Y H : ℕ) (hX : 1 ≤ X) (hY : 2 ≤ Y) :
    (rbgkaMemberJoinCost X).unicastSize < (gdhJoinCost (X * Y)).unicastSize ∧
    (rbgkaMemberJoinCost X).broadcastSize < (gdhJoinCost (X * Y)).broadcastSize ∧
    (rbgkaMemberJoinCost X).broadcastSize < (tgdhJoinCost (X * Y) H).broadcastSize := by
  simp only [rbgkaMemberJoinCost, gdhJoinCost, tgdhJoinCost]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- **Sharp Gateway Join Broadcast Dominance Criterion (vs GDH)**: for `N = X * Y` with `X ≥ 2`
and `Y ≥ 1`, RBGKA Gateway Join broadcast `X + 2Y + 3` is strictly less than GDH's `X * Y + 1`
if and only if `4 < (X - 2) * (Y - 1)`. -/
theorem rbgkaGateway_join_broadcast_lt_gdh_iff (X Y H : ℕ) (hX : 2 ≤ X) (hY : 1 ≤ Y) :
    (rbgkaGatewayJoinCost X Y H).broadcastSize < (gdhJoinCost (X * Y)).broadcastSize ↔
      4 < (X - 2) * (Y - 1) := by
  simp only [rbgkaGatewayJoinCost, gdhJoinCost]
  have hmul : (X - 2) * (Y - 1) + X + 2 * Y = X * Y + 2 := by
    zify [hX, hY]
    ring
  omega

/-- Sharpness witness for `rbgkaGateway_join_broadcast_lt_gdh_iff`: at `X = 3, Y = 3` (`N = 9`),
Gateway Join broadcast `12` exceeds GDH Join broadcast `10`, whereas at `X = 4, Y = 4` (`N = 16`),
Gateway Join broadcast `15` strictly beats GDH Join broadcast `17`. -/
theorem rbgkaGateway_join_broadcast_boundary_witness (H : ℕ) :
    (gdhJoinCost (3 * 3)).broadcastSize < (rbgkaGatewayJoinCost 3 3 H).broadcastSize ∧
    (rbgkaGatewayJoinCost 4 4 H).broadcastSize < (gdhJoinCost (4 * 4)).broadcastSize := by
  simp [rbgkaGatewayJoinCost, gdhJoinCost]

/-- RBGKA Gateway Join broadcast strictly beats TGDH Join broadcast for all `X ≥ 2, Y ≥ 2`. -/
theorem rbgkaGateway_join_broadcast_lt_tgdh (X Y H H' : ℕ) (hX : 2 ≤ X) (hY : 2 ≤ Y) :
    (rbgkaGatewayJoinCost X Y H).broadcastSize < (tgdhJoinCost (X * Y) H').broadcastSize := by
  simp only [rbgkaGatewayJoinCost, tgdhJoinCost]
  nlinarith

/-- RBGKA Leave broadcast strictly beats BOTH GDH and TGDH for both regular members and Gateways
whenever `X ≥ 2` and `Y ≥ 2` (`N = X * Y`). -/
theorem rbgka_leave_broadcast_lt_gdh_and_tgdh (X Y H H' : ℕ) (hX : 2 ≤ X) (hY : 2 ≤ Y) :
    (rbgkaMemberLeaveCost X).broadcastSize < (gdhLeaveCost (X * Y)).broadcastSize ∧
    (rbgkaMemberLeaveCost X).broadcastSize < (tgdhLeaveCost (X * Y) H').broadcastSize ∧
    (rbgkaGatewayLeaveCost X Y H).broadcastSize < (gdhLeaveCost (X * Y)).broadcastSize ∧
    (rbgkaGatewayLeaveCost X Y H).broadcastSize < (tgdhLeaveCost (X * Y) H').broadcastSize := by
  simp only [rbgkaMemberLeaveCost, rbgkaGatewayLeaveCost, gdhLeaveCost, tgdhLeaveCost]
  have hXY : 4 ≤ X * Y := by nlinarith
  have hX1 : 1 ≤ X := by omega
  have hXY1 : 1 ≤ X * Y := by omega
  have h2XY4 : 4 ≤ 2 * (X * Y) := by omega
  have hX2Y5 : 5 ≤ X + 2 * Y := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · zify [hX1, hXY1]; nlinarith
  · zify [hX1, h2XY4]; nlinarith
  · zify [hX2Y5, hXY1]; nlinarith
  · zify [hX2Y5, h2XY4]; nlinarith

/-- Regular subgroup member Join and Leave serial exponentiations strictly beat GDH for all
`X ≥ 1, Y ≥ 2` (`N = X * Y`). -/
theorem rbgkaMember_comp_lt_gdh (X Y : ℕ) (hX : 1 ≤ X) (hY : 2 ≤ Y) :
    (rbgkaMemberJoinCost X).serialExps < (gdhJoinCost (X * Y)).serialExps ∧
    (rbgkaMemberLeaveCost X).serialExps < (gdhLeaveCost (X * Y)).serialExps := by
  simp only [rbgkaMemberJoinCost, rbgkaMemberLeaveCost, gdhJoinCost, gdhLeaveCost]
  have hXY1 : 1 ≤ X * Y := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  zify [hX, hXY1]
  nlinarith

/-- **Sharp Gateway Computation Dominance Criteria (vs GDH)**: for `N = X * Y` with `X ≥ 1, Y ≥ 1`,
Gateway Join beats GDH iff `3 * H < 2 * X * (Y - 1)` and Gateway Leave beats GDH iff
`3 * H < X * (Y - 1)`. -/
theorem rbgkaGateway_comp_lt_gdh_iff (X Y H : ℕ) (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    ((rbgkaGatewayJoinCost X Y H).serialExps < (gdhJoinCost (X * Y)).serialExps ↔
      3 * H < 2 * X * (Y - 1)) ∧
    ((rbgkaGatewayLeaveCost X Y H).serialExps < (gdhLeaveCost (X * Y)).serialExps ↔
      3 * H < X * (Y - 1)) := by
  simp only [rbgkaGatewayJoinCost, rbgkaGatewayLeaveCost, gdhJoinCost, gdhLeaveCost]
  have hmul : X * (Y - 1) + X = X * Y := by
    zify [hY]
    ring
  have hmul2 : 2 * X * (Y - 1) = 2 * (X * (Y - 1)) := by ring
  have hXY : 1 ≤ X * Y := by nlinarith
  constructor <;> omega

/-! ## Section V Quantitative Benchmarks (`N = 1024` and `N = 512`) -/

/-- **Section V.A Memory Benchmark (`N = 1024`, `paper.md:381`)**:
For any subgroup size `X ≤ 100` (including Algorithm 1's `X < 100`), a regular member's public-key
memory `X + 1` is strictly below `10%` of GDH (`1025`) and strictly below `5%` of TGDH (`2046`). -/
theorem benchmark_N1024_memory_member {X : ℕ} (hX : X ≤ 100) :
    (rbgkaMemberMemoryCost X).publicKeyValues * 10 < (gdhMemoryCost 1024).publicKeyValues ∧
    (rbgkaMemberMemoryCost X).publicKeyValues * 20 < (tgdhMemoryCostAvg 1024).publicKeyValues := by
  simp only [rbgkaMemberMemoryCost, gdhMemoryCost, tgdhMemoryCostAvg]
  omega

/-- **Section V.A Gateway Memory Benchmark (`N = 1024`, `paper.md:381`)**:
At the balanced power-of-two factorizations `(X, Y) = (32, 32)` and `(64, 16)` of `1024`, even a
Gateway node's public-key memory (`95`) is strictly below `10%` of GDH (`1025`) and strictly below
`5%` of TGDH (`2046`). -/
theorem benchmark_N1024_memory_gateway (L : ℕ) :
    (rbgkaGatewayMemoryCost 32 32 L).publicKeyValues = 95 ∧
    (rbgkaGatewayMemoryCost 64 16 L).publicKeyValues = 95 ∧
    (rbgkaGatewayMemoryCost 32 32 L).publicKeyValues * 10 <
      (gdhMemoryCost 1024).publicKeyValues ∧
    (rbgkaGatewayMemoryCost 32 32 L).publicKeyValues * 20 <
      (tgdhMemoryCostAvg 1024).publicKeyValues := by
  simp [rbgkaGatewayMemoryCost, gdhMemoryCost, tgdhMemoryCostAvg]

/-- **Section V.B.1 Join Communication Benchmark (`N = 512`, `paper.md:414`)**:
For `X ≤ 50` (e.g., `(X, Y) = (32, 16)`), RBGKA member Join broadcast is strictly below `10%` of
GDH (`513`) and strictly below `10%` of TGDH (`1026`). -/
theorem benchmark_N512_comm_join {X H : ℕ} (hX : X ≤ 50) :
    (rbgkaMemberJoinCost X).broadcastSize * 10 < (gdhJoinCost 512).broadcastSize ∧
    (rbgkaMemberJoinCost X).broadcastSize * 10 < (tgdhJoinCost 512 H).broadcastSize := by
  simp only [rbgkaMemberJoinCost, gdhJoinCost, tgdhJoinCost]
  omega

/-- **Section V.B.1 Leave Communication Benchmark (`N = 512`, `paper.md:428`)**:
For any subgroup size `X < 100` (Algorithm 1), RBGKA member Leave broadcast is strictly below
`20%` of GDH (`511`) and strictly below `10%` of TGDH (`1020`); at `(X, Y) = (64, 8)`, even
Gateway Leave broadcast (`75`) is strictly below `20%` of GDH and strictly below `10%` of TGDH. -/
theorem benchmark_N512_comm_leave {X H H' : ℕ} (hX : X < 100) :
    (rbgkaMemberLeaveCost X).broadcastSize * 5 < (gdhLeaveCost 512).broadcastSize ∧
    (rbgkaMemberLeaveCost X).broadcastSize * 10 < (tgdhLeaveCost 512 H').broadcastSize ∧
    (rbgkaGatewayLeaveCost 64 8 H).broadcastSize * 5 < (gdhLeaveCost 512).broadcastSize ∧
    (rbgkaGatewayLeaveCost 64 8 H).broadcastSize * 10 < (tgdhLeaveCost 512 H').broadcastSize := by
  simp only [rbgkaMemberLeaveCost, rbgkaGatewayLeaveCost, gdhLeaveCost, tgdhLeaveCost]
  omega

/-- **Section V.C Computation Benchmark (`N = 512`, `paper.md:436-438`)**:
For `X ≤ 75` (including `(X, Y, H) = (64, 8, 3)`), regular member Join and Leave serial
exponentiations are strictly below `15%` of GDH (`1025` and `511`); at `(X, Y, H) = (64, 8, 3)`,
even Gateway Join (`138`) and Gateway Leave (`72`) serial exponentiations are strictly below `15%`
of GDH. -/
theorem benchmark_N512_comp_join_and_leave {X : ℕ} (hX : X ≤ 75) :
    (rbgkaMemberJoinCost X).serialExps * 100 < 15 * (gdhJoinCost 512).serialExps ∧
    (rbgkaMemberLeaveCost X).serialExps * 100 < 15 * (gdhLeaveCost 512).serialExps ∧
    (rbgkaGatewayJoinCost 64 8 3).serialExps * 100 < 15 * (gdhJoinCost 512).serialExps ∧
    (rbgkaGatewayLeaveCost 64 8 3).serialExps * 100 < 15 * (gdhLeaveCost 512).serialExps := by
  simp only [rbgkaMemberJoinCost, rbgkaMemberLeaveCost, rbgkaGatewayJoinCost,
    rbgkaGatewayLeaveCost, gdhJoinCost, gdhLeaveCost]
  omega

end Papers.arxiv_1007_0087
