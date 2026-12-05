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

public import Papers.arxiv_1007_0087.GDH
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Tree-Based Group Diffie–Hellman (TGDH) Outer Protocol (`arXiv:1007.0087`, Section III.F)

This module formalizes the binary-tree Tree-Based Group Diffie–Hellman (TGDH) contributory key
agreement protocol used for the outer group connecting subgroup gateways in RBGKA
(`arXiv:1007.0087`, Sections III.B, III.C, III.F, and V).

## Main definitions

- `Papers.arxiv_1007_0087.TGDHTree`: nonempty full binary key tree storing member identities and
  leaf session keys.
- `Papers.arxiv_1007_0087.nodeLevel`, `nodeIndex`: binary tree node coordinates `⟨l, v⟩`.
- `Papers.arxiv_1007_0087.TGDHTree.leafCount`, `nodeCount`, `nonRootCount`, `height`,
  `IsPerfect`, `perfectTree`: exact tree combinatorics underlying Tables 1 and 2.
- `Papers.arxiv_1007_0087.TGDHTree.nodeKey`, `blindKey`, `coPathBlindedKeys`,
  `reconstructRootKey`: recursive Diffie–Hellman tree key computation and leaf co-path key
  reconstruction over `ZMod p`.
- `Papers.arxiv_1007_0087.TGDHTree.refreshLeaf`, `joinAtRoot`, `joinAtLeaf`, `leaveAt`:
  dynamic TGDH join and leave transitions.

## Main results

- `Papers.arxiv_1007_0087.nodeIndex_lt_two_pow`: every node coordinate `⟨l, v⟩` satisfies
  `v < 2 ^ l` (`paper.md:232`).
- `Papers.arxiv_1007_0087.TGDHTree.nonRootCount_eq`: every `N`-leaf TGDH tree has exactly
  `2 * N - 2` non-root blinded keys (Table 1).
- `Papers.arxiv_1007_0087.TGDHTree.IsPerfect.keyPathLength_eq_log`: in a balanced perfect tree
  of `N = 2 ^ h` leaves, every member's key-path has length `Nat.log 2 N + 1` (Table 1).
- `Papers.arxiv_1007_0087.TGDHTree.reconstructRootKey_eq_rootKey`: every member at every leaf
  reconstructs the exact same outer group key `K_⟨0, 0⟩` from its leaf secret and co-path blinded
  keys.
- `Papers.arxiv_1007_0087.TGDHTree.leaveAt_nonRootCount`: removing a leaf from an `N`-leaf TGDH
  tree leaves exactly `2 * N - 4` non-root blinded keys (Table 2).
- `Papers.arxiv_1007_0087.sec3F_literal_product_eq_counterexample`: compiling counterexample to
  the superscript-omitted product transcription in `paper.md:240-245` (`## Formalization Notes`).
- `Papers.arxiv_1007_0087.sec3F1_M1_M2_join_example`, `sec3F2_M3_join_example`,
  `sec3F3a_M3_leave_example`, `sec3F3b_controller_leave_example`: exact verification of all four
  Section III.F numerical traces (`p = 32713`, `g = 5`).
-/

public section

namespace Papers.arxiv_1007_0087

private def tgdhModPowFuel (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | k + 1, n =>
    if n = 0 then 1 % p
    else
      let half := tgdhModPowFuel p a k (n / 2)
      if n % 2 = 0 then (half * half) % p else (half * half * a) % p

private theorem natCast_tgdhModPowFuel (p a k n : ℕ) (hk : n < 2 ^ k) :
    (tgdhModPowFuel p a k n : ZMod p) = (a : ZMod p) ^ n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simp only [pow_zero, Nat.lt_one_iff] at hk; exact hk
    subst hn
    simp [tgdhModPowFuel]
  | succ k ih =>
    simp only [tgdhModPowFuel]
    split_ifs with h0 hmod
    · subst h0; simp
    · have hhalf : n / 2 < 2 ^ k := by rw [pow_succ] at hk; omega
      have hcast := ih (n / 2) hhalf
      rw [ZMod.natCast_mod, Nat.cast_mul, hcast, ← pow_add]
      congr 1; omega
    · have hhalf : n / 2 < 2 ^ k := by rw [pow_succ] at hk; omega
      have hcast := ih (n / 2) hhalf
      rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, hcast, ← pow_add, ← pow_succ]
      congr 1; omega

private theorem tgdh_zmod_pow_ofNat {p a n r : ℕ} (hk : n < 2 ^ 17)
    (heq : tgdhModPowFuel p a 17 n = r) : (a : ZMod p) ^ n = (r : ZMod p) := by
  rw [← natCast_tgdhModPowFuel p a 17 n hk, heq]

/-! ## Binary Tree Node Coordinates `⟨l, v⟩` -/

/-- Level `l` of a binary tree node addressed by root-to-node path `path` (`false` = left child,
`true` = right child). -/
def nodeLevel (path : List Bool) : ℕ :=
  path.length

/-- Horizontal index `v` of a binary tree node addressed by `path`, where root is `0`, left child
of `⟨l, v⟩` is `⟨l + 1, 2v⟩`, and right child is `⟨l + 1, 2v + 1⟩` (`paper.md:232,241`). -/
def nodeIndex (path : List Bool) : ℕ :=
  path.foldl (fun v b ↦ if b then 2 * v + 1 else 2 * v) 0

private theorem foldl_nodeIndex_bound (acc : ℕ) (l : ℕ) (hacc : acc < 2 ^ l) (bs : List Bool) :
    bs.foldl (fun v b ↦ if b then 2 * v + 1 else 2 * v) acc < 2 ^ (l + bs.length) := by
  induction bs generalizing acc l with
  | nil => simpa using hacc
  | cons b tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hstep : (if b then 2 * acc + 1 else 2 * acc) < 2 ^ (l + 1) := by
      cases b <;> simp [pow_succ] <;> omega
    have h := ih (if b then 2 * acc + 1 else 2 * acc) (l + 1) hstep
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- Every node `⟨l, v⟩` at level `l` satisfies `0 ≤ v ≤ 2 ^ l - 1` (`paper.md:232`). -/
theorem nodeIndex_lt_two_pow (path : List Bool) :
    nodeIndex path < 2 ^ nodeLevel path := by
  simpa [nodeIndex, nodeLevel] using foldl_nodeIndex_bound 0 0 (by decide) path

/-- Left child of `⟨l, v⟩` has horizontal index `2 * v` (`paper.md:241`). -/
@[simp]
theorem nodeIndex_left (path : List Bool) :
    nodeIndex (path ++ [false]) = 2 * nodeIndex path := by
  simp [nodeIndex]

/-- Right child of `⟨l, v⟩` has horizontal index `2 * v + 1` (`paper.md:241`). -/
@[simp]
theorem nodeIndex_right (path : List Bool) :
    nodeIndex (path ++ [true]) = 2 * nodeIndex path + 1 := by
  simp [nodeIndex]

/-! ## Inductive TGDH Binary Key Tree & Combinatorics -/

/-- Nonempty full binary key tree for Tree-Based Group Diffie–Hellman (`paper.md` Section III.F,
Figure 11). Each leaf hosts a member together with its private session key; each internal node
combines its left and right subtrees via Diffie–Hellman exponentiation. -/
inductive TGDHTree (α : Type*) where
  /-- Leaf node hosting `member` with private session key `secretKey`. -/
  | leaf (member : α) (secretKey : ℕ) : TGDHTree α
  /-- Internal node combining `left` and `right` subtrees. -/
  | node (left right : TGDHTree α) : TGDHTree α
  deriving DecidableEq, Repr

namespace TGDHTree

variable {α : Type*}

/-- Number of leaves (members) hosted in the TGDH key tree. -/
def leafCount : TGDHTree α → ℕ
  | .leaf _ _ => 1
  | .node l r => l.leafCount + r.leafCount

/-- A single leaf has leaf count `1`. -/
@[simp]
theorem leafCount_leaf (m : α) (s : ℕ) : (TGDHTree.leaf m s).leafCount = 1 := by rfl

/-- An internal node's leaf count is the sum of its children's leaf counts. -/
@[simp]
theorem leafCount_node (l r : TGDHTree α) :
    (TGDHTree.node l r).leafCount = l.leafCount + r.leafCount := by rfl

/-- Total number of nodes (leaves and internal nodes) in the TGDH key tree. -/
def nodeCount : TGDHTree α → ℕ
  | .leaf _ _ => 1
  | .node l r => 1 + l.nodeCount + r.nodeCount

/-- Number of internal nodes in the TGDH key tree. -/
def internalNodeCount : TGDHTree α → ℕ
  | .leaf _ _ => 0
  | .node l r => 1 + l.internalNodeCount + r.internalNodeCount

/-- Number of non-root nodes in the TGDH key tree (each non-root node has a public blinded key
`BK_⟨l, v⟩` stored by group members, matching Table 1's `2N - 2`). -/
def nonRootCount (t : TGDHTree α) : ℕ :=
  t.nodeCount - 1

/-- Height of the TGDH key tree (maximum leaf depth; `0` for a single leaf). -/
def height : TGDHTree α → ℕ
  | .leaf _ _ => 0
  | .node l r => 1 + max l.height r.height

/-- Predicate holding when `path` addresses an existing leaf in `t`. -/
@[expose]
def ValidLeafPath : TGDHTree α → List Bool → Prop
  | .leaf _ _, [] => True
  | .node l _, false :: bs => l.ValidLeafPath bs
  | .node _ r, true :: bs => r.ValidLeafPath bs
  | _, _ => False

/-- The empty path is valid on a leaf node. -/
@[simp]
theorem validLeafPath_leaf_nil (m : α) (s : ℕ) :
    (TGDHTree.leaf m s).ValidLeafPath [] := trivial

/-- A left-branch path `false :: bs` is valid in `node l r` iff `bs` is valid in `l`. -/
@[simp]
theorem validLeafPath_node_false (l r : TGDHTree α) (bs : List Bool) :
    (TGDHTree.node l r).ValidLeafPath (false :: bs) ↔ l.ValidLeafPath bs := Iff.rfl

/-- A right-branch path `true :: bs` is valid in `node l r` iff `bs` is valid in `r`. -/
@[simp]
theorem validLeafPath_node_true (l r : TGDHTree α) (bs : List Bool) :
    (TGDHTree.node l r).ValidLeafPath (true :: bs) ↔ r.ValidLeafPath bs := Iff.rfl

/-- Member hosted at the leaf addressed by `path`. -/
def leafMemberAt : (t : TGDHTree α) → (path : List Bool) → t.ValidLeafPath path → α
  | .leaf m _, [], _ => m
  | .node l _, false :: bs, h => l.leafMemberAt bs h
  | .node _ r, true :: bs, h => r.leafMemberAt bs h

/-- The member at the root of a leaf node is its stored member. -/
@[simp]
theorem leafMemberAt_leaf (m : α) (s : ℕ) (h : (TGDHTree.leaf m s).ValidLeafPath []) :
    (TGDHTree.leaf m s).leafMemberAt [] h = m := by rfl

/-- Looking up a left-branch path `false :: bs` descends into the left subtree. -/
@[simp]
theorem leafMemberAt_node_false (l r : TGDHTree α) (bs : List Bool)
    (h : (TGDHTree.node l r).ValidLeafPath (false :: bs)) :
    (TGDHTree.node l r).leafMemberAt (false :: bs) h = l.leafMemberAt bs h := by rfl

/-- Looking up a right-branch path `true :: bs` descends into the right subtree. -/
@[simp]
theorem leafMemberAt_node_true (l r : TGDHTree α) (bs : List Bool)
    (h : (TGDHTree.node l r).ValidLeafPath (true :: bs)) :
    (TGDHTree.node l r).leafMemberAt (true :: bs) h = r.leafMemberAt bs h := by rfl

/-- Private session key stored at the leaf addressed by `path`. -/
def leafSecretAt : (t : TGDHTree α) → (path : List Bool) → t.ValidLeafPath path → ℕ
  | .leaf _ s, [], _ => s
  | .node l _, false :: bs, h => l.leafSecretAt bs h
  | .node _ r, true :: bs, h => r.leafSecretAt bs h

/-- Number of secret keys along a leaf's key-path from `⟨L, V⟩` to root `⟨0, 0⟩` (`L + 1`,
matching Table 1's `Per(L, V)` keys). -/
@[expose]
def keyPathLength (path : List Bool) : ℕ :=
  path.length + 1

/-- Every `TGDHTree` hosts at least one member. -/
theorem leafCount_pos (t : TGDHTree α) : 1 ≤ t.leafCount := by
  induction t with
  | leaf _ _ => simp [leafCount]
  | node l r ihl _ => simp only [leafCount]; omega

/-- Every full binary TGDH tree with `N` leaves has exactly `2 * N - 1` total nodes. -/
theorem nodeCount_eq (t : TGDHTree α) : t.nodeCount = 2 * t.leafCount - 1 := by
  induction t with
  | leaf _ _ => simp [nodeCount, leafCount]
  | node l r ihl ihr =>
    have hl := l.leafCount_pos
    have hr := r.leafCount_pos
    simp only [nodeCount, leafCount]
    omega

/-- Every full binary TGDH tree with `N` leaves has exactly `N - 1` internal nodes. -/
theorem internalNodeCount_eq (t : TGDHTree α) : t.internalNodeCount = t.leafCount - 1 := by
  induction t with
  | leaf _ _ => simp [internalNodeCount, leafCount]
  | node l r ihl ihr =>
    have hl := l.leafCount_pos
    have hr := r.leafCount_pos
    simp only [internalNodeCount, leafCount]
    omega

/-- **Table 1 Derivation (`2N - 2`)**: every full binary TGDH key tree with `N` leaves has
exactly `2 * N - 2` non-root nodes carrying blinded public keys `BK_⟨l, v⟩`. -/
theorem nonRootCount_eq (t : TGDHTree α) : t.nonRootCount = 2 * t.leafCount - 2 := by
  have hpos := t.leafCount_pos
  have hnc := t.nodeCount_eq
  simp only [nonRootCount]
  omega

/-- A binary tree of height `H` has at most `2 ^ H` leaves. -/
theorem leafCount_le_two_pow_height (t : TGDHTree α) : t.leafCount ≤ 2 ^ t.height := by
  induction t with
  | leaf _ _ => simp [leafCount, height]
  | node l r ihl ihr =>
    simp only [leafCount, height]
    rw [Nat.add_comm 1, pow_succ]
    have h1 : 2 ^ l.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have h2 : 2 ^ r.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    omega

/-- Every valid leaf path has length at most the tree height. -/
theorem validLeafPath_length_le_height {t : TGDHTree α} {path : List Bool}
    (h : t.ValidLeafPath path) : path.length ≤ t.height := by
  induction t generalizing path with
  | leaf _ _ =>
    cases path with
    | nil => simp [height]
    | cons _ _ => cases h
  | node l r ihl ihr =>
    cases path with
    | nil => cases h
    | cons b bs =>
      cases b
      · have hle := ihl h
        simp only [List.length_cons, height]
        omega
      · have hle := ihr h
        simp only [List.length_cons, height]
        omega

/-- Predicate characterizing a perfectly balanced binary tree of uniform depth `h` (`2 ^ h`
leaves all at level `h`). -/
@[expose]
def IsPerfect : ℕ → TGDHTree α → Prop
  | 0, .leaf _ _ => True
  | h + 1, .node l r => IsPerfect h l ∧ IsPerfect h r
  | _, _ => False

/-- Construct a perfectly balanced binary key tree of height `h` from `2 ^ h` leaf assignments. -/
def perfectTree : (h : ℕ) → (Fin (2 ^ h) → α × ℕ) → TGDHTree α
  | 0, f => .leaf (f ⟨0, by decide⟩).1 (f ⟨0, by decide⟩).2
  | h + 1, f =>
    .node
      (perfectTree h fun i ↦ f ⟨i.val, by have := i.isLt; simp [pow_succ]; omega⟩)
      (perfectTree h fun i ↦ f ⟨i.val + 2 ^ h, by have := i.isLt; simp [pow_succ]; omega⟩)

/-- `perfectTree h f` is perfectly balanced of height `h`. -/
theorem isPerfect_perfectTree (h : ℕ) (f : Fin (2 ^ h) → α × ℕ) :
    IsPerfect h (perfectTree h f) := by
  induction h with
  | zero => trivial
  | succ h ih => exact ⟨ih _, ih _⟩

/-- A perfectly balanced TGDH tree of height `h` has `2 ^ h` leaves. -/
theorem IsPerfect.leafCount_eq {h : ℕ} {t : TGDHTree α} (hp : IsPerfect h t) :
    t.leafCount = 2 ^ h := by
  induction h generalizing t with
  | zero =>
    cases t with
    | leaf _ _ => simp [leafCount]
    | node _ _ => cases hp
  | succ h ih =>
    cases t with
    | leaf _ _ => cases hp
    | node l r =>
      simp only [leafCount, ih hp.1, ih hp.2, pow_succ]
      omega

/-- A perfectly balanced TGDH tree of height `h` has height `h`. -/
theorem IsPerfect.height_eq {h : ℕ} {t : TGDHTree α} (hp : IsPerfect h t) :
    t.height = h := by
  induction h generalizing t with
  | zero =>
    cases t with
    | leaf _ _ => simp [height]
    | node _ _ => cases hp
  | succ h ih =>
    cases t with
    | leaf _ _ => cases hp
    | node l r =>
      simp only [height, ih hp.1, ih hp.2, max_self]
      omega

/-- Every valid leaf in a perfectly balanced TGDH tree of height `h` lies at exact level `h`. -/
theorem IsPerfect.validLeafPath_length {h : ℕ} {t : TGDHTree α} (hp : IsPerfect h t)
    {path : List Bool} (hv : t.ValidLeafPath path) : path.length = h := by
  induction h generalizing t path with
  | zero =>
    cases t with
    | leaf _ _ =>
      cases path with
      | nil => rfl
      | cons _ _ => cases hv
    | node _ _ => cases hp
  | succ h ih =>
    cases t with
    | leaf _ _ => cases hp
    | node l r =>
      cases path with
      | nil => cases hv
      | cons b bs =>
        cases b
        · simp [ih hp.1 hv]
        · simp [ih hp.2 hv]

/-- **Table 1 Derivation (`⌊log₂ N⌋ + 1`)**: in a perfectly balanced TGDH tree of `N = 2 ^ h`
leaves, every member's key-path length equals `Nat.log 2 N + 1`. -/
theorem IsPerfect.keyPathLength_eq_log {h : ℕ} {t : TGDHTree α} (hp : IsPerfect h t)
    {path : List Bool} (hv : t.ValidLeafPath path) :
    keyPathLength path = Nat.log 2 t.leafCount + 1 := by
  rw [keyPathLength, hp.validLeafPath_length hv, hp.leafCount_eq, Nat.log_pow (by decide)]

/-! ## Recursive Diffie–Hellman Key Computation & Co-Path Reconstruction -/

/-- Blinding function `f(k) = g ^ k` in `ZMod p` (`paper.md:232`). -/
@[expose]
def blindKeyVal (p : ℕ) (g : ZMod p) (k : ℕ) : ZMod p :=
  g ^ k

/-- Recursive TGDH node key `K_⟨l, v⟩`: a leaf holds its member's private key `s`, and an internal
node holds `((BK_right) ^ K_left).val` in `ℕ` (`paper.md` Section III.F, exponentiated form). -/
def nodeKey (p : ℕ) (g : ZMod p) : TGDHTree α → ℕ
  | .leaf _ s => s
  | .node l r => ((blindKeyVal p g (r.nodeKey p g)) ^ (l.nodeKey p g)).val

/-- Blinded public key `BK_⟨l, v⟩ = g ^ K_⟨l, v⟩` of a TGDH subtree in `ZMod p`. -/
def blindKey (p : ℕ) (g : ZMod p) (t : TGDHTree α) : ZMod p :=
  blindKeyVal p g (t.nodeKey p g)

/-- Root group key `K_⟨0, 0⟩` of the TGDH tree in `ZMod p` (the value in `ZMod p` at an internal
root, or cast of the leaf key for a 1-member tree). -/
def rootKey (p : ℕ) (g : ZMod p) (t : TGDHTree α) : ℕ :=
  t.nodeKey p g

/-- **TGDH Recursive Exponentiation Symmetry (`paper.md` Section III.F)**:
For any internal node `⟨l, v⟩` with children `l` and `r`,
`(BK_r) ^ K_l = (BK_l) ^ K_r = g ^ (K_l * K_r)` in `ZMod p`. -/
theorem blindKey_pow_comm (p : ℕ) (g : ZMod p) (l r : TGDHTree α) :
    (r.blindKey p g) ^ (l.nodeKey p g) = (l.blindKey p g) ^ (r.nodeKey p g) ∧
    (r.blindKey p g) ^ (l.nodeKey p g) = g ^ (l.nodeKey p g * r.nodeKey p g) := by
  simp only [blindKey, blindKeyVal, ← pow_mul]
  exact ⟨by rw [mul_comm], by rw [mul_comm]⟩

/-- Co-path of sibling blinded keys ordered bottom-up from the leaf at `path` to the root. -/
def coPathBlindedKeys (p : ℕ) (g : ZMod p) :
    (t : TGDHTree α) → (path : List Bool) → t.ValidLeafPath path → List (ZMod p)
  | .leaf _ _, [], _ => []
  | .node l r, false :: bs, h => l.coPathBlindedKeys p g bs h ++ [r.blindKey p g]
  | .node l r, true :: bs, h => r.coPathBlindedKeys p g bs h ++ [l.blindKey p g]

/-- Bottom-up key-path computation from a leaf's secret key and its co-path blinded keys. -/
def reconstructFromCoPath (p : ℕ) (secretKey : ℕ) (coPath : List (ZMod p)) : ℕ :=
  coPath.foldl (fun k bk ↦ (bk ^ k).val) secretKey

/-- Outer group key locally reconstructed by the member at `path` using ONLY its own leaf secret
key and the sibling blinded keys along its co-path (`paper.md:232`). -/
def reconstructRootKey (p : ℕ) (g : ZMod p) (t : TGDHTree α) (path : List Bool)
    (h : t.ValidLeafPath path) : ℕ :=
  reconstructFromCoPath p (t.leafSecretAt path h) (t.coPathBlindedKeys p g path h)

/-- The co-path blinded key list of a leaf at level `L` has exact length `L`. -/
theorem coPathBlindedKeys_length (p : ℕ) (g : ZMod p) {t : TGDHTree α} {path : List Bool}
    (h : t.ValidLeafPath path) :
    (t.coPathBlindedKeys p g path h).length = path.length := by
  induction t generalizing path with
  | leaf _ _ =>
    cases path with
    | nil => rfl
    | cons _ _ => cases h
  | node l r ihl ihr =>
    cases path with
    | nil => cases h
    | cons b bs =>
      cases b
      · simp [coPathBlindedKeys, ihl h]
      · simp [coPathBlindedKeys, ihr h]

/-- **Fundamental TGDH Agreement Theorem**: every member at any valid leaf `⟨l, v⟩` reconstructs
the exact root key `K_⟨0, 0⟩` using only its own private key and its co-path blinded keys. -/
theorem reconstructRootKey_eq_rootKey (p : ℕ) (g : ZMod p) {t : TGDHTree α} {path : List Bool}
    (h : t.ValidLeafPath path) :
    t.reconstructRootKey p g path h = t.rootKey p g := by
  induction t generalizing path with
  | leaf _ s =>
    cases path with
    | nil => rfl
    | cons _ _ => cases h
  | node l r ihl ihr =>
    cases path with
    | nil => cases h
    | cons b bs =>
      cases b
      · simp only [reconstructRootKey, leafSecretAt, coPathBlindedKeys, reconstructFromCoPath,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        change ((r.blindKey p g) ^ (l.reconstructRootKey p g bs h)).val =
          ((r.blindKey p g) ^ (l.nodeKey p g)).val
        rw [ihl h, rootKey]
      · simp only [reconstructRootKey, leafSecretAt, coPathBlindedKeys, reconstructFromCoPath,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        change ((l.blindKey p g) ^ (r.reconstructRootKey p g bs h)).val =
          ((r.blindKey p g) ^ (l.nodeKey p g)).val
        rw [ihr h, rootKey, (blindKey_pow_comm p g l r).1]

/-- Any two valid members in a TGDH key tree reconstruct the exact same outer group key. -/
theorem reconstructRootKey_eq_reconstructRootKey (p : ℕ) (g : ZMod p) {t : TGDHTree α}
    {p₁ p₂ : List Bool} (h₁ : t.ValidLeafPath p₁) (h₂ : t.ValidLeafPath p₂) :
    t.reconstructRootKey p g p₁ h₁ = t.reconstructRootKey p g p₂ h₂ := by
  rw [reconstructRootKey_eq_rootKey p g h₁, reconstructRootKey_eq_rootKey p g h₂]

/-! ## Dynamic TGDH Operations (Sponsor Refresh, Join, Leave) -/

/-- Refresh the private key of the leaf addressed by `path` to `newKey` (leaving the tree
topology and all other leaves unchanged). -/
def refreshLeaf : TGDHTree α → List Bool → ℕ → TGDHTree α
  | .leaf m _, [], newKey => .leaf m newKey
  | .node l r, false :: bs, newKey => .node (l.refreshLeaf bs newKey) r
  | .node l r, true :: bs, newKey => .node l (r.refreshLeaf bs newKey)
  | t, _, _ => t

/-- TGDH Root-Level Join (`paper.md` Section III.F.2, Figure 13): the sponsor at `sponsorPath`
refreshes its secret key to `newSponsorKey`, and the new member is attached as the right child
of a new root node. -/
def joinAtRoot (t : TGDHTree α) (sponsorPath : List Bool) (newSponsorKey : ℕ)
    (newMember : α) (newMemberKey : ℕ) : TGDHTree α :=
  .node (t.refreshLeaf sponsorPath newSponsorKey) (.leaf newMember newMemberKey)

/-- TGDH Leaf-Splitting Join: the sponsor leaf at `sponsorPath` refreshes its secret key to
`newSponsorKey` and splits into an internal node hosting the sponsor and `newMember`. -/
def joinAtLeaf : TGDHTree α → List Bool → ℕ → α → ℕ → TGDHTree α
  | .leaf m _, [], newSponsorKey, newMember, newMemberKey =>
      .node (.leaf m newSponsorKey) (.leaf newMember newMemberKey)
  | .node l r, false :: bs, newSponsorKey, newMember, newMemberKey =>
      .node (l.joinAtLeaf bs newSponsorKey newMember newMemberKey) r
  | .node l r, true :: bs, newSponsorKey, newMember, newMemberKey =>
      .node l (r.joinAtLeaf bs newSponsorKey newMember newMemberKey)
  | t, _, _, _, _ => t

/-- TGDH Leave (`paper.md` Section III.F.3, Figures 15–16): remove the departing leaf at a
non-root valid path `path` and promote its sibling subtree to take the parent's place. -/
def leaveAt : (t : TGDHTree α) → (path : List Bool) → path ≠ [] → t.ValidLeafPath path → TGDHTree α
  | .leaf _ _, [], hne, _ => absurd rfl hne
  | .node _ r, [false], _, _ => r
  | .node l _, [true], _, _ => l
  | .node l r, false :: b :: bs, _, h => .node (l.leaveAt (b :: bs) (by simp) h) r
  | .node l r, true :: b :: bs, _, h => .node l (r.leaveAt (b :: bs) (by simp) h)

/-- Refreshing a leaf preserves `leafCount`. -/
@[simp]
theorem refreshLeaf_leafCount (t : TGDHTree α) (path : List Bool) (newKey : ℕ) :
    (t.refreshLeaf path newKey).leafCount = t.leafCount := by
  induction t generalizing path with
  | leaf _ _ =>
    cases path <;> simp [refreshLeaf, leafCount]
  | node l r ihl ihr =>
    cases path with
    | nil => rfl
    | cons b bs =>
      cases b <;> simp [refreshLeaf, leafCount, ihl, ihr]

/-- Refreshing a leaf preserves `ValidLeafPath` for all paths. -/
theorem refreshLeaf_validLeafPath_iff (t : TGDHTree α) (sp path : List Bool) (newKey : ℕ) :
    (t.refreshLeaf sp newKey).ValidLeafPath path ↔ t.ValidLeafPath path := by
  induction t generalizing sp path with
  | leaf _ _ =>
    cases sp <;> cases path <;> simp [refreshLeaf, ValidLeafPath]
  | node l r ihl ihr =>
    cases sp with
    | nil => simp [refreshLeaf]
    | cons sb sbs =>
      cases sb <;> cases path with
      | nil => simp [refreshLeaf, ValidLeafPath]
      | cons b bs =>
        cases b <;> simp [refreshLeaf, ValidLeafPath, ihl, ihr]

/-- Refreshing a leaf preserves `leafMemberAt` for every valid leaf path. -/
theorem leafMemberAt_refreshLeaf (t : TGDHTree α) (sp path : List Bool) (newKey : ℕ)
    (h : (t.refreshLeaf sp newKey).ValidLeafPath path) :
    (t.refreshLeaf sp newKey).leafMemberAt path h =
      t.leafMemberAt path ((t.refreshLeaf_validLeafPath_iff sp path newKey).mp h) := by
  induction t generalizing sp path with
  | leaf _ _ =>
    cases sp <;> cases path with
    | nil => rfl
    | cons _ _ => cases h
  | node l r ihl ihr =>
    cases sp with
    | nil => rfl
    | cons sb sbs =>
      cases sb
      · cases path with
        | nil => cases h
        | cons b bs =>
          cases b
          · exact ihl sbs bs h
          · rfl
      · cases path with
        | nil => cases h
        | cons b bs =>
          cases b
          · rfl
          · exact ihr sbs bs h

/-- Remap a surviving leaf path `p` (distinct from `leavePath`) after `leaveAt leavePath`
promotes the sibling subtree of the departed leaf. -/
def remapPathAfterLeave : List Bool → List Bool → List Bool
  | [false], true :: bs => bs
  | [true], false :: bs => bs
  | false :: b :: rest, false :: bs => false :: remapPathAfterLeave (b :: rest) bs
  | true :: b :: rest, true :: bs => true :: remapPathAfterLeave (b :: rest) bs
  | _, p => p

/-- Every surviving valid leaf path `p ≠ leavePath` remains valid after `leaveAt` under
`remapPathAfterLeave`. -/
theorem validLeafPath_leaveAt_remap {t : TGDHTree α} {leavePath p : List Bool}
    (hne : leavePath ≠ []) (hl : t.ValidLeafPath leavePath) (hp : t.ValidLeafPath p)
    (hdiff : p ≠ leavePath) :
    (t.leaveAt leavePath hne hl).ValidLeafPath (remapPathAfterLeave leavePath p) := by
  induction t generalizing leavePath p with
  | leaf _ _ =>
    cases leavePath with
    | nil => exact absurd rfl hne
    | cons _ _ => cases hl
  | node l r ihl ihr =>
    cases leavePath with
    | nil => exact absurd rfl hne
    | cons lb lbs =>
      cases p with
      | nil => cases hp
      | cons pb pbs =>
        cases lb
        · cases lbs with
          | nil =>
            cases pb
            · cases l with
              | leaf _ _ =>
                cases pbs with
                | nil => exact absurd rfl hdiff
                | cons _ _ => cases hp
              | node _ _ => cases hl
            · exact hp
          | cons lb' lbs' =>
            cases pb
            · exact ihl (by simp) hl hp (fun heq ↦ hdiff (by rw [heq]))
            · exact hp
        · cases lbs with
          | nil =>
            cases pb
            · exact hp
            · cases r with
              | leaf _ _ =>
                cases pbs with
                | nil => exact absurd rfl hdiff
                | cons _ _ => cases hp
              | node _ _ => cases hl
          | cons lb' lbs' =>
            cases pb
            · exact hp
            · exact ihr (by simp) hl hp (fun heq ↦ hdiff (by rw [heq]))

/-- Remapping a surviving leaf path after `leaveAt` preserves the hosted member identity. -/
theorem leafMemberAt_leaveAt_remap {t : TGDHTree α} {leavePath p : List Bool}
    (hne : leavePath ≠ []) (hl : t.ValidLeafPath leavePath) (hp : t.ValidLeafPath p)
    (hdiff : p ≠ leavePath) :
    (t.leaveAt leavePath hne hl).leafMemberAt (remapPathAfterLeave leavePath p)
        (validLeafPath_leaveAt_remap hne hl hp hdiff) =
      t.leafMemberAt p hp := by
  induction t generalizing leavePath p with
  | leaf _ _ =>
    cases leavePath with
    | nil => exact absurd rfl hne
    | cons _ _ => cases hl
  | node l r ihl ihr =>
    cases leavePath with
    | nil => exact absurd rfl hne
    | cons lb lbs =>
      cases p with
      | nil => cases hp
      | cons pb pbs =>
        cases lb
        · cases lbs with
          | nil =>
            cases pb
            · cases l with
              | leaf _ _ =>
                cases pbs with
                | nil => exact absurd rfl hdiff
                | cons _ _ => cases hp
              | node _ _ => cases hl
            · rfl
          | cons lb' lbs' =>
            cases pb
            · exact ihl (by simp) hl hp (fun heq ↦ hdiff (by rw [heq]))
            · rfl
        · cases lbs with
          | nil =>
            cases pb
            · rfl
            · cases r with
              | leaf _ _ =>
                cases pbs with
                | nil => exact absurd rfl hdiff
                | cons _ _ => cases hp
              | node _ _ => cases hl
          | cons lb' lbs' =>
            cases pb
            · rfl
            · exact ihr (by simp) hl hp (fun heq ↦ hdiff (by rw [heq]))

/-- Root-level TGDH Join increases `leafCount` by `1`. -/
@[simp]
theorem joinAtRoot_leafCount (t : TGDHTree α) (sp : List Bool) (sk : ℕ) (m : α) (mk : ℕ) :
    (t.joinAtRoot sp sk m mk).leafCount = t.leafCount + 1 := by
  simp [joinAtRoot, leafCount]

/-- The newly joined member sits at valid leaf path `[true]` after `joinAtRoot`. -/
@[simp]
theorem joinAtRoot_validLeafPath_true (t : TGDHTree α) (sp : List Bool) (sk : ℕ)
    (m : α) (mk : ℕ) :
    (t.joinAtRoot sp sk m mk).ValidLeafPath [true] := trivial

/-- Any valid leaf path `p` of `t` remains valid at `false :: p` after `joinAtRoot`. -/
theorem joinAtRoot_validLeafPath_false (t : TGDHTree α) (sp : List Bool) (sk : ℕ)
    (m : α) (mk : ℕ) {p : List Bool} (hp : t.ValidLeafPath p) :
    (t.joinAtRoot sp sk m mk).ValidLeafPath (false :: p) :=
  (t.refreshLeaf_validLeafPath_iff sp p sk).mpr hp

/-- The member at `[true]` after `joinAtRoot` is the newly joined member `m`. -/
@[simp]
theorem joinAtRoot_leafMemberAt_true (t : TGDHTree α) (sp : List Bool) (sk : ℕ)
    (m : α) (mk : ℕ) :
    (t.joinAtRoot sp sk m mk).leafMemberAt [true]
      (t.joinAtRoot_validLeafPath_true sp sk m mk) = m := by rfl

/-- Any pre-existing member at `p` is preserved at `false :: p` after `joinAtRoot`. -/
theorem joinAtRoot_leafMemberAt_false (t : TGDHTree α) (sp : List Bool) (sk : ℕ)
    (m : α) (mk : ℕ) {p : List Bool} (hp : t.ValidLeafPath p) :
    (t.joinAtRoot sp sk m mk).leafMemberAt (false :: p)
      (t.joinAtRoot_validLeafPath_false sp sk m mk hp) = t.leafMemberAt p hp := by
  exact t.leafMemberAt_refreshLeaf sp p sk ((t.refreshLeaf_validLeafPath_iff sp p sk).mpr hp)

/-- Root-level TGDH Join produces exactly `2 * N` non-root blinded keys. -/
theorem joinAtRoot_nonRootCount (t : TGDHTree α) (sp : List Bool) (sk : ℕ) (m : α) (mk : ℕ) :
    (t.joinAtRoot sp sk m mk).nonRootCount = 2 * t.leafCount := by
  rw [nonRootCount_eq, joinAtRoot_leafCount]
  omega

/-- Leaf-splitting TGDH Join at a valid leaf increases `leafCount` by `1`. -/
theorem joinAtLeaf_leafCount {t : TGDHTree α} {sp : List Bool} (hv : t.ValidLeafPath sp)
    (sk : ℕ) (m : α) (mk : ℕ) :
    (t.joinAtLeaf sp sk m mk).leafCount = t.leafCount + 1 := by
  induction t generalizing sp with
  | leaf _ _ =>
    cases sp with
    | nil => simp [joinAtLeaf, leafCount]
    | cons _ _ => cases hv
  | node l r ihl ihr =>
    cases sp with
    | nil => cases hv
    | cons b bs =>
      cases b
      · simp only [joinAtLeaf, leafCount, ihl hv]; omega
      · simp only [joinAtLeaf, leafCount, ihr hv]; omega

/-- Any tree with a valid non-root leaf path has at least `2` leaves. -/
theorem two_le_leafCount_of_validLeafPath_ne_nil {t : TGDHTree α} {path : List Bool}
    (hne : path ≠ []) (h : t.ValidLeafPath path) : 2 ≤ t.leafCount := by
  cases t with
  | leaf _ _ =>
    cases path with
    | nil => exact absurd rfl hne
    | cons _ _ => cases h
  | node l r =>
    have hl := l.leafCount_pos
    have hr := r.leafCount_pos
    simp only [leafCount]
    omega

/-- TGDH Leave decreases `leafCount` by `1`. -/
theorem leaveAt_leafCount {t : TGDHTree α} {path : List Bool}
    (hne : path ≠ []) (h : t.ValidLeafPath path) :
    (t.leaveAt path hne h).leafCount = t.leafCount - 1 := by
  induction t generalizing path with
  | leaf _ _ =>
    cases path with
    | nil => exact absurd rfl hne
    | cons _ _ => cases h
  | node l r ihl ihr =>
    cases path with
    | nil => exact absurd rfl hne
    | cons b bs =>
      cases b
      · cases bs with
        | nil =>
          cases l with
          | leaf _ _ => simp [leaveAt, leafCount]
          | node _ _ => cases h
        | cons b' bs' =>
          have h2 : 2 ≤ l.leafCount := two_le_leafCount_of_validLeafPath_ne_nil (by simp) h
          simp only [leaveAt, leafCount, ihl (by simp) h]
          omega
      · cases bs with
        | nil =>
          cases r with
          | leaf _ _ => simp [leaveAt, leafCount]
          | node _ _ => cases h
        | cons b' bs' =>
          have h2 : 2 ≤ r.leafCount := two_le_leafCount_of_validLeafPath_ne_nil (by simp) h
          simp only [leaveAt, leafCount, ihr (by simp) h]
          omega

/-- **Table 2 Derivation (`2N - 4`)**: removing a member from an `N`-leaf TGDH key tree leaves
exactly `2 * N - 4` non-root blinded keys (which the sponsor broadcasts after refreshing its own
leaf key). -/
theorem leaveAt_nonRootCount {t : TGDHTree α} {path : List Bool}
    (hne : path ≠ []) (h : t.ValidLeafPath path) :
    (t.leaveAt path hne h).nonRootCount = 2 * t.leafCount - 4 := by
  have h2 := two_le_leafCount_of_validLeafPath_ne_nil hne h
  rw [nonRootCount_eq, leaveAt_leafCount hne h]
  omega

/-- Performing TGDH Leave followed by a sponsor leaf refresh preserves the exact `2 * N - 4`
non-root blinded key count and preserves root-key agreement for every remaining member. -/
theorem leaveAt_refresh_agreement (p : ℕ) (g : ZMod p) {t : TGDHTree α} {leavePath : List Bool}
    (hne : leavePath ≠ []) (h : t.ValidLeafPath leavePath)
    (sponsorPath : List Bool) (newSponsorKey : ℕ) :
    let t' := (t.leaveAt leavePath hne h).refreshLeaf sponsorPath newSponsorKey
    t'.nonRootCount = 2 * t.leafCount - 4 ∧
    ∀ (mp : List Bool) (hm : t'.ValidLeafPath mp),
      t'.reconstructRootKey p g mp hm = t'.rootKey p g := by
  refine ⟨?_, fun mp hm ↦ reconstructRootKey_eq_rootKey p g hm⟩
  rw [nonRootCount_eq, refreshLeaf_leafCount, leaveAt_leafCount hne h]
  have h2 := two_le_leafCount_of_validLeafPath_ne_nil hne h
  omega

end TGDHTree

/-! ## Formalization Note Counterexample (`paper.md:240-245`) & Section III.F Traces -/

private theorem sec3F_bk1 : (5 : ZMod 32713) ^ 79342 = 16678 := by
  simpa using tgdh_zmod_pow_ofNat (p := 32713) (a := 5) (n := 79342) (r := 16678) (by decide) rfl

private theorem sec3F_bk2 : (5 : ZMod 32713) ^ 85271 = 27214 := by
  simpa using tgdh_zmod_pow_ofNat (p := 32713) (a := 5) (n := 85271) (r := 27214) (by decide) rfl

private theorem sec3F_K12 : (5 : ZMod 32713) ^ (79342 * 85271) = 12430 := by
  have hK_step : (16678 : ZMod 32713) ^ 85271 = 12430 := by
    simpa using tgdh_zmod_pow_ofNat (p := 32713) (a := 16678) (n := 85271) (r := 12430)
      (by decide) rfl
  rw [pow_mul, sec3F_bk1, hK_step]

private theorem sec3F_K12p : (5 : ZMod 32713) ^ (17258 * 79342) = 5527 := by
  have hK12p_step : (16678 : ZMod 32713) ^ 17258 = 5527 := by
    simpa using tgdh_zmod_pow_ofNat (p := 32713) (a := 16678) (n := 17258) (r := 5527)
      (by decide) rfl
  rw [mul_comm, pow_mul, sec3F_bk1, hK12p_step]

private theorem sec3F_BK12p : (5 : ZMod 32713) ^ 5527 = 10930 := by
  simpa using tgdh_zmod_pow_ofNat (p := 32713) (a := 5) (n := 5527) (r := 10930) (by decide) rfl

/-- **Formalization Note Counterexample (`paper.md:240-245`)**:
In the PDF-to-Markdown transcription of Section III.F (`paper.md:240-245`), the superscript
exponents in the TGDH recursion were dropped, printing the multiplicative products
`K_L * BK_R = K_R * BK_L = F(K_L * K_R) (mod p)` instead of the exponential form
`BK_R ^ K_L = BK_L ^ K_R = g ^ (K_L * K_R) (mod p)`. On the paper's own parameters
`p = 32713`, `g = 5`, `K_L = 79342`, `K_R = 85271`, the literal product expressions disagree
with one another and with `12430`, whereas the exponentiated TGDH recursion agrees identically on
`12430`. -/
theorem sec3F_literal_product_eq_counterexample :
    let p := paperPrime
    let g := paperGenerator
    let kL : ℕ := 79342
    let kR : ℕ := 85271
    let bkL : ZMod p := TGDHTree.blindKeyVal p g kL
    let bkR : ZMod p := TGDHTree.blindKeyVal p g kR
    ((kL : ZMod p) * bkR ≠ (kR : ZMod p) * bkL) ∧
    ((kL : ZMod p) * bkR ≠ TGDHTree.blindKeyVal p g (kL * kR)) ∧
    (bkR ^ kL = bkL ^ kR ∧ bkR ^ kL = TGDHTree.blindKeyVal p g (kL * kR) ∧
      bkR ^ kL = (12430 : ZMod p)) := by
  have hK1 : (27214 : ZMod 32713) ^ 79342 = 12430 := by
    rw [← sec3F_bk2, ← pow_mul, mul_comm]; exact sec3F_K12
  have hK2 : (16678 : ZMod 32713) ^ 85271 = 12430 := by
    rw [← sec3F_bk1, ← pow_mul]; exact sec3F_K12
  simp only [TGDHTree.blindKeyVal]
  rw [sec3F_bk1, sec3F_bk2, sec3F_K12, hK1, hK2]
  exact ⟨by decide, by decide, rfl, rfl, rfl⟩

/-- **Section III.F.1 (lines 249–259)**: Users `M_1` (`79342`) and `M_2` (`85271`) produce
blinded keys `16678` and `27214` and agree on outer group key `12430` modulo `32713`. -/
theorem sec3F1_M1_M2_join_example :
    let t12 : TGDHTree ℕ := .node (.leaf 1 79342) (.leaf 2 85271)
    TGDHTree.blindKey paperPrime paperGenerator (.leaf 1 79342 : TGDHTree ℕ) = 16678 ∧
    TGDHTree.blindKey paperPrime paperGenerator (.leaf 2 85271 : TGDHTree ℕ) = 27214 ∧
    t12.rootKey paperPrime paperGenerator = 12430 ∧
    t12.reconstructRootKey paperPrime paperGenerator [false] (by simp [t12]) = 12430 ∧
    t12.reconstructRootKey paperPrime paperGenerator [true] (by simp [t12]) = 12430 := by
  have hroot : (TGDHTree.node (.leaf 1 79342) (.leaf 2 85271)).rootKey
      paperPrime paperGenerator = 12430 := by
    simp only [TGDHTree.rootKey, TGDHTree.nodeKey, TGDHTree.blindKeyVal, ← pow_mul,
      mul_comm 85271 79342, sec3F_K12]
    decide
  refine ⟨?_, ?_, hroot, ?_, ?_⟩
  · simpa [TGDHTree.blindKey, TGDHTree.blindKeyVal, TGDHTree.nodeKey] using sec3F_bk1
  · simpa [TGDHTree.blindKey, TGDHTree.blindKeyVal, TGDHTree.nodeKey] using sec3F_bk2
  · rw [TGDHTree.reconstructRootKey_eq_rootKey]; exact hroot
  · rw [TGDHTree.reconstructRootKey_eq_rootKey]; exact hroot

/-- **Section III.F.2 (lines 261–275)**: When `M_3` (`69816`, blinded key `7866`) joins
`{M_1, M_2}`, sponsor `M_2` refreshes its private key from `85271` to `17258`, yielding left
subtree key `5527`, blinded key `10930`, and outer group key `23793` reconstructed identically
by all three members `M_1`, `M_2`, `M_3`. -/
theorem sec3F2_M3_join_example :
    let t12 : TGDHTree ℕ := .node (.leaf 1 79342) (.leaf 2 85271)
    let t123 := t12.joinAtRoot [true] 17258 3 69816
    TGDHTree.blindKey paperPrime paperGenerator (.leaf 3 69816 : TGDHTree ℕ) = 7866 ∧
    t123.rootKey paperPrime paperGenerator = 23793 ∧
    t123.reconstructRootKey paperPrime paperGenerator [false, false]
      (by simp [t123, t12, TGDHTree.joinAtRoot, TGDHTree.refreshLeaf]) = 23793 ∧
    t123.reconstructRootKey paperPrime paperGenerator [false, true]
      (by simp [t123, t12, TGDHTree.joinAtRoot, TGDHTree.refreshLeaf]) = 23793 ∧
    t123.reconstructRootKey paperPrime paperGenerator [true]
      (by simp [t123, t12, TGDHTree.joinAtRoot]) = 23793 := by
  have hbk3 : (5 : ZMod 32713) ^ 69816 = 7866 := by
    simpa using tgdh_zmod_pow_ofNat (p := 32713) (a := 5) (n := 69816) (r := 7866) (by decide) rfl
  have hK123_step : (7866 : ZMod 32713) ^ 5527 = 23793 := by
    simpa using tgdh_zmod_pow_ofNat (p := 32713) (a := 7866) (n := 5527) (r := 23793)
      (by decide) rfl
  have hK123 : (5 : ZMod 32713) ^ (69816 * 5527) = 23793 := by
    rw [pow_mul, hbk3, hK123_step]
  have hroot : ((TGDHTree.node (.leaf 1 79342) (.leaf 2 85271)).joinAtRoot [true] 17258 3
      69816).rootKey paperPrime paperGenerator = 23793 := by
    simp only [TGDHTree.joinAtRoot, TGDHTree.refreshLeaf, TGDHTree.rootKey, TGDHTree.nodeKey,
      TGDHTree.blindKeyVal, ← pow_mul, sec3F_K12p]
    have hval : (5527 : ZMod 32713).val = 5527 := by decide
    rw [hval, hK123]
    decide
  refine ⟨?_, hroot, ?_, ?_, ?_⟩
  · simpa [TGDHTree.blindKey, TGDHTree.blindKeyVal, TGDHTree.nodeKey] using hbk3
  · rw [TGDHTree.reconstructRootKey_eq_rootKey]; exact hroot
  · rw [TGDHTree.reconstructRootKey_eq_rootKey]; exact hroot
  · rw [TGDHTree.reconstructRootKey_eq_rootKey]; exact hroot

/-- **Section III.F.3.a (lines 280–288)**: When gateway `M_3` leaves the 4-member outer tree
`{{M_1, M_2}, {M_3, M_4}}`, sponsor `M_4` refreshes its private key from `18155` to `55181`,
producing the new outer group key `13151` reconstructed identically by `M_1`, `M_2`, and `M_4`. -/
theorem sec3F3a_M3_leave_example (k3 : ℕ) :
    let t1234 : TGDHTree ℕ :=
      .node (.node (.leaf 1 79342) (.leaf 2 17258)) (.node (.leaf 3 k3) (.leaf 4 18155))
    let tAfter :=
      (t1234.leaveAt [true, false] (by simp) (by simp [t1234])).refreshLeaf [true] 55181
    tAfter.rootKey paperPrime paperGenerator = 13151 ∧
    tAfter.reconstructRootKey paperPrime paperGenerator [false, false]
      (by simp [tAfter, t1234, TGDHTree.leaveAt, TGDHTree.refreshLeaf]) = 13151 ∧
    tAfter.reconstructRootKey paperPrime paperGenerator [false, true]
      (by simp [tAfter, t1234, TGDHTree.leaveAt, TGDHTree.refreshLeaf]) = 13151 ∧
    tAfter.reconstructRootKey paperPrime paperGenerator [true]
      (by simp [tAfter, t1234, TGDHTree.leaveAt, TGDHTree.refreshLeaf]) = 13151 := by
  have hK13151_step : (10930 : ZMod 32713) ^ 55181 = 13151 := by
    simpa using tgdh_zmod_pow_ofNat (p := 32713) (a := 10930) (n := 55181) (r := 13151)
      (by decide) rfl
  have hK13151 : (5 : ZMod 32713) ^ (55181 * 5527) = 13151 := by
    rw [mul_comm, pow_mul, sec3F_BK12p, hK13151_step]
  have hroot : (((TGDHTree.node (.node (.leaf 1 79342) (.leaf 2 17258))
      (.node (.leaf 3 k3) (.leaf 4 18155))).leaveAt [true, false] (by simp)
      (by simp)).refreshLeaf [true] 55181).rootKey paperPrime paperGenerator = 13151 := by
    simp only [TGDHTree.leaveAt, TGDHTree.refreshLeaf, TGDHTree.rootKey, TGDHTree.nodeKey,
      TGDHTree.blindKeyVal, ← pow_mul, sec3F_K12p]
    have hval : (5527 : ZMod 32713).val = 5527 := by decide
    rw [hval, hK13151]
    decide
  refine ⟨hroot, ?_, ?_, ?_⟩
  · rw [TGDHTree.reconstructRootKey_eq_rootKey]; exact hroot
  · rw [TGDHTree.reconstructRootKey_eq_rootKey]; exact hroot
  · rw [TGDHTree.reconstructRootKey_eq_rootKey]; exact hroot

/-- **Section III.F.3.b (lines 290–298)**: When the Outer Group Controller leaves, its sibling
becomes the new Outer Group Controller and refreshes its private key from `61896` to `98989`,
yielding the new outer group key `23257` reconstructed identically by all remaining members. -/
theorem sec3F3b_controller_leave_example (kCtrl : ℕ) :
    let tBefore : TGDHTree ℕ :=
      .node (.node (.leaf 1 79342) (.leaf 2 17258)) (.node (.leaf 3 61896) (.leaf 4 kCtrl))
    let tAfter :=
      (tBefore.leaveAt [true, true] (by simp) (by simp [tBefore])).refreshLeaf [true] 98989
    tAfter.rootKey paperPrime paperGenerator = 23257 ∧
    tAfter.reconstructRootKey paperPrime paperGenerator [false, false]
      (by simp [tAfter, tBefore, TGDHTree.leaveAt, TGDHTree.refreshLeaf]) = 23257 ∧
    tAfter.reconstructRootKey paperPrime paperGenerator [false, true]
      (by simp [tAfter, tBefore, TGDHTree.leaveAt, TGDHTree.refreshLeaf]) = 23257 ∧
    tAfter.reconstructRootKey paperPrime paperGenerator [true]
      (by simp [tAfter, tBefore, TGDHTree.leaveAt, TGDHTree.refreshLeaf]) = 23257 := by
  have hK23257_step : (10930 : ZMod 32713) ^ 98989 = 23257 := by
    simpa using tgdh_zmod_pow_ofNat (p := 32713) (a := 10930) (n := 98989) (r := 23257)
      (by decide) rfl
  have hK23257 : (5 : ZMod 32713) ^ (98989 * 5527) = 23257 := by
    rw [mul_comm, pow_mul, sec3F_BK12p, hK23257_step]
  have hroot : (((TGDHTree.node (.node (.leaf 1 79342) (.leaf 2 17258))
      (.node (.leaf 3 61896) (.leaf 4 kCtrl))).leaveAt [true, true] (by simp)
      (by simp)).refreshLeaf [true] 98989).rootKey paperPrime paperGenerator = 23257 := by
    simp only [TGDHTree.leaveAt, TGDHTree.refreshLeaf, TGDHTree.rootKey, TGDHTree.nodeKey,
      TGDHTree.blindKeyVal, ← pow_mul, sec3F_K12p]
    have hval : (5527 : ZMod 32713).val = 5527 := by decide
    rw [hval, hK23257]
    decide
  refine ⟨hroot, ?_, ?_, ?_⟩
  · rw [TGDHTree.reconstructRootKey_eq_rootKey]; exact hroot
  · rw [TGDHTree.reconstructRootKey_eq_rootKey]; exact hroot
  · rw [TGDHTree.reconstructRootKey_eq_rootKey]; exact hroot

end Papers.arxiv_1007_0087
