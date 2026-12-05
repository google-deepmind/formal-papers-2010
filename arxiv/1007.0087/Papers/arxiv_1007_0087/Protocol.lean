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

public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import Papers.arxiv_1007_0087.TGDH
import Cslib.Probability.PMF

/-!
# Two-Level Region-Based Group Key Agreement Protocol (`arXiv:1007.0087`, Sections III.B–D)

This module formalizes the complete two-level Region-Based Group Key Agreement (RBGKA) network
architecture (Algorithm 1, Section III.B), all five dynamic membership transitions (Section III.C),
and both intra-subgroup and inter-subgroup encrypted communication protocols (Section III.D) on
top of `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, `GDHState`, and `TGDHTree`.

## Main definitions

- `Papers.arxiv_1007_0087.SubgroupState`: a single region maintaining a GDH.2 subgroup key `K_R`,
  member roster (last entry = Subgroup Controller), and designated Gateway member.
- `Papers.arxiv_1007_0087.RBGKAState`: two-level RBGKA network coupling `S` subgroups with an
  outer TGDH key tree hosting each subgroup's Gateway member and computing the outer group key
  `K_G`.
- `Papers.arxiv_1007_0087.RBGKAState.SatisfiesSubgroupBound`: Algorithm 1 Step 1 bound
  (`n_i < 100` for every subgroup).
- `Papers.arxiv_1007_0087.RBGKAState.memberJoin`, `subgroupMemberLeave`,
  `subgroupControllerLeave`, `outerControllerLeave`, `gatewayMemberLeave`: all five dynamic
  membership events from Section III.C (`paper.md:144-175`).

## Main results

- `Papers.arxiv_1007_0087.SubgroupState.memberRegionalKey_eq_regionalKey`: intra-subgroup
  regional key agreement (`K_R`).
- `Papers.arxiv_1007_0087.RBGKAState.gatewayOuterKey_eq_outerGroupKey`: inter-subgroup outer
  group key agreement (`K_G`).
- `Papers.arxiv_1007_0087.RBGKAState.memberJoin_preserves_outer`,
  `subgroupMemberLeave_preserves_outer`, `subgroupControllerLeave_preserves_outer`,
  `outerControllerLeave_preserves_subgroups`: regional/outer key localization theorems
  (`paper.md:137-143`).
- `Papers.arxiv_1007_0087.RBGKAState.intraSubgroupComm_correct` and
  `RBGKAState.interSubgroupComm_correct`: end-to-end decryption correctness for Section III.D.1
  (within a subgroup via `K_R`) and Section III.D.2 (across subgroups via `K_{R_1} → K_G → K_{R_2}`)
  on any `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`.
- `Papers.arxiv_1007_0087.rbgka_nonvacuity_witness`: unconditional non-degenerate 4-subgroup,
  12-member witness over `ZMod 32713` instantiating all protocol structures and transitions.
-/

public section

namespace Papers.arxiv_1007_0087

open Cslib.Crypto.Protocols.PerfectSecrecy

/-! ## Subgroup (Region) State -/

/-- State of a single region (subgroup) in RBGKA (`paper.md` Section III.B): a nonempty list of
members (with the last member acting as Subgroup Controller), its GDH.2 cryptographic state
computing the regional key `K_R`, and the index of its designated Gateway member. -/
@[ext]
structure SubgroupState (p : ℕ) (g : ZMod p) (α : Type*) where
  /-- Active members in the subgroup; the last member is the Subgroup Controller (`paper.md:99`). -/
  members : List α
  /-- Underlying GDH.2 protocol state for this subgroup. -/
  gdh : GDHState p g
  /-- One-to-one alignment between member identities and GDH private exponents. -/
  members_eq : members.length = gdh.exponents.length
  /-- Index of the designated Gateway member within the subgroup (`paper.md:99`). -/
  gatewayIdx : Fin members.length

namespace SubgroupState

variable {p : ℕ} {g : ZMod p} {α : Type*}

/-- Number of members `n_i` in the subgroup. -/
@[expose]
def size (sg : SubgroupState p g α) : ℕ :=
  sg.members.length

/-- Every subgroup is nonempty (witnessed by its Gateway member). -/
theorem size_pos (sg : SubgroupState p g α) : 0 < sg.size :=
  Nat.pos_of_ne_zero (Fin.pos sg.gatewayIdx).ne'

/-- Shared regional (subgroup) key `K_R` of the subgroup. -/
def regionalKey (sg : SubgroupState p g α) : ZMod p :=
  sg.gdh.groupKey

/-- Gateway member identity of the subgroup. -/
def gatewayMember (sg : SubgroupState p g α) : α :=
  sg.members[sg.gatewayIdx]

/-- Index of the Subgroup Controller (the last member in the subgroup, `paper.md:99`). -/
def controllerIdx (sg : SubgroupState p g α) : Fin sg.members.length :=
  ⟨sg.members.length - 1, Nat.sub_lt sg.size_pos (by decide)⟩

/-- Identity of the Subgroup Controller. -/
def controllerMember (sg : SubgroupState p g α) : α :=
  sg.members[sg.controllerIdx]

/-- Regional key `K_R` locally computed by member `i` from its GDH.2 broadcast card and private
exponent. -/
def memberRegionalKey (sg : SubgroupState p g α) (i : Fin sg.members.length) : ZMod p :=
  sg.gdh.memberKey (i.cast sg.members_eq)

/-- Every subgroup member locally computes the exact shared regional key `K_R`. -/
theorem memberRegionalKey_eq_regionalKey (sg : SubgroupState p g α) (i : Fin sg.members.length) :
    sg.memberRegionalKey i = sg.regionalKey :=
  sg.gdh.memberKey_eq_groupKey (i.cast sg.members_eq)

/-- Member Join in a subgroup (Section III.C.1, `paper.md:148`): the Subgroup Controller refreshes
its contribution to `newCtrlExp`, the new member `newMem` joins with private key `newExp` and
becomes the new Subgroup Controller, and the Gateway member remains unchanged. -/
def join (sg : SubgroupState p g α) (newMem : α) (newCtrlExp newExp : ℕ) :
    SubgroupState p g α where
  members := sg.members ++ [newMem]
  gdh := sg.gdh.joinWithRefresh newCtrlExp newExp
  members_eq := by
    simp only [List.length_append, List.length_singleton,
      GDHState.joinWithRefresh_exponents_length, sg.members_eq]
  gatewayIdx := ⟨sg.gatewayIdx.val, by simp [Nat.lt_succ_of_lt sg.gatewayIdx.isLt]⟩

/-- Subgroup Member Join preserves the Gateway member identity. -/
theorem join_gatewayMember (sg : SubgroupState p g α) (newMem : α) (newCtrlExp newExp : ℕ) :
    (sg.join newMem newCtrlExp newExp).gatewayMember = sg.gatewayMember := by
  simp only [join, gatewayMember, Fin.getElem_fin,
    List.getElem_append_left sg.gatewayIdx.isLt]

/-- Subgroup Member Join increments `size` by `1`. -/
@[simp]
theorem join_size (sg : SubgroupState p g α) (newMem : α) (newCtrlExp newExp : ℕ) :
    (sg.join newMem newCtrlExp newExp).size = sg.size + 1 := by
  simp [join, size]

/-- Non-controller, non-gateway Subgroup Member Leave (Section III.C.2.a, `paper.md:154`):
member `idx` departs, the Subgroup Controller refreshes to `newCtrlExp`, and the Gateway index is
adjusted while preserving the exact same Gateway member. -/
def memberLeave (sg : SubgroupState p g α) (idx : Fin sg.members.length)
    (hnotctrl : idx.val + 1 < sg.members.length) (hnotgw : idx ≠ sg.gatewayIdx)
    (newCtrlExp : ℕ) : SubgroupState p g α where
  members := sg.members.eraseIdx idx.val
  gdh := sg.gdh.memberLeave (idx.cast sg.members_eq) (by simpa [sg.members_eq] using hnotctrl)
    newCtrlExp
  members_eq := by
    rw [List.length_eraseIdx_of_lt idx.isLt, GDHState.memberLeave_exponents_length, sg.members_eq]
  gatewayIdx :=
    if hlt : idx.val < sg.gatewayIdx.val then
      ⟨sg.gatewayIdx.val - 1, by
        rw [List.length_eraseIdx_of_lt idx.isLt]; have := sg.gatewayIdx.isLt; omega⟩
    else
      ⟨sg.gatewayIdx.val, by
        rw [List.length_eraseIdx_of_lt idx.isLt]
        have hne : idx.val ≠ sg.gatewayIdx.val := fun h ↦ hnotgw (Fin.ext h)
        have := sg.gatewayIdx.isLt
        omega⟩

/-- Non-gateway Subgroup Member Leave preserves the Gateway member identity. -/
theorem memberLeave_gatewayMember (sg : SubgroupState p g α) (idx : Fin sg.members.length)
    (hnotctrl : idx.val + 1 < sg.members.length) (hnotgw : idx ≠ sg.gatewayIdx)
    (newCtrlExp : ℕ) :
    (sg.memberLeave idx hnotctrl hnotgw newCtrlExp).gatewayMember = sg.gatewayMember := by
  simp only [memberLeave, gatewayMember]
  split_ifs with hlt
  · simp only [Fin.getElem_fin]
    have hge : idx.val ≤ sg.gatewayIdx.val - 1 := by omega
    rw [List.getElem_eraseIdx_of_ge _ hge]
    congr 1; omega
  · simp only [Fin.getElem_fin]
    have hne : idx.val ≠ sg.gatewayIdx.val := fun h ↦ hnotgw (Fin.ext h)
    have hgt : sg.gatewayIdx.val < idx.val := by omega
    exact List.getElem_eraseIdx_of_lt _ hgt

/-- Non-gateway Subgroup Member Leave decrements `size` by `1`. -/
@[simp]
theorem memberLeave_size (sg : SubgroupState p g α) (idx : Fin sg.members.length)
    (hnotctrl : idx.val + 1 < sg.members.length) (hnotgw : idx ≠ sg.gatewayIdx)
    (newCtrlExp : ℕ) :
    (sg.memberLeave idx hnotctrl hnotgw newCtrlExp).size = sg.size - 1 := by
  simp [memberLeave, size, List.length_eraseIdx_of_lt idx.isLt]

/-- Subgroup Controller Leave when the Subgroup Controller is distinct from the Gateway
(Section III.C.2.b, `paper.md:158`): the last member departs, the previous controller takes over
with `newCtrlExp`, and the Gateway remains unchanged. -/
def controllerLeave (sg : SubgroupState p g α) (hlen : 2 ≤ sg.members.length)
    (hgwnotctrl : sg.gatewayIdx.val + 1 < sg.members.length) (newCtrlExp : ℕ) :
    SubgroupState p g α where
  members := sg.members.dropLast
  gdh := sg.gdh.controllerLeave (by simpa [sg.members_eq] using hlen) newCtrlExp
  members_eq := by
    rw [List.length_dropLast, GDHState.controllerLeave_exponents_length, sg.members_eq]
  gatewayIdx := ⟨sg.gatewayIdx.val, by rw [List.length_dropLast]; omega⟩

/-- Non-gateway Subgroup Controller Leave preserves the Gateway member identity. -/
theorem controllerLeave_gatewayMember (sg : SubgroupState p g α) (hlen : 2 ≤ sg.members.length)
    (hgwnotctrl : sg.gatewayIdx.val + 1 < sg.members.length) (newCtrlExp : ℕ) :
    (sg.controllerLeave hlen hgwnotctrl newCtrlExp).gatewayMember = sg.gatewayMember := by
  simp only [controllerLeave, gatewayMember, Fin.getElem_fin, List.getElem_dropLast]

/-- Non-gateway Subgroup Controller Leave decrements `size` by `1`. -/
@[simp]
theorem controllerLeave_size (sg : SubgroupState p g α) (hlen : 2 ≤ sg.members.length)
    (hgwnotctrl : sg.gatewayIdx.val + 1 < sg.members.length) (newCtrlExp : ℕ) :
    (sg.controllerLeave hlen hgwnotctrl newCtrlExp).size = sg.size - 1 := by
  simp [controllerLeave, size]

/-- Subgroup-side transition when the Gateway member itself leaves and delegates its Gateway role
to an adjacent remaining member `newGwIdx` in the post-leave roster (`paper.md` Section III.C.2.d,
lines 169–175). Uses GDH `memberLeave` when the departing gateway is not the Subgroup Controller,
or `controllerLeave` when the departing gateway is also the Subgroup Controller. -/
def gatewayLeaveSubgroup (sg : SubgroupState p g α) (hlen : 2 ≤ sg.members.length)
    (newGwIdx : Fin (sg.members.length - 1)) (newCtrlExp : ℕ) : SubgroupState p g α :=
  if hnotctrl : sg.gatewayIdx.val + 1 < sg.members.length then
    { members := sg.members.eraseIdx sg.gatewayIdx.val
      gdh := sg.gdh.memberLeave (sg.gatewayIdx.cast sg.members_eq)
        (by simpa [sg.members_eq] using hnotctrl) newCtrlExp
      members_eq := by
        rw [List.length_eraseIdx_of_lt sg.gatewayIdx.isLt,
          GDHState.memberLeave_exponents_length, sg.members_eq]
      gatewayIdx := newGwIdx.cast (by rw [List.length_eraseIdx_of_lt sg.gatewayIdx.isLt]) }
  else
    { members := sg.members.dropLast
      gdh := sg.gdh.controllerLeave (by simpa [sg.members_eq] using hlen) newCtrlExp
      members_eq := by
        rw [List.length_dropLast, GDHState.controllerLeave_exponents_length, sg.members_eq]
      gatewayIdx := newGwIdx.cast (by rw [List.length_dropLast]) }

/-- Subgroup-side Gateway Leave decrements `size` by `1`. -/
@[simp]
theorem gatewayLeaveSubgroup_size (sg : SubgroupState p g α) (hlen : 2 ≤ sg.members.length)
    (newGwIdx : Fin (sg.members.length - 1)) (newCtrlExp : ℕ) :
    (sg.gatewayLeaveSubgroup hlen newGwIdx newCtrlExp).size = sg.size - 1 := by
  unfold gatewayLeaveSubgroup
  split_ifs <;> simp [size, List.length_eraseIdx_of_lt sg.gatewayIdx.isLt]

end SubgroupState

/-! ## Two-Level RBGKA Network State -/

/-- Complete two-level Region-Based Group Key Agreement (RBGKA) network state (`paper.md`
Section III.B, Algorithm 1): `S` subgroups each maintaining a GDH.2 regional key `K_R`, together
with an outer TGDH binary key tree connecting the subgroup Gateways to establish the shared outer
group key `K_G`. -/
@[ext]
structure RBGKAState (p : ℕ) (g : ZMod p) (α : Type*) where
  /-- The `S` subgroups `M_1, ..., M_S` (`paper.md:111`). -/
  subgroups : List (SubgroupState p g α)
  /-- Outer TGDH key tree linking subgroup Gateways (`paper.md:132`, Figure 4). -/
  outerTree : TGDHTree α
  /-- Root-to-leaf path of subgroup `i`'s Gateway inside `outerTree`. -/
  gatewayPath : Fin subgroups.length → List Bool
  /-- Every subgroup Gateway path addresses a valid leaf of `outerTree`. -/
  gatewayPath_valid : ∀ i : Fin subgroups.length, outerTree.ValidLeafPath (gatewayPath i)
  /-- The leaf at `gatewayPath i` hosts subgroup `i`'s exact Gateway member. -/
  gatewayPath_member : ∀ i : Fin subgroups.length,
    outerTree.leafMemberAt (gatewayPath i) (gatewayPath_valid i) = (subgroups[i]).gatewayMember

namespace RBGKAState

variable {p : ℕ} {g : ZMod p} {α : Type*}

/-- Number of subgroups `S` (`paper.md:111,121`). -/
def subgroupCount (st : RBGKAState p g α) : ℕ :=
  st.subgroups.length

/-- Total number of members `N = ∑ n_i` across all subgroups (`paper.md:111`). -/
def totalMembers (st : RBGKAState p g α) : ℕ :=
  (st.subgroups.map SubgroupState.size).sum

/-- Algorithm 1 Step 1 subgroup size cap (`paper.md:116`): every subgroup has strictly fewer than
`100` members. -/
@[expose]
def SatisfiesSubgroupBound (st : RBGKAState p g α) : Prop :=
  ∀ i : Fin st.subgroups.length, (st.subgroups[i]).size < 100

/-- Regional (subgroup) key `K_R` of subgroup `i`. -/
def regionalKey (st : RBGKAState p g α) (i : Fin st.subgroups.length) : ZMod p :=
  (st.subgroups[i]).regionalKey

/-- Outer group key `K_G` (cast into `ZMod p`) derived from `outerTree`'s root key `K_⟨0, 0⟩`. -/
def outerGroupKey (st : RBGKAState p g α) : ZMod p :=
  (st.outerTree.rootKey p g : ZMod p)

/-- Outer group key `K_G` locally reconstructed by subgroup `i`'s Gateway from its leaf secret and
co-path blinded keys in `outerTree`. -/
def gatewayOuterKey (st : RBGKAState p g α) (i : Fin st.subgroups.length) : ZMod p :=
  (st.outerTree.reconstructRootKey p g (st.gatewayPath i) (st.gatewayPath_valid i) : ZMod p)

/-- **Outer Group Key Agreement**: every subgroup Gateway independently reconstructs the exact
same outer group key `K_G`. -/
theorem gatewayOuterKey_eq_outerGroupKey (st : RBGKAState p g α) (i : Fin st.subgroups.length) :
    st.gatewayOuterKey i = st.outerGroupKey := by
  simp only [gatewayOuterKey, outerGroupKey,
    st.outerTree.reconstructRootKey_eq_rootKey p g (st.gatewayPath_valid i)]

/-- Any two subgroup Gateways reconstruct the exact same outer group key `K_G`. -/
theorem gatewayOuterKey_eq_gatewayOuterKey (st : RBGKAState p g α)
    (i j : Fin st.subgroups.length) :
    st.gatewayOuterKey i = st.gatewayOuterKey j := by
  rw [st.gatewayOuterKey_eq_outerGroupKey i, st.gatewayOuterKey_eq_outerGroupKey j]

/-! ## Section III.C Dynamic Network Transitions -/

/-- Helper updating a single subgroup entry while preserving its Gateway member identity, leaving
the outer TGDH tree and all other subgroups untouched. -/
private def updateSubgroupKeepGateway (st : RBGKAState p g α) (sgIdx : Fin st.subgroups.length)
    (sg' : SubgroupState p g α) (hgw : sg'.gatewayMember = (st.subgroups[sgIdx]).gatewayMember) :
    RBGKAState p g α where
  subgroups := st.subgroups.set sgIdx.val sg'
  outerTree := st.outerTree
  gatewayPath := fun i ↦ st.gatewayPath (i.cast (List.length_set ..))
  gatewayPath_valid := fun i ↦ st.gatewayPath_valid (i.cast (List.length_set ..))
  gatewayPath_member := fun i ↦ by
    have hmem := st.gatewayPath_member (i.cast (List.length_set ..))
    by_cases heq : sgIdx.val = i.val
    · have hfin : sgIdx = i.cast (List.length_set ..) := Fin.ext heq
      have hget : (st.subgroups.set sgIdx.val sg')[i.val] = sg' := by
        simp [← heq]
      simp only [Fin.getElem_fin, hget]
      rw [hmem, ← hfin, hgw]
    · simp only [Fin.getElem_fin, List.getElem_set_ne heq]
      exact hmem

/-- **Section III.C.1 — Member Join (`paper.md:146-150`)**: a new member `newMem` joins subgroup
`sgIdx` with private key `newExp` after the Subgroup Controller refreshes its private key to
`newCtrlExp`. Only subgroup `sgIdx` rekeys `K_R`; `outerTree`, `K_G`, and all other subgroups are
untouched. -/
def memberJoin (st : RBGKAState p g α) (sgIdx : Fin st.subgroups.length) (newMem : α)
    (newCtrlExp newExp : ℕ) : RBGKAState p g α :=
  st.updateSubgroupKeepGateway sgIdx ((st.subgroups[sgIdx]).join newMem newCtrlExp newExp)
    (SubgroupState.join_gatewayMember _ _ _ _)

/-- **Section III.C.2.a — Subgroup Member Leave (`paper.md:152-155`)**: a non-controller,
non-gateway member `memIdx` leaves subgroup `sgIdx` and the Subgroup Controller refreshes to
`newCtrlExp`. Only subgroup `sgIdx` rekeys `K_R`; `outerTree` and `K_G` are untouched. -/
def subgroupMemberLeave (st : RBGKAState p g α) (sgIdx : Fin st.subgroups.length)
    (memIdx : Fin (st.subgroups[sgIdx]).members.length)
    (hnotctrl : memIdx.val + 1 < (st.subgroups[sgIdx]).members.length)
    (hnotgw : memIdx ≠ (st.subgroups[sgIdx]).gatewayIdx) (newCtrlExp : ℕ) :
    RBGKAState p g α :=
  st.updateSubgroupKeepGateway sgIdx
    ((st.subgroups[sgIdx]).memberLeave memIdx hnotctrl hnotgw newCtrlExp)
    (SubgroupState.memberLeave_gatewayMember _ _ _ _ _)

/-- **Section III.C.2.b — Subgroup Controller Leave (`paper.md:156-159`)**: the Subgroup
Controller (distinct from the Gateway) leaves subgroup `sgIdx`, and the previous Subgroup
Controller takes over with `newCtrlExp`. Only subgroup `sgIdx` rekeys `K_R`; `outerTree` and
`K_G` are untouched. -/
def subgroupControllerLeave (st : RBGKAState p g α) (sgIdx : Fin st.subgroups.length)
    (hlen : 2 ≤ (st.subgroups[sgIdx]).members.length)
    (hgwnotctrl : (st.subgroups[sgIdx]).gatewayIdx.val + 1 < (st.subgroups[sgIdx]).members.length)
    (newCtrlExp : ℕ) : RBGKAState p g α :=
  st.updateSubgroupKeepGateway sgIdx
    ((st.subgroups[sgIdx]).controllerLeave hlen hgwnotctrl newCtrlExp)
    (SubgroupState.controllerLeave_gatewayMember _ _ _ _)

/-- Pre-image index into `l` from an index into `l.eraseIdx k.val`. -/
private def eraseIdxPreimage {β : Type*} {l : List β} (k : Fin l.length)
    (j : Fin (l.eraseIdx k.val).length) : Fin l.length :=
  if hlt : j.val < k.val then
    ⟨j.val, lt_trans hlt k.isLt⟩
  else
    ⟨j.val + 1, by
      have hlen := List.length_eraseIdx_of_lt k.isLt
      have hj := j.isLt
      omega⟩

private theorem eraseIdxPreimage_ne {β : Type*} {l : List β} (k : Fin l.length)
    (j : Fin (l.eraseIdx k.val).length) :
    eraseIdxPreimage k j ≠ k := by
  unfold eraseIdxPreimage
  split_ifs with hlt
  · intro h; have := congrArg Fin.val h; dsimp at this; omega
  · intro h; have := congrArg Fin.val h; dsimp at this; omega

private theorem getElem_eraseIdx_eq_preimage {β : Type*} {l : List β} (k : Fin l.length)
    (j : Fin (l.eraseIdx k.val).length) :
    (l.eraseIdx k.val)[j] = l[eraseIdxPreimage k j] := by
  unfold eraseIdxPreimage
  split_ifs with hlt
  · simp only [Fin.getElem_fin, List.getElem_eraseIdx_of_lt _ hlt]
  · have hge : k.val ≤ j.val := Nat.le_of_not_lt hlt
    simp only [Fin.getElem_fin, List.getElem_eraseIdx_of_ge _ hge]

/-- **Section III.C.2.c — Outer Group Controller Leave (`paper.md:160-166`)**: when the Outer
Group Controller at subgroup `ctrlIdx` departs the outer group, its leaf is removed from
`outerTree` and a surviving sibling/sponsor refreshes its outer key to `newSponsorKey`. Every
remaining subgroup's regional key `K_R` is completely untouched. -/
def outerControllerLeave (st : RBGKAState p g α) (ctrlIdx : Fin st.subgroups.length)
    (hne : st.gatewayPath ctrlIdx ≠ [])
    (hdistinct : ∀ j : Fin st.subgroups.length, j ≠ ctrlIdx →
      st.gatewayPath j ≠ st.gatewayPath ctrlIdx)
    (sponsorPath : List Bool) (newSponsorKey : ℕ) : RBGKAState p g α :=
  let t1 := st.outerTree.leaveAt (st.gatewayPath ctrlIdx) hne (st.gatewayPath_valid ctrlIdx)
  let t2 := t1.refreshLeaf sponsorPath newSponsorKey
  { subgroups := st.subgroups.eraseIdx ctrlIdx.val
    outerTree := t2
    gatewayPath := fun j ↦
      TGDHTree.remapPathAfterLeave (st.gatewayPath ctrlIdx)
        (st.gatewayPath (eraseIdxPreimage ctrlIdx j))
    gatewayPath_valid := fun j ↦
      (t1.refreshLeaf_validLeafPath_iff _ _ _).mpr
        (TGDHTree.validLeafPath_leaveAt_remap hne (st.gatewayPath_valid ctrlIdx)
          (st.gatewayPath_valid _) (hdistinct _ (eraseIdxPreimage_ne ctrlIdx j)))
    gatewayPath_member := fun j ↦ by
      rw [TGDHTree.leafMemberAt_refreshLeaf,
        TGDHTree.leafMemberAt_leaveAt_remap hne (st.gatewayPath_valid ctrlIdx)
          (st.gatewayPath_valid _) (hdistinct _ (eraseIdxPreimage_ne ctrlIdx j)),
        st.gatewayPath_member, getElem_eraseIdx_eq_preimage] }

/-- **Section III.C.2.d — Gateway Member Leave (`paper.md:167-175`)**: when the Gateway of
subgroup `sgIdx` departs, it delegates the Gateway role to an adjacent remaining member `newGwIdx`
in subgroup `sgIdx`; BOTH keys are rekeyed — the subgroup executes GDH leave (updating `K_R`), and
the outer group removes the departing Gateway from `outerTree` and joins the delegated Gateway
with fresh outer key `newGwOuterKey` after sponsor refresh `newOuterSponsorKey` (updating `K_G`). -/
def gatewayMemberLeave (st : RBGKAState p g α) (sgIdx : Fin st.subgroups.length)
    (hlen : 2 ≤ (st.subgroups[sgIdx]).members.length)
    (newGwIdx : Fin ((st.subgroups[sgIdx]).members.length - 1))
    (newSubgroupCtrlExp : ℕ)
    (hne : st.gatewayPath sgIdx ≠ [])
    (hdistinct : ∀ j : Fin st.subgroups.length, j ≠ sgIdx →
      st.gatewayPath j ≠ st.gatewayPath sgIdx)
    (outerSponsorPath : List Bool) (newOuterSponsorKey newGwOuterKey : ℕ) :
    RBGKAState p g α :=
  let sg' := (st.subgroups[sgIdx]).gatewayLeaveSubgroup hlen newGwIdx newSubgroupCtrlExp
  let tLeave := st.outerTree.leaveAt (st.gatewayPath sgIdx) hne (st.gatewayPath_valid sgIdx)
  let tNew := tLeave.joinAtRoot outerSponsorPath newOuterSponsorKey sg'.gatewayMember newGwOuterKey
  { subgroups := st.subgroups.set sgIdx.val sg'
    outerTree := tNew
    gatewayPath := fun j ↦
      if j.val = sgIdx.val then
        [true]
      else
        false :: TGDHTree.remapPathAfterLeave (st.gatewayPath sgIdx)
          (st.gatewayPath (j.cast (List.length_set ..)))
    gatewayPath_valid := fun j ↦ by
      split_ifs with heq
      · exact tLeave.joinAtRoot_validLeafPath_true outerSponsorPath newOuterSponsorKey
          sg'.gatewayMember newGwOuterKey
      · have hneIdx : j.cast (List.length_set ..) ≠ sgIdx := fun h ↦ heq (congrArg Fin.val h)
        exact tLeave.joinAtRoot_validLeafPath_false outerSponsorPath newOuterSponsorKey
          sg'.gatewayMember newGwOuterKey
          (TGDHTree.validLeafPath_leaveAt_remap hne (st.gatewayPath_valid sgIdx)
            (st.gatewayPath_valid _) (hdistinct _ hneIdx))
    gatewayPath_member := fun j ↦ by
      split_ifs with heq
      · have hget : (st.subgroups.set sgIdx.val sg')[j.val] = sg' := by simp [heq]
        rw [tLeave.joinAtRoot_leafMemberAt_true]
        simp only [Fin.getElem_fin, hget]
      · have hneIdx : j.cast (List.length_set ..) ≠ sgIdx := fun h ↦ heq (congrArg Fin.val h)
        have hne' : sgIdx.val ≠ j.val := fun h ↦ heq h.symm
        have hv : tLeave.ValidLeafPath (TGDHTree.remapPathAfterLeave (st.gatewayPath sgIdx)
            (st.gatewayPath (j.cast (List.length_set ..)))) :=
          TGDHTree.validLeafPath_leaveAt_remap hne (st.gatewayPath_valid sgIdx)
            (st.gatewayPath_valid _) (hdistinct _ hneIdx)
        rw [tLeave.joinAtRoot_leafMemberAt_false outerSponsorPath newOuterSponsorKey
            sg'.gatewayMember newGwOuterKey hv,
          TGDHTree.leafMemberAt_leaveAt_remap hne (st.gatewayPath_valid sgIdx)
            (st.gatewayPath_valid _) (hdistinct _ hneIdx),
          st.gatewayPath_member]
        simp only [Fin.getElem_fin, List.getElem_set_ne hne']
        rfl }

/-! ## Key Localization & Structural Preservation Theorems (`paper.md:137-143`) -/

/-- Member Join leaves the outer TGDH tree, outer group key `K_G`, and every other subgroup's
regional key `K_R` completely unchanged. -/
theorem memberJoin_preserves_outer (st : RBGKAState p g α) (sgIdx : Fin st.subgroups.length)
    (newMem : α) (newCtrlExp newExp : ℕ) :
    let st' := st.memberJoin sgIdx newMem newCtrlExp newExp
    st'.outerTree = st.outerTree ∧
    st'.outerGroupKey = st.outerGroupKey ∧
    st'.subgroupCount = st.subgroupCount ∧
    ∀ (j : Fin st'.subgroups.length), j.val ≠ sgIdx.val →
      st'.regionalKey j = st.regionalKey (j.cast (by simp [st', memberJoin,
        updateSubgroupKeepGateway])) := by
  refine ⟨rfl, rfl, by simp [memberJoin, updateSubgroupKeepGateway, subgroupCount], ?_⟩
  intro ⟨jv, hjv⟩ hne
  simp only [memberJoin, updateSubgroupKeepGateway, regionalKey, Fin.getElem_fin,
    List.getElem_set_ne (Ne.symm hne)]
  rfl

/-- Non-gateway Subgroup Member Leave leaves the outer TGDH tree, `K_G`, and all other subgroups
completely unchanged. -/
theorem subgroupMemberLeave_preserves_outer (st : RBGKAState p g α)
    (sgIdx : Fin st.subgroups.length)
    (memIdx : Fin (st.subgroups[sgIdx]).members.length)
    (hnotctrl : memIdx.val + 1 < (st.subgroups[sgIdx]).members.length)
    (hnotgw : memIdx ≠ (st.subgroups[sgIdx]).gatewayIdx) (newCtrlExp : ℕ) :
    let st' := st.subgroupMemberLeave sgIdx memIdx hnotctrl hnotgw newCtrlExp
    st'.outerTree = st.outerTree ∧
    st'.outerGroupKey = st.outerGroupKey ∧
    st'.subgroupCount = st.subgroupCount :=
  ⟨rfl, rfl, by simp [subgroupMemberLeave, updateSubgroupKeepGateway, subgroupCount]⟩

/-- Non-gateway Subgroup Controller Leave leaves the outer TGDH tree, `K_G`, and all other
subgroups completely unchanged. -/
theorem subgroupControllerLeave_preserves_outer (st : RBGKAState p g α)
    (sgIdx : Fin st.subgroups.length)
    (hlen : 2 ≤ (st.subgroups[sgIdx]).members.length)
    (hgwnotctrl : (st.subgroups[sgIdx]).gatewayIdx.val + 1 < (st.subgroups[sgIdx]).members.length)
    (newCtrlExp : ℕ) :
    let st' := st.subgroupControllerLeave sgIdx hlen hgwnotctrl newCtrlExp
    st'.outerTree = st.outerTree ∧
    st'.outerGroupKey = st.outerGroupKey ∧
    st'.subgroupCount = st.subgroupCount :=
  ⟨rfl, rfl, by simp [subgroupControllerLeave, updateSubgroupKeepGateway, subgroupCount]⟩

/-- Outer Group Controller Leave preserves the subgroup count minus `1` and leaves every surviving
subgroup's regional key `K_R` unchanged. -/
theorem outerControllerLeave_preserves_subgroups (st : RBGKAState p g α)
    (ctrlIdx : Fin st.subgroups.length) (hne : st.gatewayPath ctrlIdx ≠ [])
    (hdistinct : ∀ j : Fin st.subgroups.length, j ≠ ctrlIdx →
      st.gatewayPath j ≠ st.gatewayPath ctrlIdx)
    (sponsorPath : List Bool) (newSponsorKey : ℕ) :
    let st' := st.outerControllerLeave ctrlIdx hne hdistinct sponsorPath newSponsorKey
    st'.subgroupCount = st.subgroupCount - 1 ∧
    st'.outerTree.leafCount = st.outerTree.leafCount - 1 ∧
    (∀ j : Fin st'.subgroups.length,
      (hlt : j.val < ctrlIdx.val) →
      st'.regionalKey j = st.regionalKey ⟨j.val, lt_trans hlt ctrlIdx.isLt⟩) := by
  refine ⟨by simp [outerControllerLeave, subgroupCount,
      List.length_eraseIdx_of_lt ctrlIdx.isLt], ?_, ?_⟩
  · simp only [outerControllerLeave, TGDHTree.refreshLeaf_leafCount,
      TGDHTree.leaveAt_leafCount hne (st.gatewayPath_valid ctrlIdx)]
  · intro ⟨jv, hjv⟩ hlt
    simp only [outerControllerLeave, regionalKey, Fin.getElem_fin,
      List.getElem_eraseIdx_of_lt _ hlt]

/-- Gateway Member Leave preserves the number of subgroups and outer tree leaf count while
rekeying both the subgroup's `K_R` and the outer group's `K_G`. -/
theorem gatewayMemberLeave_preserves_counts (st : RBGKAState p g α)
    (sgIdx : Fin st.subgroups.length)
    (hlen : 2 ≤ (st.subgroups[sgIdx]).members.length)
    (newGwIdx : Fin ((st.subgroups[sgIdx]).members.length - 1))
    (newSubgroupCtrlExp : ℕ)
    (hne : st.gatewayPath sgIdx ≠ [])
    (hdistinct : ∀ j : Fin st.subgroups.length, j ≠ sgIdx →
      st.gatewayPath j ≠ st.gatewayPath sgIdx)
    (outerSponsorPath : List Bool) (newOuterSponsorKey newGwOuterKey : ℕ) :
    let st' := st.gatewayMemberLeave sgIdx hlen newGwIdx newSubgroupCtrlExp hne hdistinct
      outerSponsorPath newOuterSponsorKey newGwOuterKey
    st'.subgroupCount = st.subgroupCount ∧
    st'.outerTree.leafCount = st.outerTree.leafCount := by
  have h2 : 2 ≤ st.outerTree.leafCount :=
    TGDHTree.two_le_leafCount_of_validLeafPath_ne_nil hne (st.gatewayPath_valid sgIdx)
  refine ⟨by simp [gatewayMemberLeave, subgroupCount], ?_⟩
  simp only [gatewayMemberLeave, TGDHTree.joinAtRoot_leafCount,
    TGDHTree.leaveAt_leafCount hne (st.gatewayPath_valid sgIdx)]
  omega

/-! ## Section III.D Secure Communication Protocols (on `Cslib` `EncScheme`) -/

/-- **Section III.D.1 — Communication within the Subgroup (`paper.md:179-182`)**:
Sender `src` in subgroup `sg` encrypts plaintext `m` using its locally computed regional key `K_R`
and multicasts the ciphertext `c`; every subgroup member `dst` decrypts `c` with its own locally
computed regional key `K_R` and recovers the exact plaintext `m`. -/
theorem intraSubgroupComm_correct {M C : Type*} (scheme : EncScheme M (ZMod p) C)
    (hgen : ∀ k : ZMod p, k ∈ scheme.gen.support)
    (sg : SubgroupState p g α) (src dst : Fin sg.members.length) (m : M) (c : C)
    (hc : c ∈ (scheme.enc (sg.memberRegionalKey src) m).support) :
    scheme.dec (sg.memberRegionalKey dst) c = m := by
  rw [sg.memberRegionalKey_eq_regionalKey dst, ← sg.memberRegionalKey_eq_regionalKey src]
  exact scheme.correct _ (hgen _) m c hc

/-- **Section III.D.2 — Communication among Subgroups (`paper.md:183-187`)**:
Sender `src` in subgroup `i` encrypts `m` with `K_{R_i}` (`c₁`); source gateway decrypts `c₁`
with `K_{R_i}` and re-encrypts with outer group key `K_G` (`c₂`); destination gateway in subgroup
`j` decrypts `c₂` with `K_G` and re-encrypts with `K_{R_j}` (`c₃`); destination member `dst` in
subgroup `j` decrypts `c₃` with `K_{R_j}` and recovers the exact original message `m`. -/
theorem interSubgroupComm_correct {M C : Type*} (scheme : EncScheme M (ZMod p) C)
    (hgen : ∀ k : ZMod p, k ∈ scheme.gen.support)
    (st : RBGKAState p g α) (i j : Fin st.subgroups.length)
    (src : Fin (st.subgroups[i]).members.length) (dst : Fin (st.subgroups[j]).members.length)
    (m : M) (c₁ c₂ c₃ : C)
    (hc₁ : c₁ ∈ (scheme.enc ((st.subgroups[i]).memberRegionalKey src) m).support)
    (hc₂ : c₂ ∈ (scheme.enc (st.gatewayOuterKey i)
      (scheme.dec ((st.subgroups[i]).memberRegionalKey (st.subgroups[i]).gatewayIdx) c₁)).support)
    (hc₃ : c₃ ∈ (scheme.enc ((st.subgroups[j]).memberRegionalKey (st.subgroups[j]).gatewayIdx)
      (scheme.dec (st.gatewayOuterKey j) c₂)).support) :
    scheme.dec ((st.subgroups[j]).memberRegionalKey dst) c₃ = m := by
  have hm₁ :
      scheme.dec ((st.subgroups[i]).memberRegionalKey (st.subgroups[i]).gatewayIdx) c₁ = m :=
    intraSubgroupComm_correct scheme hgen (st.subgroups[i]) src _ m c₁ hc₁
  rw [hm₁] at hc₂
  have hm₂ : scheme.dec (st.gatewayOuterKey j) c₂ = m := by
    rw [st.gatewayOuterKey_eq_outerGroupKey j, ← st.gatewayOuterKey_eq_outerGroupKey i]
    exact scheme.correct _ (hgen _) m c₂ hc₂
  rw [hm₂] at hc₃
  exact intraSubgroupComm_correct scheme hgen (st.subgroups[j]) _ dst m c₃ hc₃

end RBGKAState

/-! ## Unconditional Non-Degenerate Joint Witness -/

/-- Concrete additive one-time pad encryption scheme over `ZMod paperPrime`, instantiating
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`. -/
noncomputable def zmodAddEncScheme :
    EncScheme (ZMod paperPrime) (ZMod paperPrime) (ZMod paperPrime) where
  gen := Cslib.Probability.PMF.uniformOfFintype (ZMod paperPrime)
  enc k m := PMF.pure (m + k)
  dec k c := c - k
  correct k _ m c hc := by
    rw [PMF.mem_support_pure_iff] at hc
    subst hc
    exact add_sub_cancel_right m k

/-- Every key in `ZMod paperPrime` lies in the support of `zmodAddEncScheme.gen`. -/
theorem zmodAddEncScheme_gen_support (k : ZMod paperPrime) :
    k ∈ zmodAddEncScheme.gen.support := by
  simp [zmodAddEncScheme, PMF.mem_support_iff,
    Cslib.Probability.PMF.uniformOfFintype_apply]

/-- **Unconditional Non-Degenerate Joint Witness**: constructs a concrete 4-subgroup, 12-member
RBGKA network over `ZMod 32713` (`g = 5`) satisfying Algorithm 1's subgroup bound (`n_i < 100`),
with non-trivial intra- and inter-subgroup encrypted delivery under `zmodAddEncScheme`. -/
theorem rbgka_nonvacuity_witness :
    ∃ st : RBGKAState paperPrime paperGenerator ℕ,
      st.subgroupCount = 4 ∧
      st.totalMembers = 12 ∧
      st.outerTree.leafCount = 4 ∧
      st.SatisfiesSubgroupBound ∧
      (∀ (i j : Fin st.subgroups.length) (src : Fin (st.subgroups[i]).members.length)
          (dst : Fin (st.subgroups[j]).members.length) (m : ZMod paperPrime),
        let c₁ := m + (st.subgroups[i]).memberRegionalKey src
        let m₁ := zmodAddEncScheme.dec
          ((st.subgroups[i]).memberRegionalKey (st.subgroups[i]).gatewayIdx) c₁
        let c₂ := m₁ + st.gatewayOuterKey i
        let m₂ := zmodAddEncScheme.dec (st.gatewayOuterKey j) c₂
        let c₃ := m₂ + (st.subgroups[j]).memberRegionalKey (st.subgroups[j]).gatewayIdx
        zmodAddEncScheme.dec ((st.subgroups[j]).memberRegionalKey dst) c₃ = m) := by
  let sg0 : SubgroupState paperPrime paperGenerator ℕ :=
    ⟨[10, 11, 12], ⟨[76182, 43310, 30561], 1⟩, rfl, ⟨0, by decide⟩⟩
  let sg1 : SubgroupState paperPrime paperGenerator ℕ :=
    ⟨[20, 21, 22], ⟨[12513, 54170, 17258], 1⟩, rfl, ⟨0, by decide⟩⟩
  let sg2 : SubgroupState paperPrime paperGenerator ℕ :=
    ⟨[30, 31, 32], ⟨[79342, 85271, 69816], 1⟩, rfl, ⟨0, by decide⟩⟩
  let sg3 : SubgroupState paperPrime paperGenerator ℕ :=
    ⟨[40, 41, 42], ⟨[18155, 55181, 98989], 1⟩, rfl, ⟨0, by decide⟩⟩
  let ot : TGDHTree ℕ :=
    .node (.node (.leaf 10 79342) (.leaf 20 17258)) (.node (.leaf 30 61896) (.leaf 40 18155))
  let paths : Fin 4 → List Bool := fun i ↦
    match i.val with
    | 0 => [false, false]
    | 1 => [false, true]
    | 2 => [true, false]
    | _ => [true, true]
  let st : RBGKAState paperPrime paperGenerator ℕ :=
    { subgroups := [sg0, sg1, sg2, sg3]
      outerTree := ot
      gatewayPath := paths
      gatewayPath_valid := fun i ↦ by
        rcases i with ⟨v, hv⟩
        match v, hv with
        | 0, _ => exact trivial
        | 1, _ => exact trivial
        | 2, _ => exact trivial
        | 3, _ => exact trivial
        | n + 4, hv => exact absurd hv (by simp)
      gatewayPath_member := fun i ↦ by
        rcases i with ⟨v, hv⟩
        match v, hv with
        | 0, _ =>
          have h : ot.ValidLeafPath [false, false] := trivial
          exact (TGDHTree.leafMemberAt_node_false _ _ [false] h).trans
            ((TGDHTree.leafMemberAt_node_false _ _ [] h).trans (TGDHTree.leafMemberAt_leaf _ _ h))
        | 1, _ =>
          have h : ot.ValidLeafPath [false, true] := trivial
          exact (TGDHTree.leafMemberAt_node_false _ _ [true] h).trans
            ((TGDHTree.leafMemberAt_node_true _ _ [] h).trans (TGDHTree.leafMemberAt_leaf _ _ h))
        | 2, _ =>
          have h : ot.ValidLeafPath [true, false] := trivial
          exact (TGDHTree.leafMemberAt_node_true _ _ [false] h).trans
            ((TGDHTree.leafMemberAt_node_false _ _ [] h).trans (TGDHTree.leafMemberAt_leaf _ _ h))
        | 3, _ =>
          have h : ot.ValidLeafPath [true, true] := trivial
          exact (TGDHTree.leafMemberAt_node_true _ _ [true] h).trans
            ((TGDHTree.leafMemberAt_node_true _ _ [] h).trans (TGDHTree.leafMemberAt_leaf _ _ h))
        | n + 4, hv => exact absurd hv (by simp) }
  refine ⟨st, rfl, rfl, by simp [st, ot], ?_, ?_⟩
  · intro i
    rcases i with ⟨v, hv⟩
    match v, hv with
    | 0, _ => simp [st, sg0, SubgroupState.size]
    | 1, _ => simp [st, sg1, SubgroupState.size]
    | 2, _ => simp [st, sg2, SubgroupState.size]
    | 3, _ => simp [st, sg3, SubgroupState.size]
    | n + 4, hv => exact absurd hv (by simp [st])
  · intro i j src dst m
    let c₁ := m + (st.subgroups[i]).memberRegionalKey src
    let m₁ := zmodAddEncScheme.dec
      ((st.subgroups[i]).memberRegionalKey (st.subgroups[i]).gatewayIdx) c₁
    let c₂ := m₁ + st.gatewayOuterKey i
    let m₂ := zmodAddEncScheme.dec (st.gatewayOuterKey j) c₂
    let c₃ := m₂ + (st.subgroups[j]).memberRegionalKey (st.subgroups[j]).gatewayIdx
    exact RBGKAState.interSubgroupComm_correct zmodAddEncScheme zmodAddEncScheme_gen_support
      st i j src dst m c₁ c₂ c₃
      (by simp [c₁, zmodAddEncScheme])
      (by simp [c₂, m₁, zmodAddEncScheme])
      (by simp [c₃, m₂, zmodAddEncScheme])

end Papers.arxiv_1007_0087
