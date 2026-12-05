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

public import Cslib.Algorithms.StatefulProcesses.DiffieHellman.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Group Diffie–Hellman (GDH.2) Subgroup Protocol (`arXiv:1007.0087`, Section III.B–E)

This module formalizes the intra-subgroup Group Diffie–Hellman (GDH.2) contributory key agreement
protocol used inside each region of the Region-Based Group Key Agreement (RBGKA) scheme of
Krishnan Kumar, Nafeesa Begum J, and V. Sumathy (`arXiv:1007.0087`, Sections III.B, III.C, III.E).

## Main definitions

- `Papers.arxiv_1007_0087.GDHState`: state of a subgroup executing GDH.2 over `ZMod p` with
  generator `g`, active member exponents (last entry = Subgroup Controller), and accumulated
  frozen leave factor.
- `Papers.arxiv_1007_0087.GDHState.groupKey`: shared subgroup key `K_R`.
- `Papers.arxiv_1007_0087.GDHState.broadcastCard`: intermediate public value broadcast to member
  `i` so that raising it to member `i`'s private exponent yields `K_R`.
- `Papers.arxiv_1007_0087.GDHState.unicastJoinTuple`: `(N + 1)`-element intermediate message sent
  by the Subgroup Controller to a joining member.
- `Papers.arxiv_1007_0087.GDHState.joinWithRefresh`, `joinUnrefreshed`, `memberLeave`,
  `controllerLeave`: dynamic membership transitions from Sections III.C.1, III.C.2.a, III.C.2.b,
  and III.E.

## Main results

- `Papers.arxiv_1007_0087.GDHState.memberKey_eq_groupKey`: every subgroup member independently
  computes the exact same subgroup key `K_R`.
- `Papers.arxiv_1007_0087.GDHState.twoParty_eq_cslib_dh`: two-member GDH coincides with
  `Cslib.Algorithms.StatefulProcesses.DiffieHellman.computePublicMessage` and
  `computeSharedSecret`.
- `Papers.arxiv_1007_0087.GDHState.unicastJoinTuple_length`: the join unicast message carries
  exactly `N + 1` public values (Table 2).
- `Papers.arxiv_1007_0087.GDHState.joinUnrefreshed_exposes_old_key`: omitting the Section III.C.1
  controller key refresh exposes the prior subgroup key in the join unicast message (logged in
  `README.md` `## Formalization Notes`).
- `Papers.arxiv_1007_0087.sec3E1_two_party_example`, `sec3E1_userC_join_example`,
  `sec3E2_userB_leave_example`, `sec3E3_controllerD_leave_example`: exact verification of every
  numerical trace in Section III.E (`p = 32713`, `g = 5`).
-/

public section

namespace Papers.arxiv_1007_0087

open Cslib.Algorithms.StatefulProcesses.DiffieHellman

/-- Structurally recursive binary modular exponentiation on `ℕ` with fuel `k` (reduces cleanly in
the kernel for `n < 2 ^ k`). -/
private def modPowFuel (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | k + 1, n =>
    if n = 0 then 1 % p
    else
      let half := modPowFuel p a k (n / 2)
      if n % 2 = 0 then (half * half) % p else (half * half * a) % p

private theorem natCast_modPowFuel (p a k n : ℕ) (hk : n < 2 ^ k) :
    (modPowFuel p a k n : ZMod p) = (a : ZMod p) ^ n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simp only [pow_zero, Nat.lt_one_iff] at hk; exact hk
    subst hn
    simp [modPowFuel]
  | succ k ih =>
    simp only [modPowFuel]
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

private theorem zmod_pow_eq_of_modPowFuel {p a k n r : ℕ} (hk : n < 2 ^ k)
    (heq : modPowFuel p a k n = r) : (a : ZMod p) ^ n = (r : ZMod p) := by
  rw [← natCast_modPowFuel p a k n hk, heq]

private theorem zmod_pow_ofNat {p a n r : ℕ} (hk : n < 2 ^ 17)
    (heq : modPowFuel p a 17 n = r) : (a : ZMod p) ^ n = (r : ZMod p) :=
  zmod_pow_eq_of_modPowFuel hk heq

private theorem list_prod_eraseIdx_mul (l : List ℕ) (i : Fin l.length) :
    (l.eraseIdx i.val).prod * l[i.val] = l.prod := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a tl ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, List.eraseIdx_zero, List.tail_cons, List.getElem_cons_zero,
        List.prod_cons, mul_comm]
    | succ j =>
      simp only [Fin.val_succ, List.eraseIdx_cons_succ, List.prod_cons, List.getElem_cons_succ]
      rw [mul_assoc, ih j]

/-- State of a subgroup executing the GDH.2 key agreement protocol over `ZMod p` with generator `g`
(`paper.md` Sections III.B, III.C, III.E). The last entry of `exponents` is the Subgroup
Controller; `frozenFactor` accumulates the exponents of previously departed non-controller members
as retained by the CLIQUES GDH.2 Leave rekeying step (Section III.E.2). -/
@[ext]
structure GDHState (p : ℕ) (g : ZMod p) where
  /-- Private exponents of the active subgroup members (last entry = Subgroup Controller). -/
  exponents : List ℕ
  /-- Cumulative frozen exponent factor from prior non-controller leave events (`1` initially). -/
  frozenFactor : ℕ := 1

namespace GDHState

variable {p : ℕ} {g : ZMod p}

/-- Number of active members in the subgroup. -/
@[expose]
def size (s : GDHState p g) : ℕ :=
  s.exponents.length

/-- Shared subgroup (regional) key `K_R = g ^ (frozenFactor * ∏ e_i)` in `ZMod p`. -/
def groupKey (s : GDHState p g) : ZMod p :=
  g ^ (s.frozenFactor * s.exponents.prod)

/-- Public broadcast card prepared by the Subgroup Controller for member `i`, equal to
`g ^ (frozenFactor * ∏_{j ≠ i} e_j)`. -/
def broadcastCard (s : GDHState p g) (i : Fin s.exponents.length) : ZMod p :=
  g ^ (s.frozenFactor * (s.exponents.eraseIdx i.val).prod)

/-- Subgroup key locally computed by member `i` by raising its received broadcast card to its own
private exponent `e_i`. -/
def memberKey (s : GDHState p g) (i : Fin s.exponents.length) : ZMod p :=
  (s.broadcastCard i) ^ s.exponents[i]

/-- Intermediate public tuple unicast by the current Subgroup Controller to a joining member:
all `N` per-member broadcast cards together with the current subgroup key (`N + 1` values total,
matching Section III.E.1 and Table 2). -/
def unicastJoinTuple (s : GDHState p g) : List (ZMod p) :=
  List.ofFn s.broadcastCard ++ [s.groupKey]

/-- List of broadcast cards distributed to all non-controller members (`N - 1` cards when
`N ≥ 1`). -/
def nonControllerBroadcast (s : GDHState p g) : List (ZMod p) :=
  (List.ofFn s.broadcastCard).dropLast

/-- Refresh the current Subgroup Controller's private exponent (the last entry of `exponents`) to
`newCtrlExp`, as specified at the start of Member Join in Section III.C.1 (`paper.md:148`). -/
def refreshController (s : GDHState p g) (newCtrlExp : ℕ) : GDHState p g where
  exponents := s.exponents.set (s.exponents.length - 1) newCtrlExp
  frozenFactor := s.frozenFactor

/-- Member Join without refreshing the previous Subgroup Controller's key, appending the new member
as the new Subgroup Controller (as traced in the Section III.E.1 numerical walkthrough,
`paper.md:195`). -/
def joinUnrefreshed (s : GDHState p g) (newMemberExp : ℕ) : GDHState p g where
  exponents := s.exponents ++ [newMemberExp]
  frozenFactor := s.frozenFactor

/-- Member Join following the Section III.C.1 protocol (`paper.md:148`): the previous Subgroup
Controller first refreshes its private contribution to `newCtrlExp`, sends the updated intermediate
values to the joining member, and the new member becomes Subgroup Controller with `newMemberExp`. -/
def joinWithRefresh (s : GDHState p g) (newCtrlExp newMemberExp : ℕ) : GDHState p g :=
  (s.refreshController newCtrlExp).joinUnrefreshed newMemberExp

/-- Non-controller Subgroup Member Leave (`paper.md` Sections III.C.2.a and III.E.2): member `idx`
(strictly before the controller) departs, its exponent is frozen into `frozenFactor`, and the
Subgroup Controller refreshes its own private exponent to `newCtrlExp`. -/
def memberLeave (s : GDHState p g) (idx : Fin s.exponents.length)
    (_hnotctrl : idx.val + 1 < s.exponents.length) (newCtrlExp : ℕ) : GDHState p g where
  exponents := (s.exponents.eraseIdx idx.val).set (s.exponents.length - 2) newCtrlExp
  frozenFactor := s.frozenFactor * s.exponents[idx]

/-- Subgroup Controller Leave (`paper.md` Sections III.C.2.b and III.E.3): the Subgroup Controller
(last member) departs, and the previous Subgroup Controller takes over and refreshes its private
exponent to `newCtrlExp`. -/
def controllerLeave (s : GDHState p g) (_hlen : 2 ≤ s.exponents.length) (newCtrlExp : ℕ) :
    GDHState p g where
  exponents := s.exponents.dropLast.set (s.exponents.length - 2) newCtrlExp
  frozenFactor := s.frozenFactor

/-- **GDH.2 Agreement Theorem**: every active subgroup member independently recovers the exact
same subgroup key `K_R` from its received broadcast card and its own private exponent. -/
theorem memberKey_eq_groupKey (s : GDHState p g) (i : Fin s.exponents.length) :
    s.memberKey i = s.groupKey := by
  simp only [memberKey, broadcastCard, groupKey, ← pow_mul, mul_assoc, Fin.getElem_fin]
  rw [list_prod_eraseIdx_mul]

/-- Any two subgroup members compute identical subgroup keys. -/
theorem memberKey_eq_memberKey (s : GDHState p g) (i j : Fin s.exponents.length) :
    s.memberKey i = s.memberKey j := by
  rw [s.memberKey_eq_groupKey i, s.memberKey_eq_groupKey j]

/-- Two-member GDH.2 (with `frozenFactor = 1`) agrees 1:1 with the canonical CSLib Diffie–Hellman
`computePublicMessage` and `computeSharedSecret` operations. -/
theorem twoParty_eq_cslib_dh (a b : ℕ) :
    let s : GDHState p g := ⟨[a, b], 1⟩
    s.broadcastCard ⟨0, by simp [s]⟩ = computePublicMessage p g b ∧
    s.broadcastCard ⟨1, by simp [s]⟩ = computePublicMessage p g a ∧
    s.memberKey ⟨0, by simp [s]⟩ = computeSharedSecret p (computePublicMessage p g b) a ∧
    s.memberKey ⟨1, by simp [s]⟩ = computeSharedSecret p (computePublicMessage p g a) b ∧
    s.memberKey ⟨0, by simp [s]⟩ = s.memberKey ⟨1, by simp [s]⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change g ^ (1 * (b * 1)) = g ^ b; simp
  · change g ^ (1 * (a * 1)) = g ^ a; simp
  · change (g ^ (1 * (b * 1))) ^ a = (g ^ b) ^ a; simp
  · change (g ^ (1 * (a * 1))) ^ b = (g ^ a) ^ b; simp
  · exact memberKey_eq_memberKey ⟨[a, b], 1⟩ ⟨0, by simp⟩ ⟨1, by simp⟩

/-- The unicast intermediate message sent during GDH Join has size exactly `N + 1`
(matching `paper.md` Section III.E.1 and Table 2). -/
@[simp]
theorem unicastJoinTuple_length (s : GDHState p g) :
    s.unicastJoinTuple.length = s.size + 1 := by
  simp [unicastJoinTuple, size]

/-- The broadcast message to all non-controller members has size `N - 1`. -/
@[simp]
theorem nonControllerBroadcast_length (s : GDHState p g) :
    s.nonControllerBroadcast.length = s.size - 1 := by
  simp [nonControllerBroadcast, size]

/-- Refreshing the Subgroup Controller preserves the subgroup size. -/
@[simp]
theorem refreshController_size (s : GDHState p g) (newCtrlExp : ℕ) :
    (s.refreshController newCtrlExp).size = s.size := by
  simp [refreshController, size]

/-- Unrefreshed Member Join increases the subgroup size by `1`. -/
@[simp]
theorem joinUnrefreshed_size (s : GDHState p g) (newMemberExp : ℕ) :
    (s.joinUnrefreshed newMemberExp).size = s.size + 1 := by
  simp [joinUnrefreshed, size]

/-- Refreshed Member Join (Section III.C.1) increases the subgroup size by `1`. -/
@[simp]
theorem joinWithRefresh_size (s : GDHState p g) (newCtrlExp newMemberExp : ℕ) :
    (s.joinWithRefresh newCtrlExp newMemberExp).size = s.size + 1 := by
  simp [joinWithRefresh]

/-- Refreshed Member Join increases the exponent list length by `1`. -/
@[simp]
theorem joinWithRefresh_exponents_length (s : GDHState p g) (newCtrlExp newMemberExp : ℕ) :
    (s.joinWithRefresh newCtrlExp newMemberExp).exponents.length = s.exponents.length + 1 := by
  simp [joinWithRefresh, joinUnrefreshed, refreshController]

/-- Non-controller Member Leave decreases the subgroup size by `1`. -/
@[simp]
theorem memberLeave_size (s : GDHState p g) (idx : Fin s.exponents.length)
    (hnotctrl : idx.val + 1 < s.exponents.length) (newCtrlExp : ℕ) :
    (s.memberLeave idx hnotctrl newCtrlExp).size = s.size - 1 := by
  simp [memberLeave, size, List.length_eraseIdx_of_lt idx.isLt]

/-- Non-controller Member Leave decreases the exponent list length by `1`. -/
@[simp]
theorem memberLeave_exponents_length (s : GDHState p g) (idx : Fin s.exponents.length)
    (hnotctrl : idx.val + 1 < s.exponents.length) (newCtrlExp : ℕ) :
    (s.memberLeave idx hnotctrl newCtrlExp).exponents.length = s.exponents.length - 1 := by
  simp [memberLeave, List.length_eraseIdx_of_lt idx.isLt]

/-- Subgroup Controller Leave decreases the subgroup size by `1`. -/
@[simp]
theorem controllerLeave_size (s : GDHState p g) (hlen : 2 ≤ s.exponents.length)
    (newCtrlExp : ℕ) :
    (s.controllerLeave hlen newCtrlExp).size = s.size - 1 := by
  simp [controllerLeave, size]

/-- Subgroup Controller Leave decreases the exponent list length by `1`. -/
@[simp]
theorem controllerLeave_exponents_length (s : GDHState p g) (hlen : 2 ≤ s.exponents.length)
    (newCtrlExp : ℕ) :
    (s.controllerLeave hlen newCtrlExp).exponents.length = s.exponents.length - 1 := by
  simp [controllerLeave]

/-- In unrefreshed GDH Join, the new subgroup key equals the previous subgroup key raised to the
new member's private exponent. -/
theorem joinUnrefreshed_groupKey (s : GDHState p g) (newMemberExp : ℕ) :
    (s.joinUnrefreshed newMemberExp).groupKey = s.groupKey ^ newMemberExp := by
  simp only [joinUnrefreshed, groupKey, List.prod_append, List.prod_singleton, ← pow_mul,
    mul_assoc]

/-- In refreshed GDH Join (Section III.C.1), the new subgroup key equals the refreshed intermediate
key raised to the new member's private exponent. -/
theorem joinWithRefresh_groupKey (s : GDHState p g) (newCtrlExp newMemberExp : ℕ) :
    (s.joinWithRefresh newCtrlExp newMemberExp).groupKey =
      (s.refreshController newCtrlExp).groupKey ^ newMemberExp :=
  joinUnrefreshed_groupKey (s.refreshController newCtrlExp) newMemberExp

/-- In unrefreshed GDH Join, every existing member's new broadcast card equals its old broadcast
card raised to the new member's exponent. -/
theorem joinUnrefreshed_broadcastCard_old (s : GDHState p g) (newMemberExp : ℕ)
    (i : Fin s.exponents.length) :
    (s.joinUnrefreshed newMemberExp).broadcastCard
        ⟨i.val, by simp [joinUnrefreshed, Nat.lt_succ_of_lt i.isLt]⟩ =
      (s.broadcastCard i) ^ newMemberExp := by
  simp only [joinUnrefreshed, broadcastCard, ← pow_mul]
  rw [List.eraseIdx_append_of_lt_length i.isLt, List.prod_append, List.prod_singleton, mul_assoc]

/-- In unrefreshed GDH Join, the newly joined Subgroup Controller's own card is the previous
subgroup key. -/
theorem joinUnrefreshed_broadcastCard_new (s : GDHState p g) (newMemberExp : ℕ) :
    (s.joinUnrefreshed newMemberExp).broadcastCard
        ⟨s.exponents.length, by simp [joinUnrefreshed]⟩ =
      s.groupKey := by
  simp only [joinUnrefreshed, broadcastCard, groupKey]
  rw [List.eraseIdx_append_of_length_le (le_refl _)]
  simp

/-- All members agree on the new subgroup key after refreshed GDH Join (Section III.C.1). -/
theorem joinWithRefresh_agreement (s : GDHState p g) (newCtrlExp newMemberExp : ℕ)
    (i : Fin (s.joinWithRefresh newCtrlExp newMemberExp).exponents.length) :
    (s.joinWithRefresh newCtrlExp newMemberExp).memberKey i =
      (s.joinWithRefresh newCtrlExp newMemberExp).groupKey :=
  memberKey_eq_groupKey _ i

/-- All remaining members agree on the new subgroup key after non-controller Member Leave
(Section III.C.2.a). -/
theorem memberLeave_agreement (s : GDHState p g) (idx : Fin s.exponents.length)
    (hnotctrl : idx.val + 1 < s.exponents.length) (newCtrlExp : ℕ)
    (i : Fin (s.memberLeave idx hnotctrl newCtrlExp).exponents.length) :
    (s.memberLeave idx hnotctrl newCtrlExp).memberKey i =
      (s.memberLeave idx hnotctrl newCtrlExp).groupKey :=
  memberKey_eq_groupKey _ i

/-- All remaining members agree on the new subgroup key after Subgroup Controller Leave
(Section III.C.2.b). -/
theorem controllerLeave_agreement (s : GDHState p g) (hlen : 2 ≤ s.exponents.length)
    (newCtrlExp : ℕ)
    (i : Fin (s.controllerLeave hlen newCtrlExp).exponents.length) :
    (s.controllerLeave hlen newCtrlExp).memberKey i =
      (s.controllerLeave hlen newCtrlExp).groupKey :=
  memberKey_eq_groupKey _ i

/-- **Formalization Note (Section III.C.1 vs Section III.E.1)**:
When the previous Subgroup Controller omits the contribution refresh prescribed in Section III.C.1
(`paper.md:148`) and directly sends `s.unicastJoinTuple` (as in the Section III.E.1 worked example,
`paper.md:195`), the prior subgroup key `s.groupKey` appears verbatim in the unicast message sent
to the joining member, directly exposing the pre-join key. -/
theorem joinUnrefreshed_exposes_old_key (s : GDHState p g) :
    s.groupKey ∈ s.unicastJoinTuple := by
  simp [unicastJoinTuple]

end GDHState

/-! ## Section III.E Concrete Worked Examples (`p = 32713`, `g = 5`) -/

/-- Prime modulus `p = 32713` used across Sections III.E and III.F (`paper.md:190,251`). -/
abbrev paperPrime : ℕ := 32713

/-- Generator `g = 5` in `ZMod 32713` used across Sections III.E and III.F (`paper.md:190,251`). -/
abbrev paperGenerator : ZMod paperPrime := 5

/-- The modulus `32713` used in the paper's worked examples is prime. -/
theorem paperPrime_prime : Nat.Prime paperPrime := by
  unfold paperPrime
  norm_num

/-- **Section III.E.1 (lines 190–194)**: User A (`nA = 76182`) and User B (`nB = 43310`)
compute public keys `PA = 30754`, `PB = 5984` and agree on `K_AB = 16972` modulo `32713`. -/
theorem sec3E1_two_party_example :
    let sAB : GDHState paperPrime paperGenerator := ⟨[76182, 43310], 1⟩
    sAB.broadcastCard ⟨1, by simp [sAB]⟩ = 30754 ∧
    sAB.broadcastCard ⟨0, by simp [sAB]⟩ = 5984 ∧
    sAB.groupKey = 16972 ∧
    sAB.memberKey ⟨0, by simp [sAB]⟩ = 16972 ∧
    sAB.memberKey ⟨1, by simp [sAB]⟩ = 16972 := by
  have hPA : (5 : ZMod 32713) ^ 76182 = 30754 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 5) (n := 76182) (r := 30754) (by decide) rfl
  have hPB : (5 : ZMod 32713) ^ 43310 = 5984 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 5) (n := 43310) (r := 5984) (by decide) rfl
  have hKAB_step : (30754 : ZMod 32713) ^ 43310 = 16972 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 30754) (n := 43310) (r := 16972) (by decide) rfl
  have hKAB : (5 : ZMod 32713) ^ (76182 * 43310) = 16972 := by
    rw [pow_mul, hPA, hKAB_step]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [GDHState.broadcastCard, paperPrime, paperGenerator] using hPA
  · simpa [GDHState.broadcastCard, paperPrime, paperGenerator] using hPB
  · simpa [GDHState.groupKey, paperPrime, paperGenerator] using hKAB
  · rw [GDHState.memberKey_eq_groupKey]
    simpa [GDHState.groupKey, paperPrime, paperGenerator] using hKAB
  · rw [GDHState.memberKey_eq_groupKey]
    simpa [GDHState.groupKey, paperPrime, paperGenerator] using hKAB

/-- **Section III.E.1 (lines 195–201)**: When User C (`nC = 30561`) joins `{A, B}`, the
broadcast intermediate keys are `P_BC = 25090` (for A) and `P_AC = 1369` (for B), and all three
members A, B, and C agree on the new subgroup key `25404` modulo `32713`. -/
theorem sec3E1_userC_join_example :
    let sAB : GDHState paperPrime paperGenerator := ⟨[76182, 43310], 1⟩
    let sABC := sAB.joinUnrefreshed 30561
    sABC.broadcastCard ⟨0, by simp [sABC, sAB, GDHState.joinUnrefreshed]⟩ = 25090 ∧
    sABC.broadcastCard ⟨1, by simp [sABC, sAB, GDHState.joinUnrefreshed]⟩ = 1369 ∧
    sABC.groupKey = 25404 ∧
    sABC.memberKey ⟨0, by simp [sABC, sAB, GDHState.joinUnrefreshed]⟩ = 25404 ∧
    sABC.memberKey ⟨1, by simp [sABC, sAB, GDHState.joinUnrefreshed]⟩ = 25404 ∧
    sABC.memberKey ⟨2, by simp [sABC, sAB, GDHState.joinUnrefreshed]⟩ = 25404 := by
  have hPA : (5 : ZMod 32713) ^ 76182 = 30754 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 5) (n := 76182) (r := 30754) (by decide) rfl
  have hPB : (5 : ZMod 32713) ^ 43310 = 5984 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 5) (n := 43310) (r := 5984) (by decide) rfl
  have hPBC_step : (5984 : ZMod 32713) ^ 30561 = 25090 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 5984) (n := 30561) (r := 25090) (by decide) rfl
  have hPAC_step : (30754 : ZMod 32713) ^ 30561 = 1369 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 30754) (n := 30561) (r := 1369) (by decide) rfl
  have hKAB_step : (30754 : ZMod 32713) ^ 43310 = 16972 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 30754) (n := 43310) (r := 16972) (by decide) rfl
  have hKABC_step : (16972 : ZMod 32713) ^ 30561 = 25404 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 16972) (n := 30561) (r := 25404) (by decide) rfl
  have hPBC : (5 : ZMod 32713) ^ (43310 * 30561) = 25090 := by
    rw [pow_mul, hPB, hPBC_step]
  have hPAC : (5 : ZMod 32713) ^ (76182 * 30561) = 1369 := by
    rw [pow_mul, hPA, hPAC_step]
  have hKABC : (5 : ZMod 32713) ^ (76182 * (43310 * 30561)) = 25404 := by
    rw [← mul_assoc, pow_mul, pow_mul, hPA, hKAB_step, hKABC_step]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [GDHState.joinUnrefreshed, GDHState.broadcastCard, paperPrime, paperGenerator] using hPBC
  · simpa [GDHState.joinUnrefreshed, GDHState.broadcastCard, paperPrime, paperGenerator] using hPAC
  · simpa [GDHState.joinUnrefreshed, GDHState.groupKey, paperPrime, paperGenerator] using hKABC
  · rw [GDHState.memberKey_eq_groupKey]
    simpa [GDHState.joinUnrefreshed, GDHState.groupKey, paperPrime, paperGenerator] using hKABC
  · rw [GDHState.memberKey_eq_groupKey]
    simpa [GDHState.joinUnrefreshed, GDHState.groupKey, paperPrime, paperGenerator] using hKABC
  · rw [GDHState.memberKey_eq_groupKey]
    simpa [GDHState.joinUnrefreshed, GDHState.groupKey, paperPrime, paperGenerator] using hKABC

/-- **Section III.E.1 vs Section III.C.1 Witness**: Performing Section III.C.1's controller
refresh on `sAB` (e.g., changing B's exponent from `43310` to `17258`) changes the intermediate
key sent to C away from the old subgroup key `16972`, whereas omitting the refresh sends `16972`
verbatim in `unicastJoinTuple`. -/
theorem sec3E1_refresh_hides_old_key :
    let sAB : GDHState paperPrime paperGenerator := ⟨[76182, 43310], 1⟩
    sAB.groupKey ∈ sAB.unicastJoinTuple ∧
    (sAB.refreshController 17258).groupKey ≠ sAB.groupKey := by
  have hPA : (5 : ZMod 32713) ^ 76182 = 30754 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 5) (n := 76182) (r := 30754) (by decide) rfl
  have hOld_step : (30754 : ZMod 32713) ^ 43310 = 16972 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 30754) (n := 43310) (r := 16972) (by decide) rfl
  have hNew_step : (30754 : ZMod 32713) ^ 17258 = 32218 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 30754) (n := 17258) (r := 32218) (by decide) rfl
  have hOld : (5 : ZMod 32713) ^ (76182 * 43310) = 16972 := by
    rw [pow_mul, hPA, hOld_step]
  have hNew : (5 : ZMod 32713) ^ (76182 * 17258) = 32218 := by
    rw [pow_mul, hPA, hNew_step]
  refine ⟨GDHState.joinUnrefreshed_exposes_old_key _, ?_⟩
  simp only [GDHState.refreshController, GDHState.groupKey, paperPrime, paperGenerator,
    List.length_cons, List.length_nil, List.set_cons_succ, List.set_cons_zero, List.prod_cons,
    List.prod_nil, mul_one, one_mul]
  rw [hNew, hOld]
  decide

/-- **Section III.E.2 (line 212)**: When User B leaves `{A, B, C, D}`, Subgroup Controller D
changes its private key to `nD' = 12513`, producing broadcast cards `11296` (for A) and `26470`
(for C) and new subgroup key `5903` modulo `32713` for all remaining members A, C, and D (holding
for any prior exponent `nD` of D). -/
theorem sec3E2_userB_leave_example (nD : ℕ) :
    let sABCD : GDHState paperPrime paperGenerator := ⟨[76182, 43310, 30561, nD], 1⟩
    let sAfter := sABCD.memberLeave ⟨1, by simp [sABCD]⟩ (by simp [sABCD]) 12513
    sAfter.broadcastCard ⟨0, by simp [sAfter, sABCD, GDHState.memberLeave]⟩ = 11296 ∧
    sAfter.broadcastCard ⟨1, by simp [sAfter, sABCD, GDHState.memberLeave]⟩ = 26470 ∧
    sAfter.groupKey = 5903 ∧
    sAfter.memberKey ⟨0, by simp [sAfter, sABCD, GDHState.memberLeave]⟩ = 5903 ∧
    sAfter.memberKey ⟨1, by simp [sAfter, sABCD, GDHState.memberLeave]⟩ = 5903 ∧
    sAfter.memberKey ⟨2, by simp [sAfter, sABCD, GDHState.memberLeave]⟩ = 5903 := by
  have hPA : (5 : ZMod 32713) ^ 76182 = 30754 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 5) (n := 76182) (r := 30754) (by decide) rfl
  have hPB : (5 : ZMod 32713) ^ 43310 = 5984 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 5) (n := 43310) (r := 5984) (by decide) rfl
  have hPBC_step : (5984 : ZMod 32713) ^ 30561 = 25090 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 5984) (n := 30561) (r := 25090) (by decide) rfl
  have hA_step : (25090 : ZMod 32713) ^ 12513 = 11296 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 25090) (n := 12513) (r := 11296) (by decide) rfl
  have hKAB_step : (30754 : ZMod 32713) ^ 43310 = 16972 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 30754) (n := 43310) (r := 16972) (by decide) rfl
  have hC_step : (16972 : ZMod 32713) ^ 12513 = 26470 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 16972) (n := 12513) (r := 26470) (by decide) rfl
  have hKABC_step : (16972 : ZMod 32713) ^ 30561 = 25404 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 16972) (n := 30561) (r := 25404) (by decide) rfl
  have hK_step : (25404 : ZMod 32713) ^ 12513 = 5903 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 25404) (n := 12513) (r := 5903) (by decide) rfl
  have hA : (5 : ZMod 32713) ^ (43310 * (30561 * 12513)) = 11296 := by
    rw [← mul_assoc, pow_mul, pow_mul, hPB, hPBC_step, hA_step]
  have hC : (5 : ZMod 32713) ^ (43310 * (76182 * 12513)) = 26470 := by
    rw [← mul_assoc, mul_comm 43310 76182, pow_mul, pow_mul, hPA, hKAB_step, hC_step]
  have hK : (5 : ZMod 32713) ^ (43310 * (76182 * (30561 * 12513))) = 5903 := by
    have heq : 43310 * (76182 * (30561 * 12513)) = ((76182 * 43310) * 30561) * 12513 := by
      omega
    rw [heq, pow_mul, pow_mul, pow_mul, hPA, hKAB_step, hKABC_step, hK_step]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [GDHState.memberLeave, GDHState.broadcastCard, paperPrime, paperGenerator] using hA
  · simpa [GDHState.memberLeave, GDHState.broadcastCard, paperPrime, paperGenerator] using hC
  · simpa [GDHState.memberLeave, GDHState.groupKey, paperPrime, paperGenerator] using hK
  · rw [GDHState.memberKey_eq_groupKey]
    simpa [GDHState.memberLeave, GDHState.groupKey, paperPrime, paperGenerator] using hK
  · rw [GDHState.memberKey_eq_groupKey]
    simpa [GDHState.memberLeave, GDHState.groupKey, paperPrime, paperGenerator] using hK
  · rw [GDHState.memberKey_eq_groupKey]
    simpa [GDHState.memberLeave, GDHState.groupKey, paperPrime, paperGenerator] using hK

/-- **Section III.E.3 (line 222)**: When Subgroup Controller D leaves `{A, B, C, D}`, previous
Subgroup Controller C takes over with refreshed private key `nC' = 54170`, producing broadcast
cards `17618` (for A) and `14156` (for B) and new subgroup key `27086` modulo `32713` for all
remaining members A, B, and C. -/
theorem sec3E3_controllerD_leave_example (nD : ℕ) :
    let sABCD : GDHState paperPrime paperGenerator := ⟨[76182, 43310, 30561, nD], 1⟩
    let sAfter := sABCD.controllerLeave (by simp [sABCD]) 54170
    sAfter.broadcastCard ⟨0, by simp [sAfter, sABCD, GDHState.controllerLeave]⟩ = 17618 ∧
    sAfter.broadcastCard ⟨1, by simp [sAfter, sABCD, GDHState.controllerLeave]⟩ = 14156 ∧
    sAfter.groupKey = 27086 ∧
    sAfter.memberKey ⟨0, by simp [sAfter, sABCD, GDHState.controllerLeave]⟩ = 27086 ∧
    sAfter.memberKey ⟨1, by simp [sAfter, sABCD, GDHState.controllerLeave]⟩ = 27086 ∧
    sAfter.memberKey ⟨2, by simp [sAfter, sABCD, GDHState.controllerLeave]⟩ = 27086 := by
  have hPA : (5 : ZMod 32713) ^ 76182 = 30754 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 5) (n := 76182) (r := 30754) (by decide) rfl
  have hPB : (5 : ZMod 32713) ^ 43310 = 5984 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 5) (n := 43310) (r := 5984) (by decide) rfl
  have hA_step : (5984 : ZMod 32713) ^ 54170 = 17618 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 5984) (n := 54170) (r := 17618) (by decide) rfl
  have hB_step : (30754 : ZMod 32713) ^ 54170 = 14156 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 30754) (n := 54170) (r := 14156) (by decide) rfl
  have hKAB_step : (30754 : ZMod 32713) ^ 43310 = 16972 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 30754) (n := 43310) (r := 16972) (by decide) rfl
  have hK_step : (16972 : ZMod 32713) ^ 54170 = 27086 := by
    simpa using zmod_pow_ofNat (p := 32713) (a := 16972) (n := 54170) (r := 27086) (by decide) rfl
  have hA : (5 : ZMod 32713) ^ (43310 * 54170) = 17618 := by
    rw [pow_mul, hPB, hA_step]
  have hB : (5 : ZMod 32713) ^ (76182 * 54170) = 14156 := by
    rw [pow_mul, hPA, hB_step]
  have hK : (5 : ZMod 32713) ^ (76182 * (43310 * 54170)) = 27086 := by
    rw [← mul_assoc, pow_mul, pow_mul, hPA, hKAB_step, hK_step]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [GDHState.controllerLeave, GDHState.broadcastCard, paperPrime, paperGenerator] using hA
  · simpa [GDHState.controllerLeave, GDHState.broadcastCard, paperPrime, paperGenerator] using hB
  · simpa [GDHState.controllerLeave, GDHState.groupKey, paperPrime, paperGenerator] using hK
  · rw [GDHState.memberKey_eq_groupKey]
    simpa [GDHState.controllerLeave, GDHState.groupKey, paperPrime, paperGenerator] using hK
  · rw [GDHState.memberKey_eq_groupKey]
    simpa [GDHState.controllerLeave, GDHState.groupKey, paperPrime, paperGenerator] using hK
  · rw [GDHState.memberKey_eq_groupKey]
    simpa [GDHState.controllerLeave, GDHState.groupKey, paperPrime, paperGenerator] using hK

end Papers.arxiv_1007_0087
