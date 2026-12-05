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

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.KeyExchange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Computational Security under DDH: Eavesdropper, Backward & Forward Secrecy (`arXiv:1007.0087`)

This module formalizes the cryptographic security guarantees claimed for the Region-Based Group
Key Agreement (RBGKA) protocol (`arXiv:1007.0087`, Sections I and III.C) over any
`Cslib.Crypto.PrimeOrderGroupFamily` under the Decisional Diffie–Hellman (`DDH`) assumption from
`CslibFrontier.Crypto.Computational.DiffieHellman` and
`CslibFrontier.Crypto.Computational.KeyExchange`.

## Main definitions

- `Papers.arxiv_1007_0087.JoinBackwardTranscript`, `joinBackwardSecrecyProtocol`:
  adversarial view of a newly joined member observing both the pre-join transcript and all
  refreshed post-join secrets and keys (Section III.C.1 refreshed GDH Join and Section III.F.2
  refreshed TGDH Join), challenged on the pre-join group key `K_old`.
- `Papers.arxiv_1007_0087.LeaveForwardTranscript`, `leaveForwardSecrecyProtocol`:
  adversarial view of a departed member possessing its own secret exponent, the pre-leave group
  key `K_old`, and the post-leave broadcast transcript (Section III.C.2 and Section III.F.3),
  challenged on the post-leave group key `K_new`.
- `Papers.arxiv_1007_0087.TwoLevelSeparationTranscript`, `twoLevelOuterKeyProtocol`:
  adversarial view compromising an entire subgroup's private exponents and regional key `K_R`
  while observing the outer TGDH transcript (Section III.B, `paper.md:143`), challenged on the
  outer group key `K_G`.

## Main results

- `Papers.arxiv_1007_0087.baseGroupDH_eavSecure_ideal` and `baseGroupDH_eavSecure_prob`:
  passive eavesdropper security of the base two-party Diffie–Hellman exchange under `DDH`
  (directly via `Cslib.Crypto.PrimeOrderGroupFamily.DDH.dhKeyExchange_eavSecure_ideal` and
  `DDH.dhKeyExchangeProb_eavSecure`).
- `Papers.arxiv_1007_0087.joinBackwardSecrecyProtocol_correct` and
  `DDH.joinBackwardSecrecy_eavSecure`: under `DDH`, refreshing the controller/sponsor key on
  Member Join guarantees computational backward secrecy (`EavSecure`) against a newly joined
  member.
- `Papers.arxiv_1007_0087.leaveForwardSecrecyProtocol_correct` and
  `DDH.leaveForwardSecrecy_eavSecure`: under `DDH`, refreshing the controller/sponsor key on
  Member Leave guarantees computational forward secrecy (`EavSecure`) against a departed member.
- `Papers.arxiv_1007_0087.twoLevelOuterKeyProtocol_correct` and
  `DDH.twoLevelOuterKey_eavSecure`: under `DDH`, compromising a subgroup's regional key `K_R`
  and private exponents provides negligible advantage in distinguishing the outer group key `K_G`.
-/

public section

namespace Papers.arxiv_1007_0087

open Cslib.Crypto Cslib.Crypto.KeyExchange Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Probability Turing.MultiTapeTM
open scoped Cslib.Probability.PMF Cslib.Crypto.KeyExchange Cslib.Crypto.PrimeOrderGroupFamily

/-! ## Base Two-Party Diffie–Hellman Security (Direct Upstream Recall) -/

/-- Passive eavesdropper security of ideal-sampling two-party Diffie–Hellman (base step of GDH
and TGDH) under `DDH`, recalling `DDH.dhKeyExchange_eavSecure_ideal`. -/
theorem baseGroupDH_eavSecure_ideal {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) :
    (F.dhKeyExchange setup).EavSecure F.encDHTranscript F.encDHKey fun _ ↦ F.dhIdealKey :=
  DDH.dhKeyExchange_eavSecure_ideal hDDH

/-- Passive eavesdropper security of fair-coin two-party Diffie–Hellman (base step of GDH and
TGDH) under `DDH`, recalling `DDH.dhKeyExchangeProb_eavSecure`. -/
theorem baseGroupDH_eavSecure_prob {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) :
    (F.dhKeyExchangeProb setup).EavSecure F.encDHTranscript F.encDHKey fun _ ↦ F.dhIdealKey :=
  DDH.dhKeyExchangeProb_eavSecure hDDH

/-! ## Backward Secrecy on Member Join (`paper.md` Sections III.C.1 & III.F.2) -/

/-- Transcript and post-join knowledge observed by a newly joined member during refreshed Member
Join (`paper.md` Section III.C.1 / Section III.F.2): the pre-join public transcript
`preJoin = (d, a • g, b • g)`, the sponsor/controller's refreshed exponent `b'`, the new member's
own exponent `c`, the refreshed intermediate key `b' • (a • g)`, and the post-join group key
`c • (b' • (a • g))`. -/
@[ext]
structure JoinBackwardTranscript (F : PrimeOrderGroupFamily) where
  /-- Pre-join Diffie–Hellman public shares `(d, a • g, b • g)`. -/
  preJoin : F.DHTranscript
  /-- Refreshed controller/sponsor private exponent `b'`. -/
  refreshedCtrlExp : ℕ
  /-- Newly joined member's private exponent `c`. -/
  joinerExp : ℕ
  /-- Refreshed intermediate key `(b' : ZMod q) • preJoin.aliceShare` sent to the new member. -/
  refreshedIntermediate : F.Carrier preJoin.groupParameters
  /-- Post-join group key `(c : ZMod q) • refreshedIntermediate`. -/
  postJoinKey : F.Carrier preJoin.groupParameters

/-- Canonical binary encoding of `JoinBackwardTranscript F`. -/
def encJoinBackwardTranscript (F : PrimeOrderGroupFamily) :
    JoinBackwardTranscript F ↪ List Bool where
  toFun t :=
    encPair F.encDHTranscript (encPair encNat (encPair encNat (encPair encBits encBits)))
      (t.preJoin, t.refreshedCtrlExp, t.joinerExp,
        F.encode t.preJoin.groupParameters t.refreshedIntermediate,
        F.encode t.preJoin.groupParameters t.postJoinKey)
  inj' := by
    intro t₁ t₂ h
    have hp := (encPair F.encDHTranscript
      (encPair encNat (encPair encNat (encPair encBits encBits)))).injective h
    rcases t₁ with ⟨p₁, b₁, c₁, m₁, k₁⟩
    rcases t₂ with ⟨p₂, b₂, c₂, m₂, k₂⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, rfl, hm, hk⟩
    have hm' := F.encode_injective p₁.groupParameters hm
    have hk' := F.encode_injective p₁.groupParameters hk
    subst hm'; subst hk'
    rfl

/-- Execution law for the refreshed Member Join backward-secrecy game in group `d`: pre-join
members hold uniform exponents `a, b` with shared pre-join key `(a * b) • g`; on join, the
sponsor refreshes to `b'` via `F.sampleExp n d` and the joiner samples `c` via `F.sampleExp n d`. -/
noncomputable def joinBackwardExecution (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    PMF (KeyExchange.Outcome (JoinBackwardTranscript F) (fun t ↦ F.DHKey t.preJoin)) := do
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let b ← PMF.uniformOfFintype (ZMod (F.order d))
  let b' ← (F.sampleExp n d).eval
  let c ← (F.sampleExp n d).eval
  let hA := a • F.generator d
  let hB := b • F.generator d
  let mid := (b' : ZMod (F.order d)) • hA
  let post := (c : ZMod (F.order d)) • mid
  return {
    transcript := ⟨⟨d, hA, hB⟩, b', c, mid, post⟩
    aliceKey := a • hB
    bobKey := b • hA }

/-- Key-exchange formulation of refreshed Member Join backward secrecy (`paper.md` Sections III.C.1
and III.F.2): the adversary sees the complete post-join view (including `b'`, `c`, `mid`, `post`)
and is challenged on the pre-join key `K_old`. -/
noncomputable def joinBackwardSecrecyProtocol (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) :
    KeyExchange (JoinBackwardTranscript F) (fun t ↦ F.DHKey t.preJoin) where
  execute n := (setup n).bind (joinBackwardExecution F n)

/-- Pre-join honest parties always agree on the pre-join group key `K_old`. -/
theorem joinBackwardSecrecyProtocol_correct (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) :
    (joinBackwardSecrecyProtocol F setup).Correct := by
  intro n outcome h
  supp_cases h [joinBackwardSecrecyProtocol, joinBackwardExecution] with
    ⟨d, -, a, b, b', -, c, -, rfl⟩
  dsimp only
  rw [smul_smul, smul_smul, mul_comm b a]

/-- Reduction turning any backward-secrecy eavesdropper on refreshed Member Join into a DDH
distinguisher by sampling the fresh join-phase exponents `b', c` via `F.sampleExp`. -/
noncomputable def joinBackwardToDDH (F : PrimeOrderGroupFamily)
    (adversary : Eavesdropper (JoinBackwardTranscript F) (fun t ↦ F.DHKey t.preJoin)) :
    F.DDHDistinguisher :=
  fun n d u v w ↦ do
    let b' ← F.sampleExp n d
    let c ← F.sampleExp n d
    let mid := (b' : ZMod (F.order d)) • u
    let post := (c : ZMod (F.order d)) • mid
    adversary n ⟨⟨⟨d, u, v⟩, b', c, mid, post⟩, w⟩

private theorem isPPT_joinBackwardToDDH {F : PrimeOrderGroupFamily}
    {adversary : Eavesdropper (JoinBackwardTranscript F) (fun t ↦ F.DHKey t.preJoin)}
    (hA : adversary.IsPPT (encJoinBackwardTranscript F) (fun t ↦ F.encDHKey t.preJoin)) :
    (joinBackwardToDDH F adversary).IsPPT := by
  unfold DDHDistinguisher.IsPPT joinBackwardToDDH
  have hn : ComputableInPolyTime (fun x : F.DDHInput ↦ x.secParam) F.encDDHInput encUnary := by
    fun_prop
  have hd : ComputableInPolyTime (fun x : F.DDHInput ↦ x.groupParameters)
      F.encDDHInput F.encDesc := by fun_prop
  have hfst₁ : ComputableInPolyTime (Prod.fst : F.DDHInput × ℕ → F.DDHInput)
      (encPair F.encDDHInput encNat) F.encDDHInput := .fst _ _
  have hprep : ComputableInPolyTime
      (fun p : (F.DDHInput × ℕ) × ℕ ↦
        let x := p.1.1
        let b' := p.1.2
        let c := p.2
        let mid := (b' : ZMod (F.order x.groupParameters)) • x.leftPublic
        let post := (c : ZMod (F.order x.groupParameters)) • mid
        (x.secParam, (⟨⟨⟨x.groupParameters, x.leftPublic, x.rightPublic⟩, b', c, mid, post⟩,
          x.candidateShared⟩ : View (JoinBackwardTranscript F) (fun t ↦ F.DHKey t.preJoin))))
      (encPair (encPair F.encDDHInput encNat) encNat)
      (encEavInput (encJoinBackwardTranscript F) (fun t ↦ F.encDHKey t.preJoin)) := by
    have htr : ComputableInPolyTime
        (fun p : (F.DDHInput × ℕ) × ℕ ↦
          let x := p.1.1
          let b' := p.1.2
          let c := p.2
          let mid := (b' : ZMod (F.order x.groupParameters)) • x.leftPublic
          let post := (c : ZMod (F.order x.groupParameters)) • mid
          (⟨⟨x.groupParameters, x.leftPublic, x.rightPublic⟩, b', c, mid, post⟩ :
            JoinBackwardTranscript F))
        (encPair (encPair F.encDDHInput encNat) encNat)
        (encJoinBackwardTranscript F) := by
      refine ComputableInPolyTime.of_enc_eq
        (encMid := encPair F.encDHTranscript
          (encPair encNat (encPair encNat (encPair encBits encBits))))
        (f := fun p : (F.DDHInput × ℕ) × ℕ ↦
          let x := p.1.1
          let b' := p.1.2
          let c := p.2
          let mid := (b' : ZMod (F.order x.groupParameters)) • x.leftPublic
          let post := (c : ZMod (F.order x.groupParameters)) • mid
          (⟨x.groupParameters, x.leftPublic, x.rightPublic⟩, b', c,
            F.encode x.groupParameters mid, F.encode x.groupParameters post))
        ?_ (fun _ ↦ rfl)
      have hx : ComputableInPolyTime (fun p : (F.DDHInput × ℕ) × ℕ ↦ p.1.1)
          (encPair (encPair F.encDDHInput encNat) encNat) F.encDDHInput := by fun_prop
      have hpd : ComputableInPolyTime (fun p : (F.DDHInput × ℕ) × ℕ ↦ p.1.1.groupParameters)
          (encPair (encPair F.encDDHInput encNat) encNat) F.encDesc := by fun_prop
      have hpu : ComputableInPolyTime
          (fun p : (F.DDHInput × ℕ) × ℕ ↦ F.encode p.1.1.groupParameters p.1.1.leftPublic)
          (encPair (encPair F.encDDHInput encNat) encNat) encBits := by fun_prop
      have hpb' : ComputableInPolyTime (fun p : (F.DDHInput × ℕ) × ℕ ↦ p.1.2)
          (encPair (encPair F.encDDHInput encNat) encNat) encNat := by fun_prop
      have hpc : ComputableInPolyTime (fun p : (F.DDHInput × ℕ) × ℕ ↦ p.2)
          (encPair (encPair F.encDDHInput encNat) encNat) encNat := by fun_prop
      have hmid : ComputableInPolyTime
          (fun p : (F.DDHInput × ℕ) × ℕ ↦
            F.encode p.1.1.groupParameters
              ((p.1.2 : ZMod (F.order p.1.1.groupParameters)) • p.1.1.leftPublic))
          (encPair (encPair F.encDDHInput encNat) encNat) encBits :=
        F.computableInPolyTime_encode_natCast_smul hpd hpb' hpu
      have hpost : ComputableInPolyTime
          (fun p : (F.DDHInput × ℕ) × ℕ ↦
            F.encode p.1.1.groupParameters
              ((p.2 : ZMod (F.order p.1.1.groupParameters)) •
                ((p.1.2 : ZMod (F.order p.1.1.groupParameters)) • p.1.1.leftPublic)))
          (encPair (encPair F.encDDHInput encNat) encNat) encBits :=
        F.computableInPolyTime_encode_natCast_smul hpd hpc hmid
      have hdh : ComputableInPolyTime
          (fun p : (F.DDHInput × ℕ) × ℕ ↦
            (⟨p.1.1.groupParameters, p.1.1.leftPublic, p.1.1.rightPublic⟩ : F.DHTranscript))
          (encPair (encPair F.encDDHInput encNat) encNat) F.encDHTranscript := by fun_prop
      exact hdh.prod (hpb'.prod (hpc.prod (hmid.prod hpost)))
    have hview : ComputableInPolyTime
        (fun p : (F.DDHInput × ℕ) × ℕ ↦
          let x := p.1.1
          let b' := p.1.2
          let c := p.2
          let mid := (b' : ZMod (F.order x.groupParameters)) • x.leftPublic
          let post := (c : ZMod (F.order x.groupParameters)) • mid
          (⟨⟨⟨x.groupParameters, x.leftPublic, x.rightPublic⟩, b', c, mid, post⟩,
            x.candidateShared⟩ : View (JoinBackwardTranscript F) (fun t ↦ F.DHKey t.preJoin)))
        (encPair (encPair F.encDDHInput encNat) encNat)
        (encView (encJoinBackwardTranscript F) (fun t ↦ F.encDHKey t.preJoin)) := by
      refine encView_mk_polyTime (encJoinBackwardTranscript F) (fun t ↦ F.encDHKey t.preJoin) htr ?_
      have hcand : ComputableInPolyTime
          (fun p : (F.DDHInput × ℕ) × ℕ ↦
            F.encode p.1.1.groupParameters p.1.1.candidateShared)
          (encPair (encPair F.encDDHInput encNat) encNat) encBits := by fun_prop
      exact hcand
    have hsec : ComputableInPolyTime (fun p : (F.DDHInput × ℕ) × ℕ ↦ p.1.1.secParam)
        (encPair (encPair F.encDDHInput encNat) encNat) encUnary := by fun_prop
    exact hsec.prod hview
  exact (F.isPPTOn_sampleExp hn hd).bind_with
    ((F.isPPTOn_sampleExp (hn.comp hfst₁) (hd.comp hfst₁)).bind_with
      (IsPPTOn.preprocess hA hprep))

/-- **Backward Secrecy under DDH (`paper.md` Sections III.C.1 & III.F.2)**:
If `F.DDH setup` holds, no uniform strict PPT newly joined member can distinguish the pre-join
group key `K_old` from an independent uniform group element, even given the entire post-join
transcript, its own secret key `c`, and the controller's refreshed secret `b'`. -/
theorem DDH.joinBackwardSecrecy_eavSecure {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) :
    (joinBackwardSecrecyProtocol F setup).EavSecure (encJoinBackwardTranscript F)
      (fun t ↦ F.encDHKey t.preJoin) (fun _ t ↦ F.dhIdealKey t.preJoin) := by
  intro adversary hA
  have hreal : ∀ n, (joinBackwardSecrecyProtocol F setup).realGame adversary n =
      F.ddhRealGame setup (joinBackwardToDDH F adversary) n := by
    intro n
    rw [ddhRealGame, Game.withSetup]
    simp only [KeyExchange.realGame, joinBackwardSecrecyProtocol, Game.withSetup,
      KeyExchange.realView, joinBackwardExecution, eval_ddhRealExperiment, joinBackwardToDDH,
      pmf_norm, smul_smul]
  have hideal : ∀ n,
      (joinBackwardSecrecyProtocol F setup).idealGame (fun _ t ↦ F.dhIdealKey t.preJoin)
        adversary n =
      F.ddhRandomGame setup (joinBackwardToDDH F adversary) n := by
    intro n
    rw [ddhRandomGame, Game.withSetup]
    simp only [KeyExchange.idealGame, joinBackwardSecrecyProtocol, Game.withSetup,
      KeyExchange.idealView, joinBackwardExecution, PrimeOrderGroupFamily.dhIdealKey,
      eval_ddhRandomExperiment, joinBackwardToDDH, pmf_norm]
    refine congrArg (PMF.bind (setup n)) (funext fun d ↦ ?_)
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (F.order d)))) (funext fun a ↦ ?_)
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (F.order d)))) (funext fun b ↦ ?_)
    simp_rw [PMF.bind_comm ((F.sampleExp n d).eval) (PMF.uniformOfFintype (ZMod (F.order d)))]
  simpa only [hreal, hideal] using hDDH _ (isPPT_joinBackwardToDDH hA)

/-! ## Forward Secrecy on Member Leave (`paper.md` Sections III.C.2 & III.F.3) -/

/-- Transcript and pre-leave knowledge retained by a departed member after Member Leave
(`paper.md` Sections III.C.2 and III.F.3): the post-leave public shares
`postLeave = (d, a • g, d' • g)`, the departed member's own secret exponent `c`, and the exact
pre-leave group key `preLeaveKey = (c : ZMod q) • (a • g)`. -/
@[ext]
structure LeaveForwardTranscript (F : PrimeOrderGroupFamily) where
  /-- Post-leave Diffie–Hellman public shares `(d, a • g, d' • g)`. -/
  postLeave : F.DHTranscript
  /-- Departed member's own private exponent `c`. -/
  departedExp : ℕ
  /-- Exact pre-leave group key `(c : ZMod q) • postLeave.aliceShare` known to the departed user. -/
  preLeaveKey : F.Carrier postLeave.groupParameters

/-- Canonical binary encoding of `LeaveForwardTranscript F`. -/
def encLeaveForwardTranscript (F : PrimeOrderGroupFamily) :
    LeaveForwardTranscript F ↪ List Bool where
  toFun t :=
    encPair F.encDHTranscript (encPair encNat encBits)
      (t.postLeave, t.departedExp, F.encode t.postLeave.groupParameters t.preLeaveKey)
  inj' := by
    intro t₁ t₂ h
    have hp := (encPair F.encDHTranscript (encPair encNat encBits)).injective h
    rcases t₁ with ⟨p₁, c₁, k₁⟩
    rcases t₂ with ⟨p₂, c₂, k₂⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, hk⟩
    have hk' := F.encode_injective p₁.groupParameters hk
    subst hk'
    rfl

/-- Execution law for the Member Leave forward-secrecy game in group `d`: surviving members hold
uniform secret `a` and refreshed sponsor secret `d'`, agreeing on post-leave key `(a * d') • g`;
the departed member held exponent `c` (sampled via `F.sampleExp n d`) and knew
`K_old = c • (a • g)`. -/
noncomputable def leaveForwardExecution (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    PMF (KeyExchange.Outcome (LeaveForwardTranscript F) (fun t ↦ F.DHKey t.postLeave)) := do
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let d' ← PMF.uniformOfFintype (ZMod (F.order d))
  let c ← (F.sampleExp n d).eval
  let hA := a • F.generator d
  let hD := d' • F.generator d
  let oldKey := (c : ZMod (F.order d)) • hA
  return {
    transcript := ⟨⟨d, hA, hD⟩, c, oldKey⟩
    aliceKey := a • hD
    bobKey := d' • hA }

/-- Key-exchange formulation of Member Leave forward secrecy (`paper.md` Sections III.C.2 and
III.F.3): the departed member retains its secret `c`, the pre-leave key `K_old`, and the post-leave
broadcast shares, and is challenged on the post-leave key `K_new`. -/
noncomputable def leaveForwardSecrecyProtocol (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) :
    KeyExchange (LeaveForwardTranscript F) (fun t ↦ F.DHKey t.postLeave) where
  execute n := (setup n).bind (leaveForwardExecution F n)

/-- Surviving honest parties always agree on the post-leave group key `K_new`. -/
theorem leaveForwardSecrecyProtocol_correct (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) :
    (leaveForwardSecrecyProtocol F setup).Correct := by
  intro n outcome h
  supp_cases h [leaveForwardSecrecyProtocol, leaveForwardExecution] with
    ⟨d, -, a, d', c, -, rfl⟩
  dsimp only
  rw [smul_smul, smul_smul, mul_comm d' a]

/-- Reduction turning any forward-secrecy eavesdropper on Member Leave into a DDH distinguisher
by simulating the departed member's secret `c` and pre-leave key `c • u`. -/
noncomputable def leaveForwardToDDH (F : PrimeOrderGroupFamily)
    (adversary : Eavesdropper (LeaveForwardTranscript F) (fun t ↦ F.DHKey t.postLeave)) :
    F.DDHDistinguisher :=
  fun n d u v w ↦ do
    let c ← F.sampleExp n d
    let oldKey := (c : ZMod (F.order d)) • u
    adversary n ⟨⟨⟨d, u, v⟩, c, oldKey⟩, w⟩

private theorem isPPT_leaveForwardToDDH {F : PrimeOrderGroupFamily}
    {adversary : Eavesdropper (LeaveForwardTranscript F) (fun t ↦ F.DHKey t.postLeave)}
    (hA : adversary.IsPPT (encLeaveForwardTranscript F) (fun t ↦ F.encDHKey t.postLeave)) :
    (leaveForwardToDDH F adversary).IsPPT := by
  unfold DDHDistinguisher.IsPPT leaveForwardToDDH
  have hn : ComputableInPolyTime (fun x : F.DDHInput ↦ x.secParam) F.encDDHInput encUnary := by
    fun_prop
  have hd : ComputableInPolyTime (fun x : F.DDHInput ↦ x.groupParameters)
      F.encDDHInput F.encDesc := by fun_prop
  have hprep : ComputableInPolyTime
      (fun p : F.DDHInput × ℕ ↦
        let x := p.1
        let c := p.2
        let oldKey := (c : ZMod (F.order x.groupParameters)) • x.leftPublic
        (x.secParam, (⟨⟨⟨x.groupParameters, x.leftPublic, x.rightPublic⟩, c, oldKey⟩,
          x.candidateShared⟩ : View (LeaveForwardTranscript F) (fun t ↦ F.DHKey t.postLeave))))
      (encPair F.encDDHInput encNat)
      (encEavInput (encLeaveForwardTranscript F) (fun t ↦ F.encDHKey t.postLeave)) := by
    have htr : ComputableInPolyTime
        (fun p : F.DDHInput × ℕ ↦
          let x := p.1
          let c := p.2
          let oldKey := (c : ZMod (F.order x.groupParameters)) • x.leftPublic
          (⟨⟨x.groupParameters, x.leftPublic, x.rightPublic⟩, c, oldKey⟩ :
            LeaveForwardTranscript F))
        (encPair F.encDDHInput encNat) (encLeaveForwardTranscript F) := by
      refine ComputableInPolyTime.of_enc_eq
        (encMid := encPair F.encDHTranscript (encPair encNat encBits))
        (f := fun p : F.DDHInput × ℕ ↦
          let x := p.1
          let c := p.2
          let oldKey := (c : ZMod (F.order x.groupParameters)) • x.leftPublic
          (⟨x.groupParameters, x.leftPublic, x.rightPublic⟩, c,
            F.encode x.groupParameters oldKey))
        ?_ (fun _ ↦ rfl)
      have hpd : ComputableInPolyTime (fun p : F.DDHInput × ℕ ↦ p.1.groupParameters)
          (encPair F.encDDHInput encNat) F.encDesc := by fun_prop
      have hpu : ComputableInPolyTime
          (fun p : F.DDHInput × ℕ ↦ F.encode p.1.groupParameters p.1.leftPublic)
          (encPair F.encDDHInput encNat) encBits := by fun_prop
      have hpc : ComputableInPolyTime (fun p : F.DDHInput × ℕ ↦ p.2)
          (encPair F.encDDHInput encNat) encNat := by fun_prop
      have hold : ComputableInPolyTime
          (fun p : F.DDHInput × ℕ ↦
            F.encode p.1.groupParameters
              ((p.2 : ZMod (F.order p.1.groupParameters)) • p.1.leftPublic))
          (encPair F.encDDHInput encNat) encBits :=
        F.computableInPolyTime_encode_natCast_smul hpd hpc hpu
      have hdh : ComputableInPolyTime
          (fun p : F.DDHInput × ℕ ↦
            (⟨p.1.groupParameters, p.1.leftPublic, p.1.rightPublic⟩ : F.DHTranscript))
          (encPair F.encDDHInput encNat) F.encDHTranscript := by fun_prop
      exact hdh.prod (hpc.prod hold)
    have hview : ComputableInPolyTime
        (fun p : F.DDHInput × ℕ ↦
          let x := p.1
          let c := p.2
          let oldKey := (c : ZMod (F.order x.groupParameters)) • x.leftPublic
          (⟨⟨⟨x.groupParameters, x.leftPublic, x.rightPublic⟩, c, oldKey⟩,
            x.candidateShared⟩ : View (LeaveForwardTranscript F) (fun t ↦ F.DHKey t.postLeave)))
        (encPair F.encDDHInput encNat)
        (encView (encLeaveForwardTranscript F) (fun t ↦ F.encDHKey t.postLeave)) := by
      refine encView_mk_polyTime (encLeaveForwardTranscript F) (fun t ↦ F.encDHKey t.postLeave)
        htr ?_
      have hcand : ComputableInPolyTime
          (fun p : F.DDHInput × ℕ ↦ F.encode p.1.groupParameters p.1.candidateShared)
          (encPair F.encDDHInput encNat) encBits := by fun_prop
      exact hcand
    have hsec : ComputableInPolyTime (fun p : F.DDHInput × ℕ ↦ p.1.secParam)
        (encPair F.encDDHInput encNat) encUnary := by fun_prop
    exact hsec.prod hview
  exact (F.isPPTOn_sampleExp hn hd).bind_with (IsPPTOn.preprocess hA hprep)

/-- **Forward Secrecy under DDH (`paper.md` Sections III.C.2 & III.F.3)**:
If `F.DDH setup` holds, no uniform strict PPT departed member can distinguish the post-leave
group key `K_new` from an independent uniform group element, even given its own secret key `c`,
the pre-leave group key `K_old`, and the complete post-leave broadcast transcript. -/
theorem DDH.leaveForwardSecrecy_eavSecure {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) :
    (leaveForwardSecrecyProtocol F setup).EavSecure (encLeaveForwardTranscript F)
      (fun t ↦ F.encDHKey t.postLeave) (fun _ t ↦ F.dhIdealKey t.postLeave) := by
  intro adversary hA
  have hreal : ∀ n, (leaveForwardSecrecyProtocol F setup).realGame adversary n =
      F.ddhRealGame setup (leaveForwardToDDH F adversary) n := by
    intro n
    rw [ddhRealGame, Game.withSetup]
    simp only [KeyExchange.realGame, leaveForwardSecrecyProtocol, Game.withSetup,
      KeyExchange.realView, leaveForwardExecution, eval_ddhRealExperiment, leaveForwardToDDH,
      pmf_norm, smul_smul]
  have hideal : ∀ n,
      (leaveForwardSecrecyProtocol F setup).idealGame (fun _ t ↦ F.dhIdealKey t.postLeave)
        adversary n =
      F.ddhRandomGame setup (leaveForwardToDDH F adversary) n := by
    intro n
    rw [ddhRandomGame, Game.withSetup]
    simp only [KeyExchange.idealGame, leaveForwardSecrecyProtocol, Game.withSetup,
      KeyExchange.idealView, leaveForwardExecution, PrimeOrderGroupFamily.dhIdealKey,
      eval_ddhRandomExperiment, leaveForwardToDDH, pmf_norm]
    refine congrArg (PMF.bind (setup n)) (funext fun d ↦ ?_)
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (F.order d)))) (funext fun a ↦ ?_)
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (F.order d)))) (funext fun d' ↦ ?_)
    rw [PMF.bind_comm ((F.sampleExp n d).eval) (PMF.uniformOfFintype (ZMod (F.order d)))]
  simpa only [hreal, hideal] using hDDH _ (isPPT_leaveForwardToDDH hA)

/-! ## Two-Level Regional/Outer Key Separation (`paper.md:143`) -/

/-- Transcript compromising an entire subgroup's GDH secrets `(x₁, x₂)` and regional key `K_R`
alongside the outer group's public Diffie–Hellman transcript `outer = (d, a • g, b • g)`. -/
@[ext]
structure TwoLevelSeparationTranscript (F : PrimeOrderGroupFamily) where
  /-- Outer-group Diffie–Hellman public shares `(d, a • g, b • g)`. -/
  outer : F.DHTranscript
  /-- Compromised subgroup member 1 secret exponent `x₁`. -/
  subgroupExp₁ : ℕ
  /-- Compromised subgroup member 2 secret exponent `x₂`. -/
  subgroupExp₂ : ℕ
  /-- Compromised subgroup regional key `K_R = x₂ • (x₁ • g)`. -/
  regionalKey : F.Carrier outer.groupParameters

/-- Canonical binary encoding of `TwoLevelSeparationTranscript F`. -/
def encTwoLevelSeparationTranscript (F : PrimeOrderGroupFamily) :
    TwoLevelSeparationTranscript F ↪ List Bool where
  toFun t :=
    encPair F.encDHTranscript (encPair encNat (encPair encNat encBits))
      (t.outer, t.subgroupExp₁, t.subgroupExp₂,
        F.encode t.outer.groupParameters t.regionalKey)
  inj' := by
    intro t₁ t₂ h
    have hp := (encPair F.encDHTranscript (encPair encNat (encPair encNat encBits))).injective h
    rcases t₁ with ⟨o₁, x₁, y₁, r₁⟩
    rcases t₂ with ⟨o₂, x₂, y₂, r₂⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, rfl, hr⟩
    have hr' := F.encode_injective o₁.groupParameters hr
    subst hr'
    rfl

/-- Execution law for two-level regional/outer key separation (`paper.md:143`): independent outer
secrets `(a, b)` establish `K_G = (a * b) • g` while a subgroup establishes `K_R` from fresh
independent secrets `(x₁, x₂)` (compromised in full to the adversary). -/
noncomputable def twoLevelOuterKeyExecution (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    PMF (KeyExchange.Outcome (TwoLevelSeparationTranscript F) (fun t ↦ F.DHKey t.outer)) := do
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let b ← PMF.uniformOfFintype (ZMod (F.order d))
  let x₁ ← (F.sampleExp n d).eval
  let x₂ ← (F.sampleExp n d).eval
  let hA := a • F.generator d
  let hB := b • F.generator d
  let kR := (x₂ : ZMod (F.order d)) • ((x₁ : ZMod (F.order d)) • F.generator d)
  return {
    transcript := ⟨⟨d, hA, hB⟩, x₁, x₂, kR⟩
    aliceKey := a • hB
    bobKey := b • hA }

/-- Two-level key-separation protocol (`paper.md:143`): tests whether full compromise of a
subgroup's regional key `K_R` and private exponents leaks information about `K_G`. -/
noncomputable def twoLevelOuterKeyProtocol (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) :
    KeyExchange (TwoLevelSeparationTranscript F) (fun t ↦ F.DHKey t.outer) where
  execute n := (setup n).bind (twoLevelOuterKeyExecution F n)

/-- Honest outer gateways always agree on the outer group key `K_G`. -/
theorem twoLevelOuterKeyProtocol_correct (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) :
    (twoLevelOuterKeyProtocol F setup).Correct := by
  intro n outcome h
  supp_cases h [twoLevelOuterKeyProtocol, twoLevelOuterKeyExecution] with
    ⟨d, -, a, b, x₁, -, x₂, -, rfl⟩
  dsimp only
  rw [smul_smul, smul_smul, mul_comm b a]

/-- Reduction turning any adversary against `twoLevelOuterKeyProtocol` into a DDH distinguisher. -/
noncomputable def twoLevelToDDH (F : PrimeOrderGroupFamily)
    (adversary : Eavesdropper (TwoLevelSeparationTranscript F) (fun t ↦ F.DHKey t.outer)) :
    F.DDHDistinguisher :=
  fun n d u v w ↦ do
    let x₁ ← F.sampleExp n d
    let x₂ ← F.sampleExp n d
    let kR := (x₂ : ZMod (F.order d)) • ((x₁ : ZMod (F.order d)) • F.generator d)
    adversary n ⟨⟨⟨d, u, v⟩, x₁, x₂, kR⟩, w⟩

private theorem isPPT_twoLevelToDDH {F : PrimeOrderGroupFamily}
    {adversary : Eavesdropper (TwoLevelSeparationTranscript F) (fun t ↦ F.DHKey t.outer)}
    (hA : adversary.IsPPT (encTwoLevelSeparationTranscript F) (fun t ↦ F.encDHKey t.outer)) :
    (twoLevelToDDH F adversary).IsPPT := by
  unfold DDHDistinguisher.IsPPT twoLevelToDDH
  have hn : ComputableInPolyTime (fun x : F.DDHInput ↦ x.secParam) F.encDDHInput encUnary := by
    fun_prop
  have hd : ComputableInPolyTime (fun x : F.DDHInput ↦ x.groupParameters)
      F.encDDHInput F.encDesc := by fun_prop
  have hfst₁ : ComputableInPolyTime (Prod.fst : F.DDHInput × ℕ → F.DDHInput)
      (encPair F.encDDHInput encNat) F.encDDHInput := .fst _ _
  have hprep : ComputableInPolyTime
      (fun p : (F.DDHInput × ℕ) × ℕ ↦
        let x := p.1.1
        let x₁ := p.1.2
        let x₂ := p.2
        let kR := (x₂ : ZMod (F.order x.groupParameters)) •
          ((x₁ : ZMod (F.order x.groupParameters)) • F.generator x.groupParameters)
        (x.secParam, (⟨⟨⟨x.groupParameters, x.leftPublic, x.rightPublic⟩, x₁, x₂, kR⟩,
          x.candidateShared⟩ :
          View (TwoLevelSeparationTranscript F) (fun t ↦ F.DHKey t.outer))))
      (encPair (encPair F.encDDHInput encNat) encNat)
      (encEavInput (encTwoLevelSeparationTranscript F) (fun t ↦ F.encDHKey t.outer)) := by
    have htr : ComputableInPolyTime
        (fun p : (F.DDHInput × ℕ) × ℕ ↦
          let x := p.1.1
          let x₁ := p.1.2
          let x₂ := p.2
          let kR := (x₂ : ZMod (F.order x.groupParameters)) •
            ((x₁ : ZMod (F.order x.groupParameters)) • F.generator x.groupParameters)
          (⟨⟨x.groupParameters, x.leftPublic, x.rightPublic⟩, x₁, x₂, kR⟩ :
            TwoLevelSeparationTranscript F))
        (encPair (encPair F.encDDHInput encNat) encNat)
        (encTwoLevelSeparationTranscript F) := by
      refine ComputableInPolyTime.of_enc_eq
        (encMid := encPair F.encDHTranscript (encPair encNat (encPair encNat encBits)))
        (f := fun p : (F.DDHInput × ℕ) × ℕ ↦
          let x := p.1.1
          let x₁ := p.1.2
          let x₂ := p.2
          let kR := (x₂ : ZMod (F.order x.groupParameters)) •
            ((x₁ : ZMod (F.order x.groupParameters)) • F.generator x.groupParameters)
          (⟨x.groupParameters, x.leftPublic, x.rightPublic⟩, x₁, x₂,
            F.encode x.groupParameters kR))
        ?_ (fun _ ↦ rfl)
      have hpd : ComputableInPolyTime (fun p : (F.DDHInput × ℕ) × ℕ ↦ p.1.1.groupParameters)
          (encPair (encPair F.encDDHInput encNat) encNat) F.encDesc := by fun_prop
      have hgen : ComputableInPolyTime
          (fun p : (F.DDHInput × ℕ) × ℕ ↦
            F.encode p.1.1.groupParameters (F.generator p.1.1.groupParameters))
          (encPair (encPair F.encDDHInput encNat) encNat) encBits :=
        F.computableInPolyTime_encode_generator hpd
      have hpx₁ : ComputableInPolyTime (fun p : (F.DDHInput × ℕ) × ℕ ↦ p.1.2)
          (encPair (encPair F.encDDHInput encNat) encNat) encNat := by fun_prop
      have hpx₂ : ComputableInPolyTime (fun p : (F.DDHInput × ℕ) × ℕ ↦ p.2)
          (encPair (encPair F.encDDHInput encNat) encNat) encNat := by fun_prop
      have hx₁g : ComputableInPolyTime
          (fun p : (F.DDHInput × ℕ) × ℕ ↦
            F.encode p.1.1.groupParameters
              ((p.1.2 : ZMod (F.order p.1.1.groupParameters)) •
                F.generator p.1.1.groupParameters))
          (encPair (encPair F.encDDHInput encNat) encNat) encBits :=
        F.computableInPolyTime_encode_natCast_smul hpd hpx₁ hgen
      have hkR : ComputableInPolyTime
          (fun p : (F.DDHInput × ℕ) × ℕ ↦
            F.encode p.1.1.groupParameters
              ((p.2 : ZMod (F.order p.1.1.groupParameters)) •
                ((p.1.2 : ZMod (F.order p.1.1.groupParameters)) •
                  F.generator p.1.1.groupParameters)))
          (encPair (encPair F.encDDHInput encNat) encNat) encBits :=
        F.computableInPolyTime_encode_natCast_smul hpd hpx₂ hx₁g
      have hdh : ComputableInPolyTime
          (fun p : (F.DDHInput × ℕ) × ℕ ↦
            (⟨p.1.1.groupParameters, p.1.1.leftPublic, p.1.1.rightPublic⟩ : F.DHTranscript))
          (encPair (encPair F.encDDHInput encNat) encNat) F.encDHTranscript := by fun_prop
      exact hdh.prod (hpx₁.prod (hpx₂.prod hkR))
    have hview : ComputableInPolyTime
        (fun p : (F.DDHInput × ℕ) × ℕ ↦
          let x := p.1.1
          let x₁ := p.1.2
          let x₂ := p.2
          let kR := (x₂ : ZMod (F.order x.groupParameters)) •
            ((x₁ : ZMod (F.order x.groupParameters)) • F.generator x.groupParameters)
          (⟨⟨⟨x.groupParameters, x.leftPublic, x.rightPublic⟩, x₁, x₂, kR⟩,
            x.candidateShared⟩ :
            View (TwoLevelSeparationTranscript F) (fun t ↦ F.DHKey t.outer)))
        (encPair (encPair F.encDDHInput encNat) encNat)
        (encView (encTwoLevelSeparationTranscript F) (fun t ↦ F.encDHKey t.outer)) := by
      refine encView_mk_polyTime (encTwoLevelSeparationTranscript F)
        (fun t ↦ F.encDHKey t.outer) htr ?_
      have hcand : ComputableInPolyTime
          (fun p : (F.DDHInput × ℕ) × ℕ ↦
            F.encode p.1.1.groupParameters p.1.1.candidateShared)
          (encPair (encPair F.encDDHInput encNat) encNat) encBits := by fun_prop
      exact hcand
    have hsec : ComputableInPolyTime (fun p : (F.DDHInput × ℕ) × ℕ ↦ p.1.1.secParam)
        (encPair (encPair F.encDDHInput encNat) encNat) encUnary := by fun_prop
    exact hsec.prod hview
  exact (F.isPPTOn_sampleExp hn hd).bind_with
    ((F.isPPTOn_sampleExp (hn.comp hfst₁) (hd.comp hfst₁)).bind_with
      (IsPPTOn.preprocess hA hprep))

/-- **Two-Level Key Separation under DDH (`paper.md:143`)**:
If `F.DDH setup` holds, compromising an entire subgroup's private exponents `(x₁, x₂)` and
regional key `K_R` gives no uniform strict PPT adversary non-negligible advantage in distinguishing
the outer group key `K_G` from a uniform random group element. -/
theorem DDH.twoLevelOuterKey_eavSecure {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.DDH setup) :
    (twoLevelOuterKeyProtocol F setup).EavSecure (encTwoLevelSeparationTranscript F)
      (fun t ↦ F.encDHKey t.outer) (fun _ t ↦ F.dhIdealKey t.outer) := by
  intro adversary hA
  have hreal : ∀ n, (twoLevelOuterKeyProtocol F setup).realGame adversary n =
      F.ddhRealGame setup (twoLevelToDDH F adversary) n := by
    intro n
    rw [ddhRealGame, Game.withSetup]
    simp only [KeyExchange.realGame, twoLevelOuterKeyProtocol, Game.withSetup,
      KeyExchange.realView, twoLevelOuterKeyExecution, eval_ddhRealExperiment, twoLevelToDDH,
      pmf_norm, smul_smul]
  have hideal : ∀ n,
      (twoLevelOuterKeyProtocol F setup).idealGame (fun _ t ↦ F.dhIdealKey t.outer)
        adversary n =
      F.ddhRandomGame setup (twoLevelToDDH F adversary) n := by
    intro n
    rw [ddhRandomGame, Game.withSetup]
    simp only [KeyExchange.idealGame, twoLevelOuterKeyProtocol, Game.withSetup,
      KeyExchange.idealView, twoLevelOuterKeyExecution, PrimeOrderGroupFamily.dhIdealKey,
      eval_ddhRandomExperiment, twoLevelToDDH, pmf_norm]
    refine congrArg (PMF.bind (setup n)) (funext fun d ↦ ?_)
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (F.order d)))) (funext fun a ↦ ?_)
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (F.order d)))) (funext fun b ↦ ?_)
    simp_rw [PMF.bind_comm ((F.sampleExp n d).eval) (PMF.uniformOfFintype (ZMod (F.order d)))]
  simpa only [hreal, hideal] using hDDH _ (isPPT_twoLevelToDDH hA)

end Papers.arxiv_1007_0087
