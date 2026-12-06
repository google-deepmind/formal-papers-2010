module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaustuv Chaudhuri, "Classical and
   Intuitionistic Subexponential Logics are Equally Expressive", arXiv:1006.3134v1,
   https://arxiv.org/abs/1006.3134. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1006_3134.ClassicalToIntuitionistic
public import Papers.arxiv_1006_3134.IntuitionisticToClassicalBase

/-!
# Focal Adequacy of Intuitionistic in Classical Subexponential Logic (Theorem 17, Corollary 18)

This module completes Section 4.2 of the paper (`main.tex:1416-1572`):

1. **Synthetic-rule bijection and Theorem 17 (`main.tex:1416-1420`)**: lifts `iFocusREquivC`
   and `iFocusLEquivC` to `iSynthRuleEquivC`, proves `islToCslFocallyAdequateAnyLin` (for any
   target working zone `lin₀`) and `islToCslFocallyAdequate` (for literal `splitSig`), together
   with open-derivation, closed-proof, global, and raw-calculus adequacy.
2. **Signature-isomorphism transport for CSL**: proves that any `SigIso sig₁ sig₂` induces a
   focally adequate bijection on classical synthetic rules (`cslSigIsoFocallyAdequate`).
3. **Corollary 18 (`main.tex:1551-1571`)**: composes `islToCslFocallyAdequateAnyLin`
   at working zone `(l, r)` with `splitSigRightClIsoLL : SigIso (splitSigRight clSig) llSig` to
   obtain a focally adequate encoding of intuitionistic logic (`clSig`) directly into classical
   linear logic (`llSig`).
4. **Mutual expressivity composition and concrete witnesses**: composes Sections 3.1 and 3.2
   (`focallyAdequateComp`) and gives concrete non-degenerate provability and unprovability
   witnesses for Corollary 18.

## Main results

- `islToCslFocallyAdequateAnyLin`, `islToCslFocallyAdequate`: Theorem 17
  (`main.tex:1416-1420`).
- `islToCslOpenDerivEquiv`, `islToCslSynthProofEquiv`, `islToCsl_globallyAdequate`,
  `islToCsl_rawProof_iff`: adequacy hierarchy for Theorem 17.
- `cslSigIsoFocallyAdequate`: signature-isomorphism invariance of CSL synthetic rules.
- `ilInCllFocallyAdequate`, `ilInCllOpenDerivEquiv`, `ilInCllSynthProofEquiv`,
  `il_in_cll_globallyAdequate`, `il_in_cll_rawProof_iff`: Corollary 18
  (`main.tex:1551-1571`).
- `cslViaIslFocallyAdequate`, `islViaCslFocallyAdequate`: round-trip expressivity.
- `il_in_cll_identity_witness`, `il_in_cll_atomic_unprovable_witness`: concrete non-degenerate
  witnesses for Corollary 18.
-/

public section

namespace Papers.arxiv_1006_3134

universe u u' v w

/-! ### Synthetic rule bijection and Theorem 17 (`main.tex:1416-1546`) -/

section MainTheorem

variable {sig : SubexpSig.{u}} {lin₀ : sig.Z × SplitSide} {PA : Type v} {NA : Type w}

/-- Helper casting `CFocusL` along equalities on its left context and focused formula. -/
@[expose] public def castCFocusL
    {Γ₁ Γ₂ : List ((sig.Z × SplitSide) × CNPlus (sig.Z × SplitSide) PA NA)}
    {N₁ N₂ : CNeg (sig.Z × SplitSide) PA NA}
    {Δ : List ((sig.Z × SplitSide) × CPMinus (sig.Z × SplitSide) PA NA)}
    (hΓ : Γ₁ = Γ₂) (hN : N₁ = N₂)
    (d : CFocusL (splitSigWithLin sig lin₀) Γ₁ N₁ Δ) :
    CFocusL (splitSigWithLin sig lin₀) Γ₂ N₂ Δ := by
  cases hΓ; cases hN; exact d

/-- Helper decoding `CSynthRule.rdr` on a singleton right-form context `[trRPEntry (y, Q)]`. -/
@[expose] public def i2cSynthRuleFromCRdr {Γ : List (sig.Z × INPlus sig.Z PA NA)} {y : sig.Z}
    {Δ' : List ((sig.Z × SplitSide) × CPMinus (sig.Z × SplitSide) PA NA)} :
    ∀ {w : sig.Z × SplitSide} {P' : CPos (sig.Z × SplitSide) PA NA} {Q : IPMinus sig.Z PA NA},
      Select (w, CPMinus.pos P') [trRPEntry sig (y, Q)] Δ' →
      CFocusR (splitSigWithLin sig lin₀) (trLPList sig Γ) P' Δ' →
      ISynthRule sig ⟨Γ, (y, Q)⟩
  | _, _, .pos P, .here _, d => .dr (i2cFocusRFromC P d)
  | _, _, .pos _, .there _ s, _ => nomatch s
  | _, _, .natom _, .there _ s, _ => nomatch s

/-- Helper ruling out `CSynthRule.udr` on `[trRPEntry (y, Q)]` (since `(y, .right) ∉ Û`). -/
public theorem i2cSynthRuleFromC_udr {y : sig.Z} :
    ∀ {w : sig.Z × SplitSide} {P' : CPos (sig.Z × SplitSide) PA NA} {Q : IPMinus sig.Z PA NA},
      MemT (w, CPMinus.pos P') [trRPEntry sig (y, Q)] →
      w ∈ (splitSigWithLin sig lin₀).unr → False
  | _, _, .pos _, .here _, hu => not_unr_right y hu
  | _, _, .pos _, .there _ m, _ => nomatch m
  | _, _, .natom _, .there _ m, _ => nomatch m

/-- Forward map from intuitionistic synthetic rules on `S` to classical synthetic rules on
`encIslToCslNeutralWithLin sig lin₀ S`. -/
@[expose] public def i2cSynthRuleToC {S : INeutral sig PA NA} :
    ISynthRule sig S →
    CSynthRule (splitSigWithLin sig lin₀) (encIslToCslNeutralWithLin sig lin₀ S)
  | .dr (z := y) d =>
      .rdr (.here []) (not_unr_right y) (i2cFocusRToC d)
  | .rdl sel hr d =>
      .rdl (sel.map (trLPEntry sig)) (fun hu ↦ hr ((unr_left_iff _).mp hu)) (i2cFocusLToC d)
  | .udl mem hu d =>
      .udl (mem.map (trLPEntry sig)) ((unr_left_iff _).mpr hu) (i2cFocusLToC d)

/-- Helper decoding classical synthetic rules on `⟨trLPList sig Γ, [trRPEntry sig (y, Q)]⟩`. -/
@[expose] public def i2cSynthRuleFromCAux (Γ : List (sig.Z × INPlus sig.Z PA NA))
    (y : sig.Z) (Q : IPMinus sig.Z PA NA) :
    CSynthRule (splitSigWithLin sig lin₀) ⟨trLPList sig Γ, [trRPEntry sig (y, Q)]⟩ →
    ISynthRule sig ⟨Γ, (y, Q)⟩
  | .rdr sel _ d => i2cSynthRuleFromCRdr (lin₀ := lin₀) sel d
  | .udr mem hu _ => False.elim (i2cSynthRuleFromC_udr (lin₀ := lin₀) mem hu)
  | .rdl sel hr d =>
      let res := selNegFromTrLP sel
      have hhr : res.1 ∉ sig.unr :=
        fun hu ↦ hr (res.2.2.2.2.1.down ▸ (unr_left_iff _).mpr hu)
      let d' := castCFocusL res.2.2.2.2.2.2.down res.2.2.2.2.2.1.down d
      .rdl res.2.2.2.1 hhr (i2cFocusLFromC res.2.1 d')
  | .udl mem hu d =>
      let res := memNegFromTrLP mem
      have hhu : res.1 ∈ sig.unr :=
        (unr_left_iff _).mp (res.2.2.2.1.down ▸ hu)
      let d' := castCFocusL rfl res.2.2.2.2.down d
      .udl res.2.2.1 hhu (i2cFocusLFromC res.2.1 d')

/-- Backward map from classical synthetic rules on `encIslToCslNeutralWithLin sig lin₀ S` to
intuitionistic synthetic rules on `S`. -/
public def i2cSynthRuleFromC :
    {S : INeutral sig PA NA} →
      CSynthRule (splitSigWithLin sig lin₀) (encIslToCslNeutralWithLin sig lin₀ S) →
      ISynthRule sig S
  | ⟨Γ, (y, Q)⟩, rule => i2cSynthRuleFromCAux Γ y Q rule

private theorem i2c_left_inv_rdl_aux {Γ Γ' : List (sig.Z × INPlus sig.Z PA NA)}
    {y : sig.Z} {Q : IPMinus sig.Z PA NA} {r : sig.Z} {N : INeg sig.Z PA NA}
    {sel : Select (r, INPlus.neg N) Γ Γ'} {hr : r ∉ sig.unr} {d : IFocusL sig Γ' N (y, Q)}
    (res : Σ z M Γ₁, Select (z, INPlus.neg M) Γ Γ₁ ×
      PLift ((r, SplitSide.left) = (z, SplitSide.left)) ×
      PLift (trLF sig N = trLF sig M) ×
      PLift (trLPList sig Γ' = trLPList sig Γ₁))
    (hRes : res = ⟨r, N, Γ', sel, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩⟩)
    {hhr : res.1 ∉ sig.unr} :
    ISynthRule.rdl res.2.2.2.1 hhr
      (i2cFocusLFromC (lin₀ := lin₀) res.2.1
        (castCFocusL res.2.2.2.2.2.2.down res.2.2.2.2.2.1.down
          (i2cFocusLToC (lin₀ := lin₀) d))) = ISynthRule.rdl sel hr d := by
  subst hRes
  simp only [castCFocusL, i2cFocusL_left_inv]

private theorem i2c_left_inv_udl_aux {Γ : List (sig.Z × INPlus sig.Z PA NA)}
    {y : sig.Z} {Q : IPMinus sig.Z PA NA} {u : sig.Z} {N : INeg sig.Z PA NA}
    {mem : MemT (u, INPlus.neg N) Γ} {hu : u ∈ sig.unr} {d : IFocusL sig Γ N (y, Q)}
    (res : Σ z M, MemT (z, INPlus.neg M) Γ ×
      PLift ((u, SplitSide.left) = (z, SplitSide.left)) ×
      PLift (trLF sig N = trLF sig M))
    (hRes : res = ⟨u, N, mem, ⟨rfl⟩, ⟨rfl⟩⟩)
    {hhu : res.1 ∈ sig.unr} :
    ISynthRule.udl res.2.2.1 hhu
      (i2cFocusLFromC (lin₀ := lin₀) res.2.1
        (castCFocusL rfl res.2.2.2.2.down
          (i2cFocusLToC (lin₀ := lin₀) d))) = ISynthRule.udl mem hu d := by
  subst hRes
  simp only [castCFocusL, i2cFocusL_left_inv]

/-- Left inverse for `i2cSynthRuleToC` / `i2cSynthRuleFromC`. -/
public theorem i2cSynthRule_left_inv {S : INeutral sig PA NA} (r : ISynthRule sig S) :
    i2cSynthRuleFromC (lin₀ := lin₀) (i2cSynthRuleToC (lin₀ := lin₀) r) = r := by
  cases r with
  | @dr Γ y P d =>
      exact congrArg ISynthRule.dr (i2cFocusR_left_inv d)
  | @rdl Γ Γ' rhs z N sel hr d =>
      rcases rhs with ⟨y, Q⟩
      let s : Select ((z, SplitSide.left), CNPlus.neg (trLF sig N))
          (trLPList sig Γ) (trLPList sig Γ') := sel.map (trLPEntry sig)
      exact i2c_left_inv_rdl_aux (selNegFromTrLP s) (selNegFromTrLP_map sel)
  | @udl Γ rhs u N mem hu d =>
      rcases rhs with ⟨y, Q⟩
      let m : MemT ((u, SplitSide.left), CNPlus.neg (trLF sig N)) (trLPList sig Γ) :=
        mem.map (trLPEntry sig)
      exact i2c_left_inv_udl_aux (memNegFromTrLP m) (memNegFromTrLP_map mem)

private theorem i2c_right_inv_rdl_aux {Γ : List (sig.Z × INPlus sig.Z PA NA)}
    {y : sig.Z} {Q : IPMinus sig.Z PA NA}
    {w : sig.Z × SplitSide} {M : CNeg (sig.Z × SplitSide) PA NA}
    {ψ' : List ((sig.Z × SplitSide) × CNPlus (sig.Z × SplitSide) PA NA)}
    {sel : Select (w, CNPlus.neg M) (trLPList sig Γ) ψ'}
    {hr : w ∉ (splitSigWithLin sig lin₀).unr}
    {d : CFocusL (splitSigWithLin sig lin₀) ψ' M [trRPEntry sig (y, Q)]}
    (res : Σ z N Γ', Select (z, INPlus.neg N) Γ Γ' ×
      PLift (w = (z, SplitSide.left)) × PLift (M = trLF sig N) × PLift (ψ' = trLPList sig Γ'))
    (hRt : (⟨(res.1, SplitSide.left), trLF sig res.2.1, trLPList sig res.2.2.1,
      res.2.2.2.1.map (trLPEntry sig)⟩ :
      Σ w' M' l', Select (w', CNPlus.neg M') (trLPList sig Γ) l') = ⟨w, M, ψ', sel⟩)
    {hr' : (res.1, SplitSide.left) ∉ (splitSigWithLin sig lin₀).unr} :
    CSynthRule.rdl (sig := splitSigWithLin sig lin₀) (res.2.2.2.1.map (trLPEntry sig)) hr'
      (i2cFocusLToC (lin₀ := lin₀) (i2cFocusLFromC (lin₀ := lin₀) res.2.1
        (castCFocusL res.2.2.2.2.2.2.down res.2.2.2.2.2.1.down d))) =
      CSynthRule.rdl (sig := splitSigWithLin sig lin₀) sel hr d := by
  rcases res with ⟨z, N, Γ', s', ⟨hw⟩, ⟨hM⟩, ⟨hEq⟩⟩
  subst hw; subst hM; subst hEq
  cases hRt
  simp only [castCFocusL, i2cFocusL_right_inv]

private theorem i2c_right_inv_udl_aux {Γ : List (sig.Z × INPlus sig.Z PA NA)}
    {y : sig.Z} {Q : IPMinus sig.Z PA NA}
    {w : sig.Z × SplitSide} {M : CNeg (sig.Z × SplitSide) PA NA}
    {mem : MemT (w, CNPlus.neg M) (trLPList sig Γ)}
    {hu : w ∈ (splitSigWithLin sig lin₀).unr}
    {d : CFocusL (splitSigWithLin sig lin₀) (trLPList sig Γ) M [trRPEntry sig (y, Q)]}
    (res : Σ z N, MemT (z, INPlus.neg N) Γ ×
      PLift (w = (z, SplitSide.left)) × PLift (M = trLF sig N))
    (hRt : (⟨(res.1, SplitSide.left), trLF sig res.2.1, res.2.2.1.map (trLPEntry sig)⟩ :
      Σ w' M', MemT (w', CNPlus.neg M') (trLPList sig Γ)) = ⟨w, M, mem⟩)
    {hu' : (res.1, SplitSide.left) ∈ (splitSigWithLin sig lin₀).unr} :
    CSynthRule.udl (sig := splitSigWithLin sig lin₀) (res.2.2.1.map (trLPEntry sig)) hu'
      (i2cFocusLToC (lin₀ := lin₀) (i2cFocusLFromC (lin₀ := lin₀) res.2.1
        (castCFocusL rfl res.2.2.2.2.down d))) =
      CSynthRule.udl (sig := splitSigWithLin sig lin₀) mem hu d := by
  rcases res with ⟨z, N, m', ⟨hw⟩, ⟨hM⟩⟩
  subst hw; subst hM
  cases hRt
  simp only [castCFocusL, i2cFocusL_right_inv]

private theorem i2cSynthRule_right_inv_aux (Γ : List (sig.Z × INPlus sig.Z PA NA))
    (y : sig.Z) (Q : IPMinus sig.Z PA NA)
    (r : CSynthRule (splitSigWithLin sig lin₀) ⟨trLPList sig Γ, [trRPEntry sig (y, Q)]⟩) :
    i2cSynthRuleToC (lin₀ := lin₀) (S := ⟨Γ, (y, Q)⟩) (i2cSynthRuleFromCAux Γ y Q r) = r := by
  cases r with
  | rdr sel hr d =>
      cases Q with
      | pos P =>
          cases sel with
          | here _ =>
              change CSynthRule.rdr (.here []) (not_unr_right y)
                (i2cFocusRToC (lin₀ := lin₀) (i2cFocusRFromC (lin₀ := lin₀) P d)) = _
              exact congrArg (CSynthRule.rdr (.here []) hr) (i2cFocusR_right_inv P d)
          | there _ s => exact nomatch s
      | natom n =>
          cases sel with
          | there _ s => exact nomatch s
  | udr mem hu _ => exact False.elim (i2cSynthRuleFromC_udr (lin₀ := lin₀) mem hu)
  | rdl sel hr d =>
      rw [i2cSynthRuleFromCAux, i2cSynthRuleToC]
      exact i2c_right_inv_rdl_aux (selNegFromTrLP sel) (selNegFromTrLP_roundtrip sel)
  | udl mem hu d =>
      rw [i2cSynthRuleFromCAux, i2cSynthRuleToC]
      exact i2c_right_inv_udl_aux (memNegFromTrLP mem) (memNegFromTrLP_roundtrip mem)

/-- Right inverse for `i2cSynthRuleToC` / `i2cSynthRuleFromC`. -/
public theorem i2cSynthRule_right_inv {S : INeutral sig PA NA}
    (r : CSynthRule (splitSigWithLin sig lin₀) (encIslToCslNeutralWithLin sig lin₀ S)) :
    i2cSynthRuleToC (lin₀ := lin₀) (i2cSynthRuleFromC (lin₀ := lin₀) r) = r := by
  rcases S with ⟨Γ, ⟨y, Q⟩⟩
  exact i2cSynthRule_right_inv_aux Γ y Q r

/-- Exact bijection of synthetic rules between `ISynthRule sig S` and
`CSynthRule (splitSigWithLin sig lin₀) (encIslToCslNeutralWithLin sig lin₀ S)`. -/
public def iSynthRuleEquivC (S : INeutral sig PA NA) :
    ISynthRule sig S ≃
      CSynthRule (splitSigWithLin sig lin₀) (encIslToCslNeutralWithLin sig lin₀ S) where
  toFun := i2cSynthRuleToC
  invFun := i2cSynthRuleFromC
  left_inv := i2cSynthRule_left_inv
  right_inv := i2cSynthRule_right_inv

/-- Synthetic rule premise lists match by literal list equality `=`. -/
public theorem i2cSynthRuleToC_premises {S : INeutral sig PA NA} (r : ISynthRule sig S) :
    (i2cSynthRuleToC (lin₀ := lin₀) r).premises =
      r.premises.map (encIslToCslNeutralWithLin sig lin₀) := by
  rcases S with ⟨Γ, rhs⟩
  cases r with
  | dr d => exact i2cFocusRToC_premises d
  | rdl sel hr d => exact i2cFocusLToC_premises d
  | udl mem hu d => exact i2cFocusLToC_premises d

private def forall₂T_cNeutralPermT_refl {sig' : SubexpSig.{u}} :
    ∀ (l : List (CNeutral sig' PA NA)), Forall₂T CNeutralPermT l l
  | [] => .nil
  | S :: l => .cons (PermT.refl S.left, PermT.refl S.right) (forall₂T_cNeutralPermT_refl l)

/-- **Theorem 17** (`main.tex:1416-1420`, arbitrary target working zone `lin₀`): the
intuitionistic-in-classical encoding is focally adequate for every subexponential signature `sig`
and every working zone `lin₀`. -/
public def islToCslFocallyAdequateAnyLin (sig : SubexpSig.{u}) (lin₀ : sig.Z × SplitSide)
    {PA : Type v} {NA : Type w} :
    FocallyAdequate (ISynthRule sig) ISynthRule.premises
      (CSynthRule (splitSigWithLin sig lin₀)) CSynthRule.premises
      (encIslToCslNeutralWithLin sig lin₀ (PA := PA) (NA := NA)) CNeutralPermT where
  ruleEquiv := iSynthRuleEquivC
  premRel := fun r ↦ (i2cSynthRuleToC_premises (lin₀ := lin₀) r).symm ▸
    forall₂T_cNeutralPermT_refl _

/-- **Theorem 17** (`main.tex:1416-1420`, literal `splitSig`): the encoding
of Definition 16 into literal `splitSig sig` is focally adequate. -/
public def islToCslFocallyAdequate (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
    FocallyAdequate (ISynthRule sig) ISynthRule.premises
      (CSynthRule (splitSig sig)) CSynthRule.premises
      (encIslToCslNeutral sig (PA := PA) (NA := NA)) CNeutralPermT :=
  islToCslFocallyAdequateAnyLin sig (sig.lin, .left)

/-- Open-derivation bijection induced by Theorem 17 (`main.tex:1416-1420`) via focal adequacy
(Definition 2, `main.tex:364-368`) for any working zone `lin₀`. -/
public noncomputable def islToCslOpenDerivEquivAnyLin (sig : SubexpSig.{u})
    (lin₀ : sig.Z × SplitSide) {PA : Type v} {NA : Type w} (S : INeutral sig PA NA) :
    ISynthPartialDeriv sig S ≃
      CSynthPartialDeriv (splitSigWithLin sig lin₀) (encIslToCslNeutralWithLin sig lin₀ S) :=
  focallyAdequateOpenDerivEquiv (α := PUnit.{1}) (islToCslFocallyAdequateAnyLin sig lin₀)
    (tr := cSynthRulePermEquiv)
    (trPrem := cSynthRulePermEquivPremRel)
    (rRefl := fun T ↦ (PermT.refl T.left, PermT.refl T.right))
    (rTrans := fun p q ↦ (PermT.trans p.1 q.1, PermT.trans p.2 q.2))
    S

/-- Open-derivation bijection induced by Theorem 17 (`main.tex:1416-1420`) via focal adequacy
(Definition 2, `main.tex:364-368`) on literal `splitSig`. -/
public noncomputable def islToCslOpenDerivEquiv (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (S : INeutral sig PA NA) :
    ISynthPartialDeriv sig S ≃ CSynthPartialDeriv (splitSig sig) (encIslToCslNeutral sig S) :=
  islToCslOpenDerivEquivAnyLin sig (sig.lin, .left) S

/-- Full adequacy (Definition 1, `main.tex:338-340`) on closed synthetic proofs induced by
Theorem 17 (`main.tex:1416-1420`). -/
public noncomputable def islToCslSynthProofEquiv (sig : SubexpSig.{u})
    {PA : Type v} {NA : Type w} :
    Adequate (ISynthProof sig) (CSynthProof (splitSig sig))
      (encIslToCslNeutral sig (PA := PA) (NA := NA)) :=
  focallyAdequateSynthProofEquiv (islToCslFocallyAdequate sig)
    (tr := cSynthRulePermEquiv)
    (trPrem := cSynthRulePermEquivPremRel)
    (rRefl := fun T ↦ (PermT.refl T.left, PermT.refl T.right))
    (rTrans := fun p q ↦ (PermT.trans p.1 q.1, PermT.trans p.2 q.2))

/-- Global adequacy (Definition 1, `main.tex:335-337`) on synthetic proofs induced by
Theorem 17 (`main.tex:1416-1420`). -/
public theorem islToCsl_globallyAdequate (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
    GloballyAdequate (ISynthProof sig) (CSynthProof (splitSig sig))
      (encIslToCslNeutral sig (PA := PA) (NA := NA)) :=
  focallyAdequate_globallyAdequate (islToCslFocallyAdequate sig)
    (tr := cSynthRulePermEquiv)
    (trPrem := cSynthRulePermEquivPremRel)
    (rRefl := fun T ↦ (PermT.refl T.left, PermT.refl T.right))
    (rTrans := fun p q ↦ (PermT.trans p.1 q.1, PermT.trans p.2 q.2))

/-- Global adequacy at the level of raw Figure 2 `IProof` and Figure 1 `CProof` derivations. -/
public theorem islToCsl_rawProof_iff (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (S : INeutral sig PA NA) :
    Nonempty (IProof sig (.neutral S)) ↔
      Nonempty (CProof (splitSig sig) (.neutral (encIslToCslNeutral sig S))) :=
  (iProof_nonempty_iff_iSynthProof S).trans
    ((islToCsl_globallyAdequate sig S).trans
      (cProof_nonempty_iff_cSynthProof (encIslToCslNeutral sig S)).symm)

end MainTheorem

/-! ### Signature-isomorphism transport for CSL and Corollary 18 (`main.tex:1551-1571`) -/

section SigIsoTransport

/-- Symmetric inverse of a signature isomorphism `SigIso`. -/
@[expose] public def SigIso.symm {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
    (e : SigIso sig₁ sig₂) : SigIso sig₂ sig₁ where
  toEquiv := e.toEquiv.symm
  map_le_iff x y := by
    have h := e.map_le_iff (e.toEquiv.symm x) (e.toEquiv.symm y)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  map_lin := by
    apply e.toEquiv.injective
    simp only [Equiv.apply_symm_apply, e.map_lin]
  map_unr_iff z := by
    have h := e.map_unr_iff (e.toEquiv.symm z)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm

mutual
  public theorem cPos_mapZone_comp {Z₁ : Type u} {Z₂ : Type u'} {Z₃ : Type u}
      {PA : Type v} {NA : Type w} (g : Z₂ → Z₃) (f : Z₁ → Z₂) :
      ∀ (P : CPos Z₁ PA NA), (P.mapZone f).mapZone g = P.mapZone (g ∘ f)
    | .atom _ => rfl
    | .tens P Q => congrArg₂ CPos.tens (cPos_mapZone_comp g f P) (cPos_mapZone_comp g f Q)
    | .one => rfl
    | .plus P Q => congrArg₂ CPos.plus (cPos_mapZone_comp g f P) (cPos_mapZone_comp g f Q)
    | .zero => rfl
    | .bang z A => congrArg (CPos.bang (g (f z))) (cNPlus_mapZone_comp g f A)

  public theorem cNeg_mapZone_comp {Z₁ : Type u} {Z₂ : Type u'} {Z₃ : Type u}
      {PA : Type v} {NA : Type w} (g : Z₂ → Z₃) (f : Z₁ → Z₂) :
      ∀ (N : CNeg Z₁ PA NA), (N.mapZone f).mapZone g = N.mapZone (g ∘ f)
    | .atom _ => rfl
    | .with_ N M => congrArg₂ CNeg.with_ (cNeg_mapZone_comp g f N) (cNeg_mapZone_comp g f M)
    | .top => rfl
    | .par N M => congrArg₂ CNeg.par (cNeg_mapZone_comp g f N) (cNeg_mapZone_comp g f M)
    | .bot => rfl
    | .imp P N => congrArg₂ CNeg.imp (cPos_mapZone_comp g f P) (cNeg_mapZone_comp g f N)
    | .qmark z A => congrArg (CNeg.qmark (g (f z))) (cPMinus_mapZone_comp g f A)

  public theorem cNPlus_mapZone_comp {Z₁ : Type u} {Z₂ : Type u'} {Z₃ : Type u}
      {PA : Type v} {NA : Type w} (g : Z₂ → Z₃) (f : Z₁ → Z₂) :
      ∀ (A : CNPlus Z₁ PA NA), (A.mapZone f).mapZone g = A.mapZone (g ∘ f)
    | .neg N => congrArg CNPlus.neg (cNeg_mapZone_comp g f N)
    | .patom _ => rfl

  public theorem cPMinus_mapZone_comp {Z₁ : Type u} {Z₂ : Type u'} {Z₃ : Type u}
      {PA : Type v} {NA : Type w} (g : Z₂ → Z₃) (f : Z₁ → Z₂) :
      ∀ (A : CPMinus Z₁ PA NA), (A.mapZone f).mapZone g = A.mapZone (g ∘ f)
    | .pos P => congrArg CPMinus.pos (cPos_mapZone_comp g f P)
    | .natom _ => rfl
end

mutual
  public theorem cPos_mapZone_id {Z : Type u} {PA : Type v} {NA : Type w} :
      ∀ (P : CPos Z PA NA), P.mapZone id = P
    | .atom _ => rfl
    | .tens P Q => congrArg₂ CPos.tens (cPos_mapZone_id P) (cPos_mapZone_id Q)
    | .one => rfl
    | .plus P Q => congrArg₂ CPos.plus (cPos_mapZone_id P) (cPos_mapZone_id Q)
    | .zero => rfl
    | .bang z A => congrArg (CPos.bang z) (cNPlus_mapZone_id A)

  public theorem cNeg_mapZone_id {Z : Type u} {PA : Type v} {NA : Type w} :
      ∀ (N : CNeg Z PA NA), N.mapZone id = N
    | .atom _ => rfl
    | .with_ N M => congrArg₂ CNeg.with_ (cNeg_mapZone_id N) (cNeg_mapZone_id M)
    | .top => rfl
    | .par N M => congrArg₂ CNeg.par (cNeg_mapZone_id N) (cNeg_mapZone_id M)
    | .bot => rfl
    | .imp P N => congrArg₂ CNeg.imp (cPos_mapZone_id P) (cNeg_mapZone_id N)
    | .qmark z A => congrArg (CNeg.qmark z) (cPMinus_mapZone_id A)

  public theorem cNPlus_mapZone_id {Z : Type u} {PA : Type v} {NA : Type w} :
      ∀ (A : CNPlus Z PA NA), A.mapZone id = A
    | .neg N => congrArg CNPlus.neg (cNeg_mapZone_id N)
    | .patom _ => rfl

  public theorem cPMinus_mapZone_id {Z : Type u} {PA : Type v} {NA : Type w} :
      ∀ (A : CPMinus Z PA NA), A.mapZone id = A
    | .pos P => congrArg CPMinus.pos (cPos_mapZone_id P)
    | .natom _ => rfl
end

/-- Map a classical left-passive context along a zone isomorphism `e`. -/
public abbrev mapCLCtx {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}} {PA : Type v} {NA : Type w}
    (e : SigIso sig₁ sig₂) (Γ : List (sig₁.Z × CNPlus sig₁.Z PA NA)) :
    List (sig₂.Z × CNPlus sig₂.Z PA NA) :=
  Γ.map (Prod.map e.toEquiv (CNPlus.mapZone e.toEquiv))

/-- Map a classical right-passive context along a zone isomorphism `e`. -/
public abbrev mapCRCtx {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}} {PA : Type v} {NA : Type w}
    (e : SigIso sig₁ sig₂) (Δ : List (sig₁.Z × CPMinus sig₁.Z PA NA)) :
    List (sig₂.Z × CPMinus sig₂.Z PA NA) :=
  Δ.map (Prod.map e.toEquiv (CPMinus.mapZone e.toEquiv))

/-- Map a classical neutral sequent along a signature isomorphism `e`. -/
@[expose] public def CNeutral.mapZone {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
    {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) (S : CNeutral sig₁ PA NA) :
    CNeutral sig₂ PA NA :=
  ⟨mapCLCtx e S.left, mapCRCtx e S.right⟩

public theorem mapCLCtx_symm_apply {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
    {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂)
    (Γ : List (sig₁.Z × CNPlus sig₁.Z PA NA)) :
    mapCLCtx e.symm (mapCLCtx e Γ) = Γ := by
  induction Γ with
  | nil => rfl
  | cons x Γ ih =>
      rcases x with ⟨z, A⟩
      simp only [mapCLCtx, List.map_cons, Prod.map, SigIso.symm, Equiv.symm_apply_apply] at ih ⊢
      rw [cNPlus_mapZone_comp, Equiv.symm_comp_self, cNPlus_mapZone_id, ih]

public theorem mapCRCtx_symm_apply {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
    {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂)
    (Δ : List (sig₁.Z × CPMinus sig₁.Z PA NA)) :
    mapCRCtx e.symm (mapCRCtx e Δ) = Δ := by
  induction Δ with
  | nil => rfl
  | cons x Δ ih =>
      rcases x with ⟨z, A⟩
      simp only [mapCRCtx, List.map_cons, Prod.map, SigIso.symm, Equiv.symm_apply_apply] at ih ⊢
      rw [cPMinus_mapZone_comp, Equiv.symm_comp_self, cPMinus_mapZone_id, ih]

public theorem cNeutral_mapZone_symm_apply {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
    {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) (S : CNeutral sig₁ PA NA) :
    (S.mapZone e).mapZone e.symm = S := by
  rcases S with ⟨Γ, Δ⟩
  exact congrArg₂ CNeutral.mk (mapCLCtx_symm_apply e Γ) (mapCRCtx_symm_apply e Δ)

mutual
  public theorem cDecompPos_mapZone {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
      {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) :
      ∀ (P : CPos sig₁.Z PA NA),
        cDecompPos sig₂ (P.mapZone e.toEquiv) =
          (cDecompPos sig₁ P).map (fun p ↦ (mapCLCtx e p.1, mapCRCtx e p.2)) := fun
    | .atom p => by simp only [CPos.mapZone, cDecompPos, mapCLCtx, mapCRCtx, List.map_cons,
        List.map_nil, Prod.map, CNPlus.mapZone, e.map_lin]
    | .tens P Q => by
        simp only [CPos.mapZone, cDecompPos, cDecompPos_mapZone e P, cDecompPos_mapZone e Q,
          prodInc, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def,
          List.map_append]
    | .one => rfl
    | .plus P Q => by
        simp only [CPos.mapZone, cDecompPos, cDecompPos_mapZone e P, cDecompPos_mapZone e Q,
          List.map_append]
    | .zero => rfl
    | .bang z A => rfl

  public theorem cDecompNeg_mapZone {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
      {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) :
      ∀ (N : CNeg sig₁.Z PA NA),
        cDecompNeg sig₂ (N.mapZone e.toEquiv) =
          (cDecompNeg sig₁ N).map (fun p ↦ (mapCLCtx e p.1, mapCRCtx e p.2)) := fun
    | .atom n => by simp only [CNeg.mapZone, cDecompNeg, mapCLCtx, mapCRCtx, List.map_cons,
        List.map_nil, Prod.map, CPMinus.mapZone, e.map_lin]
    | .with_ N M => by
        simp only [CNeg.mapZone, cDecompNeg, cDecompNeg_mapZone e N, cDecompNeg_mapZone e M,
          List.map_append]
    | .top => rfl
    | .par N M => by
        simp only [CNeg.mapZone, cDecompNeg, cDecompNeg_mapZone e N, cDecompNeg_mapZone e M,
          prodInc, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def,
          List.map_append]
    | .bot => rfl
    | .imp P N => by
        simp only [CNeg.mapZone, cDecompNeg, cDecompPos_mapZone e P, cDecompNeg_mapZone e N,
          prodInc, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def,
          List.map_append]
    | .qmark z A => rfl
end

public theorem cDecompL_mapZone {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
    {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) :
    ∀ (A : CPMinus sig₁.Z PA NA),
      cDecompL sig₂ (A.mapZone e.toEquiv) =
        (cDecompL sig₁ A).map (fun p ↦ (mapCLCtx e p.1, mapCRCtx e p.2)) := fun
  | .pos P => cDecompPos_mapZone e P
  | .natom n => by
      change [([(sig₂.lin, (CNPlus.neg (.atom n) : CNPlus sig₂.Z PA NA))], [])] =
        [([(e.toEquiv sig₁.lin, (CNPlus.neg (.atom n) : CNPlus sig₂.Z PA NA))], [])]
      rw [e.map_lin]

public theorem cDecompR_mapZone {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
    {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) :
    ∀ (A : CNPlus sig₁.Z PA NA),
      cDecompR sig₂ (A.mapZone e.toEquiv) =
        (cDecompR sig₁ A).map (fun p ↦ (mapCLCtx e p.1, mapCRCtx e p.2)) := fun
  | .neg N => cDecompNeg_mapZone e N
  | .patom p => by
      change [([], [(sig₂.lin, (CPMinus.pos (.atom p) : CPMinus sig₂.Z PA NA))])] =
        [([], [(e.toEquiv sig₁.lin, (CPMinus.pos (.atom p) : CPMinus sig₂.Z PA NA))])]
      rw [e.map_lin]

mutual
  /-- Transport a classical right-focused derivation along a `SigIso`. -/
  @[expose] public def cFocusRMapZone {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
      {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) :
      {Γ : List (sig₁.Z × CNPlus sig₁.Z PA NA)} → {P : CPos sig₁.Z PA NA} →
        {Δ : List (sig₁.Z × CPMinus sig₁.Z PA NA)} →
        CFocusR sig₁ Γ P Δ →
        CFocusR sig₂ (mapCLCtx e Γ) (P.mapZone e.toEquiv) (mapCRCtx e Δ)
    | _, .atom _, _, .pr sel hΓ hΔ =>
        .pr (sel.map (Prod.map e.toEquiv (CNPlus.mapZone e.toEquiv)))
          ((AllUnr.map_iff (g := e.toEquiv) (f := CNPlus.mapZone e.toEquiv) e.map_unr_iff).mpr hΓ)
          ((AllUnr.map_iff (g := e.toEquiv) (f := CPMinus.mapZone e.toEquiv) e.map_unr_iff).mpr hΔ)
    | _, .tens _ _, _, .tensR spL spR d₁ d₂ =>
        .tensR
          (spL.map e.toEquiv (CNPlus.mapZone e.toEquiv) e.map_unr_iff)
          (spR.map e.toEquiv (CPMinus.mapZone e.toEquiv) e.map_unr_iff)
          (cFocusRMapZone e d₁) (cFocusRMapZone e d₂)
    | _, .one, _, .oneR hΓ hΔ =>
        .oneR
          ((AllUnr.map_iff (g := e.toEquiv) (f := CNPlus.mapZone e.toEquiv) e.map_unr_iff).mpr hΓ)
          ((AllUnr.map_iff (g := e.toEquiv) (f := CPMinus.mapZone e.toEquiv) e.map_unr_iff).mpr hΔ)
    | _, .plus _ _, _, .plusR₁ d => .plusR₁ (cFocusRMapZone e d)
    | _, .plus _ _, _, .plusR₂ d => .plusR₂ (cFocusRMapZone e d)
    | _, .bang _ _, _, .bangR hΓ hΔ =>
        .bangR
          (fun x hx ↦ by
            rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
            exact (e.map_le_iff _ _).mpr (hΓ a ha))
          (fun y hy ↦ by
            rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
            exact (e.map_le_iff _ _).mpr (hΔ b hb))

  /-- Transport a classical left-focused derivation along a `SigIso`. -/
  @[expose] public def cFocusLMapZone {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
      {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) :
      {Γ : List (sig₁.Z × CNPlus sig₁.Z PA NA)} → {N : CNeg sig₁.Z PA NA} →
        {Δ : List (sig₁.Z × CPMinus sig₁.Z PA NA)} →
        CFocusL sig₁ Γ N Δ →
        CFocusL sig₂ (mapCLCtx e Γ) (N.mapZone e.toEquiv) (mapCRCtx e Δ)
    | _, .atom _, _, .nl sel hΓ hΔ =>
        .nl (sel.map (Prod.map e.toEquiv (CPMinus.mapZone e.toEquiv)))
          ((AllUnr.map_iff (g := e.toEquiv) (f := CNPlus.mapZone e.toEquiv) e.map_unr_iff).mpr hΓ)
          ((AllUnr.map_iff (g := e.toEquiv) (f := CPMinus.mapZone e.toEquiv) e.map_unr_iff).mpr hΔ)
    | _, .with_ _ _, _, .withL₁ d => .withL₁ (cFocusLMapZone e d)
    | _, .with_ _ _, _, .withL₂ d => .withL₂ (cFocusLMapZone e d)
    | _, .par _ _, _, .parL spL spR d₁ d₂ =>
        .parL
          (spL.map e.toEquiv (CNPlus.mapZone e.toEquiv) e.map_unr_iff)
          (spR.map e.toEquiv (CPMinus.mapZone e.toEquiv) e.map_unr_iff)
          (cFocusLMapZone e d₁) (cFocusLMapZone e d₂)
    | _, .bot, _, .botL hΓ hΔ =>
        .botL
          ((AllUnr.map_iff (g := e.toEquiv) (f := CNPlus.mapZone e.toEquiv) e.map_unr_iff).mpr hΓ)
          ((AllUnr.map_iff (g := e.toEquiv) (f := CPMinus.mapZone e.toEquiv) e.map_unr_iff).mpr hΔ)
    | _, .imp _ _, _, .impL spL spR d₁ d₂ =>
        .impL
          (spL.map e.toEquiv (CNPlus.mapZone e.toEquiv) e.map_unr_iff)
          (spR.map e.toEquiv (CPMinus.mapZone e.toEquiv) e.map_unr_iff)
          (cFocusRMapZone e d₁) (cFocusLMapZone e d₂)
    | _, .qmark _ _, _, .qmarkL hΓ hΔ =>
        .qmarkL
          (fun x hx ↦ by
            rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
            exact (e.map_le_iff _ _).mpr (hΓ a ha))
          (fun y hy ↦ by
            rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
            exact (e.map_le_iff _ _).mpr (hΔ b hb))
end

/-- Transport a classical synthetic rule along a `SigIso`. -/
@[expose] public def cSynthRuleMapZone {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
    {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) {S : CNeutral sig₁ PA NA} :
    CSynthRule sig₁ S → CSynthRule sig₂ (S.mapZone e)
  | .rdr sel hr d =>
      .rdr (sel.map (Prod.map e.toEquiv (CPMinus.mapZone e.toEquiv)))
        (fun hu ↦ hr ((e.map_unr_iff _).mp hu)) (cFocusRMapZone e d)
  | .udr mem hu d =>
      .udr (mem.map (Prod.map e.toEquiv (CPMinus.mapZone e.toEquiv)))
        ((e.map_unr_iff _).mpr hu) (cFocusRMapZone e d)
  | .rdl sel hr d =>
      .rdl (sel.map (Prod.map e.toEquiv (CNPlus.mapZone e.toEquiv)))
        (fun hu ↦ hr ((e.map_unr_iff _).mp hu)) (cFocusLMapZone e d)
  | .udl mem hu d =>
      .udl (mem.map (Prod.map e.toEquiv (CNPlus.mapZone e.toEquiv)))
        ((e.map_unr_iff _).mpr hu) (cFocusLMapZone e d)

private theorem select_here_heq {α : Type u} {x₁ x₂ : α} {l₁ l₂ : List α}
    (hx : x₁ = x₂) (hl : l₁ = l₂) : HEq (Select.here (x := x₁) l₁) (Select.here (x := x₂) l₂) := by
  subst hx; subst hl; exact HEq.refl _

private theorem select_there_heq {α : Type u} {x₁ x₂ y₁ y₂ : α} {l₁ l₂ r₁ r₂ : List α}
    {s₁ : Select x₁ l₁ r₁} {s₂ : Select x₂ l₂ r₂}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hl : l₁ = l₂) (hr : r₁ = r₂) (hs : HEq s₁ s₂) :
    HEq (Select.there y₁ s₁) (Select.there y₂ s₂) := by
  subst hx; subst hy; subst hl; subst hr; cases hs; exact HEq.refl _

private theorem select_map_symm_heq {α : Type u} {β : Type u'} (f : α → β) (g : β → α)
    (hgf : ∀ a, g (f a) = a) :
    ∀ {x : α} {l l' : List α} (s : Select x l l'), HEq ((s.map f).map g) s
  | _, _, _, .here l =>
      select_here_heq (hgf _) (by rw [List.map_map]; exact List.map_id'' hgf l)
  | _, _, _, .there y s =>
      select_there_heq (hgf _) (hgf y)
        (by rw [List.map_map]; exact List.map_id'' hgf _)
        (by rw [List.map_map]; exact List.map_id'' hgf _)
        (select_map_symm_heq f g hgf s)

private theorem memT_here_heq {α : Type u} {x₁ x₂ : α} {l₁ l₂ : List α}
    (hx : x₁ = x₂) (hl : l₁ = l₂) : HEq (MemT.here (x := x₁) l₁) (MemT.here (x := x₂) l₂) := by
  subst hx; subst hl; exact HEq.refl _

private theorem memT_there_heq {α : Type u} {x₁ x₂ y₁ y₂ : α} {l₁ l₂ : List α}
    {m₁ : MemT x₁ l₁} {m₂ : MemT x₂ l₂}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hl : l₁ = l₂) (hm : HEq m₁ m₂) :
    HEq (MemT.there y₁ m₁) (MemT.there y₂ m₂) := by
  subst hx; subst hy; subst hl; cases hm; exact HEq.refl _

private theorem memT_map_symm_heq {α : Type u} {β : Type u'} (f : α → β) (g : β → α)
    (hgf : ∀ a, g (f a) = a) :
    ∀ {x : α} {l : List α} (m : MemT x l), HEq ((m.map f).map g) m
  | _, _, .here l =>
      memT_here_heq (hgf _) (by rw [List.map_map]; exact List.map_id'' hgf l)
  | _, _, .there y m =>
      memT_there_heq (hgf _) (hgf y) (by rw [List.map_map]; exact List.map_id'' hgf _)
        (memT_map_symm_heq f g hgf m)

private theorem ctxSplit_unr_heq {Z : Type u} {A : Type v} {U : Set Z}
    {z₁ z₂ : Z} {a₁ a₂ : A} {l₁ l₂ l₁a l₂a l₁b l₂b : List (Z × A)}
    {h₁ : z₁ ∈ U} {h₂ : z₂ ∈ U} {sp₁ : CtxSplit U l₁ l₁a l₁b} {sp₂ : CtxSplit U l₂ l₂a l₂b}
    (hz : z₁ = z₂) (ha : a₁ = a₂) (hl : l₁ = l₂) (hla : l₁a = l₂a) (hlb : l₁b = l₂b)
    (hsp : HEq sp₁ sp₂) :
    HEq (CtxSplit.unr a₁ h₁ sp₁) (CtxSplit.unr a₂ h₂ sp₂) := by
  subst hz; subst ha; subst hl; subst hla; subst hlb; cases hsp; exact HEq.refl _

private theorem ctxSplit_left_heq {Z : Type u} {A : Type v} {U : Set Z}
    {z₁ z₂ : Z} {a₁ a₂ : A} {l₁ l₂ l₁a l₂a l₁b l₂b : List (Z × A)}
    {h₁ : z₁ ∉ U} {h₂ : z₂ ∉ U} {sp₁ : CtxSplit U l₁ l₁a l₁b} {sp₂ : CtxSplit U l₂ l₂a l₂b}
    (hz : z₁ = z₂) (ha : a₁ = a₂) (hl : l₁ = l₂) (hla : l₁a = l₂a) (hlb : l₁b = l₂b)
    (hsp : HEq sp₁ sp₂) :
    HEq (CtxSplit.left a₁ h₁ sp₁) (CtxSplit.left a₂ h₂ sp₂) := by
  subst hz; subst ha; subst hl; subst hla; subst hlb; cases hsp; exact HEq.refl _

private theorem ctxSplit_right_heq {Z : Type u} {A : Type v} {U : Set Z}
    {z₁ z₂ : Z} {a₁ a₂ : A} {l₁ l₂ l₁a l₂a l₁b l₂b : List (Z × A)}
    {h₁ : z₁ ∉ U} {h₂ : z₂ ∉ U} {sp₁ : CtxSplit U l₁ l₁a l₁b} {sp₂ : CtxSplit U l₂ l₂a l₂b}
    (hz : z₁ = z₂) (ha : a₁ = a₂) (hl : l₁ = l₂) (hla : l₁a = l₂a) (hlb : l₁b = l₂b)
    (hsp : HEq sp₁ sp₂) :
    HEq (CtxSplit.right a₁ h₁ sp₁) (CtxSplit.right a₂ h₂ sp₂) := by
  subst hz; subst ha; subst hl; subst hla; subst hlb; cases hsp; exact HEq.refl _

private theorem ctxSplit_map_symm_heq {Z₁ : Type u} {Z₂ : Type u'} {A₁ : Type v} {A₂ : Type w}
    {U₁ : Set Z₁} {U₂ : Set Z₂}
    (fZ : Z₁ → Z₂) (gZ : Z₂ → Z₁) (hgZ : ∀ z, gZ (fZ z) = z)
    (fA : A₁ → A₂) (gA : A₂ → A₁) (hgA : ∀ a, gA (fA a) = a)
    (hfU : ∀ z, fZ z ∈ U₂ ↔ z ∈ U₁) (hgU : ∀ z, gZ z ∈ U₁ ↔ z ∈ U₂) :
    ∀ {l l₁ l₂ : List (Z₁ × A₁)} (sp : CtxSplit U₁ l l₁ l₂),
      HEq ((sp.map fZ fA hfU).map gZ gA hgU) sp
  | _, _, _, .nil => HEq.refl _
  | _, _, _, .unr (z := z) a _ sp =>
      have hmap : ∀ xs : List (Z₁ × A₁),
          (xs.map (Prod.map fZ fA)).map (Prod.map gZ gA) = xs := fun xs ↦ by
        rw [List.map_map]; exact List.map_id'' (fun ⟨z', a'⟩ ↦ Prod.ext (hgZ z') (hgA a')) xs
      ctxSplit_unr_heq (hgZ z) (hgA a) (hmap _) (hmap _) (hmap _)
        (ctxSplit_map_symm_heq fZ gZ hgZ fA gA hgA hfU hgU sp)
  | _, _, _, .left (z := z) a _ sp =>
      have hmap : ∀ xs : List (Z₁ × A₁),
          (xs.map (Prod.map fZ fA)).map (Prod.map gZ gA) = xs := fun xs ↦ by
        rw [List.map_map]; exact List.map_id'' (fun ⟨z', a'⟩ ↦ Prod.ext (hgZ z') (hgA a')) xs
      ctxSplit_left_heq (hgZ z) (hgA a) (hmap _) (hmap _) (hmap _)
        (ctxSplit_map_symm_heq fZ gZ hgZ fA gA hgA hfU hgU sp)
  | _, _, _, .right (z := z) a _ sp =>
      have hmap : ∀ xs : List (Z₁ × A₁),
          (xs.map (Prod.map fZ fA)).map (Prod.map gZ gA) = xs := fun xs ↦ by
        rw [List.map_map]; exact List.map_id'' (fun ⟨z', a'⟩ ↦ Prod.ext (hgZ z') (hgA a')) xs
      ctxSplit_right_heq (hgZ z) (hgA a) (hmap _) (hmap _) (hmap _)
        (ctxSplit_map_symm_heq fZ gZ hgZ fA gA hgA hfU hgU sp)

private theorem cFocusR_pr_heq {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w} {p : PA}
    {z₁ z₂ : sig.Z} {Γ₁ Γ₂ Γ₁' Γ₂' : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    {s₁ : Select (z₁, .patom p) Γ₁ Γ₁'} {s₂ : Select (z₂, .patom p) Γ₂ Γ₂'}
    {hΓ₁ : AllUnr sig.unr Γ₁'} {hΓ₂ : AllUnr sig.unr Γ₂'}
    {hΔ₁ : AllUnr sig.unr Δ₁} {hΔ₂ : AllUnr sig.unr Δ₂}
    (hz : z₁ = z₂) (hG : Γ₁ = Γ₂) (hG' : Γ₁' = Γ₂') (hD : Δ₁ = Δ₂) (hs : HEq s₁ s₂) :
    HEq (CFocusR.pr (sig := sig) s₁ hΓ₁ hΔ₁) (CFocusR.pr (sig := sig) s₂ hΓ₂ hΔ₂) := by
  subst hz; subst hG; subst hG'; subst hD; cases hs; exact HEq.refl _

private theorem cFocusR_tensR_heq {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {P₁ P₂ Q₁ Q₂ : CPos sig.Z PA NA}
    {Γ₁ Γ₂ Γ₁a Γ₂a Γ₁b Γ₂b : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ₁ Δ₂ Δ₁a Δ₂a Δ₁b Δ₂b : List (sig.Z × CPMinus sig.Z PA NA)}
    {spL₁ : CtxSplit sig.unr Γ₁ Γ₁a Γ₁b} {spL₂ : CtxSplit sig.unr Γ₂ Γ₂a Γ₂b}
    {spR₁ : CtxSplit sig.unr Δ₁ Δ₁a Δ₁b} {spR₂ : CtxSplit sig.unr Δ₂ Δ₂a Δ₂b}
    {d₁a : CFocusR sig Γ₁a P₁ Δ₁a} {d₂a : CFocusR sig Γ₂a P₂ Δ₂a}
    {d₁b : CFocusR sig Γ₁b Q₁ Δ₁b} {d₂b : CFocusR sig Γ₂b Q₂ Δ₂b}
    (hP : P₁ = P₂) (hQ : Q₁ = Q₂) (hG : Γ₁ = Γ₂) (hGa : Γ₁a = Γ₂a) (hGb : Γ₁b = Γ₂b)
    (hD : Δ₁ = Δ₂) (hDa : Δ₁a = Δ₂a) (hDb : Δ₁b = Δ₂b)
    (hL : HEq spL₁ spL₂) (hR : HEq spR₁ spR₂) (ha : HEq d₁a d₂a) (hb : HEq d₁b d₂b) :
    HEq (CFocusR.tensR spL₁ spR₁ d₁a d₁b) (CFocusR.tensR spL₂ spR₂ d₂a d₂b) := by
  subst hP; subst hQ; subst hG; subst hGa; subst hGb; subst hD; subst hDa; subst hDb
  cases hL; cases hR; cases ha; cases hb; exact HEq.refl _

private theorem cFocusR_oneR_heq {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    {hΓ₁ : AllUnr sig.unr Γ₁} {hΓ₂ : AllUnr sig.unr Γ₂}
    {hΔ₁ : AllUnr sig.unr Δ₁} {hΔ₂ : AllUnr sig.unr Δ₂}
    (hG : Γ₁ = Γ₂) (hD : Δ₁ = Δ₂) :
    HEq (CFocusR.oneR (sig := sig) hΓ₁ hΔ₁) (CFocusR.oneR (sig := sig) hΓ₂ hΔ₂) := by
  subst hG; subst hD; exact HEq.refl _

private theorem cFocusR_plusR₁_heq {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {P₁ P₂ Q₁ Q₂ : CPos sig.Z PA NA}
    {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    {d₁ : CFocusR sig Γ₁ P₁ Δ₁} {d₂ : CFocusR sig Γ₂ P₂ Δ₂}
    (hP : P₁ = P₂) (hQ : Q₁ = Q₂) (hG : Γ₁ = Γ₂) (hD : Δ₁ = Δ₂) (hd : HEq d₁ d₂) :
    HEq (CFocusR.plusR₁ (Q := Q₁) d₁) (CFocusR.plusR₁ (Q := Q₂) d₂) := by
  subst hP; subst hQ; subst hG; subst hD; cases hd; exact HEq.refl _

private theorem cFocusR_plusR₂_heq {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {P₁ P₂ Q₁ Q₂ : CPos sig.Z PA NA}
    {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    {d₁ : CFocusR sig Γ₁ Q₁ Δ₁} {d₂ : CFocusR sig Γ₂ Q₂ Δ₂}
    (hP : P₁ = P₂) (hQ : Q₁ = Q₂) (hG : Γ₁ = Γ₂) (hD : Δ₁ = Δ₂) (hd : HEq d₁ d₂) :
    HEq (CFocusR.plusR₂ (P := P₁) d₁) (CFocusR.plusR₂ (P := P₂) d₂) := by
  subst hP; subst hQ; subst hG; subst hD; cases hd; exact HEq.refl _

private theorem cFocusR_bangR_heq {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {z₁ z₂ : sig.Z} {A₁ A₂ : CNPlus sig.Z PA NA}
    {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    {hΓ₁ : ∀ x ∈ Γ₁, sig.preorder.le z₁ x.1} {hΓ₂ : ∀ x ∈ Γ₂, sig.preorder.le z₂ x.1}
    {hΔ₁ : ∀ y ∈ Δ₁, sig.preorder.le z₁ y.1} {hΔ₂ : ∀ y ∈ Δ₂, sig.preorder.le z₂ y.1}
    (hz : z₁ = z₂) (hA : A₁ = A₂) (hG : Γ₁ = Γ₂) (hD : Δ₁ = Δ₂) :
    HEq (CFocusR.bangR (sig := sig) (A := A₁) hΓ₁ hΔ₁)
      (CFocusR.bangR (sig := sig) (A := A₂) hΓ₂ hΔ₂) := by
  subst hz; subst hA; subst hG; subst hD; exact HEq.refl _

private theorem cFocusL_nl_heq {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w} {n : NA}
    {z₁ z₂ : sig.Z} {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ₁ Δ₂ Δ₁' Δ₂' : List (sig.Z × CPMinus sig.Z PA NA)}
    {s₁ : Select (z₁, .natom n) Δ₁ Δ₁'} {s₂ : Select (z₂, .natom n) Δ₂ Δ₂'}
    {hΓ₁ : AllUnr sig.unr Γ₁} {hΓ₂ : AllUnr sig.unr Γ₂}
    {hΔ₁ : AllUnr sig.unr Δ₁'} {hΔ₂ : AllUnr sig.unr Δ₂'}
    (hz : z₁ = z₂) (hG : Γ₁ = Γ₂) (hD : Δ₁ = Δ₂) (hD' : Δ₁' = Δ₂') (hs : HEq s₁ s₂) :
    HEq (CFocusL.nl (sig := sig) s₁ hΓ₁ hΔ₁) (CFocusL.nl (sig := sig) s₂ hΓ₂ hΔ₂) := by
  subst hz; subst hG; subst hD; subst hD'; cases hs; exact HEq.refl _

private theorem cFocusL_withL₁_heq {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {N₁ N₂ M₁ M₂ : CNeg sig.Z PA NA}
    {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    {d₁ : CFocusL sig Γ₁ N₁ Δ₁} {d₂ : CFocusL sig Γ₂ N₂ Δ₂}
    (hN : N₁ = N₂) (hM : M₁ = M₂) (hG : Γ₁ = Γ₂) (hD : Δ₁ = Δ₂) (hd : HEq d₁ d₂) :
    HEq (CFocusL.withL₁ (M := M₁) d₁) (CFocusL.withL₁ (M := M₂) d₂) := by
  subst hN; subst hM; subst hG; subst hD; cases hd; exact HEq.refl _

private theorem cFocusL_withL₂_heq {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {N₁ N₂ M₁ M₂ : CNeg sig.Z PA NA}
    {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    {d₁ : CFocusL sig Γ₁ M₁ Δ₁} {d₂ : CFocusL sig Γ₂ M₂ Δ₂}
    (hN : N₁ = N₂) (hM : M₁ = M₂) (hG : Γ₁ = Γ₂) (hD : Δ₁ = Δ₂) (hd : HEq d₁ d₂) :
    HEq (CFocusL.withL₂ (N := N₁) d₁) (CFocusL.withL₂ (N := N₂) d₂) := by
  subst hN; subst hM; subst hG; subst hD; cases hd; exact HEq.refl _

private theorem cFocusL_parL_heq {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {N₁ N₂ M₁ M₂ : CNeg sig.Z PA NA}
    {Γ₁ Γ₂ Γ₁a Γ₂a Γ₁b Γ₂b : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ₁ Δ₂ Δ₁a Δ₂a Δ₁b Δ₂b : List (sig.Z × CPMinus sig.Z PA NA)}
    {spL₁ : CtxSplit sig.unr Γ₁ Γ₁a Γ₁b} {spL₂ : CtxSplit sig.unr Γ₂ Γ₂a Γ₂b}
    {spR₁ : CtxSplit sig.unr Δ₁ Δ₁a Δ₁b} {spR₂ : CtxSplit sig.unr Δ₂ Δ₂a Δ₂b}
    {d₁a : CFocusL sig Γ₁a N₁ Δ₁a} {d₂a : CFocusL sig Γ₂a N₂ Δ₂a}
    {d₁b : CFocusL sig Γ₁b M₁ Δ₁b} {d₂b : CFocusL sig Γ₂b M₂ Δ₂b}
    (hN : N₁ = N₂) (hM : M₁ = M₂) (hG : Γ₁ = Γ₂) (hGa : Γ₁a = Γ₂a) (hGb : Γ₁b = Γ₂b)
    (hD : Δ₁ = Δ₂) (hDa : Δ₁a = Δ₂a) (hDb : Δ₁b = Δ₂b)
    (hL : HEq spL₁ spL₂) (hR : HEq spR₁ spR₂) (ha : HEq d₁a d₂a) (hb : HEq d₁b d₂b) :
    HEq (CFocusL.parL spL₁ spR₁ d₁a d₁b) (CFocusL.parL spL₂ spR₂ d₂a d₂b) := by
  subst hN; subst hM; subst hG; subst hGa; subst hGb; subst hD; subst hDa; subst hDb
  cases hL; cases hR; cases ha; cases hb; exact HEq.refl _

private theorem cFocusL_botL_heq {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    {hΓ₁ : AllUnr sig.unr Γ₁} {hΓ₂ : AllUnr sig.unr Γ₂}
    {hΔ₁ : AllUnr sig.unr Δ₁} {hΔ₂ : AllUnr sig.unr Δ₂}
    (hG : Γ₁ = Γ₂) (hD : Δ₁ = Δ₂) :
    HEq (CFocusL.botL (sig := sig) hΓ₁ hΔ₁) (CFocusL.botL (sig := sig) hΓ₂ hΔ₂) := by
  subst hG; subst hD; exact HEq.refl _

private theorem cFocusL_impL_heq {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {P₁ P₂ : CPos sig.Z PA NA} {M₁ M₂ : CNeg sig.Z PA NA}
    {Γ₁ Γ₂ Γ₁a Γ₂a Γ₁b Γ₂b : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ₁ Δ₂ Δ₁a Δ₂a Δ₁b Δ₂b : List (sig.Z × CPMinus sig.Z PA NA)}
    {spL₁ : CtxSplit sig.unr Γ₁ Γ₁a Γ₁b} {spL₂ : CtxSplit sig.unr Γ₂ Γ₂a Γ₂b}
    {spR₁ : CtxSplit sig.unr Δ₁ Δ₁a Δ₁b} {spR₂ : CtxSplit sig.unr Δ₂ Δ₂a Δ₂b}
    {d₁a : CFocusR sig Γ₁a P₁ Δ₁a} {d₂a : CFocusR sig Γ₂a P₂ Δ₂a}
    {d₁b : CFocusL sig Γ₁b M₁ Δ₁b} {d₂b : CFocusL sig Γ₂b M₂ Δ₂b}
    (hP : P₁ = P₂) (hM : M₁ = M₂) (hG : Γ₁ = Γ₂) (hGa : Γ₁a = Γ₂a) (hGb : Γ₁b = Γ₂b)
    (hD : Δ₁ = Δ₂) (hDa : Δ₁a = Δ₂a) (hDb : Δ₁b = Δ₂b)
    (hL : HEq spL₁ spL₂) (hR : HEq spR₁ spR₂) (ha : HEq d₁a d₂a) (hb : HEq d₁b d₂b) :
    HEq (CFocusL.impL spL₁ spR₁ d₁a d₁b) (CFocusL.impL spL₂ spR₂ d₂a d₂b) := by
  subst hP; subst hM; subst hG; subst hGa; subst hGb; subst hD; subst hDa; subst hDb
  cases hL; cases hR; cases ha; cases hb; exact HEq.refl _

private theorem cFocusL_qmarkL_heq {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {z₁ z₂ : sig.Z} {A₁ A₂ : CPMinus sig.Z PA NA}
    {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    {hΓ₁ : ∀ x ∈ Γ₁, sig.preorder.le z₁ x.1} {hΓ₂ : ∀ x ∈ Γ₂, sig.preorder.le z₂ x.1}
    {hΔ₁ : ∀ y ∈ Δ₁, sig.preorder.le z₁ y.1} {hΔ₂ : ∀ y ∈ Δ₂, sig.preorder.le z₂ y.1}
    (hz : z₁ = z₂) (hA : A₁ = A₂) (hG : Γ₁ = Γ₂) (hD : Δ₁ = Δ₂) :
    HEq (CFocusL.qmarkL (sig := sig) (A := A₁) hΓ₁ hΔ₁)
      (CFocusL.qmarkL (sig := sig) (A := A₂) hΓ₂ hΔ₂) := by
  subst hz; subst hA; subst hG; subst hD; exact HEq.refl _

private theorem cPos_mapZone_symm {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
    {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) (P : CPos sig₁.Z PA NA) :
    (P.mapZone e.toEquiv).mapZone e.symm.toEquiv = P := by
  rw [cPos_mapZone_comp,
    show (e.symm.toEquiv ∘ e.toEquiv : sig₁.Z → sig₁.Z) = id from
      funext e.toEquiv.symm_apply_apply,
    cPos_mapZone_id]

private theorem cNeg_mapZone_symm {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
    {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) (N : CNeg sig₁.Z PA NA) :
    (N.mapZone e.toEquiv).mapZone e.symm.toEquiv = N := by
  rw [cNeg_mapZone_comp,
    show (e.symm.toEquiv ∘ e.toEquiv : sig₁.Z → sig₁.Z) = id from
      funext e.toEquiv.symm_apply_apply,
    cNeg_mapZone_id]

private theorem cNPlus_mapZone_symm {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
    {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) (A : CNPlus sig₁.Z PA NA) :
    (A.mapZone e.toEquiv).mapZone e.symm.toEquiv = A := by
  rw [cNPlus_mapZone_comp,
    show (e.symm.toEquiv ∘ e.toEquiv : sig₁.Z → sig₁.Z) = id from
      funext e.toEquiv.symm_apply_apply,
    cNPlus_mapZone_id]

private theorem cPMinus_mapZone_symm {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
    {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) (A : CPMinus sig₁.Z PA NA) :
    (A.mapZone e.toEquiv).mapZone e.symm.toEquiv = A := by
  rw [cPMinus_mapZone_comp,
    show (e.symm.toEquiv ∘ e.toEquiv : sig₁.Z → sig₁.Z) = id from
      funext e.toEquiv.symm_apply_apply,
    cPMinus_mapZone_id]

mutual
  private theorem cFocusRMapZone_symm_heq {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
      {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) :
      ∀ {Γ : List (sig₁.Z × CNPlus sig₁.Z PA NA)} {P : CPos sig₁.Z PA NA}
        {Δ : List (sig₁.Z × CPMinus sig₁.Z PA NA)} (d : CFocusR sig₁ Γ P Δ),
        HEq (cFocusRMapZone e.symm (cFocusRMapZone e d)) d
    | Γ, .atom _, Δ, .pr (z := z) sel _ _ =>
        cFocusR_pr_heq (e.toEquiv.symm_apply_apply z) (mapCLCtx_symm_apply e Γ)
          (mapCLCtx_symm_apply e _) (mapCRCtx_symm_apply e Δ)
          (select_map_symm_heq (Prod.map e.toEquiv (CNPlus.mapZone e.toEquiv))
            (Prod.map e.symm.toEquiv (CNPlus.mapZone e.symm.toEquiv))
            (fun ⟨z', A⟩ ↦ Prod.ext (e.toEquiv.symm_apply_apply z') (cNPlus_mapZone_symm e A)) sel)
    | Γ, .tens P Q, Δ, .tensR spL spR d₁ d₂ =>
        cFocusR_tensR_heq (cPos_mapZone_symm e P) (cPos_mapZone_symm e Q)
          (mapCLCtx_symm_apply e Γ) (mapCLCtx_symm_apply e _) (mapCLCtx_symm_apply e _)
          (mapCRCtx_symm_apply e Δ) (mapCRCtx_symm_apply e _) (mapCRCtx_symm_apply e _)
          (ctxSplit_map_symm_heq e.toEquiv e.symm.toEquiv e.toEquiv.symm_apply_apply
            (CNPlus.mapZone e.toEquiv) (CNPlus.mapZone e.symm.toEquiv) (cNPlus_mapZone_symm e)
            e.map_unr_iff e.symm.map_unr_iff spL)
          (ctxSplit_map_symm_heq e.toEquiv e.symm.toEquiv e.toEquiv.symm_apply_apply
            (CPMinus.mapZone e.toEquiv) (CPMinus.mapZone e.symm.toEquiv) (cPMinus_mapZone_symm e)
            e.map_unr_iff e.symm.map_unr_iff spR)
          (cFocusRMapZone_symm_heq e d₁) (cFocusRMapZone_symm_heq e d₂)
    | Γ, .one, Δ, .oneR _ _ =>
        cFocusR_oneR_heq (mapCLCtx_symm_apply e Γ) (mapCRCtx_symm_apply e Δ)
    | Γ, .plus P Q, Δ, .plusR₁ d =>
        cFocusR_plusR₁_heq (cPos_mapZone_symm e P) (cPos_mapZone_symm e Q)
          (mapCLCtx_symm_apply e Γ) (mapCRCtx_symm_apply e Δ) (cFocusRMapZone_symm_heq e d)
    | Γ, .plus P Q, Δ, .plusR₂ d =>
        cFocusR_plusR₂_heq (cPos_mapZone_symm e P) (cPos_mapZone_symm e Q)
          (mapCLCtx_symm_apply e Γ) (mapCRCtx_symm_apply e Δ) (cFocusRMapZone_symm_heq e d)
    | Γ, .bang z A, Δ, .bangR _ _ =>
        cFocusR_bangR_heq (e.toEquiv.symm_apply_apply z) (cNPlus_mapZone_symm e A)
          (mapCLCtx_symm_apply e Γ) (mapCRCtx_symm_apply e Δ)

  private theorem cFocusLMapZone_symm_heq {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
      {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) :
      ∀ {Γ : List (sig₁.Z × CNPlus sig₁.Z PA NA)} {N : CNeg sig₁.Z PA NA}
        {Δ : List (sig₁.Z × CPMinus sig₁.Z PA NA)} (d : CFocusL sig₁ Γ N Δ),
        HEq (cFocusLMapZone e.symm (cFocusLMapZone e d)) d
    | Γ, .atom _, Δ, .nl (z := z) sel _ _ =>
        cFocusL_nl_heq (e.toEquiv.symm_apply_apply z) (mapCLCtx_symm_apply e Γ)
          (mapCRCtx_symm_apply e Δ) (mapCRCtx_symm_apply e _)
          (select_map_symm_heq (Prod.map e.toEquiv (CPMinus.mapZone e.toEquiv))
            (Prod.map e.symm.toEquiv (CPMinus.mapZone e.symm.toEquiv))
            (fun ⟨z', A⟩ ↦ Prod.ext (e.toEquiv.symm_apply_apply z') (cPMinus_mapZone_symm e A)) sel)
    | Γ, .with_ N M, Δ, .withL₁ d =>
        cFocusL_withL₁_heq (cNeg_mapZone_symm e N) (cNeg_mapZone_symm e M)
          (mapCLCtx_symm_apply e Γ) (mapCRCtx_symm_apply e Δ) (cFocusLMapZone_symm_heq e d)
    | Γ, .with_ N M, Δ, .withL₂ d =>
        cFocusL_withL₂_heq (cNeg_mapZone_symm e N) (cNeg_mapZone_symm e M)
          (mapCLCtx_symm_apply e Γ) (mapCRCtx_symm_apply e Δ) (cFocusLMapZone_symm_heq e d)
    | Γ, .par N M, Δ, .parL spL spR d₁ d₂ =>
        cFocusL_parL_heq (cNeg_mapZone_symm e N) (cNeg_mapZone_symm e M)
          (mapCLCtx_symm_apply e Γ) (mapCLCtx_symm_apply e _) (mapCLCtx_symm_apply e _)
          (mapCRCtx_symm_apply e Δ) (mapCRCtx_symm_apply e _) (mapCRCtx_symm_apply e _)
          (ctxSplit_map_symm_heq e.toEquiv e.symm.toEquiv e.toEquiv.symm_apply_apply
            (CNPlus.mapZone e.toEquiv) (CNPlus.mapZone e.symm.toEquiv) (cNPlus_mapZone_symm e)
            e.map_unr_iff e.symm.map_unr_iff spL)
          (ctxSplit_map_symm_heq e.toEquiv e.symm.toEquiv e.toEquiv.symm_apply_apply
            (CPMinus.mapZone e.toEquiv) (CPMinus.mapZone e.symm.toEquiv) (cPMinus_mapZone_symm e)
            e.map_unr_iff e.symm.map_unr_iff spR)
          (cFocusLMapZone_symm_heq e d₁) (cFocusLMapZone_symm_heq e d₂)
    | Γ, .bot, Δ, .botL _ _ =>
        cFocusL_botL_heq (mapCLCtx_symm_apply e Γ) (mapCRCtx_symm_apply e Δ)
    | Γ, .imp P M, Δ, .impL spL spR d₁ d₂ =>
        cFocusL_impL_heq (cPos_mapZone_symm e P) (cNeg_mapZone_symm e M)
          (mapCLCtx_symm_apply e Γ) (mapCLCtx_symm_apply e _) (mapCLCtx_symm_apply e _)
          (mapCRCtx_symm_apply e Δ) (mapCRCtx_symm_apply e _) (mapCRCtx_symm_apply e _)
          (ctxSplit_map_symm_heq e.toEquiv e.symm.toEquiv e.toEquiv.symm_apply_apply
            (CNPlus.mapZone e.toEquiv) (CNPlus.mapZone e.symm.toEquiv) (cNPlus_mapZone_symm e)
            e.map_unr_iff e.symm.map_unr_iff spL)
          (ctxSplit_map_symm_heq e.toEquiv e.symm.toEquiv e.toEquiv.symm_apply_apply
            (CPMinus.mapZone e.toEquiv) (CPMinus.mapZone e.symm.toEquiv) (cPMinus_mapZone_symm e)
            e.map_unr_iff e.symm.map_unr_iff spR)
          (cFocusRMapZone_symm_heq e d₁) (cFocusLMapZone_symm_heq e d₂)
    | Γ, .qmark z A, Δ, .qmarkL _ _ =>
        cFocusL_qmarkL_heq (e.toEquiv.symm_apply_apply z) (cPMinus_mapZone_symm e A)
          (mapCLCtx_symm_apply e Γ) (mapCRCtx_symm_apply e Δ)
end

private theorem cSynthRule_rdr_heq {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {r₁ r₂ : sig.Z} {P₁ P₂ : CPos sig.Z PA NA}
    {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ₁ Δ₂ Δ₁' Δ₂' : List (sig.Z × CPMinus sig.Z PA NA)}
    {s₁ : Select (r₁, .pos P₁) Δ₁ Δ₁'} {s₂ : Select (r₂, .pos P₂) Δ₂ Δ₂'}
    {hr₁ : r₁ ∉ sig.unr} {hr₂ : r₂ ∉ sig.unr}
    {d₁ : CFocusR sig Γ₁ P₁ Δ₁'} {d₂ : CFocusR sig Γ₂ P₂ Δ₂'}
    (hr : r₁ = r₂) (hP : P₁ = P₂) (hG : Γ₁ = Γ₂) (hD : Δ₁ = Δ₂) (hD' : Δ₁' = Δ₂')
    (hs : HEq s₁ s₂) (hd : HEq d₁ d₂) :
    HEq (CSynthRule.rdr s₁ hr₁ d₁) (CSynthRule.rdr s₂ hr₂ d₂) := by
  subst hr; subst hP; subst hG; subst hD; subst hD'; cases hs; cases hd; exact HEq.refl _

private theorem cSynthRule_udr_heq {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {u₁ u₂ : sig.Z} {P₁ P₂ : CPos sig.Z PA NA}
    {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    {m₁ : MemT (u₁, .pos P₁) Δ₁} {m₂ : MemT (u₂, .pos P₂) Δ₂}
    {hu₁ : u₁ ∈ sig.unr} {hu₂ : u₂ ∈ sig.unr}
    {d₁ : CFocusR sig Γ₁ P₁ Δ₁} {d₂ : CFocusR sig Γ₂ P₂ Δ₂}
    (hu : u₁ = u₂) (hP : P₁ = P₂) (hG : Γ₁ = Γ₂) (hD : Δ₁ = Δ₂)
    (hm : HEq m₁ m₂) (hd : HEq d₁ d₂) :
    HEq (CSynthRule.udr m₁ hu₁ d₁) (CSynthRule.udr m₂ hu₂ d₂) := by
  subst hu; subst hP; subst hG; subst hD; cases hm; cases hd; exact HEq.refl _

private theorem cSynthRule_rdl_heq {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {r₁ r₂ : sig.Z} {N₁ N₂ : CNeg sig.Z PA NA}
    {Γ₁ Γ₂ Γ₁' Γ₂' : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    {s₁ : Select (r₁, .neg N₁) Γ₁ Γ₁'} {s₂ : Select (r₂, .neg N₂) Γ₂ Γ₂'}
    {hr₁ : r₁ ∉ sig.unr} {hr₂ : r₂ ∉ sig.unr}
    {d₁ : CFocusL sig Γ₁' N₁ Δ₁} {d₂ : CFocusL sig Γ₂' N₂ Δ₂}
    (hr : r₁ = r₂) (hN : N₁ = N₂) (hG : Γ₁ = Γ₂) (hG' : Γ₁' = Γ₂') (hD : Δ₁ = Δ₂)
    (hs : HEq s₁ s₂) (hd : HEq d₁ d₂) :
    HEq (CSynthRule.rdl s₁ hr₁ d₁) (CSynthRule.rdl s₂ hr₂ d₂) := by
  subst hr; subst hN; subst hG; subst hG'; subst hD; cases hs; cases hd; exact HEq.refl _

private theorem cSynthRule_udl_heq {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {u₁ u₂ : sig.Z} {N₁ N₂ : CNeg sig.Z PA NA}
    {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    {m₁ : MemT (u₁, .neg N₁) Γ₁} {m₂ : MemT (u₂, .neg N₂) Γ₂}
    {hu₁ : u₁ ∈ sig.unr} {hu₂ : u₂ ∈ sig.unr}
    {d₁ : CFocusL sig Γ₁ N₁ Δ₁} {d₂ : CFocusL sig Γ₂ N₂ Δ₂}
    (hu : u₁ = u₂) (hN : N₁ = N₂) (hG : Γ₁ = Γ₂) (hD : Δ₁ = Δ₂)
    (hm : HEq m₁ m₂) (hd : HEq d₁ d₂) :
    HEq (CSynthRule.udl m₁ hu₁ d₁) (CSynthRule.udl m₂ hu₂ d₂) := by
  subst hu; subst hN; subst hG; subst hD; cases hm; cases hd; exact HEq.refl _

private theorem cSynthRuleMapZone_symm_heq {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
    {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) {S : CNeutral sig₁ PA NA}
    (r : CSynthRule sig₁ S) :
    HEq (cSynthRuleMapZone e.symm (cSynthRuleMapZone e r)) r := by
  cases r with
  | @rdr Γ Δ Δ' r P sel _ d =>
      exact cSynthRule_rdr_heq (e.toEquiv.symm_apply_apply r) (cPos_mapZone_symm e P)
        (mapCLCtx_symm_apply e Γ) (mapCRCtx_symm_apply e Δ) (mapCRCtx_symm_apply e Δ')
        (select_map_symm_heq (Prod.map e.toEquiv (CPMinus.mapZone e.toEquiv))
          (Prod.map e.symm.toEquiv (CPMinus.mapZone e.symm.toEquiv))
          (fun ⟨z', A⟩ ↦ Prod.ext (e.toEquiv.symm_apply_apply z') (cPMinus_mapZone_symm e A)) sel)
        (cFocusRMapZone_symm_heq e d)
  | @udr Γ Δ u P mem _ d =>
      exact cSynthRule_udr_heq (e.toEquiv.symm_apply_apply u) (cPos_mapZone_symm e P)
        (mapCLCtx_symm_apply e Γ) (mapCRCtx_symm_apply e Δ)
        (memT_map_symm_heq (Prod.map e.toEquiv (CPMinus.mapZone e.toEquiv))
          (Prod.map e.symm.toEquiv (CPMinus.mapZone e.symm.toEquiv))
          (fun ⟨z', A⟩ ↦ Prod.ext (e.toEquiv.symm_apply_apply z') (cPMinus_mapZone_symm e A)) mem)
        (cFocusRMapZone_symm_heq e d)
  | @rdl Γ Γ' Δ r N sel _ d =>
      exact cSynthRule_rdl_heq (e.toEquiv.symm_apply_apply r) (cNeg_mapZone_symm e N)
        (mapCLCtx_symm_apply e Γ) (mapCLCtx_symm_apply e Γ') (mapCRCtx_symm_apply e Δ)
        (select_map_symm_heq (Prod.map e.toEquiv (CNPlus.mapZone e.toEquiv))
          (Prod.map e.symm.toEquiv (CNPlus.mapZone e.symm.toEquiv))
          (fun ⟨z', A⟩ ↦ Prod.ext (e.toEquiv.symm_apply_apply z') (cNPlus_mapZone_symm e A)) sel)
        (cFocusLMapZone_symm_heq e d)
  | @udl Γ Δ u N mem _ d =>
      exact cSynthRule_udl_heq (e.toEquiv.symm_apply_apply u) (cNeg_mapZone_symm e N)
        (mapCLCtx_symm_apply e Γ) (mapCRCtx_symm_apply e Δ)
        (memT_map_symm_heq (Prod.map e.toEquiv (CNPlus.mapZone e.toEquiv))
          (Prod.map e.symm.toEquiv (CNPlus.mapZone e.symm.toEquiv))
          (fun ⟨z', A⟩ ↦ Prod.ext (e.toEquiv.symm_apply_apply z') (cNPlus_mapZone_symm e A)) mem)
        (cFocusLMapZone_symm_heq e d)

private theorem cSynthRuleMapZone_cast_heq {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
    {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) {S₁ S₂ : CNeutral sig₁ PA NA}
    (h : S₁ = S₂) (r : CSynthRule sig₁ S₁) :
    HEq (cSynthRuleMapZone e (h ▸ r : CSynthRule sig₁ S₂)) (cSynthRuleMapZone e r) := by
  subst h; exact HEq.refl _

private theorem sigIso_symm_symm {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
    (e : SigIso sig₁ sig₂) : e.symm.symm = e := by
  cases e; rfl

/-- Exact bijection of classical synthetic rules induced by a `SigIso`. -/
public def cSynthRuleSigIsoEquiv {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
    {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) (S : CNeutral sig₁ PA NA) :
    CSynthRule sig₁ S ≃ CSynthRule sig₂ (S.mapZone e) where
  toFun := cSynthRuleMapZone e
  invFun r := (cNeutral_mapZone_symm_apply e S) ▸ cSynthRuleMapZone e.symm r
  left_inv r := by
    apply eq_of_heq
    exact (eqRec_heq _ _).trans (cSynthRuleMapZone_symm_heq e r)
  right_inv r := by
    apply eq_of_heq
    have h1 := cSynthRuleMapZone_symm_heq e.symm r
    rw [sigIso_symm_symm] at h1
    exact (cSynthRuleMapZone_cast_heq e (cNeutral_mapZone_symm_apply e S)
      (cSynthRuleMapZone e.symm r)).trans h1

mutual
  public theorem cFocusRMapZone_premises {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
      {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) :
      ∀ {Γ : List (sig₁.Z × CNPlus sig₁.Z PA NA)} {P : CPos sig₁.Z PA NA}
        {Δ : List (sig₁.Z × CPMinus sig₁.Z PA NA)} (d : CFocusR sig₁ Γ P Δ),
        (cFocusRMapZone e d).premises = d.premises.map (CNeutral.mapZone e) :=
    fun {Γ} {P} {Δ} d ↦ match Γ, P, Δ, d with
    | _, .atom _, _, .pr _ _ _ => rfl
    | _, .tens _ _, _, .tensR _ _ d₁ d₂ => by
        change (cFocusRMapZone e d₁).premises ++ (cFocusRMapZone e d₂).premises =
          (d₁.premises ++ d₂.premises).map (CNeutral.mapZone e)
        rw [cFocusRMapZone_premises e d₁, cFocusRMapZone_premises e d₂, List.map_append]
    | _, .one, _, .oneR _ _ => rfl
    | _, .plus _ _, _, .plusR₁ d => cFocusRMapZone_premises e d
    | _, .plus _ _, _, .plusR₂ d => cFocusRMapZone_premises e d
    | Γ, .bang _ A, Δ, .bangR _ _ => by
        change cActivePremises sig₂ (Γ.map (Prod.map e.toEquiv (CNPlus.mapZone e.toEquiv))) []
          [A.mapZone e.toEquiv] (Δ.map (Prod.map e.toEquiv (CPMinus.mapZone e.toEquiv))) =
          (cActivePremises sig₁ Γ [] [A] Δ).map (CNeutral.mapZone e)
        simp only [cActivePremises_singleR, cDecompR_mapZone, List.map_map, Function.comp_def,
          CNeutral.mapZone, List.map_append]

  public theorem cFocusLMapZone_premises {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
      {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) :
      ∀ {Γ : List (sig₁.Z × CNPlus sig₁.Z PA NA)} {N : CNeg sig₁.Z PA NA}
        {Δ : List (sig₁.Z × CPMinus sig₁.Z PA NA)} (d : CFocusL sig₁ Γ N Δ),
        (cFocusLMapZone e d).premises = d.premises.map (CNeutral.mapZone e) :=
    fun {Γ} {N} {Δ} d ↦ match Γ, N, Δ, d with
    | _, .atom _, _, .nl _ _ _ => rfl
    | _, .with_ _ _, _, .withL₁ d => cFocusLMapZone_premises e d
    | _, .with_ _ _, _, .withL₂ d => cFocusLMapZone_premises e d
    | _, .par _ _, _, .parL _ _ d₁ d₂ => by
        change (cFocusLMapZone e d₁).premises ++ (cFocusLMapZone e d₂).premises =
          (d₁.premises ++ d₂.premises).map (CNeutral.mapZone e)
        rw [cFocusLMapZone_premises e d₁, cFocusLMapZone_premises e d₂, List.map_append]
    | _, .bot, _, .botL _ _ => rfl
    | _, .imp _ _, _, .impL _ _ d₁ d₂ => by
        change (cFocusRMapZone e d₁).premises ++ (cFocusLMapZone e d₂).premises =
          (d₁.premises ++ d₂.premises).map (CNeutral.mapZone e)
        rw [cFocusRMapZone_premises e d₁, cFocusLMapZone_premises e d₂, List.map_append]
    | Γ, .qmark _ A, Δ, .qmarkL _ _ => by
        change cActivePremises sig₂ (Γ.map (Prod.map e.toEquiv (CNPlus.mapZone e.toEquiv)))
          [A.mapZone e.toEquiv] [] (Δ.map (Prod.map e.toEquiv (CPMinus.mapZone e.toEquiv))) =
          (cActivePremises sig₁ Γ [A] [] Δ).map (CNeutral.mapZone e)
        simp only [cActivePremises_singleL, cDecompL_mapZone, List.map_map, Function.comp_def,
          CNeutral.mapZone, List.map_append]
end

public theorem cSynthRuleMapZone_premises {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
    {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) {S : CNeutral sig₁ PA NA}
    (r : CSynthRule sig₁ S) :
    (cSynthRuleMapZone e r).premises = r.premises.map (CNeutral.mapZone e) := by
  cases r with
  | rdr _ _ d => exact cFocusRMapZone_premises e d
  | udr _ _ d => exact cFocusRMapZone_premises e d
  | rdl _ _ d => exact cFocusLMapZone_premises e d
  | udl _ _ d => exact cFocusLMapZone_premises e d

/-- Any signature isomorphism `e : SigIso sig₁ sig₂` induces a focally adequate translation on CSL.
-/
public def cslSigIsoFocallyAdequate {sig₁ : SubexpSig.{u}} {sig₂ : SubexpSig.{u'}}
    {PA : Type v} {NA : Type w} (e : SigIso sig₁ sig₂) :
    FocallyAdequate (CSynthRule sig₁) CSynthRule.premises
      (CSynthRule sig₂) CSynthRule.premises
      (CNeutral.mapZone (PA := PA) (NA := NA) e) CNeutralPermT where
  ruleEquiv := cSynthRuleSigIsoEquiv e
  premRel r := by
    change Forall₂T CNeutralPermT (r.premises.map (CNeutral.mapZone e))
      (cSynthRuleMapZone e r).premises
    exact (cSynthRuleMapZone_premises e r).symm ▸ forall₂T_cNeutralPermT_refl _

/-- Encoding of intuitionistic logic (`clSig`) directly into classical linear logic (`llSig`)
obtained by composing `encIslToCslNeutralWithLin clSig (l, r)` with `splitSigRightClIsoLL`
(Corollary 18, `main.tex:1551-1571`). -/
@[expose] public def encIlToCllNeutral {PA : Type v} {NA : Type w}
    (S : INeutral SubexpSig.clSig PA NA) : CNeutral SubexpSig.llSig PA NA :=
  (encIslToCslNeutralWithLin SubexpSig.clSig (SubexpSig.clSig.lin, .right) S).mapZone
    splitSigRightClIsoLL

/-- **Corollary 18** (`main.tex:1551-1554`): there is a focally adequate
encoding of intuitionistic logic (`clSig`) directly into classical linear logic (`llSig`). -/
public def ilInCllFocallyAdequate {PA : Type v} {NA : Type w} :
    FocallyAdequate (ISynthRule SubexpSig.clSig) ISynthRule.premises
      (CSynthRule SubexpSig.llSig) CSynthRule.premises
      (encIlToCllNeutral (PA := PA) (NA := NA)) CNeutralPermT where
  ruleEquiv S :=
    (iSynthRuleEquivC (lin₀ := (SubexpSig.clSig.lin, .right)) S).trans
      (cSynthRuleSigIsoEquiv splitSigRightClIsoLL _)
  premRel {S} r := by
    have h1 := cSynthRuleMapZone_premises splitSigRightClIsoLL
      (i2cSynthRuleToC (lin₀ := (SubexpSig.clSig.lin, .right)) r)
    have h2 := i2cSynthRuleToC_premises (lin₀ := (SubexpSig.clSig.lin, .right)) r
    have hEq :
        ((iSynthRuleEquivC (lin₀ := (SubexpSig.clSig.lin, .right)) S).trans
          (cSynthRuleSigIsoEquiv splitSigRightClIsoLL _) r).premises =
        r.premises.map encIlToCllNeutral := by
      change (cSynthRuleMapZone splitSigRightClIsoLL
        (i2cSynthRuleToC (lin₀ := (SubexpSig.clSig.lin, .right)) r)).premises = _
      exact h1.trans ((congrArg (List.map (CNeutral.mapZone splitSigRightClIsoLL)) h2).trans
        (List.map_map (g := CNeutral.mapZone splitSigRightClIsoLL)
          (f := (encIslToCslNeutralWithLin SubexpSig.clSig (SubexpSig.clSig.lin, .right) :
            INeutral SubexpSig.clSig PA NA → CNeutral (splitSigRight SubexpSig.clSig) PA NA))))
    exact hEq.symm ▸ forall₂T_cNeutralPermT_refl _

/-- Open-derivation bijection induced by Corollary 18 (`main.tex:1551-1554`) via focal adequacy
(Definition 2, `main.tex:364-368`). -/
public noncomputable def ilInCllOpenDerivEquiv {PA : Type v} {NA : Type w}
    (S : INeutral SubexpSig.clSig PA NA) :
    ISynthPartialDeriv SubexpSig.clSig S ≃
      CSynthPartialDeriv SubexpSig.llSig (encIlToCllNeutral S) :=
  focallyAdequateOpenDerivEquiv (α := PUnit.{1}) ilInCllFocallyAdequate
    (tr := cSynthRulePermEquiv)
    (trPrem := cSynthRulePermEquivPremRel)
    (rRefl := fun T ↦ (PermT.refl T.left, PermT.refl T.right))
    (rTrans := fun p q ↦ (PermT.trans p.1 q.1, PermT.trans p.2 q.2))
    S

/-- Full adequacy (Definition 1, `main.tex:338-340`) on closed synthetic proofs for Corollary 18
(`main.tex:1551-1554`). -/
public noncomputable def ilInCllSynthProofEquiv {PA : Type v} {NA : Type w} :
    Adequate (ISynthProof SubexpSig.clSig) (CSynthProof SubexpSig.llSig)
      (encIlToCllNeutral (PA := PA) (NA := NA)) :=
  focallyAdequateSynthProofEquiv ilInCllFocallyAdequate
    (tr := cSynthRulePermEquiv)
    (trPrem := cSynthRulePermEquivPremRel)
    (rRefl := fun T ↦ (PermT.refl T.left, PermT.refl T.right))
    (rTrans := fun p q ↦ (PermT.trans p.1 q.1, PermT.trans p.2 q.2))

/-- Global adequacy (Definition 1, `main.tex:335-337`) on synthetic proofs for Corollary 18
(`main.tex:1551-1554`). -/
public theorem il_in_cll_globallyAdequate {PA : Type v} {NA : Type w} :
    GloballyAdequate (ISynthProof SubexpSig.clSig) (CSynthProof SubexpSig.llSig)
      (encIlToCllNeutral (PA := PA) (NA := NA)) :=
  focallyAdequate_globallyAdequate ilInCllFocallyAdequate
    (tr := cSynthRulePermEquiv)
    (trPrem := cSynthRulePermEquivPremRel)
    (rRefl := fun T ↦ (PermT.refl T.left, PermT.refl T.right))
    (rTrans := fun p q ↦ (PermT.trans p.1 q.1, PermT.trans p.2 q.2))

/-- Global adequacy at the level of raw Figure 2 `IProof` and Figure 1 `CProof` derivations for
Corollary 18 (`main.tex:1551-1554`). -/
public theorem il_in_cll_rawProof_iff {PA : Type v} {NA : Type w}
    (S : INeutral SubexpSig.clSig PA NA) :
    Nonempty (IProof SubexpSig.clSig (.neutral S)) ↔
      Nonempty (CProof SubexpSig.llSig (.neutral (encIlToCllNeutral S))) :=
  (iProof_nonempty_iff_iSynthProof S).trans
    ((il_in_cll_globallyAdequate S).trans
      (cProof_nonempty_iff_cSynthProof (encIlToCllNeutral S)).symm)

end SigIsoTransport

/-! ### Mutual expressivity composition and concrete witnesses -/

section ExpressivityAndWitnesses

private def forall₂T_map_both {α : Type u} {β : Type u'}
    {R : α → α → Type v} {S : β → β → Type w} (f : α → β)
    (hf : ∀ {a₁ a₂}, R a₁ a₂ → S (f a₁) (f a₂)) :
    ∀ {xs ys : List α}, Forall₂T R xs ys → Forall₂T S (xs.map f) (ys.map f)
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h tl => .cons (hf h) (forall₂T_map_both f hf tl)

private def forall₂T_trans_same {α : Type u} {R : α → α → Type w}
    (rTrans : ∀ a b c, R a b → R b c → R a c) :
    ∀ {xs ys zs : List α}, Forall₂T R xs ys → Forall₂T R ys zs → Forall₂T R xs zs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂ =>
      .cons (rTrans _ _ _ h₁ h₂) (forall₂T_trans_same rTrans t₁ t₂)

/-- Composition of two focally adequate encodings when the second respects the first's target
equivalence relation (`main.tex:383-384, 1576-1578`). -/
public def focallyAdequateComp
    {Seq₁ : Type u} {Seq₂ : Type u'} {Seq₃ : Type u}
    {Rule₁ : Seq₁ → Type v} {Prem₁ : ∀ {S}, Rule₁ S → List Seq₁}
    {Rule₂ : Seq₂ → Type v} {Prem₂ : ∀ {T}, Rule₂ T → List Seq₂}
    {Rule₃ : Seq₃ → Type w} {Prem₃ : ∀ {U}, Rule₃ U → List Seq₃}
    {enc₁₂ : Seq₁ → Seq₂} {enc₂₃ : Seq₂ → Seq₃}
    {Rel₂ : Seq₂ → Seq₂ → Type v} {Rel₃ : Seq₃ → Seq₃ → Type w}
    (fa₁₂ : FocallyAdequate Rule₁ Prem₁ Rule₂ Prem₂ enc₁₂ Rel₂)
    (fa₂₃ : FocallyAdequate Rule₂ Prem₂ Rule₃ Prem₃ enc₂₃ Rel₃)
    (mapRel : ∀ {T₁ T₂}, Rel₂ T₁ T₂ → Rel₃ (enc₂₃ T₁) (enc₂₃ T₂))
    (rTrans : ∀ {U₁ U₂ U₃}, Rel₃ U₁ U₂ → Rel₃ U₂ U₃ → Rel₃ U₁ U₃) :
    FocallyAdequate Rule₁ Prem₁ Rule₃ Prem₃ (enc₂₃ ∘ enc₁₂) Rel₃ where
  ruleEquiv S := (fa₁₂.ruleEquiv S).trans (fa₂₃.ruleEquiv (enc₁₂ S))
  premRel r := by
    have h1 := fa₁₂.premRel r
    have h2 := fa₂₃.premRel (fa₁₂.ruleEquiv _ r)
    rw [← List.map_map]
    exact forall₂T_trans_same (R := Rel₃) (fun _ _ _ a b ↦ rTrans a b)
      (forall₂T_map_both enc₂₃ mapRel h1) h2

/-- Round-trip focal adequacy from CSL to CSL via ISL (Theorem 12 followed by Theorem 17). -/
public noncomputable def cslViaIslFocallyAdequate (sig : SubexpSig.{u})
    {PA : Type v} {NA : Type w} :
    FocallyAdequate (CSynthRule sig) CSynthRule.premises
      (CSynthRule (splitSig sig)) CSynthRule.premises
      (encIslToCslNeutral sig ∘ encCslToIslNeutral sig (PA := PA) (NA := NA)) CNeutralPermT :=
  focallyAdequateComp (cslToIslFocallyAdequate sig) (islToCslFocallyAdequate sig)
    (fun ⟨pL, ⟨hR⟩⟩ ↦ (pL.map (trLPEntry sig), by
      change PermT [trRPEntry sig _] [trRPEntry sig _]
      rw [hR]; exact PermT.refl _))
    (fun p q ↦ (p.1.trans q.1, p.2.trans q.2))

/-- Round-trip focal adequacy from ISL to ISL via CSL (Theorem 17 followed by Theorem 12). -/
public noncomputable def islViaCslFocallyAdequate (sig : SubexpSig.{u})
    {PA : Type v} {NA : Type w} :
    FocallyAdequate (ISynthRule sig) ISynthRule.premises
      (ISynthRule (splitSig sig)) ISynthRule.premises
      (encCslToIslNeutral (splitSig sig) ∘ encIslToCslNeutral sig (PA := PA) (NA := NA))
      INeutralPermT :=
  focallyAdequateComp (islToCslFocallyAdequate sig) (cslToIslFocallyAdequate (splitSig sig))
    (fun ⟨pL, pR⟩ ↦
      ((pL.map (Prod.map id (encLP (splitSig sig)))).append
        (pR.map (Prod.map id (encRP (splitSig sig)))), ⟨rfl⟩))
    (fun p q ↦ (p.1.trans q.1, ⟨p.2.down.trans q.2.down⟩))

/-- Concrete non-degenerate provability witness for Corollary 18 (`main.tex:1551-1554`):
`l : !_l (p ⊸ qmark_l p)` is provable in IL (`clSig`), and its CLL encoding `encIlToCllNeutral`
is provable in `llSig`. -/
public theorem il_in_cll_identity_witness :
    let S : INeutral SubexpSig.clSig Nat Nat :=
      ⟨[], (SubexpSig.clSig.lin, .pos (.bang SubexpSig.clSig.lin (.neg (.imp (.atom 0)
        (.qmark SubexpSig.clSig.lin (.pos (.atom 0)))))))⟩
    Nonempty (ISynthProof SubexpSig.clSig S) ∧
    Nonempty (CSynthProof SubexpSig.llSig (encIlToCllNeutral S)) := by
  let S : INeutral SubexpSig.clSig Nat Nat :=
    ⟨[], (SubexpSig.clSig.lin, .pos (.bang SubexpSig.clSig.lin (.neg (.imp (.atom 0)
      (.qmark SubexpSig.clSig.lin (.pos (.atom 0)))))))⟩
  have hI : Nonempty (ISynthProof SubexpSig.clSig S) := by
    refine ⟨.step (.dr (.bangR (fun _ h ↦ nomatch h))) (.cons ?_ .nil)⟩
    exact .step (.dr (.pr (.here []) AllUnr.nil)) .nil
  exact ⟨hI, (il_in_cll_globallyAdequate S).mp hI⟩

private theorem no_il_atomic_proof :
    ISynthProof SubexpSig.clSig
      (⟨[], (SubexpSig.clSig.lin, IPMinus.pos (.atom 0))⟩ :
        INeutral SubexpSig.clSig Nat Nat) → False
  | .leaf h => nomatch h
  | .step (.dr (.pr sel _)) _ => nomatch sel
  | .step (.rdl sel _ _) _ => nomatch sel
  | .step (.udl mem _ _) _ => nomatch mem

/-- Concrete non-degenerate unprovability witness for Corollary 18 (`main.tex:1551-1554`): the
atomic sequent `· ⊢ l : p` is unprovable in IL (`clSig`), and therefore its CLL encoding
`encIlToCllNeutral` is unprovable in `llSig` as well. -/
public theorem il_in_cll_atomic_unprovable_witness :
    let S : INeutral SubexpSig.clSig Nat Nat := ⟨[], (SubexpSig.clSig.lin, .pos (.atom 0))⟩
    IsEmpty (ISynthProof SubexpSig.clSig S) ∧
    IsEmpty (CSynthProof SubexpSig.llSig (encIlToCllNeutral S)) := by
  let S : INeutral SubexpSig.clSig Nat Nat := ⟨[], (SubexpSig.clSig.lin, .pos (.atom 0))⟩
  have hI : IsEmpty (ISynthProof SubexpSig.clSig S) := ⟨no_il_atomic_proof⟩
  refine ⟨hI, ⟨fun d ↦ ?_⟩⟩
  have hNe : Nonempty (ISynthProof SubexpSig.clSig S) :=
    (il_in_cll_globallyAdequate S).mpr ⟨d⟩
  exact hNe.elim hI.false

end ExpressivityAndWitnesses

end Papers.arxiv_1006_3134
