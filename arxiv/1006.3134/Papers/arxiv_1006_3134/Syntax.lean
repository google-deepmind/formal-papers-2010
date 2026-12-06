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

public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Defs.PartialOrder

import Mathlib.Logic.Equiv.Basic

/-!
# Subexponential Signatures, Polarised Syntax, and Focal Adequacy Framework

This module defines subexponential signatures, polarised classical and intuitionistic syntax,
and the general adequacy and focal-adequacy framework for Kaustuv Chaudhuri,
*"Classical and Intuitionistic Subexponential Logics are Equally Expressive"*
(`arXiv:1006.3134v1`, `main.tex`).

## Main definitions

- `SubexpSig`, `SigIso`, `SubexpSig.IsLinMinimal`, `SubexpSig.IsUnrTop`: subexponential
  signatures `⟨Z, ≤, l, U⟩` (`main.tex:425-438`), signature isomorphisms, and the three familiar
  instances `mallSig`, `llSig`, and `clSig` (`main.tex:738-750`).
- `CPos`, `CNeg`, `CNPlus`, `CPMinus`, `CFormula`, `CPos.IsStrictlyPolar`: polarised syntax for
  classical subexponential logic (`main.tex:404-416`).
- `IPos`, `INeg`, `INPlus`, `IPMinus`, `IFormula`: polarised syntax for intuitionistic
  subexponential logic (`main.tex:757-792`), together with canonical embeddings into classical
  syntax.
- `Forall₂T`, `SynthOpenDeriv`, `SynthProof`, `SynthPartialDeriv`, `GloballyAdequate`,
  `Adequate`, `FocallyAdequate`: levels of adequacy (`main.tex:331-345`) and focal adequacy
  (`main.tex:364-368`).

## Main results

- `focallyAdequateOpenDerivEquiv`, `focallyAdequateSynthProofEquiv`,
  `focallyAdequate_globallyAdequate`: focal adequacy together with target neutral-sequent
  transport yields an exact bijection of open (partial) synthetic derivations preserving leaves,
  full adequacy on closed synthetic proofs, and global provability equivalence.
-/

public section

namespace Papers.arxiv_1006_3134

universe u v w u' v' w'

/-! ### Subexponential signatures and familiar instances (`main.tex:425-438`, `738-750`) -/

/-- A subexponential signature `⟨Z, ≤, l, U⟩` (`main.tex:425-438`): a preordered type of zones
with a distinguished working zone `lin` and an upward-closed set `unr` of unrestricted zones. -/
@[ext]
public structure SubexpSig : Type (u + 1) where
  /-- The set of subexponential zones `Z`. -/
  Z : Type u
  /-- The preorder `≤` on zones. -/
  preorder : Preorder Z
  /-- The distinguished working zone `l ∈ Z`. -/
  lin : Z
  /-- The set `U ⊆ Z` of unrestricted zones (admitting weakening and contraction). -/
  unr : Set Z
  /-- Upward closure of `U` under `≤`. -/
  unr_upward : ∀ {z₁ z₂ : Z}, preorder.le z₁ z₂ → z₁ ∈ unr → z₂ ∈ unr

/-- Order-preserving isomorphism between two subexponential signatures. -/
public structure SigIso (sig₁ : SubexpSig.{u}) (sig₂ : SubexpSig.{v}) : Type (max u v) where
  /-- Underlying bijection on zones. -/
  toEquiv : sig₁.Z ≃ sig₂.Z
  /-- Preservation and reflection of the zone preorder. -/
  map_le_iff : ∀ x y : sig₁.Z, sig₂.preorder.le (toEquiv x) (toEquiv y) ↔ sig₁.preorder.le x y
  /-- Preservation of the working zone. -/
  map_lin : toEquiv sig₁.lin = sig₂.lin
  /-- Preservation and reflection of unrestricted zones. -/
  map_unr_iff : ∀ z : sig₁.Z, toEquiv z ∈ sig₂.unr ↔ z ∈ sig₁.unr

namespace SubexpSig

/-- The working zone `l` is `≤`-minimal in `sig` (holds in `mallSig`, `llSig`, `clSig`). -/
@[expose] public def IsLinMinimal (sig : SubexpSig.{u}) : Prop :=
  ∀ z : sig.Z, sig.preorder.le sig.lin z

/-- Every unrestricted zone lies above every zone in `sig` (holds in `mallSig`, `llSig`,
`clSig`). -/
@[expose] public def IsUnrTop (sig : SubexpSig.{u}) : Prop :=
  ∀ z u : sig.Z, u ∈ sig.unr → sig.preorder.le z u

/-- **Fact 7** (`main.tex:738-750`): familiar instance for polarised
multiplicative additive linear logic `mall = ⟨{l}, ·, l, ∅⟩` (`main.tex:740-743`). -/
@[expose] public def mallSig : SubexpSig.{0} where
  Z := PUnit
  preorder := inferInstance
  lin := PUnit.unit
  unr := ∅
  unr_upward := fun _ h ↦ h

/-- The two zones of linear logic: working (`lin`) and unrestricted (`unr`). -/
public inductive LLZone : Type
  | lin
  | unr
  deriving DecidableEq

/-- Preorder relation on `LLZone` with `lin ≤ unr` and `¬(unr ≤ lin)`. -/
@[expose] public def llZoneLe : LLZone → LLZone → Prop
  | .lin, _ => True
  | .unr, .unr => True
  | .unr, .lin => False

/-- Preorder structure on `LLZone`. -/
@[expose, instance_reducible] public def llZonePreorder : Preorder LLZone where
  le := llZoneLe
  le_refl z := by cases z <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all [llZoneLe]

/-- Familiar instance: polarised linear logic `ll = ⟨{l, u}, l ≤ u, l, {u}⟩`
(`main.tex:744-746`). -/
@[expose] public def llSig : SubexpSig.{0} where
  Z := LLZone
  preorder := llZonePreorder
  lin := .lin
  unr := {LLZone.unr}
  unr_upward := fun {z₁ z₂} hle h1 ↦ by
    cases z₁ <;> cases z₂
    · exact h1
    · rfl
    · exact False.elim hle
    · rfl

/-- Familiar instance: polarised classical/intuitionistic logic `l = ⟨{l}, ·, l, {l}⟩`
(`main.tex:747-748`). -/
@[expose] public def clSig : SubexpSig.{0} where
  Z := PUnit
  preorder := inferInstance
  lin := PUnit.unit
  unr := Set.univ
  unr_upward := fun _ _ ↦ trivial

public theorem mallSig_isLinMinimal : mallSig.IsLinMinimal := fun _ ↦ trivial

public theorem mallSig_isUnrTop : mallSig.IsUnrTop := fun _ _ h ↦ False.elim h

public theorem llSig_isLinMinimal : llSig.IsLinMinimal := fun z ↦ by cases z <;> trivial

public theorem llSig_isUnrTop : llSig.IsUnrTop := fun z u hu ↦ by
  have hu' : u = LLZone.unr := hu
  subst hu'
  cases z <;> trivial

public theorem clSig_isLinMinimal : clSig.IsLinMinimal := fun _ ↦ trivial

public theorem clSig_isUnrTop : clSig.IsUnrTop := fun _ _ _ ↦ trivial

end SubexpSig

/-! ### Polarised syntax for classical and intuitionistic subexponential logics -/

mutual
  /-- Positive formulas `P, Q` of classical subexponential logic (`main.tex:408`). -/
  public inductive CPos (Z : Type u) (PA : Type v) (NA : Type w) : Type (max u v w)
    | atom (p : PA)
    | tens (P Q : CPos Z PA NA)
    | one
    | plus (P Q : CPos Z PA NA)
    | zero
    | bang (z : Z) (A : CNPlus Z PA NA)

  /-- Negative formulas `N, M` of classical subexponential logic (`main.tex:409-410`). -/
  public inductive CNeg (Z : Type u) (PA : Type v) (NA : Type w) : Type (max u v w)
    | atom (n : NA)
    | with_ (N M : CNeg Z PA NA)
    | top
    | par (N M : CNeg Z PA NA)
    | bot
    | imp (P : CPos Z PA NA) (N : CNeg Z PA NA)
    | qmark (z : Z) (A : CPMinus Z PA NA)

  /-- Classical `N⁺`: either a negative formula `N` or a positive atom `p` (`main.tex:413-414`). -/
  public inductive CNPlus (Z : Type u) (PA : Type v) (NA : Type w) : Type (max u v w)
    | neg (N : CNeg Z PA NA)
    | patom (p : PA)

  /-- Classical `P⁻`: either a positive formula `P` or a negative atom `n` (`main.tex:413-414`). -/
  public inductive CPMinus (Z : Type u) (PA : Type v) (NA : Type w) : Type (max u v w)
    | pos (P : CPos Z PA NA)
    | natom (n : NA)
end

/-- Arbitrary classical formula (`A, B` in `main.tex:415`): positive or negative. -/
public abbrev CFormula (Z : Type u) (PA : Type v) (NA : Type w) :=
  CPos Z PA NA ⊕ CNeg Z PA NA

mutual
  /-- Size measure on `CPos` for well-founded inductions. -/
  @[expose] public def CPos.size {Z : Type u} {PA : Type v} {NA : Type w} : CPos Z PA NA → ℕ
    | .atom _ => 1
    | .tens P Q => P.size + Q.size + 1
    | .one => 1
    | .plus P Q => P.size + Q.size + 1
    | .zero => 1
    | .bang _ A => A.size + 1

  /-- Size measure on `CNeg` for well-founded inductions. -/
  @[expose] public def CNeg.size {Z : Type u} {PA : Type v} {NA : Type w} : CNeg Z PA NA → ℕ
    | .atom _ => 1
    | .with_ N M => N.size + M.size + 1
    | .top => 1
    | .par N M => N.size + M.size + 1
    | .bot => 1
    | .imp P N => P.size + N.size + 1
    | .qmark _ A => A.size + 1

  /-- Size measure on `CNPlus`. -/
  @[expose] public def CNPlus.size {Z : Type u} {PA : Type v} {NA : Type w} : CNPlus Z PA NA → ℕ
    | .neg N => N.size
    | .patom _ => 1

  /-- Size measure on `CPMinus`. -/
  @[expose] public def CPMinus.size {Z : Type u} {PA : Type v} {NA : Type w} : CPMinus Z PA NA → ℕ
    | .pos P => P.size
    | .natom _ => 1
end

mutual
  /-- Predicate picking out the strictly polarity-switching fragment where `!_z` only wraps
  negative formulas `N` and `?_z` only wraps positive formulas `P` (`main.tex:1044, 1056`). -/
  @[expose] public def CPos.IsStrictlyPolar {Z : Type u} {PA : Type v} {NA : Type w} :
      CPos Z PA NA → Prop
    | .atom _ => True
    | .tens P Q => P.IsStrictlyPolar ∧ Q.IsStrictlyPolar
    | .one => True
    | .plus P Q => P.IsStrictlyPolar ∧ Q.IsStrictlyPolar
    | .zero => True
    | .bang _ (.neg N) => N.IsStrictlyPolar
    | .bang _ (.patom _) => False

  /-- Strictly polarity-switching predicate on `CNeg`. -/
  @[expose] public def CNeg.IsStrictlyPolar {Z : Type u} {PA : Type v} {NA : Type w} :
      CNeg Z PA NA → Prop
    | .atom _ => True
    | .with_ N M => N.IsStrictlyPolar ∧ M.IsStrictlyPolar
    | .top => True
    | .par N M => N.IsStrictlyPolar ∧ M.IsStrictlyPolar
    | .bot => True
    | .imp P N => P.IsStrictlyPolar ∧ N.IsStrictlyPolar
    | .qmark _ (.pos P) => P.IsStrictlyPolar
    | .qmark _ (.natom _) => False
end

/-- Strictly polarity-switching predicate on `CNPlus`. -/
@[expose] public def CNPlus.IsStrictlyPolar {Z : Type u} {PA : Type v} {NA : Type w} :
    CNPlus Z PA NA → Prop
  | .neg N => N.IsStrictlyPolar
  | .patom _ => True

/-- Strictly polarity-switching predicate on `CPMinus`. -/
@[expose] public def CPMinus.IsStrictlyPolar {Z : Type u} {PA : Type v} {NA : Type w} :
    CPMinus Z PA NA → Prop
  | .pos P => P.IsStrictlyPolar
  | .natom _ => True

mutual
  /-- **Definition 8** (`main.tex:762-792`): positive formulas `P, Q` of
  intuitionistic subexponential logic (`main.tex:769-775`). -/
  public inductive IPos (Z : Type u) (PA : Type v) (NA : Type w) : Type (max u v w)
    | atom (p : PA)
    | tens (P Q : IPos Z PA NA)
    | one
    | plus (P Q : IPos Z PA NA)
    | zero
    | bang (z : Z) (A : INPlus Z PA NA)

  /-- Negative formulas `N, M` of intuitionistic subexponential logic (omitting `⅋` and `⊥`;
  `main.tex:769-775`). -/
  public inductive INeg (Z : Type u) (PA : Type v) (NA : Type w) : Type (max u v w)
    | atom (n : NA)
    | with_ (N M : INeg Z PA NA)
    | top
    | imp (P : IPos Z PA NA) (N : INeg Z PA NA)
    | qmark (z : Z) (A : IPMinus Z PA NA)

  /-- Intuitionistic `N⁺`: a negative formula `N` or a positive atom `p` (`main.tex:790-791`). -/
  public inductive INPlus (Z : Type u) (PA : Type v) (NA : Type w) : Type (max u v w)
    | neg (N : INeg Z PA NA)
    | patom (p : PA)

  /-- Intuitionistic `P⁻`: a positive formula `P` or a negative atom `n` (`main.tex:790-791`). -/
  public inductive IPMinus (Z : Type u) (PA : Type v) (NA : Type w) : Type (max u v w)
    | pos (P : IPos Z PA NA)
    | natom (n : NA)
end

/-- Arbitrary intuitionistic formula: positive or negative. -/
public abbrev IFormula (Z : Type u) (PA : Type v) (NA : Type w) :=
  IPos Z PA NA ⊕ INeg Z PA NA

mutual
  /-- Size measure on `IPos`. -/
  @[expose] public def IPos.size {Z : Type u} {PA : Type v} {NA : Type w} : IPos Z PA NA → ℕ
    | .atom _ => 1
    | .tens P Q => P.size + Q.size + 1
    | .one => 1
    | .plus P Q => P.size + Q.size + 1
    | .zero => 1
    | .bang _ A => A.size + 1

  /-- Size measure on `INeg`. -/
  @[expose] public def INeg.size {Z : Type u} {PA : Type v} {NA : Type w} : INeg Z PA NA → ℕ
    | .atom _ => 1
    | .with_ N M => N.size + M.size + 1
    | .top => 1
    | .imp P N => P.size + N.size + 1
    | .qmark _ A => A.size + 1

  /-- Size measure on `INPlus`. -/
  @[expose] public def INPlus.size {Z : Type u} {PA : Type v} {NA : Type w} : INPlus Z PA NA → ℕ
    | .neg N => N.size
    | .patom _ => 1

  /-- Size measure on `IPMinus`. -/
  @[expose] public def IPMinus.size {Z : Type u} {PA : Type v} {NA : Type w} : IPMinus Z PA NA → ℕ
    | .pos P => P.size
    | .natom _ => 1
end

mutual
  /-- Canonical inclusion of intuitionistic positive formulas into classical positive formulas. -/
  @[expose] public def IPos.toCPos {Z : Type u} {PA : Type v} {NA : Type w} :
      IPos Z PA NA → CPos Z PA NA
    | .atom p => .atom p
    | .tens P Q => .tens P.toCPos Q.toCPos
    | .one => .one
    | .plus P Q => .plus P.toCPos Q.toCPos
    | .zero => .zero
    | .bang z A => .bang z A.toCNPlus

  /-- Canonical inclusion of intuitionistic negative formulas into classical negative formulas. -/
  @[expose] public def INeg.toCNeg {Z : Type u} {PA : Type v} {NA : Type w} :
      INeg Z PA NA → CNeg Z PA NA
    | .atom n => .atom n
    | .with_ N M => .with_ N.toCNeg M.toCNeg
    | .top => .top
    | .imp P N => .imp P.toCPos N.toCNeg
    | .qmark z A => .qmark z A.toCPMinus

  /-- Canonical inclusion of `INPlus` into `CNPlus`. -/
  @[expose] public def INPlus.toCNPlus {Z : Type u} {PA : Type v} {NA : Type w} :
      INPlus Z PA NA → CNPlus Z PA NA
    | .neg N => .neg N.toCNeg
    | .patom p => .patom p

  /-- Canonical inclusion of `IPMinus` into `CPMinus`. -/
  @[expose] public def IPMinus.toCPMinus {Z : Type u} {PA : Type v} {NA : Type w} :
      IPMinus Z PA NA → CPMinus Z PA NA
    | .pos P => .pos P.toCPos
    | .natom n => .natom n
end

mutual
  /-- Rename zones along `f : Z → Z'` in `CPos`. -/
  @[expose] public def CPos.mapZone {Z : Type u} {Z' : Type u'} {PA : Type v} {NA : Type w}
      (f : Z → Z') : CPos Z PA NA → CPos Z' PA NA
    | .atom p => .atom p
    | .tens P Q => .tens (P.mapZone f) (Q.mapZone f)
    | .one => .one
    | .plus P Q => .plus (P.mapZone f) (Q.mapZone f)
    | .zero => .zero
    | .bang z A => .bang (f z) (A.mapZone f)

  /-- Rename zones along `f : Z → Z'` in `CNeg`. -/
  @[expose] public def CNeg.mapZone {Z : Type u} {Z' : Type u'} {PA : Type v} {NA : Type w}
      (f : Z → Z') : CNeg Z PA NA → CNeg Z' PA NA
    | .atom n => .atom n
    | .with_ N M => .with_ (N.mapZone f) (M.mapZone f)
    | .top => .top
    | .par N M => .par (N.mapZone f) (M.mapZone f)
    | .bot => .bot
    | .imp P N => .imp (P.mapZone f) (N.mapZone f)
    | .qmark z A => .qmark (f z) (A.mapZone f)

  /-- Rename zones along `f : Z → Z'` in `CNPlus`. -/
  @[expose] public def CNPlus.mapZone {Z : Type u} {Z' : Type u'} {PA : Type v} {NA : Type w}
      (f : Z → Z') : CNPlus Z PA NA → CNPlus Z' PA NA
    | .neg N => .neg (N.mapZone f)
    | .patom p => .patom p

  /-- Rename zones along `f : Z → Z'` in `CPMinus`. -/
  @[expose] public def CPMinus.mapZone {Z : Type u} {Z' : Type u'} {PA : Type v} {NA : Type w}
      (f : Z → Z') : CPMinus Z PA NA → CPMinus Z' PA NA
    | .pos P => .pos (P.mapZone f)
    | .natom n => .natom n
end

/-! ### Levels of adequacy and focal adequacy (`main.tex:331-368`) -/

/-- Proof-relevant pointwise relation `R` between two lists of equal length. -/
public inductive Forall₂T {α : Type u} {β : Type v} (R : α → β → Type w) :
    List α → List β → Type (max u v w)
  | nil : Forall₂T R [] []
  | cons {a : α} {b : β} {l₁ : List α} {l₂ : List β} :
      R a b → Forall₂T R l₁ l₂ → Forall₂T R (a :: l₁) (b :: l₂)

namespace Forall₂T

/-- Append two `Forall₂T` witnesses. -/
@[expose] public def append {α : Type u} {β : Type v} {R : α → β → Type w}
    {l₁ l₁' : List α} {l₂ l₂' : List β} :
    Forall₂T R l₁ l₂ → Forall₂T R l₁' l₂' → Forall₂T R (l₁ ++ l₁') (l₂ ++ l₂')
  | .nil, h₂ => h₂
  | .cons r h₁, h₂ => .cons r (h₁.append h₂)

/-- Reflexivity when `R` is reflexive. -/
@[expose] public def refl {α : Type u} {R : α → α → Type w} (hr : ∀ a, R a a) :
    (l : List α) → Forall₂T R l l
  | [] => .nil
  | a :: l => .cons (hr a) (refl hr l)

/-- Build `Forall₂T R l₁ l₂` from `l₁ = l₂` and reflexivity of `R`. -/
@[expose] public def ofEq {α : Type u} {R : α → α → Type w}
    (hr : ∀ a, R a a) {l₁ l₂ : List α} (h : l₁ = l₂) : Forall₂T R l₁ l₂ :=
  h ▸ refl hr l₁

/-- Pointwise transitivity of `Forall₂T R`. -/
@[expose] public def trans {α : Type u} {R : α → α → Type w}
    (rTrans : ∀ {A B C : α}, R A B → R B C → R A C) :
    {l₁ l₂ l₃ : List α} → Forall₂T R l₁ l₂ → Forall₂T R l₂ l₃ → Forall₂T R l₁ l₃
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons r₁ h₁, .cons r₂ h₂ =>
      .cons (rTrans r₁ r₂) (trans (R := R) rTrans h₁ h₂)

end Forall₂T

section SynthDeriv

variable {Seq : Type u} (Rule : Seq → Type v)
  (prem : ∀ {S : Seq}, Rule S → List Seq) (L : Seq → Type w)

mutual
  /-- Open (partial) synthetic derivation of a neutral sequent `S` with unproved neutral leaves
  inhabiting `L` (`main.tex:341-343`, abstract `main.tex:285-286`). -/
  public inductive SynthOpenDeriv : Seq → Type (max u v w)
    | leaf {S : Seq} (h : L S) : SynthOpenDeriv S
    | step {S : Seq} (r : Rule S) (children : SynthOpenDerivList (prem r)) : SynthOpenDeriv S

  /-- List of open synthetic derivations matching a premise list. -/
  public inductive SynthOpenDerivList : List Seq → Type (max u v w)
    | nil : SynthOpenDerivList []
    | cons {S : Seq} {Ss : List Seq}
        (hd : SynthOpenDeriv S) (tl : SynthOpenDerivList Ss) : SynthOpenDerivList (S :: Ss)
end

end SynthDeriv

mutual
  /-- Open (unproved) neutral sequent leaves of a partial synthetic derivation. -/
  @[expose] public def SynthOpenDeriv.leaves {Seq : Type u} {Rule : Seq → Type v}
      {prem : ∀ {S : Seq}, Rule S → List Seq} {α : Type w} :
      {S : Seq} → SynthOpenDeriv Rule prem (fun _ ↦ α) S → List Seq
    | S, .leaf _ => [S]
    | _, .step _ children => children.leaves

  /-- Open neutral sequent leaves of a list of partial synthetic derivations. -/
  @[expose] public def SynthOpenDerivList.leaves {Seq : Type u} {Rule : Seq → Type v}
      {prem : ∀ {S : Seq}, Rule S → List Seq} {α : Type w} :
      {Ss : List Seq} → SynthOpenDerivList Rule prem (fun _ ↦ α) Ss → List Seq
    | [], .nil => []
    | _ :: _, .cons hd tl => hd.leaves ++ tl.leaves
end

/-- Closed synthetic proof: an open synthetic derivation with no open leaves. -/
public abbrev SynthProof {Seq : Type u} (Rule : Seq → Type v)
    (prem : ∀ {S : Seq}, Rule S → List Seq) (S : Seq) : Type (max u v) :=
  SynthOpenDeriv Rule prem (fun _ ↦ PEmpty.{1}) S

/-- Partial (open) synthetic derivation whose leaves are unproved neutral sequents. -/
public abbrev SynthPartialDeriv {Seq : Type u} (Rule : Seq → Type v)
    (prem : ∀ {S : Seq}, Rule S → List Seq) (S : Seq) : Type (max u v) :=
  SynthOpenDeriv Rule prem (fun _ ↦ PUnit.{1}) S

/-- **Definition 1** (levels of adequacy: global adequacy, `main.tex:331-345`): source sequents are
derivable iff their encodings are derivable (`main.tex:335-337`). -/
@[expose] public def GloballyAdequate {Seq₁ : Type u} {Seq₂ : Type u'}
    (Deriv₁ : Seq₁ → Type v) (Deriv₂ : Seq₂ → Type v') (enc : Seq₁ → Seq₂) : Prop :=
  ∀ S : Seq₁, Nonempty (Deriv₁ S) ↔ Nonempty (Deriv₂ (enc S))

/-- **Definition 1** (levels of adequacy: full adequacy, `main.tex:331-345`): source derivations
are in bijection with target derivations of the encoding (`main.tex:338-340`). -/
@[expose] public def Adequate {Seq₁ : Type u} {Seq₂ : Type u'}
    (Deriv₁ : Seq₁ → Type v) (Deriv₂ : Seq₂ → Type v') (enc : Seq₁ → Seq₂) :
    Type (max u v v') :=
  ∀ S : Seq₁, Deriv₁ S ≃ Deriv₂ (enc S)

/-- **Definition 2** (focal adequacy, `main.tex:364-368`): for every source
neutral sequent `S`, the synthetic inference rules of `S` are in bijection with the synthetic
inference rules of `enc S`, with premise lists matching element-by-element up to the target
neutral-sequent equivalence `R` (tracked context permutation, or literal equality). -/
public structure FocallyAdequate {Seq₁ : Type u} {Seq₂ : Type u'}
    (Rule₁ : Seq₁ → Type v) (prem₁ : ∀ {S : Seq₁}, Rule₁ S → List Seq₁)
    (Rule₂ : Seq₂ → Type v') (prem₂ : ∀ {T : Seq₂}, Rule₂ T → List Seq₂)
    (enc : Seq₁ → Seq₂) (R : Seq₂ → Seq₂ → Type w) : Type (max u u' v v' w) where
  /-- Bijection between synthetic rules of `S` and synthetic rules of `enc S`. -/
  ruleEquiv : ∀ S : Seq₁, Rule₁ S ≃ Rule₂ (enc S)
  /-- Element-by-element correspondence between encoded source premises and target premises. -/
  premRel : ∀ {S : Seq₁} (r : Rule₁ S), Forall₂T R ((prem₁ r).map enc) (prem₂ (ruleEquiv S r))

section AdequacyTransfer

variable {Seq₁ : Type u} {Seq₂ : Type u'}
  {Rule₁ : Seq₁ → Type v} {prem₁ : ∀ {S : Seq₁}, Rule₁ S → List Seq₁}
  {Rule₂ : Seq₂ → Type v'} {prem₂ : ∀ {T : Seq₂}, Rule₂ T → List Seq₂}
  {enc : Seq₁ → Seq₂} {R : Seq₂ → Seq₂ → Type w} {α : Type w'}

mutual
  /-- Forward translation of open synthetic derivations under focal adequacy + target transport. -/
  @[expose] public def focallyAdequateOpenToTarget
      (fa : FocallyAdequate Rule₁ prem₁ Rule₂ prem₂ enc R)
      (tr : ∀ {T₁ T₂}, R T₁ T₂ → Rule₂ T₁ ≃ Rule₂ T₂)
      (trPrem : ∀ {T₁ T₂} (π : R T₁ T₂) (r : Rule₂ T₁),
        Forall₂T R (prem₂ r) (prem₂ (tr π r)))
      (rTrans : ∀ {A B C}, R A B → R B C → R A C) :
      {S : Seq₁} → {T : Seq₂} → R (enc S) T →
      SynthOpenDeriv Rule₁ prem₁ (fun _ ↦ α) S → SynthOpenDeriv Rule₂ prem₂ (fun _ ↦ α) T
    | _, _, _, .leaf a => .leaf a
    | S, _, π, .step r children =>
        let r' := tr π (fa.ruleEquiv S r)
        let hPrem := Forall₂T.trans (R := R) rTrans (fa.premRel r) (trPrem π (fa.ruleEquiv S r))
        .step r' (focallyAdequateOpenToTargetList fa tr trPrem rTrans hPrem children)

  /-- Forward translation on lists of open synthetic derivations. -/
  @[expose] public def focallyAdequateOpenToTargetList
      (fa : FocallyAdequate Rule₁ prem₁ Rule₂ prem₂ enc R)
      (tr : ∀ {T₁ T₂}, R T₁ T₂ → Rule₂ T₁ ≃ Rule₂ T₂)
      (trPrem : ∀ {T₁ T₂} (π : R T₁ T₂) (r : Rule₂ T₁),
        Forall₂T R (prem₂ r) (prem₂ (tr π r)))
      (rTrans : ∀ {A B C}, R A B → R B C → R A C) :
      {Ss : List Seq₁} → {Ts : List Seq₂} → Forall₂T R (Ss.map enc) Ts →
      SynthOpenDerivList Rule₁ prem₁ (fun _ ↦ α) Ss →
      SynthOpenDerivList Rule₂ prem₂ (fun _ ↦ α) Ts
    | [], [], .nil, .nil => .nil
    | _ :: _, _ :: _, .cons π hRest, .cons hd tl =>
        .cons (focallyAdequateOpenToTarget fa tr trPrem rTrans π hd)
          (focallyAdequateOpenToTargetList fa tr trPrem rTrans hRest tl)
end

mutual
  /-- Backward translation of open synthetic derivations under focal adequacy + target transport. -/
  @[expose] public def focallyAdequateOpenToSource
      (fa : FocallyAdequate Rule₁ prem₁ Rule₂ prem₂ enc R)
      (tr : ∀ {T₁ T₂}, R T₁ T₂ → Rule₂ T₁ ≃ Rule₂ T₂)
      (trPrem : ∀ {T₁ T₂} (π : R T₁ T₂) (r : Rule₂ T₁),
        Forall₂T R (prem₂ r) (prem₂ (tr π r)))
      (rTrans : ∀ {A B C}, R A B → R B C → R A C) :
      {S : Seq₁} → {T : Seq₂} → R (enc S) T →
      SynthOpenDeriv Rule₂ prem₂ (fun _ ↦ α) T → SynthOpenDeriv Rule₁ prem₁ (fun _ ↦ α) S
    | _, _, _, .leaf a => .leaf a
    | S, _, π, .step r' children =>
        let r := (fa.ruleEquiv S).symm ((tr π).symm r')
        have hr : tr π (fa.ruleEquiv S r) = r' := by
          simp only [r, Equiv.apply_symm_apply]
        let hPrem1 := Forall₂T.trans (R := R) rTrans (fa.premRel r) (trPrem π (fa.ruleEquiv S r))
        let hPrem : Forall₂T R ((prem₁ r).map enc) (prem₂ r') := hr ▸ hPrem1
        .step r (focallyAdequateOpenToSourceList fa tr trPrem rTrans hPrem children)

  /-- Backward translation on lists of open synthetic derivations. -/
  @[expose] public def focallyAdequateOpenToSourceList
      (fa : FocallyAdequate Rule₁ prem₁ Rule₂ prem₂ enc R)
      (tr : ∀ {T₁ T₂}, R T₁ T₂ → Rule₂ T₁ ≃ Rule₂ T₂)
      (trPrem : ∀ {T₁ T₂} (π : R T₁ T₂) (r : Rule₂ T₁),
        Forall₂T R (prem₂ r) (prem₂ (tr π r)))
      (rTrans : ∀ {A B C}, R A B → R B C → R A C) :
      {Ss : List Seq₁} → {Ts : List Seq₂} → Forall₂T R (Ss.map enc) Ts →
      SynthOpenDerivList Rule₂ prem₂ (fun _ ↦ α) Ts →
      SynthOpenDerivList Rule₁ prem₁ (fun _ ↦ α) Ss
    | [], [], .nil, .nil => .nil
    | _ :: _, _ :: _, .cons π hRest, .cons hd tl =>
        .cons (focallyAdequateOpenToSource fa tr trPrem rTrans π hd)
          (focallyAdequateOpenToSourceList fa tr trPrem rTrans hRest tl)
end

private theorem step_toSource_toTarget_aux
    (fa : FocallyAdequate Rule₁ prem₁ Rule₂ prem₂ enc R)
    (tr : ∀ {T₁ T₂}, R T₁ T₂ → Rule₂ T₁ ≃ Rule₂ T₂)
    (trPrem : ∀ {T₁ T₂} (π : R T₁ T₂) (r : Rule₂ T₁),
      Forall₂T R (prem₂ r) (prem₂ (tr π r)))
    (rTrans : ∀ {A B C}, R A B → R B C → R A C)
    {S : Seq₁} {T : Seq₂} (π : R (enc S) T)
    {r₁ r₂ : Rule₁ S} (hr : r₁ = r₂)
    (heq : tr π (fa.ruleEquiv S r₁) = tr π (fa.ruleEquiv S r₂))
    (children : SynthOpenDerivList Rule₁ prem₁ (fun _ ↦ α) (prem₁ r₂))
    (hRec : ∀ {Ts : List Seq₂} (hP : Forall₂T R ((prem₁ r₂).map enc) Ts),
        focallyAdequateOpenToSourceList fa tr trPrem rTrans hP
          (focallyAdequateOpenToTargetList fa tr trPrem rTrans hP children) = children) :
    SynthOpenDeriv.step r₁
      (focallyAdequateOpenToSourceList fa tr trPrem rTrans
        (heq ▸ Forall₂T.trans (R := R) rTrans (fa.premRel r₁) (trPrem π (fa.ruleEquiv S r₁)))
        (focallyAdequateOpenToTargetList fa tr trPrem rTrans
          (Forall₂T.trans (R := R) rTrans (fa.premRel r₂) (trPrem π (fa.ruleEquiv S r₂)))
          children)) =
      SynthOpenDeriv.step r₂ children := by
  subst hr
  exact congrArg (SynthOpenDeriv.step r₁) (hRec _)

private theorem step_toTarget_toSource_aux
    (fa : FocallyAdequate Rule₁ prem₁ Rule₂ prem₂ enc R)
    (tr : ∀ {T₁ T₂}, R T₁ T₂ → Rule₂ T₁ ≃ Rule₂ T₂)
    (trPrem : ∀ {T₁ T₂} (π : R T₁ T₂) (r : Rule₂ T₁),
      Forall₂T R (prem₂ r) (prem₂ (tr π r)))
    (rTrans : ∀ {A B C}, R A B → R B C → R A C)
    {S : Seq₁} {T : Seq₂} (π : R (enc S) T)
    (r : Rule₁ S) {r' : Rule₂ T} (hr : tr π (fa.ruleEquiv S r) = r')
    (children : SynthOpenDerivList Rule₂ prem₂ (fun _ ↦ α) (prem₂ r'))
    (hRec : ∀ {Ss : List Seq₁} (hP : Forall₂T R (Ss.map enc) (prem₂ r')),
        focallyAdequateOpenToTargetList fa tr trPrem rTrans hP
          (focallyAdequateOpenToSourceList fa tr trPrem rTrans hP children) = children) :
    SynthOpenDeriv.step (tr π (fa.ruleEquiv S r))
      (focallyAdequateOpenToTargetList fa tr trPrem rTrans
        (Forall₂T.trans (R := R) rTrans (fa.premRel r) (trPrem π (fa.ruleEquiv S r)))
        (focallyAdequateOpenToSourceList fa tr trPrem rTrans
          (hr ▸ Forall₂T.trans (R := R) rTrans (fa.premRel r) (trPrem π (fa.ruleEquiv S r)))
          children)) =
      SynthOpenDeriv.step r' children := by
  subst hr
  exact congrArg (SynthOpenDeriv.step _) (hRec _)

mutual
  /-- Left-inverse identity for `focallyAdequateOpenToTarget`. -/
  public theorem focallyAdequateOpenToSource_toTarget
      (fa : FocallyAdequate Rule₁ prem₁ Rule₂ prem₂ enc R)
      (tr : ∀ {T₁ T₂}, R T₁ T₂ → Rule₂ T₁ ≃ Rule₂ T₂)
      (trPrem : ∀ {T₁ T₂} (π : R T₁ T₂) (r : Rule₂ T₁),
        Forall₂T R (prem₂ r) (prem₂ (tr π r)))
      (rTrans : ∀ {A B C}, R A B → R B C → R A C) :
      ∀ {S : Seq₁} {T : Seq₂} (π : R (enc S) T) (d : SynthOpenDeriv Rule₁ prem₁ (fun _ ↦ α) S),
        focallyAdequateOpenToSource fa tr trPrem rTrans π
          (focallyAdequateOpenToTarget fa tr trPrem rTrans π d) = d := fun {S} {T} π d ↦
    match S, T, π, d with
    | _, _, _, .leaf _ => by simp only [focallyAdequateOpenToTarget, focallyAdequateOpenToSource]
    | S, _, π, .step r children => by
        simp only [focallyAdequateOpenToTarget, focallyAdequateOpenToSource]
        exact step_toSource_toTarget_aux fa tr trPrem rTrans π
          (by simp only [Equiv.symm_apply_apply])
          (by simp only [Equiv.apply_symm_apply])
          children
          (fun {Ts} hP ↦ focallyAdequateOpenToSource_toTargetList fa tr trPrem rTrans hP children)

  /-- List version of `focallyAdequateOpenToSource_toTarget`. -/
  public theorem focallyAdequateOpenToSource_toTargetList
      (fa : FocallyAdequate Rule₁ prem₁ Rule₂ prem₂ enc R)
      (tr : ∀ {T₁ T₂}, R T₁ T₂ → Rule₂ T₁ ≃ Rule₂ T₂)
      (trPrem : ∀ {T₁ T₂} (π : R T₁ T₂) (r : Rule₂ T₁),
        Forall₂T R (prem₂ r) (prem₂ (tr π r)))
      (rTrans : ∀ {A B C}, R A B → R B C → R A C) :
      ∀ {Ss : List Seq₁} {Ts : List Seq₂} (hP : Forall₂T R (Ss.map enc) Ts)
        (cs : SynthOpenDerivList Rule₁ prem₁ (fun _ ↦ α) Ss),
        focallyAdequateOpenToSourceList fa tr trPrem rTrans hP
          (focallyAdequateOpenToTargetList fa tr trPrem rTrans hP cs) = cs := fun {Ss} {Ts} hP cs ↦
    match Ss, Ts, hP, cs with
    | [], [], .nil, .nil => by
        simp only [focallyAdequateOpenToTargetList, focallyAdequateOpenToSourceList]
    | _ :: _, _ :: _, .cons π hRest, .cons hd tl => by
        simp only [focallyAdequateOpenToTargetList, focallyAdequateOpenToSourceList]
        rw [focallyAdequateOpenToSource_toTarget fa tr trPrem rTrans π hd,
          focallyAdequateOpenToSource_toTargetList fa tr trPrem rTrans hRest tl]
end

mutual
  /-- Right-inverse identity for `focallyAdequateOpenToTarget`. -/
  public theorem focallyAdequateOpenToTarget_toSource
      (fa : FocallyAdequate Rule₁ prem₁ Rule₂ prem₂ enc R)
      (tr : ∀ {T₁ T₂}, R T₁ T₂ → Rule₂ T₁ ≃ Rule₂ T₂)
      (trPrem : ∀ {T₁ T₂} (π : R T₁ T₂) (r : Rule₂ T₁),
        Forall₂T R (prem₂ r) (prem₂ (tr π r)))
      (rTrans : ∀ {A B C}, R A B → R B C → R A C) :
      ∀ {S : Seq₁} {T : Seq₂} (π : R (enc S) T) (d : SynthOpenDeriv Rule₂ prem₂ (fun _ ↦ α) T),
        focallyAdequateOpenToTarget fa tr trPrem rTrans π
          (focallyAdequateOpenToSource fa tr trPrem rTrans π d) = d := fun {S} {T} π d ↦
    match S, T, π, d with
    | _, _, _, .leaf _ => by simp only [focallyAdequateOpenToSource, focallyAdequateOpenToTarget]
    | S, _, π, .step r' children => by
        simp only [focallyAdequateOpenToSource, focallyAdequateOpenToTarget]
        exact step_toTarget_toSource_aux fa tr trPrem rTrans π
          ((fa.ruleEquiv S).symm ((tr π).symm r'))
          (by simp only [Equiv.apply_symm_apply])
          children
          (fun {Ss} hP ↦ focallyAdequateOpenToTarget_toSourceList fa tr trPrem rTrans hP children)

  /-- List version of `focallyAdequateOpenToTarget_toSource`. -/
  public theorem focallyAdequateOpenToTarget_toSourceList
      (fa : FocallyAdequate Rule₁ prem₁ Rule₂ prem₂ enc R)
      (tr : ∀ {T₁ T₂}, R T₁ T₂ → Rule₂ T₁ ≃ Rule₂ T₂)
      (trPrem : ∀ {T₁ T₂} (π : R T₁ T₂) (r : Rule₂ T₁),
        Forall₂T R (prem₂ r) (prem₂ (tr π r)))
      (rTrans : ∀ {A B C}, R A B → R B C → R A C) :
      ∀ {Ss : List Seq₁} {Ts : List Seq₂} (hP : Forall₂T R (Ss.map enc) Ts)
        (cs : SynthOpenDerivList Rule₂ prem₂ (fun _ ↦ α) Ts),
        focallyAdequateOpenToTargetList fa tr trPrem rTrans hP
          (focallyAdequateOpenToSourceList fa tr trPrem rTrans hP cs) = cs := fun {Ss} {Ts} hP cs ↦
    match Ss, Ts, hP, cs with
    | [], [], .nil, .nil => by
        simp only [focallyAdequateOpenToSourceList, focallyAdequateOpenToTargetList]
    | _ :: _, _ :: _, .cons π hRest, .cons hd tl => by
        simp only [focallyAdequateOpenToSourceList, focallyAdequateOpenToTargetList]
        rw [focallyAdequateOpenToTarget_toSource fa tr trPrem rTrans π hd,
          focallyAdequateOpenToTarget_toSourceList fa tr trPrem rTrans hRest tl]
end

mutual
  /-- The open leaves of a translated partial synthetic derivation match the encoded source open
  leaves element-by-element up to `R`. -/
  @[expose] public def focallyAdequateOpenLeavesRel
      (fa : FocallyAdequate Rule₁ prem₁ Rule₂ prem₂ enc R)
      (tr : ∀ {T₁ T₂}, R T₁ T₂ → Rule₂ T₁ ≃ Rule₂ T₂)
      (trPrem : ∀ {T₁ T₂} (π : R T₁ T₂) (r : Rule₂ T₁),
        Forall₂T R (prem₂ r) (prem₂ (tr π r)))
      (rTrans : ∀ {A B C}, R A B → R B C → R A C) :
      {S : Seq₁} → {T : Seq₂} → (π : R (enc S) T) →
      (d : SynthOpenDeriv Rule₁ prem₁ (fun _ ↦ α) S) →
      Forall₂T R (d.leaves.map enc)
        ((focallyAdequateOpenToTarget fa tr trPrem rTrans π d).leaves)
    | _, _, π, .leaf _ => by
        simpa only [focallyAdequateOpenToTarget, SynthOpenDeriv.leaves, List.map_cons,
          List.map_nil] using Forall₂T.cons π .nil
    | S, _, π, .step r children => by
        simpa only [focallyAdequateOpenToTarget, SynthOpenDeriv.leaves] using
          focallyAdequateOpenLeavesRelList fa tr trPrem rTrans
            (Forall₂T.trans (R := R) rTrans (fa.premRel r) (trPrem π (fa.ruleEquiv S r)))
            children

  /-- List version of `focallyAdequateOpenLeavesRel`. -/
  @[expose] public def focallyAdequateOpenLeavesRelList
      (fa : FocallyAdequate Rule₁ prem₁ Rule₂ prem₂ enc R)
      (tr : ∀ {T₁ T₂}, R T₁ T₂ → Rule₂ T₁ ≃ Rule₂ T₂)
      (trPrem : ∀ {T₁ T₂} (π : R T₁ T₂) (r : Rule₂ T₁),
        Forall₂T R (prem₂ r) (prem₂ (tr π r)))
      (rTrans : ∀ {A B C}, R A B → R B C → R A C) :
      {Ss : List Seq₁} → {Ts : List Seq₂} → (hP : Forall₂T R (Ss.map enc) Ts) →
      (cs : SynthOpenDerivList Rule₁ prem₁ (fun _ ↦ α) Ss) →
      Forall₂T R (cs.leaves.map enc)
        ((focallyAdequateOpenToTargetList fa tr trPrem rTrans hP cs).leaves)
    | [], [], .nil, .nil => .nil
    | _ :: _, _ :: _, .cons π hRest, .cons hd tl => by
        rw [SynthOpenDerivList.leaves, List.map_append]
        exact (focallyAdequateOpenLeavesRel fa tr trPrem rTrans π hd).append
          (focallyAdequateOpenLeavesRelList fa tr trPrem rTrans hRest tl)
end

/-- Focal adequacy together with target `R`-transport induces an exact bijection on open
(partial) synthetic derivations (`main.tex:285-286`). -/
@[expose] public def focallyAdequateOpenDerivEquiv
    (fa : FocallyAdequate Rule₁ prem₁ Rule₂ prem₂ enc R)
    (tr : ∀ {T₁ T₂}, R T₁ T₂ → Rule₂ T₁ ≃ Rule₂ T₂)
    (trPrem : ∀ {T₁ T₂} (π : R T₁ T₂) (r : Rule₂ T₁),
      Forall₂T R (prem₂ r) (prem₂ (tr π r)))
    (rRefl : ∀ T, R T T) (rTrans : ∀ {A B C}, R A B → R B C → R A C)
    (S : Seq₁) :
    SynthOpenDeriv Rule₁ prem₁ (fun _ ↦ α) S ≃
      SynthOpenDeriv Rule₂ prem₂ (fun _ ↦ α) (enc S) where
  toFun := focallyAdequateOpenToTarget fa tr trPrem rTrans (rRefl (enc S))
  invFun := focallyAdequateOpenToSource fa tr trPrem rTrans (rRefl (enc S))
  left_inv := focallyAdequateOpenToSource_toTarget fa tr trPrem rTrans (rRefl (enc S))
  right_inv := focallyAdequateOpenToTarget_toSource fa tr trPrem rTrans (rRefl (enc S))

/-- Focal adequacy together with target `R`-transport induces full adequacy (an exact bijection)
on closed synthetic proofs. -/
@[expose] public def focallyAdequateSynthProofEquiv
    (fa : FocallyAdequate Rule₁ prem₁ Rule₂ prem₂ enc R)
    (tr : ∀ {T₁ T₂}, R T₁ T₂ → Rule₂ T₁ ≃ Rule₂ T₂)
    (trPrem : ∀ {T₁ T₂} (π : R T₁ T₂) (r : Rule₂ T₁),
      Forall₂T R (prem₂ r) (prem₂ (tr π r)))
    (rRefl : ∀ T, R T T) (rTrans : ∀ {A B C}, R A B → R B C → R A C) :
    Adequate (SynthProof Rule₁ prem₁) (SynthProof Rule₂ prem₂) enc :=
  fun S ↦ focallyAdequateOpenDerivEquiv (α := PEmpty.{1}) fa tr trPrem rRefl rTrans S

/-- Focal adequacy together with target `R`-transport implies global adequacy on synthetic
proofs. -/
public theorem focallyAdequate_globallyAdequate
    (fa : FocallyAdequate Rule₁ prem₁ Rule₂ prem₂ enc R)
    (tr : ∀ {T₁ T₂}, R T₁ T₂ → Rule₂ T₁ ≃ Rule₂ T₂)
    (trPrem : ∀ {T₁ T₂} (π : R T₁ T₂) (r : Rule₂ T₁),
      Forall₂T R (prem₂ r) (prem₂ (tr π r)))
    (rRefl : ∀ T, R T T) (rTrans : ∀ {A B C}, R A B → R B C → R A C) :
    GloballyAdequate (SynthProof Rule₁ prem₁) (SynthProof Rule₂ prem₂) enc :=
  fun S ↦ (focallyAdequateSynthProofEquiv fa tr trPrem rRefl rTrans S).nonempty_congr

end AdequacyTransfer

end Papers.arxiv_1006_3134

end
