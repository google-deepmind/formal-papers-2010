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

public import Papers.arxiv_1006_3134.CSL
public import Papers.arxiv_1006_3134.ISL

/-!
# Intuitionistic-in-Classical Subexponential Encoding: Splitting and Focused Bijections

This module builds the foundation for Section 4.2 of the paper (`main.tex:1235-1572`):

1. **Signature splitting (Definition 14, `main.tex:1279-1300`)**: `SplitSide` (`right < left`),
   the product preorder `splitPreorder` proved equal to `Relation.ReflTransGen (SplitStep sig)`,
   and `splitSigWithLin` parameterized by target working zone `lin₀`, with specializations
   `splitSig` (`lin := (sig.lin, .left)`, literal `main.tex:1288`) and `splitSigRight`
   (`lin := (sig.lin, .right)`).
2. **Working-zone analysis for Corollary 18 (`main.tex:1551-1571`)**: a compiling counterexample
   `splitSig_isEmpty_iso_llSig` showing `splitSig clSig` is not isomorphic to `llSig` (since its
   working zone `(l, l)` is unrestricted), together with the explicit isomorphism
   `splitSigRightClIsoLL : SigIso (splitSigRight clSig) llSig` and preservation of
   `IsLinMinimal` / `IsUnrTop`.
3. **Six-part context translation (Definitions 15 and 16, `main.tex:1321-1408`)**:
   `trRF`, `trLF`, `trLP`, `trRP`, `trLAPos`, `trLA`, `trRANeg`, `trRA`, and
   `encIslToCslNeutralWithLin` / `encIslToCslNeutral`, noting the polarity repair
   `(a)^ra = ?_{(l, r)} a` for the typo `!_{(l, r)} a` at `main.tex:1365`.
4. **Literal-equality active decomposition and focused-phase bijections**:
   `cActivePremises_trLA`, `cActivePremises_trRA`, the right-focus blocking lemma
   `cFocusR_trRF_no_rightForm`, and exact equivalences `iFocusREquivC` and `iFocusLEquivC`
   preserving premises by literal list equality `=`.

## Main definitions

- `SplitSide`, `splitPreorder`, `SplitStep`, `splitSigWithLin`, `splitSig`, `splitSigRight`.
- `trRF`, `trLF`, `trLP`, `trRP`, `trLAPos`, `trLA`, `trRANeg`, `trRA`, `trLPEntry`, `trLPList`,
  `trRPEntry`, `encIslToCslNeutralWithLin`, `encIslToCslNeutral`.
- `iFocusREquivC`, `iFocusLEquivC`.

## Main results

- `splitLe_iff_reflTransGen`, `splitPreorder_not_left_le_right`.
- `splitSig_isEmpty_iso_llSig`, `splitSigRightClIsoLL`, `splitSigRight_isLinMinimal`,
  `splitSigRight_isUnrTop`.
- `cActivePremises_trLA`, `cActivePremises_trRA`.
- `cFocusR_trRF_no_rightForm`, `i2cFocusRToC_premises`, `i2cFocusLToC_premises`.
-/

public section

namespace Papers.arxiv_1006_3134

universe u v w

/-! ### Signature splitting (Definition 14, `main.tex:1279-1300`) -/

section SignatureSplitting

/-- Sequent-side tag for signature splitting (Definition 14, `main.tex:1283-1286`): `right`
(restricted right form `r`) lies strictly below `left` (left form `l`). -/
public inductive SplitSide : Type
  | right
  | left
  deriving DecidableEq

/-- Preorder on `SplitSide` with `right ≤ right`, `right ≤ left`, `left ≤ left`, and
`¬(left ≤ right)`. -/
@[expose] public def SplitSide.le : SplitSide → SplitSide → Prop
  | .right, _ => True
  | .left, .left => True
  | .left, .right => False

/-- Product preorder `≤̂` on `sig.Z × SplitSide` (Definition 14, `main.tex:1289-1295`). -/
@[expose, instance_reducible] public def splitPreorder (sig : SubexpSig.{u}) :
    Preorder (sig.Z × SplitSide) where
  le a b := sig.preorder.le a.1 b.1 ∧ SplitSide.le a.2 b.2
  le_refl a := ⟨sig.preorder.le_refl a.1, by cases a.2 <;> trivial⟩
  le_trans a b c hab hbc := by
    rcases a with ⟨a₁, sa⟩
    rcases b with ⟨b₁, sb⟩
    rcases c with ⟨c₁, sc⟩
    refine ⟨sig.preorder.le_trans a₁ b₁ c₁ hab.1 hbc.1, ?_⟩
    cases sa <;> cases sb <;> cases sc <;> simp_all [SplitSide.le]

/-- The three generating clauses of `≤̂` in Definition 14 (`main.tex:1292-1294`). -/
public inductive SplitStep (sig : SubexpSig.{u}) :
    (sig.Z × SplitSide) → (sig.Z × SplitSide) → Prop
  | leftMono {x y : sig.Z} (h : sig.preorder.le x y) : SplitStep sig (x, .left) (y, .left)
  | rightMono {x y : sig.Z} (h : sig.preorder.le x y) : SplitStep sig (x, .right) (y, .right)
  | rightToLeft (x : sig.Z) : SplitStep sig (x, .right) (x, .left)

/-- The product preorder `splitPreorder sig` is the reflexive-transitive closure of the three
generating clauses of Definition 14 (`main.tex:1289-1295`). -/
public theorem splitLe_iff_reflTransGen (sig : SubexpSig.{u}) (a b : sig.Z × SplitSide) :
    (splitPreorder sig).le a b ↔ Relation.ReflTransGen (SplitStep sig) a b := by
  constructor
  · rintro ⟨hle, hs⟩
    rcases a with ⟨x, sa⟩
    rcases b with ⟨y, sb⟩
    cases sa <;> cases sb
    · exact Relation.ReflTransGen.single (.rightMono hle)
    · exact (Relation.ReflTransGen.single (.rightMono hle)).tail (.rightToLeft y)
    · exact False.elim hs
    · exact Relation.ReflTransGen.single (.leftMono hle)
  · intro h
    induction h with
    | refl => exact (splitPreorder sig).le_refl _
    | tail _ hstep ih =>
        cases hstep with
        | leftMono hxy => exact (splitPreorder sig).le_trans _ _ _ ih ⟨hxy, trivial⟩
        | rightMono hxy => exact (splitPreorder sig).le_trans _ _ _ ih ⟨hxy, trivial⟩
        | rightToLeft x =>
            exact (splitPreorder sig).le_trans _ _ _ ih ⟨sig.preorder.le_refl x, trivial⟩

/-- Left-form zones are never `≤̂`-below right-form zones (`main.tex:1294`). -/
public theorem splitPreorder_not_left_le_right (sig : SubexpSig.{u}) (x y : sig.Z) :
    ¬ (splitPreorder sig).le (x, .left) (y, .right) :=
  fun (h : (splitPreorder sig).le (x, .left) (y, .right)) ↦ h.2

/-- Split signature parameterized by its target working zone `lin₀`. Since the encoding of
Definition 15 (`main.tex:1321-1379`) never triggers `c/al` or `c/ar`, focal adequacy holds for
every `lin₀`. -/
@[expose] public def splitSigWithLin (sig : SubexpSig.{u}) (lin₀ : sig.Z × SplitSide) :
    SubexpSig.{u} where
  Z := sig.Z × SplitSide
  preorder := splitPreorder sig
  lin := lin₀
  unr := { p | p.2 = .left ∧ p.1 ∈ sig.unr }
  unr_upward := fun {z₁ z₂} hle ⟨hs, hu⟩ ↦ by
    rcases z₁ with ⟨x₁, s₁⟩
    rcases z₂ with ⟨x₂, s₂⟩
    dsimp only at hle hs hu
    refine ⟨?_, sig.unr_upward hle.1 hu⟩
    cases s₁ with
    | right => cases hs
    | left =>
        cases s₂ with
        | left => rfl
        | right => exact False.elim hle.2

/-- **Definition 14** (`main.tex:1279-1300`): literal split signature
`Σ̂ = ⟨Ẑ, ≤̂, (l, l), U × {l}⟩` (`main.tex:1281-1299`). -/
@[expose] public def splitSig (sig : SubexpSig.{u}) : SubexpSig.{u} :=
  splitSigWithLin sig (sig.lin, .left)

/-- Right-working-zone split signature `⟨Ẑ, ≤̂, (l, r), U × {l}⟩`, which preserves `IsLinMinimal`
and `IsUnrTop` and yields an exact `SigIso` between `splitSigRight clSig` and `llSig`. -/
@[expose] public def splitSigRight (sig : SubexpSig.{u}) : SubexpSig.{u} :=
  splitSigWithLin sig (sig.lin, .right)

/-- `splitSigRight` preserves minimality of the working zone `lin`. -/
public theorem splitSigRight_isLinMinimal {sig : SubexpSig.{u}} (h : sig.IsLinMinimal) :
    (splitSigRight sig).IsLinMinimal :=
  fun z ↦ ⟨h z.1, by cases z.2 <;> trivial⟩

/-- `splitSigRight` preserves topness of unrestricted zones. -/
public theorem splitSigRight_isUnrTop {sig : SubexpSig.{u}} (h : sig.IsUnrTop) :
    (splitSigRight sig).IsUnrTop :=
  fun z u ⟨hu2, hu1⟩ ↦ ⟨h z.1 u.1 hu1, by rw [hu2]; cases z.2 <;> trivial⟩

/-- Counterexample showing that literal `splitSig clSig` (with working zone `(l, l) ∈ Û`) is not
isomorphic as a `SubexpSig` to `llSig` (whose working zone `l` is restricted, `l ∉ U`). -/
public theorem splitSig_isEmpty_iso_llSig :
    IsEmpty (SigIso (splitSig SubexpSig.clSig) SubexpSig.llSig) := by
  refine ⟨fun e ↦ ?_⟩
  have h1 : (splitSig SubexpSig.clSig).lin ∈ (splitSig SubexpSig.clSig).unr := ⟨rfl, trivial⟩
  have h2 : e.toEquiv (splitSig SubexpSig.clSig).lin ∈ SubexpSig.llSig.unr :=
    (e.map_unr_iff _).mpr h1
  rw [e.map_lin] at h2
  have h3 : SubexpSig.LLZone.lin = SubexpSig.LLZone.unr := h2
  cases h3

/-- Explicit signature isomorphism between `splitSigRight clSig` and `llSig`, mapping
`(l, r) ↦ l` and `(l, l) ↦ u` (`main.tex:1568-1569`). -/
@[expose] public def splitSigRightClIsoLL :
    SigIso (splitSigRight SubexpSig.clSig) SubexpSig.llSig where
  toEquiv :=
    { toFun := fun p ↦ match p.2 with | .right => .lin | .left => .unr
      invFun := fun z ↦ match z with | .lin => (PUnit.unit, .right) | .unr => (PUnit.unit, .left)
      left_inv := fun ⟨⟨⟩, s⟩ ↦ by cases s <;> rfl
      right_inv := fun z ↦ by cases z <;> rfl }
  map_le_iff := fun ⟨⟨⟩, s₁⟩ ⟨⟨⟩, s₂⟩ ↦ by
    cases s₁ <;> cases s₂
    · exact ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩
    · exact ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩
    · exact ⟨fun h ↦ False.elim h, fun h ↦ False.elim h.2⟩
    · exact ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩
  map_lin := rfl
  map_unr_iff := fun ⟨⟨⟩, s⟩ ↦ by
    cases s
    · exact ⟨(fun h ↦ by cases h), (fun h ↦ by cases h.1)⟩
    · exact ⟨(fun _ ↦ ⟨rfl, trivial⟩), (fun _ ↦ rfl)⟩

end SignatureSplitting

/-! ### Context-indexed intuitionistic-to-classical translation (Definitions 15 and 16,
`main.tex:1321-1408`) -/

section Translation

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

mutual
  /-- **Definition 15** (`main.tex:1321-1379`): right-focused
  translation `(P)^rf` (`main.tex:1345-1350`). -/
  @[expose] public def trRF (sig : SubexpSig.{u}) :
      IPos sig.Z PA NA → CPos (sig.Z × SplitSide) PA NA
    | .atom p => .atom p
    | .tens P Q => .tens (trRF sig P) (trRF sig Q)
    | .one => .one
    | .plus P Q => .plus (trRF sig P) (trRF sig Q)
    | .zero => .zero
    | .bang z A => .bang (z, .left) (trRA sig A)

  /-- Left-focused translation `(N)^lf` (Definition 15, `main.tex:1336-1340`). -/
  @[expose] public def trLF (sig : SubexpSig.{u}) :
      INeg sig.Z PA NA → CNeg (sig.Z × SplitSide) PA NA
    | .atom n => .atom n
    | .with_ N M => .with_ (trLF sig N) (trLF sig M)
    | .top => .top
    | .imp P N => .imp (trRF sig P) (trLF sig N)
    | .qmark z A => .qmark (z, .right) (trLA sig A)

  /-- Left-passive formula translation `(A)^lp` (Definition 15, `main.tex:1329-1331`). -/
  @[expose] public def trLP (sig : SubexpSig.{u}) :
      INPlus sig.Z PA NA → CNPlus (sig.Z × SplitSide) PA NA
    | .patom p => .patom p
    | .neg N => .neg (trLF sig N)

  /-- Right-passive formula translation `(Q⁻)^rp` (Definition 15, `main.tex:1374-1376`). -/
  @[expose] public def trRP (sig : SubexpSig.{u}) :
      IPMinus sig.Z PA NA → CPMinus (sig.Z × SplitSide) PA NA
    | .natom n => .natom n
    | .pos P => .pos (trRF sig P)

  /-- Left-active positive translation `(P)^la` (Definition 15, `main.tex:1355-1360`). -/
  @[expose] public def trLAPos (sig : SubexpSig.{u}) :
      IPos sig.Z PA NA → CPos (sig.Z × SplitSide) PA NA
    | .atom p => .bang (sig.lin, .left) (.patom p)
    | .tens P Q => .tens (trLAPos sig P) (trLAPos sig Q)
    | .one => .one
    | .plus P Q => .plus (trLAPos sig P) (trLAPos sig Q)
    | .zero => .zero
    | .bang z A => .bang (z, .left) (trLP sig A)

  /-- Left-active `P⁻` translation `(A)^la` (Definition 15, `main.tex:1355-1360`). -/
  @[expose] public def trLA (sig : SubexpSig.{u}) :
      IPMinus sig.Z PA NA → CPMinus (sig.Z × SplitSide) PA NA
    | .natom n => .pos (.bang (sig.lin, .left) (.neg (.atom n)))
    | .pos P => .pos (trLAPos sig P)

  /-- Right-active negative translation `(N)^ra` (Definition 15, `main.tex:1365-1369`,
  with `?_{(l, r)} n` repairing the typo `!_{(l, r)} a` at `main.tex:1365`). -/
  @[expose] public def trRANeg (sig : SubexpSig.{u}) :
      INeg sig.Z PA NA → CNeg (sig.Z × SplitSide) PA NA
    | .atom n => .qmark (sig.lin, .right) (.natom n)
    | .with_ N M => .with_ (trRANeg sig N) (trRANeg sig M)
    | .top => .top
    | .imp P N => .imp (trLAPos sig P) (trRANeg sig N)
    | .qmark z A => .qmark (z, .right) (trRP sig A)

  /-- Right-active `N⁺` translation `(A)^ra` (Definition 15, `main.tex:1365-1369`). -/
  @[expose] public def trRA (sig : SubexpSig.{u}) :
      INPlus sig.Z PA NA → CNPlus (sig.Z × SplitSide) PA NA
    | .patom p => .neg (.qmark (sig.lin, .right) (.pos (.atom p)))
    | .neg N => .neg (trRANeg sig N)
end

/-- Pointwise left-passive entry translation `(z : A)^lp = (z, l) : A^lp`. -/
public abbrev trLPEntry (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (x : sig.Z × INPlus sig.Z PA NA) :
    (sig.Z × SplitSide) × CNPlus (sig.Z × SplitSide) PA NA :=
  Prod.map (fun z ↦ (z, .left)) (trLP sig) x

/-- Pointwise left-passive context translation `(Γ)^lp`. -/
public abbrev trLPList (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (Γ : List (sig.Z × INPlus sig.Z PA NA)) :
    List ((sig.Z × SplitSide) × CNPlus (sig.Z × SplitSide) PA NA) :=
  Γ.map (trLPEntry sig)

/-- Right-passive zoned formula translation `(z : Q⁻)^rp = (z, r) : (Q⁻)^rp`. -/
public abbrev trRPEntry (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (r : sig.Z × IPMinus sig.Z PA NA) :
    (sig.Z × SplitSide) × CPMinus (sig.Z × SplitSide) PA NA :=
  ((r.1, .right), trRP sig r.2)

/-- Encoding of an intuitionistic neutral sequent into `splitSigWithLin sig lin₀`
(Definition 16, `main.tex:1388-1408`). -/
@[expose] public def encIslToCslNeutralWithLin (sig : SubexpSig.{u}) (lin₀ : sig.Z × SplitSide)
    {PA : Type v} {NA : Type w} (S : INeutral sig PA NA) :
    CNeutral (splitSigWithLin sig lin₀) PA NA :=
  ⟨trLPList sig S.left, [trRPEntry sig S.right]⟩

/-- **Definition 16** (`main.tex:1388-1408`): encoding of an intuitionistic
neutral sequent into literal `splitSig sig`. -/
@[expose] public def encIslToCslNeutral (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (S : INeutral sig PA NA) : CNeutral (splitSig sig) PA NA :=
  encIslToCslNeutralWithLin sig (sig.lin, .left) S

end Translation

/-! ### Context, selection, and split helpers for `trLPList` -/

section Helpers

variable {sig : SubexpSig.{u}} {lin₀ : sig.Z × SplitSide} {PA : Type v} {NA : Type w}

public theorem unr_left_iff (z : sig.Z) :
    (z, SplitSide.left) ∈ (splitSigWithLin sig lin₀).unr ↔ z ∈ sig.unr :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

public theorem not_unr_right (z : sig.Z) :
    (z, SplitSide.right) ∉ (splitSigWithLin sig lin₀).unr :=
  fun h ↦ by cases h.1

public theorem allUnr_trLPList {Γ : List (sig.Z × INPlus sig.Z PA NA)} :
    AllUnr (splitSigWithLin sig lin₀).unr (trLPList sig Γ) ↔ AllUnr sig.unr Γ :=
  AllUnr.map_iff (g := fun z ↦ (z, SplitSide.left)) (f := trLP sig) (fun _ ↦ unr_left_iff _)

public theorem le_trLPList_left {Γ : List (sig.Z × INPlus sig.Z PA NA)} {z : sig.Z} :
    (∀ x ∈ trLPList sig Γ, (splitSigWithLin sig lin₀).preorder.le (z, .left) x.1) ↔
      (∀ x ∈ Γ, sig.preorder.le z x.1) := by
  constructor
  · intro h x hx
    exact (h (trLPEntry sig x) (List.mem_map_of_mem hx)).1
  · intro h x hx
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    exact ⟨h a ha, trivial⟩

public theorem le_trLPList_right {Γ : List (sig.Z × INPlus sig.Z PA NA)} {z : sig.Z} :
    (∀ x ∈ trLPList sig Γ, (splitSigWithLin sig lin₀).preorder.le (z, .right) x.1) ↔
      (∀ x ∈ Γ, sig.preorder.le z x.1) := by
  constructor
  · intro h x hx
    exact (h (trLPEntry sig x) (List.mem_map_of_mem hx)).1
  · intro h x hx
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    exact ⟨h a ha, trivial⟩

/-- Transport a `CtxSplit` on `trLPList sig Γ` back into a `CtxSplit` on `Γ`. -/
@[expose] public def i2cSplitEquiv (Γ : List (sig.Z × INPlus sig.Z PA NA)) :
    (Σ (Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)), CtxSplit sig.unr Γ Γ₁ Γ₂) ≃
    (Σ (ψ₁ ψ₂ : List ((sig.Z × SplitSide) × CNPlus (sig.Z × SplitSide) PA NA)),
       CtxSplit (splitSigWithLin sig lin₀).unr (trLPList sig Γ) ψ₁ ψ₂) :=
  (CtxSplit.mapEquiv (U := sig.unr) (U' := (splitSigWithLin sig lin₀).unr)
    (fun z ↦ (z, .left)) (trLP sig) (fun _ ↦ unr_left_iff _) Γ).symm

public theorem i2cSplitEquiv_symm_apply {Γ Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)}
    (sp : CtxSplit sig.unr Γ Γ₁ Γ₂) :
    (i2cSplitEquiv (lin₀ := lin₀) Γ).symm
      ⟨trLPList sig Γ₁, trLPList sig Γ₂,
        sp.map (fun z ↦ (z, SplitSide.left)) (trLP sig) (fun _ ↦ unr_left_iff _)⟩ =
      ⟨Γ₁, Γ₂, sp⟩ :=
  (i2cSplitEquiv (lin₀ := lin₀) Γ).left_inv ⟨Γ₁, Γ₂, sp⟩

public theorem i2cSplitEquiv_symm_spec {Γ : List (sig.Z × INPlus sig.Z PA NA)}
    {ψ₁ ψ₂ : List ((sig.Z × SplitSide) × CNPlus (sig.Z × SplitSide) PA NA)}
    (sp : CtxSplit (splitSigWithLin sig lin₀).unr (trLPList sig Γ) ψ₁ ψ₂) :
    let res := (i2cSplitEquiv (lin₀ := lin₀) Γ).symm ⟨ψ₁, ψ₂, sp⟩
    trLPList sig res.1 = ψ₁ ∧ trLPList sig res.2.1 = ψ₂ :=
  CtxSplit.mapEquiv_spec (U := sig.unr) (U' := (splitSigWithLin sig lin₀).unr)
    (fun z ↦ (z, .left)) (trLP sig) (fun _ ↦ unr_left_iff _) Γ ⟨ψ₁, ψ₂, sp⟩

/-- Decode a positive-atom selection from `trLPList sig Γ` back into a selection from `Γ`. -/
@[expose] public def selPatomFromTrLP {p : PA} :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {z' : sig.Z × SplitSide} {r},
      Select (z', CNPlus.patom p) (trLPList sig Γ) r →
      Σ (z : sig.Z) (Γ' : List (sig.Z × INPlus sig.Z PA NA)),
        Select (z, INPlus.patom p) Γ Γ' ×
          PLift (z' = (z, .left)) × PLift (r = trLPList sig Γ')
  | [], _, _, s => nomatch s
  | (z, .patom _) :: Γ, _, _, .here _ => ⟨z, Γ, .here Γ, ⟨rfl⟩, ⟨rfl⟩⟩
  | (z₁, .patom q) :: _, _, _, .there _ s =>
      let res := selPatomFromTrLP s
      ⟨res.1, (z₁, .patom q) :: res.2.1, .there _ res.2.2.1, res.2.2.2.1,
        ⟨congrArg (trLPEntry sig (z₁, .patom q) :: ·) res.2.2.2.2.down⟩⟩
  | (z₁, .neg N) :: _, _, _, .there _ s =>
      let res := selPatomFromTrLP s
      ⟨res.1, (z₁, .neg N) :: res.2.1, .there _ res.2.2.1, res.2.2.2.1,
        ⟨congrArg (trLPEntry sig (z₁, .neg N) :: ·) res.2.2.2.2.down⟩⟩

public theorem selPatomFromTrLP_map {z : sig.Z} {p : PA} :
    ∀ {Γ Γ' : List (sig.Z × INPlus sig.Z PA NA)} (s : Select (z, INPlus.patom p) Γ Γ'),
      selPatomFromTrLP (s.map (trLPEntry sig)) = ⟨z, Γ', s, ⟨rfl⟩, ⟨rfl⟩⟩
  | [], _, s => nomatch s
  | _ :: _, _, .here _ => rfl
  | (z₁, .patom q) :: _, _, .there _ s => by
      have ih := selPatomFromTrLP_map s
      have hDef : selPatomFromTrLP
          ((Select.there (z₁, INPlus.patom q) s).map (trLPEntry sig)) =
        let res := selPatomFromTrLP (s.map (trLPEntry sig))
        ⟨res.1, (z₁, .patom q) :: res.2.1, .there _ res.2.2.1, res.2.2.2.1,
          ⟨congrArg (trLPEntry sig (z₁, .patom q) :: ·) res.2.2.2.2.down⟩⟩ := rfl
      rw [hDef, ih]
  | (z₁, .neg N) :: _, _, .there _ s => by
      have ih := selPatomFromTrLP_map s
      have hDef : selPatomFromTrLP
          ((Select.there (z₁, INPlus.neg N) s).map (trLPEntry sig)) =
        let res := selPatomFromTrLP (s.map (trLPEntry sig))
        ⟨res.1, (z₁, .neg N) :: res.2.1, .there _ res.2.2.1, res.2.2.2.1,
          ⟨congrArg (trLPEntry sig (z₁, .neg N) :: ·) res.2.2.2.2.down⟩⟩ := rfl
      rw [hDef, ih]

public theorem selPatomFromTrLP_roundtrip {p : PA} :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {z' : sig.Z × SplitSide} {r}
      (s : Select (z', CNPlus.patom p) (trLPList sig Γ) r),
      let res := selPatomFromTrLP s
      (⟨(res.1, .left), trLPList sig res.2.1,
        res.2.2.1.map (trLPEntry sig)⟩ :
        Σ w l', Select (w, CNPlus.patom p) (trLPList sig Γ) l') = ⟨z', r, s⟩
  | [], _, _, s => nomatch s
  | (_, .patom _) :: _, _, _, .here _ => rfl
  | (z₁, .patom q) :: Γ, z', _, .there _ s => by
      have ih := selPatomFromTrLP_roundtrip s
      change (let res := selPatomFromTrLP s
        (⟨(res.1, .left), trLPList sig ((z₁, INPlus.patom q) :: res.2.1),
          (Select.there (z₁, INPlus.patom q) res.2.2.1).map (trLPEntry sig)⟩ :
          Σ w l', Select (w, CNPlus.patom p) (trLPList sig ((z₁, .patom q) :: Γ)) l')) = _
      rcases hq : selPatomFromTrLP s with ⟨z, Γ', s', ⟨hz⟩, ⟨hEq⟩⟩
      rw [hq] at ih
      have ih' : (⟨(z, .left), trLPList sig Γ', s'.map (trLPEntry sig)⟩ :
          Σ w l', Select (w, CNPlus.patom p) (trLPList sig Γ) l') = ⟨z', _, s⟩ := ih
      cases ih'
      rfl
  | (z₁, .neg N) :: Γ, z', _, .there _ s => by
      have ih := selPatomFromTrLP_roundtrip s
      change (let res := selPatomFromTrLP s
        (⟨(res.1, .left), trLPList sig ((z₁, INPlus.neg N) :: res.2.1),
          (Select.there (z₁, INPlus.neg N) res.2.2.1).map (trLPEntry sig)⟩ :
          Σ w l', Select (w, CNPlus.patom p) (trLPList sig ((z₁, .neg N) :: Γ)) l')) = _
      rcases hq : selPatomFromTrLP s with ⟨z, Γ', s', ⟨hz⟩, ⟨hEq⟩⟩
      rw [hq] at ih
      have ih' : (⟨(z, .left), trLPList sig Γ', s'.map (trLPEntry sig)⟩ :
          Σ w l', Select (w, CNPlus.patom p) (trLPList sig Γ) l') = ⟨z', _, s⟩ := ih
      cases ih'
      rfl

/-- Decode a negative selection from `trLPList sig Γ` back into a selection from `Γ`. -/
@[expose] public def selNegFromTrLP :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)}
      {z' : sig.Z × SplitSide} {N' : CNeg (sig.Z × SplitSide) PA NA} {r},
      Select (z', CNPlus.neg N') (trLPList sig Γ) r →
      Σ (z : sig.Z) (N : INeg sig.Z PA NA) (Γ' : List (sig.Z × INPlus sig.Z PA NA)),
        Select (z, INPlus.neg N) Γ Γ' ×
          PLift (z' = (z, .left)) × PLift (N' = trLF sig N) × PLift (r = trLPList sig Γ')
  | [], _, _, _, s => nomatch s
  | (z, .neg N) :: Γ, _, _, _, .here _ => ⟨z, N, Γ, .here Γ, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩⟩
  | (z₁, .patom q) :: _, _, _, _, .there _ s =>
      let res := selNegFromTrLP s
      ⟨res.1, res.2.1, (z₁, .patom q) :: res.2.2.1, .there _ res.2.2.2.1,
        res.2.2.2.2.1, res.2.2.2.2.2.1,
        ⟨congrArg (trLPEntry sig (z₁, .patom q) :: ·) res.2.2.2.2.2.2.down⟩⟩
  | (z₁, .neg M) :: _, _, _, _, .there _ s =>
      let res := selNegFromTrLP s
      ⟨res.1, res.2.1, (z₁, .neg M) :: res.2.2.1, .there _ res.2.2.2.1,
        res.2.2.2.2.1, res.2.2.2.2.2.1,
        ⟨congrArg (trLPEntry sig (z₁, .neg M) :: ·) res.2.2.2.2.2.2.down⟩⟩

public theorem selNegFromTrLP_map {z : sig.Z} {N : INeg sig.Z PA NA} :
    ∀ {Γ Γ' : List (sig.Z × INPlus sig.Z PA NA)} (s : Select (z, INPlus.neg N) Γ Γ'),
      selNegFromTrLP (s.map (trLPEntry sig)) = ⟨z, N, Γ', s, ⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩⟩
  | [], _, s => nomatch s
  | _ :: _, _, .here _ => rfl
  | (z₁, .patom q) :: _, _, .there _ s => by
      have ih := selNegFromTrLP_map s
      have hDef : selNegFromTrLP
          ((Select.there (z₁, INPlus.patom q) s).map (trLPEntry sig)) =
        let res := selNegFromTrLP (s.map (trLPEntry sig))
        ⟨res.1, res.2.1, (z₁, .patom q) :: res.2.2.1, .there _ res.2.2.2.1,
          res.2.2.2.2.1, res.2.2.2.2.2.1,
          ⟨congrArg (trLPEntry sig (z₁, .patom q) :: ·) res.2.2.2.2.2.2.down⟩⟩ := rfl
      rw [hDef, ih]
  | (z₁, .neg M) :: _, _, .there _ s => by
      have ih := selNegFromTrLP_map s
      have hDef : selNegFromTrLP
          ((Select.there (z₁, INPlus.neg M) s).map (trLPEntry sig)) =
        let res := selNegFromTrLP (s.map (trLPEntry sig))
        ⟨res.1, res.2.1, (z₁, .neg M) :: res.2.2.1, .there _ res.2.2.2.1,
          res.2.2.2.2.1, res.2.2.2.2.2.1,
          ⟨congrArg (trLPEntry sig (z₁, .neg M) :: ·) res.2.2.2.2.2.2.down⟩⟩ := rfl
      rw [hDef, ih]

public theorem selNegFromTrLP_roundtrip :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)}
      {z' : sig.Z × SplitSide} {N' : CNeg (sig.Z × SplitSide) PA NA} {r}
      (s : Select (z', CNPlus.neg N') (trLPList sig Γ) r),
      let res := selNegFromTrLP s
      (⟨(res.1, .left), trLF sig res.2.1, trLPList sig res.2.2.1,
        res.2.2.2.1.map (trLPEntry sig)⟩ :
        Σ w M l', Select (w, CNPlus.neg M) (trLPList sig Γ) l') = ⟨z', N', r, s⟩
  | [], _, _, _, s => nomatch s
  | (_, .neg _) :: _, _, _, _, .here _ => rfl
  | (z₁, .patom q) :: Γ, z', N', _, .there _ s => by
      have ih := selNegFromTrLP_roundtrip s
      change (let res := selNegFromTrLP s
        (⟨(res.1, .left), trLF sig res.2.1, trLPList sig ((z₁, INPlus.patom q) :: res.2.2.1),
          (Select.there (z₁, INPlus.patom q) res.2.2.2.1).map (trLPEntry sig)⟩ :
          Σ w M l', Select (w, CNPlus.neg M) (trLPList sig ((z₁, .patom q) :: Γ)) l')) = _
      rcases hq : selNegFromTrLP s with ⟨z, N, Γ', s', ⟨hz⟩, ⟨hN⟩, ⟨hEq⟩⟩
      rw [hq] at ih
      have ih' : (⟨(z, .left), trLF sig N, trLPList sig Γ', s'.map (trLPEntry sig)⟩ :
          Σ w M l', Select (w, CNPlus.neg M) (trLPList sig Γ) l') = ⟨z', N', _, s⟩ := ih
      cases ih'
      rfl
  | (z₁, .neg M) :: Γ, z', N', _, .there _ s => by
      have ih := selNegFromTrLP_roundtrip s
      change (let res := selNegFromTrLP s
        (⟨(res.1, .left), trLF sig res.2.1, trLPList sig ((z₁, INPlus.neg M) :: res.2.2.1),
          (Select.there (z₁, INPlus.neg M) res.2.2.2.1).map (trLPEntry sig)⟩ :
          Σ w M' l', Select (w, CNPlus.neg M') (trLPList sig ((z₁, .neg M) :: Γ)) l')) = _
      rcases hq : selNegFromTrLP s with ⟨z, N, Γ', s', ⟨hz⟩, ⟨hN⟩, ⟨hEq⟩⟩
      rw [hq] at ih
      have ih' : (⟨(z, .left), trLF sig N, trLPList sig Γ', s'.map (trLPEntry sig)⟩ :
          Σ w M' l', Select (w, CNPlus.neg M') (trLPList sig Γ) l') = ⟨z', N', _, s⟩ := ih
      cases ih'
      rfl

/-- Decode a negative membership in `trLPList sig Γ` back into a membership in `Γ`. -/
@[expose] public def memNegFromTrLP :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)}
      {z' : sig.Z × SplitSide} {N' : CNeg (sig.Z × SplitSide) PA NA},
      MemT (z', CNPlus.neg N') (trLPList sig Γ) →
      Σ (z : sig.Z) (N : INeg sig.Z PA NA),
        MemT (z, INPlus.neg N) Γ × PLift (z' = (z, .left)) × PLift (N' = trLF sig N)
  | [], _, _, m => nomatch m
  | (z, .neg N) :: Γ, _, _, .here _ => ⟨z, N, .here Γ, ⟨rfl⟩, ⟨rfl⟩⟩
  | (z₁, .patom q) :: _, _, _, .there _ m =>
      let res := memNegFromTrLP m
      ⟨res.1, res.2.1, .there (z₁, .patom q) res.2.2.1, res.2.2.2.1, res.2.2.2.2⟩
  | (z₁, .neg M) :: _, _, _, .there _ m =>
      let res := memNegFromTrLP m
      ⟨res.1, res.2.1, .there (z₁, .neg M) res.2.2.1, res.2.2.2.1, res.2.2.2.2⟩

public theorem memNegFromTrLP_map {z : sig.Z} {N : INeg sig.Z PA NA} :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} (m : MemT (z, INPlus.neg N) Γ),
      memNegFromTrLP (m.map (trLPEntry sig)) = ⟨z, N, m, ⟨rfl⟩, ⟨rfl⟩⟩
  | [], m => nomatch m
  | _ :: _, .here _ => rfl
  | (z₁, .patom q) :: _, .there _ m => by
      have ih := memNegFromTrLP_map m
      have hDef : memNegFromTrLP
          ((MemT.there (z₁, INPlus.patom q) m).map (trLPEntry sig)) =
        let res := memNegFromTrLP (m.map (trLPEntry sig))
        ⟨res.1, res.2.1, .there (z₁, .patom q) res.2.2.1, res.2.2.2.1, res.2.2.2.2⟩ := rfl
      rw [hDef, ih]
  | (z₁, .neg M) :: _, .there _ m => by
      have ih := memNegFromTrLP_map m
      have hDef : memNegFromTrLP
          ((MemT.there (z₁, INPlus.neg M) m).map (trLPEntry sig)) =
        let res := memNegFromTrLP (m.map (trLPEntry sig))
        ⟨res.1, res.2.1, .there (z₁, .neg M) res.2.2.1, res.2.2.2.1, res.2.2.2.2⟩ := rfl
      rw [hDef, ih]

public theorem memNegFromTrLP_roundtrip :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)}
      {z' : sig.Z × SplitSide} {N' : CNeg (sig.Z × SplitSide) PA NA}
      (m : MemT (z', CNPlus.neg N') (trLPList sig Γ)),
      let res := memNegFromTrLP m
      (⟨(res.1, .left), trLF sig res.2.1, res.2.2.1.map (trLPEntry sig)⟩ :
        Σ w M, MemT (w, CNPlus.neg M) (trLPList sig Γ)) = ⟨z', N', m⟩
  | [], _, _, m => nomatch m
  | (_, .neg _) :: _, _, _, .here _ => rfl
  | (z₁, .patom q) :: Γ, z', N', .there _ m => by
      have ih := memNegFromTrLP_roundtrip m
      change (let res := memNegFromTrLP m
        (⟨(res.1, .left), trLF sig res.2.1,
          (MemT.there (z₁, INPlus.patom q) res.2.2.1).map (trLPEntry sig)⟩ :
          Σ w M, MemT (w, CNPlus.neg M) (trLPList sig ((z₁, .patom q) :: Γ)))) = _
      rcases hq : memNegFromTrLP m with ⟨z, N, m', ⟨hz⟩, ⟨hN⟩⟩
      rw [hq] at ih
      have ih' : (⟨(z, .left), trLF sig N, m'.map (trLPEntry sig)⟩ :
          Σ w M, MemT (w, CNPlus.neg M) (trLPList sig Γ)) = ⟨z', N', m⟩ := ih
      cases ih'
      rfl
  | (z₁, .neg M) :: Γ, z', N', .there _ m => by
      have ih := memNegFromTrLP_roundtrip m
      change (let res := memNegFromTrLP m
        (⟨(res.1, .left), trLF sig res.2.1,
          (MemT.there (z₁, INPlus.neg M) res.2.2.1).map (trLPEntry sig)⟩ :
          Σ w M', MemT (w, CNPlus.neg M') (trLPList sig ((z₁, .neg M) :: Γ)))) = _
      rcases hq : memNegFromTrLP m with ⟨z, N, m', ⟨hz⟩, ⟨hN⟩⟩
      rw [hq] at ih
      have ih' : (⟨(z, .left), trLF sig N, m'.map (trLPEntry sig)⟩ :
          Σ w M', MemT (w, CNPlus.neg M') (trLPList sig Γ)) = ⟨z', N', m⟩ := ih
      cases ih'
      rfl

end Helpers

/-! ### Active-phase literal-equality correspondence -/

section ActiveDecomp

variable {sig : SubexpSig.{u}} {lin₀ : sig.Z × SplitSide} {PA : Type v} {NA : Type w}

private theorem prodInc_map_left_nil {α : Type u} {β : Type v} {γ : Type w} (f : α → β)
    (xs ys : List (List α)) :
    prodInc (xs.map fun g ↦ (g.map f, ([] : List γ)))
      (ys.map fun g ↦ (g.map f, ([] : List γ))) =
    (prodIncL xs ys).map fun g ↦ (g.map f, ([] : List γ)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, prodInc_cons, prodIncL_cons, List.map_append] at ih ⊢
      rw [ih]; congr 1
      clear ih
      induction ys with
      | nil => rfl
      | cons y ys ihy =>
          simp only [List.map_cons, List.append_nil, List.map_append] at ihy ⊢
          exact congrArg _ ihy

private theorem prodInc_map_left_right {α : Type u} {β : Type v} {γ : Type w} {δ : Type w}
    (f : α → β) (h : γ → δ) (xs : List (List α)) (ys : List (List α × γ)) :
    prodInc (xs.map fun g ↦ (g.map f, ([] : List δ)))
      (ys.map fun p ↦ (p.1.map f, [h p.2])) =
    (xs.flatMap fun g ↦ ys.map fun p ↦ (g ++ p.1, p.2)).map
      fun p ↦ (p.1.map f, [h p.2]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, prodInc_cons, List.flatMap_cons, List.map_append] at ih ⊢
      rw [ih]; congr 1
      clear ih
      induction ys with
      | nil => rfl
      | cons y ys ihy =>
          simp only [List.map_cons, List.nil_append, List.map_append] at ihy ⊢
          exact congrArg _ ihy

/-- Left-active positive decomposition commutes literally with `trLAPos`. -/
public theorem cDecompPos_trLAPos :
    ∀ (P : IPos sig.Z PA NA),
      cDecompPos (splitSigWithLin sig lin₀) (trLAPos sig P) =
        (iDecompPos sig P).map (fun g ↦ (trLPList sig g, []))
  | .atom _ => rfl
  | .tens P Q => by
      change prodInc (cDecompPos (splitSigWithLin sig lin₀) (trLAPos sig P))
        (cDecompPos (splitSigWithLin sig lin₀) (trLAPos sig Q)) = _
      rw [cDecompPos_trLAPos P, cDecompPos_trLAPos Q]
      exact prodInc_map_left_nil (trLPEntry sig) (iDecompPos sig P) (iDecompPos sig Q)
  | .one => rfl
  | .plus P Q => by
      change cDecompPos (splitSigWithLin sig lin₀) (trLAPos sig P) ++
        cDecompPos (splitSigWithLin sig lin₀) (trLAPos sig Q) = _
      rw [cDecompPos_trLAPos P, cDecompPos_trLAPos Q, iDecompPos, List.map_append]
      rfl
  | .zero => rfl
  | .bang _ _ => rfl

/-- Left-active `P⁻` decomposition commutes literally with `trLA`. -/
public theorem cDecompL_trLA (A : IPMinus sig.Z PA NA) :
    cDecompL (splitSigWithLin sig lin₀) (trLA sig A) =
      (iDecompL sig A).map (fun g ↦ (trLPList sig g, [])) := by
  cases A with
  | natom n => rfl
  | pos P => exact cDecompPos_trLAPos P

/-- Right-active negative decomposition commutes literally with `trRANeg`. -/
public theorem cDecompNeg_trRANeg :
    ∀ (N : INeg sig.Z PA NA),
      cDecompNeg (splitSigWithLin sig lin₀) (trRANeg sig N) =
        (iDecompNeg sig N).map (fun p ↦ (trLPList sig p.1, [trRPEntry sig p.2]))
  | .atom _ => rfl
  | .with_ N M => by
      change cDecompNeg (splitSigWithLin sig lin₀) (trRANeg sig N) ++
        cDecompNeg (splitSigWithLin sig lin₀) (trRANeg sig M) = _
      rw [cDecompNeg_trRANeg N, cDecompNeg_trRANeg M, iDecompNeg, List.map_append]
      rfl
  | .top => rfl
  | .imp P N => by
      change prodInc (cDecompPos (splitSigWithLin sig lin₀) (trLAPos sig P))
        (cDecompNeg (splitSigWithLin sig lin₀) (trRANeg sig N)) = _
      rw [cDecompPos_trLAPos P, cDecompNeg_trRANeg N]
      exact prodInc_map_left_right (trLPEntry sig) (trRPEntry sig)
        (iDecompPos sig P) (iDecompNeg sig N)
  | .qmark _ _ => rfl

/-- Right-active `N⁺` decomposition commutes literally with `trRA`. -/
public theorem cDecompR_trRA (A : INPlus sig.Z PA NA) :
    cDecompR (splitSigWithLin sig lin₀) (trRA sig A) =
      (iDecompR sig A).map (fun p ↦ (trLPList sig p.1, [trRPEntry sig p.2])) := by
  cases A with
  | patom p => rfl
  | neg N => exact cDecompNeg_trRANeg N

/-- Single left-active premise lists match by literal equality under `encIslToCslNeutralWithLin`. -/
public theorem cActivePremises_trLA (Γ : List (sig.Z × INPlus sig.Z PA NA))
    (A : IPMinus sig.Z PA NA) (r : sig.Z × IPMinus sig.Z PA NA) :
    cActivePremises (splitSigWithLin sig lin₀) (trLPList sig Γ) [trLA sig A] []
        [trRPEntry sig r] =
      (iActivePremisesL sig Γ [A] r).map (encIslToCslNeutralWithLin sig lin₀) := by
  have h1 := cActivePremises_singleL (splitSigWithLin sig lin₀)
    (trLPList sig Γ) (trLA sig A) [trRPEntry sig r]
  rw [h1, iActivePremisesL_single, cDecompL_trLA]
  induction iDecompL sig A with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, encIslToCslNeutralWithLin, trLPList, List.map_append] at ih ⊢
      exact congrArg _ ih

/-- Single right-active premise lists match by literal equality under `encIslToCslNeutralWithLin`.
-/
public theorem cActivePremises_trRA (Γ : List (sig.Z × INPlus sig.Z PA NA))
    (A : INPlus sig.Z PA NA) :
    cActivePremises (splitSigWithLin sig lin₀) (trLPList sig Γ) [] [trRA sig A] [] =
      (iActivePremisesR sig Γ [] A).map (encIslToCslNeutralWithLin sig lin₀) := by
  have h1 := cActivePremises_singleR (splitSigWithLin sig lin₀)
    (trLPList sig Γ) (trRA sig A) []
  rw [h1, iActivePremisesR_nil, cDecompR_trRA]
  induction iDecompR sig A with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.map_cons, List.nil_append, encIslToCslNeutralWithLin, trLPList,
        List.map_append] at ih ⊢
      exact congrArg _ ih

end ActiveDecomp

/-! ### Right-focus blocking lemma and focused-phase bijections -/

section FocusedBijection

variable {sig : SubexpSig.{u}} {lin₀ : sig.Z × SplitSide} {PA : Type v} {NA : Type w}

private theorem mem_of_ctxSplit {Z : Type u} {A : Type v} {U : Set Z}
    {l l₁ l₂ : List (Z × A)} (sp : CtxSplit U l l₁ l₂) :
    ∀ {x : Z × A}, x ∈ l → x ∈ l₁ ∨ x ∈ l₂ := by
  induction sp with
  | nil => intro x hx; exact nomatch hx
  | unr _ _ _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact .inl List.mem_cons_self
      · rcases ih hx' with h1 | h2
        · exact .inl (List.mem_cons_of_mem _ h1)
        · exact .inr (List.mem_cons_of_mem _ h2)
  | left _ _ _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact .inl List.mem_cons_self
      · rcases ih hx' with h1 | h2
        · exact .inl (List.mem_cons_of_mem _ h1)
        · exact .inr h2
  | right _ _ _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact .inr List.mem_cons_self
      · rcases ih hx' with h1 | h2
        · exact .inl h1
        · exact .inr (List.mem_cons_of_mem _ h2)

/-- Key blocking lemma (`main.tex:1493-1500`): no right-focused classical derivation of `trRF P`
can succeed when the right passive context `Δ` contains any right-form entry `(w, .right)`. -/
public theorem cFocusR_trRF_no_rightForm :
    ∀ {Γ : List ((sig.Z × SplitSide) × CNPlus (sig.Z × SplitSide) PA NA)}
      {P : IPos sig.Z PA NA}
      {Δ : List ((sig.Z × SplitSide) × CPMinus (sig.Z × SplitSide) PA NA)},
      CFocusR (splitSigWithLin sig lin₀) Γ (trRF sig P) Δ →
      ∀ x ∈ Δ, x.1.2 ≠ SplitSide.right
  | _, .atom _, _, .pr _ _ hΔ, x, hx, hEq => by
      have hu := hΔ x hx
      exact not_unr_right (sig := sig) (lin₀ := lin₀) x.1.1 (by
        have : x.1 = (x.1.1, SplitSide.right) := Prod.ext rfl hEq
        rwa [← this])
  | _, .tens P Q, _, .tensR _ spR d₁ d₂, x, hx, hEq => by
      rcases mem_of_ctxSplit spR hx with hx1 | hx2
      · exact cFocusR_trRF_no_rightForm d₁ x hx1 hEq
      · exact cFocusR_trRF_no_rightForm d₂ x hx2 hEq
  | _, .one, _, .oneR _ hΔ, x, hx, hEq => by
      have hu := hΔ x hx
      exact not_unr_right (sig := sig) (lin₀ := lin₀) x.1.1 (by
        have : x.1 = (x.1.1, SplitSide.right) := Prod.ext rfl hEq
        rwa [← this])
  | _, .plus P _, _, .plusR₁ d, x, hx, hEq => cFocusR_trRF_no_rightForm d x hx hEq
  | _, .plus _ Q, _, .plusR₂ d, x, hx, hEq => cFocusR_trRF_no_rightForm d x hx hEq
  | _, .zero, _, d, _, _, _ => nomatch d
  | _, .bang z _, _, .bangR _ hΔ, x, hx, hEq => by
      have hle := (hΔ x hx).2
      rw [hEq] at hle
      exact hle

/-- Corollary: `CFocusR` of `trRF P` with a singleton right-form context `[trRPEntry r]` is empty.
-/
public theorem cFocusR_trRF_singleton_right_false
    {Γ : List ((sig.Z × SplitSide) × CNPlus (sig.Z × SplitSide) PA NA)}
    {P : IPos sig.Z PA NA} {r : sig.Z × IPMinus sig.Z PA NA}
    (d : CFocusR (splitSigWithLin sig lin₀) Γ (trRF sig P) [trRPEntry sig r]) : False :=
  cFocusR_trRF_no_rightForm d (trRPEntry sig r) List.mem_cons_self rfl

mutual
  /-- Forward right-focused map `IFocusR → CFocusR` (`main.tex:1430-1465`). -/
  @[expose] public def i2cFocusRToC :
      {Γ : List (sig.Z × INPlus sig.Z PA NA)} → {P : IPos sig.Z PA NA} →
        IFocusR sig Γ P →
        CFocusR (splitSigWithLin sig lin₀) (trLPList sig Γ) (trRF sig P) []
    | _, .atom _, .pr sel hΓ =>
        .pr (sel.map (trLPEntry sig)) (allUnr_trLPList.mpr hΓ) .nil
    | _, .tens _ _, .tensR spL d₁ d₂ =>
        .tensR (spL.map (fun z ↦ (z, SplitSide.left)) (trLP sig) (fun _ ↦ unr_left_iff _)) .nil
          (i2cFocusRToC d₁) (i2cFocusRToC d₂)
    | _, .one, .oneR hΓ => .oneR (allUnr_trLPList.mpr hΓ) .nil
    | _, .plus _ _, .plusR₁ d => .plusR₁ (i2cFocusRToC d)
    | _, .plus _ _, .plusR₂ d => .plusR₂ (i2cFocusRToC d)
    | _, .bang _ _, .bangR hΓ =>
        .bangR (le_trLPList_left.mpr hΓ) (fun _ h ↦ nomatch h)

  /-- Forward left-focused map `IFocusL → CFocusL` (`main.tex:1467-1520`). -/
  @[expose] public def i2cFocusLToC :
      {Γ : List (sig.Z × INPlus sig.Z PA NA)} → {N : INeg sig.Z PA NA} →
        {r : sig.Z × IPMinus sig.Z PA NA} →
        IFocusL sig Γ N r →
        CFocusL (splitSigWithLin sig lin₀) (trLPList sig Γ) (trLF sig N) [trRPEntry sig r]
    | _, .atom _, (_, .natom _), .nl hΓ =>
        .nl (.here []) (allUnr_trLPList.mpr hΓ) .nil
    | _, .with_ _ _, _, .withL₁ d => .withL₁ (i2cFocusLToC d)
    | _, .with_ _ _, _, .withL₂ d => .withL₂ (i2cFocusLToC d)
    | _, .imp _ _, (y, Q), .impL spL d₁ d₂ =>
        .impL (spL.map (fun z ↦ (z, SplitSide.left)) (trLP sig) (fun _ ↦ unr_left_iff _))
          (.right (trRP sig Q) (not_unr_right y) .nil)
          (i2cFocusRToC d₁) (i2cFocusLToC d₂)
    | _, .qmark _ _, _, .qmarkL hΓ hy =>
        .qmarkL (le_trLPList_right.mpr hΓ) (fun x hx ↦ by
          rcases List.mem_singleton.mp hx with rfl
          exact ⟨hy, trivial⟩)
end

/-- Helper decoding `CFocusL.nl` on a singleton right-form context `[trRPEntry (y, Q)]`. -/
@[expose] public def cFocusLToINl {Γ : List (sig.Z × INPlus sig.Z PA NA)} {y : sig.Z}
    {Δ' : List ((sig.Z × SplitSide) × CPMinus (sig.Z × SplitSide) PA NA)} :
    ∀ {w : sig.Z × SplitSide} {n : NA} {Q : IPMinus sig.Z PA NA},
      Select (w, CPMinus.natom n) [trRPEntry sig (y, Q)] Δ' →
      AllUnr (splitSigWithLin sig lin₀).unr (trLPList sig Γ) →
      IFocusL sig Γ (.atom n) (y, Q)
  | _, _, .natom _, .here _, hΓ => .nl (allUnr_trLPList.mp hΓ)
  | _, _, .natom _, .there _ s, _ => nomatch s
  | _, _, .pos _, .there _ s, _ => nomatch s

mutual
  /-- Backward right-focused map `CFocusR → IFocusR`. -/
  @[expose] public def i2cFocusRFromC :
      {Γ : List (sig.Z × INPlus sig.Z PA NA)} → (P : IPos sig.Z PA NA) →
        CFocusR (splitSigWithLin sig lin₀) (trLPList sig Γ) (trRF sig P) [] →
        IFocusR sig Γ P
    | _, .atom _, .pr sel hΓ _ =>
        let res := selPatomFromTrLP sel
        .pr res.2.2.1 (allUnr_trLPList.mp (res.2.2.2.2.down ▸ hΓ))
    | Γ, .tens P Q, .tensR spL spR d₁ d₂ =>
        match spR with
        | .nil =>
            let res := (i2cSplitEquiv (lin₀ := lin₀) Γ).symm ⟨_, _, spL⟩
            have hSpec := i2cSplitEquiv_symm_spec (lin₀ := lin₀) spL
            .tensR res.2.2
              (i2cFocusRFromC P (hSpec.1.symm ▸ d₁))
              (i2cFocusRFromC Q (hSpec.2.symm ▸ d₂))
    | _, .one, .oneR hΓ _ => .oneR (allUnr_trLPList.mp hΓ)
    | _, .plus P _, .plusR₁ d => .plusR₁ (i2cFocusRFromC P d)
    | _, .plus _ Q, .plusR₂ d => .plusR₂ (i2cFocusRFromC Q d)
    | _, .zero, d => nomatch d
    | _, .bang _ _, .bangR hΓ _ => .bangR (le_trLPList_left.mp hΓ)

  /-- Backward left-focused map `CFocusL → IFocusL`. -/
  @[expose] public def i2cFocusLFromC :
      {Γ : List (sig.Z × INPlus sig.Z PA NA)} → (N : INeg sig.Z PA NA) →
        {r : sig.Z × IPMinus sig.Z PA NA} →
        CFocusL (splitSigWithLin sig lin₀) (trLPList sig Γ) (trLF sig N) [trRPEntry sig r] →
        IFocusL sig Γ N r
    | _, .atom _, (_, _), .nl sel hΓ _ => cFocusLToINl (lin₀ := lin₀) sel hΓ
    | _, .with_ N _, _, .withL₁ d => .withL₁ (i2cFocusLFromC N d)
    | _, .with_ _ M, _, .withL₂ d => .withL₂ (i2cFocusLFromC M d)
    | _, .top, _, d => nomatch d
    | Γ, .imp P M, _, .impL spL spR d₁ d₂ =>
        match spR with
        | .unr _ hu _ => False.elim (by cases hu.1)
        | .left _ _ .nil => False.elim (cFocusR_trRF_singleton_right_false d₁)
        | .right _ _ .nil =>
            let res := (i2cSplitEquiv (lin₀ := lin₀) Γ).symm ⟨_, _, spL⟩
            have hSpec := i2cSplitEquiv_symm_spec (lin₀ := lin₀) spL
            .impL res.2.2
              (i2cFocusRFromC P (hSpec.1.symm ▸ d₁))
              (i2cFocusLFromC M (hSpec.2.symm ▸ d₂))
    | _, .qmark _ _, _, .qmarkL hΓ hΔ =>
        .qmarkL (le_trLPList_right.mp hΓ) (hΔ _ List.mem_cons_self).1
end

private theorem i2c_pr_left_inv_aux {p : PA} {Γ : List (sig.Z × INPlus sig.Z PA NA)}
    {z₁ z₂ : sig.Z} {Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)}
    {sel₁ : Select (z₁, INPlus.patom p) Γ Γ₁} {sel₂ : Select (z₂, INPlus.patom p) Γ Γ₂}
    {hΓ₁ : AllUnr sig.unr Γ₁} {hΓ₂ : AllUnr sig.unr Γ₂}
    (h : (⟨z₁, Γ₁, sel₁⟩ : Σ z Γ', Select (z, INPlus.patom p) Γ Γ') = ⟨z₂, Γ₂, sel₂⟩) :
    IFocusR.pr sel₁ hΓ₁ = IFocusR.pr sel₂ hΓ₂ := by
  cases h; rfl

private theorem i2c_tensR_left_inv_aux {Γ : List (sig.Z × INPlus sig.Z PA NA)}
    {P Q : IPos sig.Z PA NA}
    {Γ₁ Γ₂ Γ₁' Γ₂' : List (sig.Z × INPlus sig.Z PA NA)}
    {spL : CtxSplit sig.unr Γ Γ₁ Γ₂} {spL' : CtxSplit sig.unr Γ Γ₁' Γ₂'}
    (h : (⟨Γ₁', Γ₂', spL'⟩ : Σ a b, CtxSplit sig.unr Γ a b) = ⟨Γ₁, Γ₂, spL⟩)
    (h1 : trLPList sig Γ₁' = trLPList sig Γ₁)
    (h2 : trLPList sig Γ₂' = trLPList sig Γ₂)
    {d₁ : IFocusR sig Γ₁ P} {d₂ : IFocusR sig Γ₂ Q}
    (ih₁ : i2cFocusRFromC (lin₀ := lin₀) P (i2cFocusRToC (lin₀ := lin₀) d₁) = d₁)
    (ih₂ : i2cFocusRFromC (lin₀ := lin₀) Q (i2cFocusRToC (lin₀ := lin₀) d₂) = d₂) :
    IFocusR.tensR spL'
      (i2cFocusRFromC (lin₀ := lin₀) P (h1.symm ▸ i2cFocusRToC (lin₀ := lin₀) d₁))
      (i2cFocusRFromC (lin₀ := lin₀) Q (h2.symm ▸ i2cFocusRToC (lin₀ := lin₀) d₂)) =
      IFocusR.tensR spL d₁ d₂ := by
  cases h; simp only [ih₁, ih₂]

private theorem i2c_impL_left_inv_aux {Γ : List (sig.Z × INPlus sig.Z PA NA)}
    {P : IPos sig.Z PA NA} {M : INeg sig.Z PA NA} {r : sig.Z × IPMinus sig.Z PA NA}
    {Γ₁ Γ₂ Γ₁' Γ₂' : List (sig.Z × INPlus sig.Z PA NA)}
    {spL : CtxSplit sig.unr Γ Γ₁ Γ₂} {spL' : CtxSplit sig.unr Γ Γ₁' Γ₂'}
    (h : (⟨Γ₁', Γ₂', spL'⟩ : Σ a b, CtxSplit sig.unr Γ a b) = ⟨Γ₁, Γ₂, spL⟩)
    (h1 : trLPList sig Γ₁' = trLPList sig Γ₁)
    (h2 : trLPList sig Γ₂' = trLPList sig Γ₂)
    {d₁ : IFocusR sig Γ₁ P} {d₂ : IFocusL sig Γ₂ M r}
    (ih₁ : i2cFocusRFromC (lin₀ := lin₀) P (i2cFocusRToC (lin₀ := lin₀) d₁) = d₁)
    (ih₂ : i2cFocusLFromC (lin₀ := lin₀) M (i2cFocusLToC (lin₀ := lin₀) d₂) = d₂) :
    IFocusL.impL spL'
      (i2cFocusRFromC (lin₀ := lin₀) P (h1.symm ▸ i2cFocusRToC (lin₀ := lin₀) d₁))
      (i2cFocusLFromC (lin₀ := lin₀) M (h2.symm ▸ i2cFocusLToC (lin₀ := lin₀) d₂)) =
      IFocusL.impL spL d₁ d₂ := by
  cases h; simp only [ih₁, ih₂]

private theorem i2c_pr_right_inv_aux {p : PA} {Γ : List (sig.Z × INPlus sig.Z PA NA)}
    {w₁ w₂ : sig.Z × SplitSide}
    {r₁ r₂ : List ((sig.Z × SplitSide) × CNPlus (sig.Z × SplitSide) PA NA)}
    {s₁ : Select (w₁, CNPlus.patom p) (trLPList sig Γ) r₁}
    {s₂ : Select (w₂, CNPlus.patom p) (trLPList sig Γ) r₂}
    {hΓ₁ : AllUnr (splitSigWithLin sig lin₀).unr r₁}
    {hΓ₂ : AllUnr (splitSigWithLin sig lin₀).unr r₂}
    {hΔ₁ hΔ₂ : AllUnr (splitSigWithLin sig lin₀).unr ([] : List _)}
    (h : (⟨w₁, r₁, s₁⟩ : Σ w r, Select (w, CNPlus.patom p) (trLPList sig Γ) r) = ⟨w₂, r₂, s₂⟩) :
    CFocusR.pr (sig := splitSigWithLin sig lin₀) s₁ hΓ₁ hΔ₁ =
      CFocusR.pr (sig := splitSigWithLin sig lin₀) s₂ hΓ₂ hΔ₂ := by
  cases h; rfl

private theorem i2c_tensR_right_inv_aux {Γ : List (sig.Z × INPlus sig.Z PA NA)}
    {P₁ P₂ : CPos (sig.Z × SplitSide) PA NA}
    {ψ₁ ψ₂ ψ₁' ψ₂' : List ((sig.Z × SplitSide) × CNPlus (sig.Z × SplitSide) PA NA)}
    {sp : CtxSplit (splitSigWithLin sig lin₀).unr (trLPList sig Γ) ψ₁ ψ₂}
    {sp' : CtxSplit (splitSigWithLin sig lin₀).unr (trLPList sig Γ) ψ₁' ψ₂'}
    (h : (⟨ψ₁', ψ₂', sp'⟩ :
      Σ a b, CtxSplit (splitSigWithLin sig lin₀).unr (trLPList sig Γ) a b) = ⟨ψ₁, ψ₂, sp⟩)
    (h1 : ψ₁' = ψ₁) (h2 : ψ₂' = ψ₂)
    {d₁ : CFocusR (splitSigWithLin sig lin₀) ψ₁ P₁ []}
    {d₂ : CFocusR (splitSigWithLin sig lin₀) ψ₂ P₂ []}
    {e₁ : CFocusR (splitSigWithLin sig lin₀) ψ₁' P₁ []}
    {e₂ : CFocusR (splitSigWithLin sig lin₀) ψ₂' P₂ []}
    (he₁ : e₁ = h1.symm ▸ d₁) (he₂ : e₂ = h2.symm ▸ d₂) :
    CFocusR.tensR sp' .nil e₁ e₂ = CFocusR.tensR sp .nil d₁ d₂ := by
  cases h; subst he₁; subst he₂; rfl

private theorem i2c_impL_right_inv_aux {Γ : List (sig.Z × INPlus sig.Z PA NA)}
    {P : CPos (sig.Z × SplitSide) PA NA} {M : CNeg (sig.Z × SplitSide) PA NA}
    {r : sig.Z × IPMinus sig.Z PA NA}
    {ψ₁ ψ₂ ψ₁' ψ₂' : List ((sig.Z × SplitSide) × CNPlus (sig.Z × SplitSide) PA NA)}
    {sp : CtxSplit (splitSigWithLin sig lin₀).unr (trLPList sig Γ) ψ₁ ψ₂}
    {sp' : CtxSplit (splitSigWithLin sig lin₀).unr (trLPList sig Γ) ψ₁' ψ₂'}
    (h : (⟨ψ₁', ψ₂', sp'⟩ :
      Σ a b, CtxSplit (splitSigWithLin sig lin₀).unr (trLPList sig Γ) a b) = ⟨ψ₁, ψ₂, sp⟩)
    (h1 : ψ₁' = ψ₁) (h2 : ψ₂' = ψ₂)
    {d₁ : CFocusR (splitSigWithLin sig lin₀) ψ₁ P []}
    {d₂ : CFocusL (splitSigWithLin sig lin₀) ψ₂ M [trRPEntry sig r]}
    {e₁ : CFocusR (splitSigWithLin sig lin₀) ψ₁' P []}
    {e₂ : CFocusL (splitSigWithLin sig lin₀) ψ₂' M [trRPEntry sig r]}
    (he₁ : e₁ = h1.symm ▸ d₁) (he₂ : e₂ = h2.symm ▸ d₂) :
    CFocusL.impL sp' (.right (trRP sig r.2) (not_unr_right r.1) .nil) e₁ e₂ =
      CFocusL.impL sp (.right (trRP sig r.2) (not_unr_right r.1) .nil) d₁ d₂ := by
  cases h; subst he₁; subst he₂; rfl

mutual
  /-- Left inverse for `i2cFocusRToC` / `i2cFocusRFromC`. -/
  public theorem i2cFocusR_left_inv :
      ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {P : IPos sig.Z PA NA}
        (d : IFocusR sig Γ P), i2cFocusRFromC (lin₀ := lin₀) P (i2cFocusRToC (lin₀ := lin₀) d) = d
    | Γ, .atom p, .pr sel _ => by
        change IFocusR.pr (selPatomFromTrLP (sel.map (trLPEntry sig))).2.2.1 _ = _
        exact i2c_pr_left_inv_aux
          (congrArg
            (fun x ↦ (⟨x.1, x.2.1, x.2.2.1⟩ : Σ z Γ', Select (z, INPlus.patom p) Γ Γ'))
            (selPatomFromTrLP_map sel))
    | Γ, .tens P Q, .tensR spL d₁ d₂ => by
        change IFocusR.tensR
          ((i2cSplitEquiv (lin₀ := lin₀) Γ).symm
            ⟨_, _, spL.map (fun z ↦ (z, SplitSide.left)) (trLP sig) (fun _ ↦ unr_left_iff _)⟩).2.2
          (i2cFocusRFromC (lin₀ := lin₀) P _) (i2cFocusRFromC (lin₀ := lin₀) Q _) = _
        exact i2c_tensR_left_inv_aux (i2cSplitEquiv_symm_apply spL)
          (i2cSplitEquiv_symm_spec (lin₀ := lin₀) _).1
          (i2cSplitEquiv_symm_spec (lin₀ := lin₀) _).2
          (i2cFocusR_left_inv d₁) (i2cFocusR_left_inv d₂)
    | _, .one, .oneR _ => rfl
    | _, .plus _ _, .plusR₁ d => congrArg IFocusR.plusR₁ (i2cFocusR_left_inv d)
    | _, .plus _ _, .plusR₂ d => congrArg IFocusR.plusR₂ (i2cFocusR_left_inv d)
    | _, .bang _ _, .bangR _ => rfl

  /-- Left inverse for `i2cFocusLToC` / `i2cFocusLFromC`. -/
  public theorem i2cFocusL_left_inv :
      ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {N : INeg sig.Z PA NA}
        {r : sig.Z × IPMinus sig.Z PA NA} (d : IFocusL sig Γ N r),
        i2cFocusLFromC (lin₀ := lin₀) N (i2cFocusLToC (lin₀ := lin₀) d) = d
    | _, .atom _, (_, .natom _), .nl _ => rfl
    | _, .with_ _ _, _, .withL₁ d => congrArg IFocusL.withL₁ (i2cFocusL_left_inv d)
    | _, .with_ _ _, _, .withL₂ d => congrArg IFocusL.withL₂ (i2cFocusL_left_inv d)
    | Γ, .imp P M, _, .impL spL d₁ d₂ => by
        change IFocusL.impL
          ((i2cSplitEquiv (lin₀ := lin₀) Γ).symm
            ⟨_, _, spL.map (fun z ↦ (z, SplitSide.left)) (trLP sig) (fun _ ↦ unr_left_iff _)⟩).2.2
          (i2cFocusRFromC (lin₀ := lin₀) P _) (i2cFocusLFromC (lin₀ := lin₀) M _) = _
        exact i2c_impL_left_inv_aux (i2cSplitEquiv_symm_apply spL)
          (i2cSplitEquiv_symm_spec (lin₀ := lin₀) _).1
          (i2cSplitEquiv_symm_spec (lin₀ := lin₀) _).2
          (i2cFocusR_left_inv d₁) (i2cFocusL_left_inv d₂)
    | _, .qmark _ _, _, .qmarkL _ _ => rfl
end

mutual
  /-- Right inverse for `i2cFocusRToC` / `i2cFocusRFromC`. -/
  public theorem i2cFocusR_right_inv :
      ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} (P : IPos sig.Z PA NA)
        (d : CFocusR (splitSigWithLin sig lin₀) (trLPList sig Γ) (trRF sig P) []),
        i2cFocusRToC (lin₀ := lin₀) (i2cFocusRFromC (lin₀ := lin₀) P d) = d
    | _, .atom _, .pr sel _ _ =>
        i2c_pr_right_inv_aux (selPatomFromTrLP_roundtrip sel)
    | Γ, .tens P Q, .tensR spL spR d₁ d₂ => by
        cases spR
        change CFocusR.tensR
          (((i2cSplitEquiv (lin₀ := lin₀) Γ).symm ⟨_, _, spL⟩).2.2.map
            (fun z ↦ (z, SplitSide.left)) (trLP sig) (fun _ ↦ unr_left_iff _))
          .nil (i2cFocusRToC (lin₀ := lin₀) (i2cFocusRFromC (lin₀ := lin₀) P _))
          (i2cFocusRToC (lin₀ := lin₀) (i2cFocusRFromC (lin₀ := lin₀) Q _)) = _
        exact i2c_tensR_right_inv_aux
          ((i2cSplitEquiv (lin₀ := lin₀) Γ).right_inv ⟨_, _, spL⟩)
          (i2cSplitEquiv_symm_spec (lin₀ := lin₀) spL).1
          (i2cSplitEquiv_symm_spec (lin₀ := lin₀) spL).2
          (i2cFocusR_right_inv P _) (i2cFocusR_right_inv Q _)
    | _, .one, .oneR _ _ => rfl
    | _, .plus P _, .plusR₁ d => congrArg CFocusR.plusR₁ (i2cFocusR_right_inv P d)
    | _, .plus _ Q, .plusR₂ d => congrArg CFocusR.plusR₂ (i2cFocusR_right_inv Q d)
    | _, .zero, d => nomatch d
    | _, .bang _ _, .bangR _ _ => rfl

  /-- Right inverse for `i2cFocusLToC` / `i2cFocusLFromC`. -/
  public theorem i2cFocusL_right_inv :
      ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} (N : INeg sig.Z PA NA)
        {r : sig.Z × IPMinus sig.Z PA NA}
        (d : CFocusL (splitSigWithLin sig lin₀) (trLPList sig Γ) (trLF sig N) [trRPEntry sig r]),
        i2cFocusLToC (lin₀ := lin₀) (i2cFocusLFromC (lin₀ := lin₀) N d) = d
    | _, .atom _, (_, .natom _), .nl sel _ _ => by
        cases sel with
        | here _ => rfl
        | there _ s => nomatch s
    | _, .atom _, (_, .pos _), .nl sel _ _ => by
        cases sel with
        | there _ s => nomatch s
    | _, .with_ N _, _, .withL₁ d => congrArg CFocusL.withL₁ (i2cFocusL_right_inv N d)
    | _, .with_ _ M, _, .withL₂ d => congrArg CFocusL.withL₂ (i2cFocusL_right_inv M d)
    | _, .top, _, d => nomatch d
    | Γ, .imp P M, (y, Q), .impL spL spR d₁ d₂ => by
        cases spR with
        | unr _ hu _ => exact False.elim (by cases hu.1)
        | left _ _ spR' =>
            cases spR'
            exact False.elim (cFocusR_trRF_singleton_right_false d₁)
        | right _ _ spR' =>
            cases spR'
            change CFocusL.impL
              ((((i2cSplitEquiv (lin₀ := lin₀) Γ).symm ⟨_, _, spL⟩).2.2.map
                (fun z ↦ (z, SplitSide.left)) (trLP sig) (fun _ ↦ unr_left_iff _)) :
                CtxSplit (splitSigWithLin sig lin₀).unr (trLPList sig Γ)
                  (trLPList sig ((i2cSplitEquiv (lin₀ := lin₀) Γ).symm ⟨_, _, spL⟩).1)
                  (trLPList sig ((i2cSplitEquiv (lin₀ := lin₀) Γ).symm ⟨_, _, spL⟩).2.1))
              ((.right (trRP sig Q) (not_unr_right y) .nil) :
                CtxSplit (splitSigWithLin sig lin₀).unr [trRPEntry sig (y, Q)] []
                  [trRPEntry sig (y, Q)])
              (i2cFocusRToC (lin₀ := lin₀) (i2cFocusRFromC (lin₀ := lin₀) P _))
              (i2cFocusLToC (lin₀ := lin₀) (i2cFocusLFromC (lin₀ := lin₀) M _)) = _
            exact i2c_impL_right_inv_aux (r := (y, Q))
              ((i2cSplitEquiv (lin₀ := lin₀) Γ).right_inv ⟨_, _, spL⟩)
              (i2cSplitEquiv_symm_spec (lin₀ := lin₀) spL).1
              (i2cSplitEquiv_symm_spec (lin₀ := lin₀) spL).2
              (i2cFocusR_right_inv P _) (i2cFocusL_right_inv M _)
    | _, .qmark _ _, _, .qmarkL _ _ => rfl
end

/-- Exact equivalence of right-focused derivations under the intuitionistic-in-classical encoding.
-/
@[expose] public def iFocusREquivC {Γ : List (sig.Z × INPlus sig.Z PA NA)} {P : IPos sig.Z PA NA} :
    IFocusR sig Γ P ≃ CFocusR (splitSigWithLin sig lin₀) (trLPList sig Γ) (trRF sig P) [] where
  toFun := i2cFocusRToC
  invFun := i2cFocusRFromC P
  left_inv := i2cFocusR_left_inv
  right_inv := i2cFocusR_right_inv P

/-- Exact equivalence of left-focused derivations under the intuitionistic-in-classical encoding.
-/
@[expose] public def iFocusLEquivC {Γ : List (sig.Z × INPlus sig.Z PA NA)} {N : INeg sig.Z PA NA}
    {r : sig.Z × IPMinus sig.Z PA NA} :
    IFocusL sig Γ N r ≃
      CFocusL (splitSigWithLin sig lin₀) (trLPList sig Γ) (trLF sig N) [trRPEntry sig r] where
  toFun := i2cFocusLToC
  invFun := i2cFocusLFromC N
  left_inv := i2cFocusL_left_inv
  right_inv := i2cFocusL_right_inv N

mutual
  /-- Right-focused premise lists match by literal list equality `=`. -/
  public theorem i2cFocusRToC_premises :
      ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {P : IPos sig.Z PA NA} (d : IFocusR sig Γ P),
        (i2cFocusRToC (lin₀ := lin₀) d).premises =
          d.premises.map (encIslToCslNeutralWithLin sig lin₀)
    | _, .atom _, .pr _ _ => rfl
    | _, .tens _ _, .tensR _ d₁ d₂ => by
        change (i2cFocusRToC (lin₀ := lin₀) d₁).premises ++
            (i2cFocusRToC (lin₀ := lin₀) d₂).premises =
          (d₁.premises ++ d₂.premises).map (encIslToCslNeutralWithLin sig lin₀)
        rw [List.map_append, i2cFocusRToC_premises d₁, i2cFocusRToC_premises d₂]
    | _, .one, .oneR _ => rfl
    | _, .plus _ _, .plusR₁ d => i2cFocusRToC_premises d
    | _, .plus _ _, .plusR₂ d => i2cFocusRToC_premises d
    | Γ, .bang _ A, .bangR _ => cActivePremises_trRA Γ A

  /-- Left-focused premise lists match by literal list equality `=`. -/
  public theorem i2cFocusLToC_premises :
      ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {N : INeg sig.Z PA NA}
        {r : sig.Z × IPMinus sig.Z PA NA} (d : IFocusL sig Γ N r),
        (i2cFocusLToC (lin₀ := lin₀) d).premises =
          d.premises.map (encIslToCslNeutralWithLin sig lin₀)
    | _, .atom _, (_, .natom _), .nl _ => rfl
    | _, .with_ _ _, _, .withL₁ d => i2cFocusLToC_premises d
    | _, .with_ _ _, _, .withL₂ d => i2cFocusLToC_premises d
    | _, .imp _ _, _, .impL _ d₁ d₂ => by
        change (i2cFocusRToC (lin₀ := lin₀) d₁).premises ++
            (i2cFocusLToC (lin₀ := lin₀) d₂).premises =
          (d₁.premises ++ d₂.premises).map (encIslToCslNeutralWithLin sig lin₀)
        rw [List.map_append, i2cFocusRToC_premises d₁, i2cFocusLToC_premises d₂]
    | Γ, .qmark _ A, r, .qmarkL _ _ => cActivePremises_trLA Γ A r
end

end FocusedBijection

end Papers.arxiv_1006_3134
