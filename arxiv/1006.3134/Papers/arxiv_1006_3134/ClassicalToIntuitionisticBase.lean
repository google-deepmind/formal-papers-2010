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
# CSL-to-ISL Encoding Definitions and Focused-Phase Bijections (Section 4.1)

This module defines the Kuroda-style continuation-passing encoding of classical subexponential
logic (CSL) into intuitionistic subexponential logic (ISL) (Definitions 10 and 11,
`main.tex:1038-1087`), proves agreement with the literal two-part encoding on the strictly
polarity-switching fragment, establishes the compositional active-phase decomposition
correspondence, and proves exact bijections on focused phases (`CFocusR ≃ IFocusR`,
`CFocusL ≃ IFocusR`) with tracked passive-permutation premise correspondence.

## Main definitions

- `CslToIslPA`, `CslToIslNA`, `c2iNeg`: target atom types and linear negation `¬P := P ⊸ k`.
- `encRF`, `encLF`, `encLP`, `encRP`, `encLAPos`, `encLA`, `encRANeg`, `encRA`,
  `encCslToIslNeutral`: full-syntax encoding of classical formulas and neutral sequents.
- `litEqPos`, `litNeNeg`, `litCslToIslNeutral`: literal Definition 10–11 encoding.
- `iNegFocusLEquiv`, `cFocusREquivI`, `cFocusLEquivI`: focused-phase bijections.

## Main results

- `encCslToIslNeutral_eq_lit_of_strict`: equality between full-syntax and literal encodings on
  strictly polarity-switching sequents.
- `cDecompLEncLARel`, `cDecompREncRARel`: active-phase decomposition correspondences.
- `cFocusRToIPremRel`, `cFocusLToIPremRel`: focused-phase premise correspondences.
-/

public section

namespace Papers.arxiv_1006_3134

universe u v w

/-! ### Target atoms and encodings (Definitions 10 and 11, `main.tex:1038-1087`) -/

/-- Target positive atoms for the CSL-to-ISL encoding (`main.tex:1064`): classical positive atoms
`p` (`Sum.inl p`) and dualised classical negative atoms `n̄` (`Sum.inr n`). -/
public abbrev CslToIslPA (PA : Type v) (NA : Type w) : Type (max v w) :=
  PA ⊕ NA

/-- Target negative atoms for the CSL-to-ISL encoding (`main.tex:1004`): extends `NA` with a fresh
negative continuation atom `k := none`. -/
public abbrev CslToIslNA (NA : Type w) : Type w :=
  Option NA

/-- Intuitionistic linear negation `¬P ≜ P ⊸ k` (`main.tex:1003-1004`). -/
@[expose] public def c2iNeg {Z : Type u} {PA : Type v} {NA : Type w}
    (P : IPos Z (CslToIslPA PA NA) (CslToIslNA NA)) :
    INeg Z (CslToIslPA PA NA) (CslToIslNA NA) :=
  .imp P (.atom none)

mutual
  /-- **Definition 10** (`main.tex:1038-1066`): right-focused
  encoding of positive classical formulas (`\teq{P}` in right focus). -/
  @[expose] public def encRF (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
      CPos sig.Z PA NA → IPos sig.Z (CslToIslPA PA NA) (CslToIslNA NA)
    | .atom p => .atom (.inl p)
    | .tens P Q => .tens (encRF sig P) (encRF sig Q)
    | .one => .one
    | .plus P Q => .plus (encRF sig P) (encRF sig Q)
    | .zero => .zero
    | .bang z A => .bang z (.neg (c2iNeg (encRA sig A)))

  /-- Left-focused encoding of negative classical formulas (`\tne{N}` in left focus). -/
  @[expose] public def encLF (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
      CNeg sig.Z PA NA → IPos sig.Z (CslToIslPA PA NA) (CslToIslNA NA)
    | .atom n => .atom (.inr n)
    | .with_ N M => .plus (encLF sig N) (encLF sig M)
    | .top => .zero
    | .par N M => .tens (encLF sig N) (encLF sig M)
    | .bot => .one
    | .imp P N => .tens (encRF sig P) (encLF sig N)
    | .qmark z A => .bang z (.neg (c2iNeg (encLA sig A)))

  /-- Left-passive encoding of classical `N⁺` formulas (`\teq{N⁺}` in `Γ`). -/
  @[expose] public def encLP (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
      CNPlus sig.Z PA NA → INPlus sig.Z (CslToIslPA PA NA) (CslToIslNA NA)
    | .patom p => .patom (.inl p)
    | .neg N => .neg (c2iNeg (encLF sig N))

  /-- Right-passive encoding of classical `P⁻` formulas (`\tne{P⁻}` in `Δ`). -/
  @[expose] public def encRP (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
      CPMinus sig.Z PA NA → INPlus sig.Z (CslToIslPA PA NA) (CslToIslNA NA)
    | .natom n => .patom (.inr n)
    | .pos P => .neg (c2iNeg (encRF sig P))

  /-- Left-active encoding of positive classical formulas (`\teq{P}` in `Ω`). -/
  @[expose] public def encLAPos (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
      CPos sig.Z PA NA → IPos sig.Z (CslToIslPA PA NA) (CslToIslNA NA)
    | .atom p => .atom (.inl p)
    | .tens P Q => .tens (encLAPos sig P) (encLAPos sig Q)
    | .one => .one
    | .plus P Q => .plus (encLAPos sig P) (encLAPos sig Q)
    | .zero => .zero
    | .bang z A => .bang z (encLP sig A)

  /-- Left-active encoding of classical `P⁻` formulas (`Ω`). -/
  @[expose] public def encLA (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
      CPMinus sig.Z PA NA → IPos sig.Z (CslToIslPA PA NA) (CslToIslNA NA)
    | .pos P => encLAPos sig P
    | .natom n => .bang sig.lin (.neg (c2iNeg (.atom (.inr n))))

  /-- Right-active encoding of negative classical formulas (`\tne{N}` in `Ξ`). -/
  @[expose] public def encRANeg (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
      CNeg sig.Z PA NA → IPos sig.Z (CslToIslPA PA NA) (CslToIslNA NA)
    | .atom n => .atom (.inr n)
    | .with_ N M => .plus (encRANeg sig N) (encRANeg sig M)
    | .top => .zero
    | .par N M => .tens (encRANeg sig N) (encRANeg sig M)
    | .bot => .one
    | .imp P N => .tens (encLAPos sig P) (encRANeg sig N)
    | .qmark z A => .bang z (encRP sig A)

  /-- Right-active encoding of classical `N⁺` formulas (`Ξ`). -/
  @[expose] public def encRA (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
      CNPlus sig.Z PA NA → IPos sig.Z (CslToIslPA PA NA) (CslToIslNA NA)
    | .neg N => encRANeg sig N
    | .patom p => .bang sig.lin (.neg (c2iNeg (.atom (.inl p))))
end

/-- Element-wise left-passive context encoding `\teq{Γ}`. -/
public abbrev encLPList (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (Γ : List (sig.Z × CNPlus sig.Z PA NA)) :
    List (sig.Z × INPlus sig.Z (CslToIslPA PA NA) (CslToIslNA NA)) :=
  Γ.map (Prod.map id (encLP sig))

/-- Element-wise right-passive context encoding `\tne{Δ}`. -/
public abbrev encRPList (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (Δ : List (sig.Z × CPMinus sig.Z PA NA)) :
    List (sig.Z × INPlus sig.Z (CslToIslPA PA NA) (CslToIslNA NA)) :=
  Δ.map (Prod.map id (encRP sig))

/-- **Definition 11** (`main.tex:1070-1087`): encoding of classical neutral
sequents as intuitionistic neutral sequents `⌈Γ ; · ⊢ · ; Δ⌉ = Γ^=, Δ^≠ ; · ⊢ · ; l : k`. -/
@[expose] public def encCslToIslNeutral (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (S : CNeutral sig PA NA) : INeutral sig (CslToIslPA PA NA) (CslToIslNA NA) :=
  ⟨encLPList sig S.left ++ encRPList sig S.right, (sig.lin, .natom none)⟩

/-! ### Literal Definition 10–11 encoding and agreement on `IsStrictlyPolar` -/

mutual
  /-- Literal `\teq{P}` from Definition 10 (`main.tex:1042-1049`), extended naively on
  non-polarity-switching `!_z p` via `(!_z p)^= = !_z p`. -/
  @[expose] public def litEqPos {Z : Type u} {PA : Type v} {NA : Type w} :
      CPos Z PA NA → IPos Z (CslToIslPA PA NA) (CslToIslNA NA)
    | .atom p => .atom (.inl p)
    | .tens P Q => .tens (litEqPos P) (litEqPos Q)
    | .one => .one
    | .plus P Q => .plus (litEqPos P) (litEqPos Q)
    | .zero => .zero
    | .bang z (.neg N) => .bang z (.neg (c2iNeg (litNeNeg N)))
    | .bang z (.patom p) => .bang z (.patom (.inl p))

  /-- Literal `\tne{N}` from Definition 10 (`main.tex:1054-1063`), extended naively on
  non-polarity-switching `?_z n` via `(?_z n)^≠ = !_z n̄`. -/
  @[expose] public def litNeNeg {Z : Type u} {PA : Type v} {NA : Type w} :
      CNeg Z PA NA → IPos Z (CslToIslPA PA NA) (CslToIslNA NA)
    | .atom n => .atom (.inr n)
    | .with_ N M => .plus (litNeNeg N) (litNeNeg M)
    | .top => .zero
    | .par N M => .tens (litNeNeg N) (litNeNeg M)
    | .bot => .one
    | .imp P N => .tens (litEqPos P) (litNeNeg N)
    | .qmark z (.pos P) => .bang z (.neg (c2iNeg (litEqPos P)))
    | .qmark z (.natom n) => .bang z (.patom (.inr n))
end

/-- Literal left-passive encoding `\teq{N⁺}` from Definition 10 (`main.tex:1038-1066`). -/
@[expose] public def litEqLP {Z : Type u} {PA : Type v} {NA : Type w} :
    CNPlus Z PA NA → INPlus Z (CslToIslPA PA NA) (CslToIslNA NA)
  | .patom p => .patom (.inl p)
  | .neg N => .neg (c2iNeg (litNeNeg N))

/-- Literal right-passive encoding `\tne{P⁻}` from Definition 10 (`main.tex:1038-1066`). -/
@[expose] public def litNeRP {Z : Type u} {PA : Type v} {NA : Type w} :
    CPMinus Z PA NA → INPlus Z (CslToIslPA PA NA) (CslToIslNA NA)
  | .natom n => .patom (.inr n)
  | .pos P => .neg (c2iNeg (litEqPos P))

/-- Literal Definition 11 neutral-sequent encoding (`main.tex:1070-1087`). -/
@[expose] public def litCslToIslNeutral (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (S : CNeutral sig PA NA) : INeutral sig (CslToIslPA PA NA) (CslToIslNA NA) :=
  ⟨S.left.map (Prod.map id litEqLP) ++ S.right.map (Prod.map id litNeRP), (sig.lin, .natom none)⟩

/-- Strict polarity-switching predicate on a classical neutral sequent: every formula in `Γ` and
`Δ` uses only polarity-switching exponentials `!_z N` and `?_z P`. -/
@[expose] public def CNeutral.IsStrictlyPolar {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    (S : CNeutral sig PA NA) : Prop :=
  (∀ x ∈ S.left, x.2.IsStrictlyPolar) ∧ (∀ y ∈ S.right, y.2.IsStrictlyPolar)

mutual
  /-- On strictly polarity-switching positive formulas, `encRF` and `encLAPos` both coincide with
  the literal `\teq{-}` encoding of Definition 10 (`main.tex:1038-1066`). -/
  public theorem encPos_eq_lit_of_strict (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
      ∀ (P : CPos sig.Z PA NA), P.IsStrictlyPolar →
        encRF sig P = litEqPos P ∧ encLAPos sig P = litEqPos P
    | .atom _, _ => ⟨rfl, rfl⟩
    | .tens P Q, ⟨hP, hQ⟩ => by
        obtain ⟨h1, h2⟩ := encPos_eq_lit_of_strict sig P hP
        obtain ⟨h3, h4⟩ := encPos_eq_lit_of_strict sig Q hQ
        exact ⟨by simp only [encRF, litEqPos, h1, h3], by simp only [encLAPos, litEqPos, h2, h4]⟩
    | .one, _ => ⟨rfl, rfl⟩
    | .plus P Q, ⟨hP, hQ⟩ => by
        obtain ⟨h1, h2⟩ := encPos_eq_lit_of_strict sig P hP
        obtain ⟨h3, h4⟩ := encPos_eq_lit_of_strict sig Q hQ
        exact ⟨by simp only [encRF, litEqPos, h1, h3], by simp only [encLAPos, litEqPos, h2, h4]⟩
    | .zero, _ => ⟨rfl, rfl⟩
    | .bang z (.neg N), hN => by
        obtain ⟨h1, h2⟩ := encNeg_eq_lit_of_strict sig N hN
        exact ⟨by simp only [encRF, encRA, litEqPos, h2],
          by simp only [encLAPos, encLP, litEqPos, h1]⟩
    | .bang _ (.patom _), h => False.elim h

  /-- On strictly polarity-switching negative formulas, `encLF` and `encRANeg` both coincide with
  the literal `\tne{-}` encoding of Definition 10 (`main.tex:1038-1066`). -/
  public theorem encNeg_eq_lit_of_strict (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
      ∀ (N : CNeg sig.Z PA NA), N.IsStrictlyPolar →
        encLF sig N = litNeNeg N ∧ encRANeg sig N = litNeNeg N
    | .atom _, _ => ⟨rfl, rfl⟩
    | .with_ N M, ⟨hN, hM⟩ => by
        obtain ⟨h1, h2⟩ := encNeg_eq_lit_of_strict sig N hN
        obtain ⟨h3, h4⟩ := encNeg_eq_lit_of_strict sig M hM
        exact ⟨by simp only [encLF, litNeNeg, h1, h3], by simp only [encRANeg, litNeNeg, h2, h4]⟩
    | .top, _ => ⟨rfl, rfl⟩
    | .par N M, ⟨hN, hM⟩ => by
        obtain ⟨h1, h2⟩ := encNeg_eq_lit_of_strict sig N hN
        obtain ⟨h3, h4⟩ := encNeg_eq_lit_of_strict sig M hM
        exact ⟨by simp only [encLF, litNeNeg, h1, h3], by simp only [encRANeg, litNeNeg, h2, h4]⟩
    | .bot, _ => ⟨rfl, rfl⟩
    | .imp P N, ⟨hP, hN⟩ => by
        obtain ⟨h1, h2⟩ := encPos_eq_lit_of_strict sig P hP
        obtain ⟨h3, h4⟩ := encNeg_eq_lit_of_strict sig N hN
        exact ⟨by simp only [encLF, litNeNeg, h1, h3], by simp only [encRANeg, litNeNeg, h2, h4]⟩
    | .qmark z (.pos P), hP => by
        obtain ⟨h1, h2⟩ := encPos_eq_lit_of_strict sig P hP
        exact ⟨by simp only [encLF, encLA, litNeNeg, h2],
          by simp only [encRANeg, encRP, litNeNeg, h1]⟩
    | .qmark _ (.natom _), h => False.elim h
end

/-- On strictly polarity-switching classical neutral sequents, the full-syntax encoding
`encCslToIslNeutral` is literally equal to `litCslToIslNeutral` (Definition 11,
`main.tex:1070-1087`). -/
public theorem encCslToIslNeutral_eq_lit_of_strict (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    {S : CNeutral sig PA NA} (hS : S.IsStrictlyPolar) :
    encCslToIslNeutral sig S = litCslToIslNeutral sig S := by
  rcases S with ⟨Γ, Δ⟩
  rcases hS with ⟨hΓ, hΔ⟩
  have hL : encLPList sig Γ = Γ.map (Prod.map id litEqLP) := by
    apply List.map_congr_left
    intro x hx
    rcases x with ⟨z, A⟩
    cases A with
    | patom p => rfl
    | neg N =>
        simp only [Prod.map, id, encLP, litEqLP, (encNeg_eq_lit_of_strict sig N (hΓ _ hx)).1]
  have hR : encRPList sig Δ = Δ.map (Prod.map id litNeRP) := by
    apply List.map_congr_left
    intro y hy
    rcases y with ⟨z, B⟩
    cases B with
    | natom n => rfl
    | pos P =>
        simp only [Prod.map, id, encRP, litNeRP, (encPos_eq_lit_of_strict sig P (hΔ _ hy)).1]
  simp only [encCslToIslNeutral, litCslToIslNeutral, hL, hR]

/-! ### Left-focus elimination on `¬P = P ⊸ k` and list selection helpers -/

section Helpers

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

/-- Lift a selection in `l₁` into `l₁ ++ l₂`. -/
@[expose] public def selectAppendLeft {α : Type u} {x : α} {l₁ l₁' : List α} (l₂ : List α) :
    Select x l₁ l₁' → Select x (l₁ ++ l₂) (l₁' ++ l₂)
  | .here _ => .here _
  | .there y s => .there y (selectAppendLeft l₂ s)

/-- Lift a selection in `l₂` into `l₁ ++ l₂`. -/
@[expose] public def selectAppendRight {α : Type u} {x : α} :
    (l₁ : List α) → {l₂ l₂' : List α} → Select x l₂ l₂' → Select x (l₁ ++ l₂) (l₁ ++ l₂')
  | [], _, _, s => s
  | y :: l₁, _, _, s => .there y (selectAppendRight l₁ s)

public theorem selectAppendBwd_inl {α : Type u} {x : α} {l₁ l₁' : List α} (l₂ : List α)
    (s : Select x l₁ l₁') :
    Select.appendBwd l₁ l₂ (Sum.inl ⟨l₁', s⟩) = ⟨l₁' ++ l₂, selectAppendLeft l₂ s⟩ := by
  induction s with
  | here _ => rfl
  | there y _ ih =>
      rw [Select.appendBwd_cons_inl_there, ih]
      rfl

public theorem selectAppendBwd_inr {α : Type u} {x : α} (l₁ : List α) {l₂ l₂' : List α}
    (s : Select x l₂ l₂') :
    Select.appendBwd l₁ l₂ (Sum.inr ⟨l₂', s⟩) = ⟨l₁ ++ l₂', selectAppendRight l₁ s⟩ := by
  induction l₁ with
  | nil => rfl
  | cons y _ ih =>
      rw [Select.appendBwd_cons_inr, ih]
      rfl

/-- Lift a membership in `l₁` into `l₁ ++ l₂`. -/
@[expose] public def memAppendLeft {α : Type u} {x : α} {l₁ : List α} (l₂ : List α) :
    MemT x l₁ → MemT x (l₁ ++ l₂)
  | .here _ => .here _
  | .there y m => .there y (memAppendLeft l₂ m)

/-- Lift a membership in `l₂` into `l₁ ++ l₂`. -/
@[expose] public def memAppendRight {α : Type u} {x : α} :
    (l₁ : List α) → {l₂ : List α} → MemT x l₂ → MemT x (l₁ ++ l₂)
  | [], _, m => m
  | y :: l₁, _, m => .there y (memAppendRight l₁ m)

public theorem memAppendBwd_inl {α : Type u} {x : α} {l₁ : List α} (l₂ : List α) (m : MemT x l₁) :
    MemT.appendBwd l₁ l₂ (Sum.inl m) = memAppendLeft l₂ m := by
  induction m with
  | here _ => rfl
  | there y _ ih => rw [MemT.appendBwd_cons_inl_there, ih]; rfl

public theorem memAppendBwd_inr {α : Type u} {x : α} (l₁ : List α) {l₂ : List α} (m : MemT x l₂) :
    MemT.appendBwd l₁ l₂ (Sum.inr m) = memAppendRight l₁ m := by
  induction l₁ with
  | nil => rfl
  | cons y _ ih => rw [MemT.appendBwd_cons_inr, ih]; rfl

/-- Any context split whose right branch is entirely unrestricted forces the left branch to equal
the parent context and uniquely determines the split (`CtxSplit.allLeft`). -/
public theorem ctxSplit_eq_allLeft_of_allUnrRight {Z : Type u} {α : Type v} {U : Set Z} :
    ∀ {l l₁ l₂ : List (Z × α)} (sp : CtxSplit U l l₁ l₂),
      AllUnr U l₂ →
      (⟨l₁, l₂, sp⟩ : Σ a b, CtxSplit U l a b) =
        ⟨l, (CtxSplit.allLeft (U := U) l).1, (CtxSplit.allLeft (U := U) l).2⟩
  | [], [], [], .nil, _ => rfl
  | (z, a) :: l, _, _, .unr _ hz sp', h₂ => by
      have ih := ctxSplit_eq_allLeft_of_allUnrRight sp'
        (fun y hy ↦ h₂ y (List.mem_cons_of_mem _ hy))
      rw [CtxSplit.allLeft_cons_unr a l hz]
      rcases hq : CtxSplit.allLeft (U := U) l with ⟨r₂, sp₂⟩
      rw [hq] at ih
      cases ih
      rfl
  | (z, a) :: l, _, _, .left _ hz sp', h₂ => by
      have ih := ctxSplit_eq_allLeft_of_allUnrRight sp' h₂
      rw [CtxSplit.allLeft_cons_lin a l hz]
      rcases hq : CtxSplit.allLeft (U := U) l with ⟨r₂, sp₂⟩
      rw [hq] at ih
      cases ih
      rfl
  | (z, a) :: _, _, _, .right _ hz _, h₂ =>
      False.elim (hz (h₂ (z, a) List.mem_cons_self))

private theorem iNegFocusL_left_inv_aux
    {Γ Γ₁ Γ₂ r₂ : List (sig.Z × INPlus sig.Z (CslToIslPA PA NA) (CslToIslNA NA))}
    {P : IPos sig.Z (CslToIslPA PA NA) (CslToIslNA NA)}
    {sp : CtxSplit sig.unr Γ Γ₁ Γ₂} {sp₂ : CtxSplit sig.unr Γ Γ r₂}
    {h₂ : AllUnr sig.unr Γ₂} {h₂' : AllUnr sig.unr r₂}
    (h : (⟨Γ₁, Γ₂, sp⟩ : Σ a b, CtxSplit sig.unr Γ a b) = ⟨Γ, r₂, sp₂⟩)
    (hEq : Γ₁ = Γ) (d₁ : IFocusR sig Γ₁ P) :
    (IFocusL.impL sp₂ (hEq ▸ d₁) (.nl h₂') :
      IFocusL sig Γ (c2iNeg P) (sig.lin, .natom none)) =
      IFocusL.impL sp d₁ (.nl h₂) := by
  cases h; rfl

/-- Focusing on `¬P = P ⊸ k` on the left against `l : k` on the right is in exact bijection with
right-focusing on `P`, with identical neutral premises (`main.tex:1188-1206`). -/
@[expose] public noncomputable def iNegFocusLEquiv
    {Γ : List (sig.Z × INPlus sig.Z (CslToIslPA PA NA) (CslToIslNA NA))}
    {P : IPos sig.Z (CslToIslPA PA NA) (CslToIslNA NA)} :
    IFocusL sig Γ (c2iNeg P) (sig.lin, .natom none) ≃ IFocusR sig Γ P where
  toFun
    | .impL sp d₁ (.nl h₂) =>
        have hEq : _ = Γ := congrArg Sigma.fst (ctxSplit_eq_allLeft_of_allUnrRight sp h₂)
        hEq ▸ d₁
  invFun d :=
    .impL (CtxSplit.allLeft (U := sig.unr) Γ).2 d
      (.nl (CtxSplit.allLeft_allUnr (U := sig.unr) Γ))
  left_inv d := by
    cases d with
    | impL sp d₁ d₂ =>
        cases d₂ with
        | nl h₂ =>
            exact iNegFocusL_left_inv_aux (ctxSplit_eq_allLeft_of_allUnrRight sp h₂) _ d₁
  right_inv d := by
    dsimp only
    rfl

/-- `iNegFocusLEquiv` preserves the neutral premise list identically. -/
public theorem iNegFocusLEquiv_premises
    {Γ : List (sig.Z × INPlus sig.Z (CslToIslPA PA NA) (CslToIslNA NA))}
    {P : IPos sig.Z (CslToIslPA PA NA) (CslToIslNA NA)}
    (d : IFocusL sig Γ (c2iNeg P) (sig.lin, .natom none)) :
    (iNegFocusLEquiv d).premises = d.premises := by
  cases d with
  | impL sp d₁ d₂ =>
      cases d₂ with
      | nl h₂ =>
          have h := ctxSplit_eq_allLeft_of_allUnrRight sp h₂
          rcases hq : CtxSplit.allLeft (U := sig.unr) Γ with ⟨r₂, sp₂⟩
          rw [hq] at h
          cases h
          change d₁.premises = d₁.premises ++ []
          exact (List.append_nil _).symm

public theorem allUnr_encLPList {Γ : List (sig.Z × CNPlus sig.Z PA NA)} :
    AllUnr sig.unr (encLPList sig Γ) ↔ AllUnr sig.unr Γ :=
  AllUnr.map_iff (fun _ ↦ Iff.rfl)

public theorem allUnr_encRPList {Δ : List (sig.Z × CPMinus sig.Z PA NA)} :
    AllUnr sig.unr (encRPList sig Δ) ↔ AllUnr sig.unr Δ :=
  AllUnr.map_iff (fun _ ↦ Iff.rfl)

public theorem no_inl_in_encRPList {z : sig.Z} {p : PA} :
    ∀ {Δ : List (sig.Z × CPMinus sig.Z PA NA)} {r},
      Select (z, INPlus.patom (.inl p)) (encRPList sig Δ) r → False
  | [], _, s => nomatch s
  | (_, .pos _) :: _, _, .there _ s => no_inl_in_encRPList s
  | (_, .natom _) :: _, _, .there _ s => no_inl_in_encRPList s

public theorem no_inr_in_encLPList {z : sig.Z} {n : NA} :
    ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {r},
      Select (z, INPlus.patom (.inr n)) (encLPList sig Γ) r → False
  | [], _, s => nomatch s
  | (_, .patom _) :: _, _, .there _ s => no_inr_in_encLPList s
  | (_, .neg _) :: _, _, .there _ s => no_inr_in_encLPList s

/-- Decode a positive-atom selection from `encLPList Γ`. -/
@[expose] public def selInlFromEncLP {z : sig.Z} {p : PA} :
    ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {r},
      Select (z, INPlus.patom (.inl p)) (encLPList sig Γ) r →
      Σ Γ', Select (z, CNPlus.patom p) Γ Γ' × PLift (r = encLPList sig Γ')
  | [], _, s => nomatch s
  | (_, .patom _) :: Γ, _, .here _ => ⟨Γ, .here Γ, ⟨rfl⟩⟩
  | (z', .patom q) :: _, _, .there _ s =>
      let res := selInlFromEncLP s
      ⟨(z', .patom q) :: res.1, .there _ res.2.1,
        ⟨congrArg (Prod.map id (encLP sig) (z', .patom q) :: ·) res.2.2.down⟩⟩
  | (z', .neg N) :: _, _, .there _ s =>
      let res := selInlFromEncLP s
      ⟨(z', .neg N) :: res.1, .there _ res.2.1,
        ⟨congrArg (Prod.map id (encLP sig) (z', .neg N) :: ·) res.2.2.down⟩⟩

public theorem selInlFromEncLP_roundtrip {z : sig.Z} {p : PA} :
    ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {r}
      (s : Select (z, INPlus.patom (.inl p)) (encLPList sig Γ) r),
      let res := selInlFromEncLP s
      (⟨encLPList sig res.1, res.2.1.map (Prod.map id (encLP sig))⟩ :
        Σ l', Select (z, INPlus.patom (.inl p)) (encLPList sig Γ) l') = ⟨r, s⟩
  | [], _, s => nomatch s
  | (_, .patom _) :: _, _, .here _ => rfl
  | (z', .patom q) :: Γ, _, .there _ s => by
      have ih := selInlFromEncLP_roundtrip s
      change (let res := selInlFromEncLP s
        (⟨encLPList sig ((z', CNPlus.patom q) :: res.1),
          (Select.there (z', CNPlus.patom q) res.2.1).map (Prod.map id (encLP sig))⟩ :
          Σ l', Select (z, INPlus.patom (.inl p)) (encLPList sig ((z', .patom q) :: Γ)) l')) = _
      rcases hq : selInlFromEncLP s with ⟨Γ', s', ⟨hEq⟩⟩
      rw [hq] at ih
      have ih' : (⟨encLPList sig Γ', s'.map (Prod.map id (encLP sig))⟩ :
          Σ l', Select (z, INPlus.patom (.inl p)) (encLPList sig Γ) l') = ⟨_, s⟩ := ih
      cases ih'
      rfl
  | (z', .neg N) :: Γ, _, .there _ s => by
      have ih := selInlFromEncLP_roundtrip s
      change (let res := selInlFromEncLP s
        (⟨encLPList sig ((z', CNPlus.neg N) :: res.1),
          (Select.there (z', CNPlus.neg N) res.2.1).map (Prod.map id (encLP sig))⟩ :
          Σ l', Select (z, INPlus.patom (.inl p)) (encLPList sig ((z', .neg N) :: Γ)) l')) = _
      rcases hq : selInlFromEncLP s with ⟨Γ', s', ⟨hEq⟩⟩
      rw [hq] at ih
      have ih' : (⟨encLPList sig Γ', s'.map (Prod.map id (encLP sig))⟩ :
          Σ l', Select (z, INPlus.patom (.inl p)) (encLPList sig Γ) l') = ⟨_, s⟩ := ih
      cases ih'
      rfl

public theorem selInlFromEncLP_map {z : sig.Z} {p : PA} :
    ∀ {Γ Γ' : List (sig.Z × CNPlus sig.Z PA NA)} (s : Select (z, CNPlus.patom p) Γ Γ'),
      selInlFromEncLP (s.map (Prod.map id (encLP sig))) = ⟨Γ', s, ⟨rfl⟩⟩
  | [], _, s => nomatch s
  | _ :: _, _, .here _ => rfl
  | (z', .patom q) :: _, _, .there _ s => by
      have ih := selInlFromEncLP_map s
      have hDef : selInlFromEncLP
          ((Select.there (z', CNPlus.patom q) s).map (Prod.map id (encLP sig))) =
        let res := selInlFromEncLP (s.map (Prod.map id (encLP sig)))
        ⟨(z', .patom q) :: res.1, .there _ res.2.1,
          ⟨congrArg (Prod.map id (encLP sig) (z', .patom q) :: ·) res.2.2.down⟩⟩ := rfl
      rw [hDef, ih]
  | (z', .neg N) :: _, _, .there _ s => by
      have ih := selInlFromEncLP_map s
      have hDef : selInlFromEncLP
          ((Select.there (z', CNPlus.neg N) s).map (Prod.map id (encLP sig))) =
        let res := selInlFromEncLP (s.map (Prod.map id (encLP sig)))
        ⟨(z', .neg N) :: res.1, .there _ res.2.1,
          ⟨congrArg (Prod.map id (encLP sig) (z', .neg N) :: ·) res.2.2.down⟩⟩ := rfl
      rw [hDef, ih]

/-- Decode a dualised negative-atom selection from `encRPList Δ`. -/
@[expose] public def selInrFromEncRP {z : sig.Z} {n : NA} :
    ∀ {Δ : List (sig.Z × CPMinus sig.Z PA NA)} {r},
      Select (z, INPlus.patom (.inr n)) (encRPList sig Δ) r →
      Σ Δ', Select (z, CPMinus.natom n) Δ Δ' × PLift (r = encRPList sig Δ')
  | [], _, s => nomatch s
  | (_, .natom _) :: Δ, _, .here _ => ⟨Δ, .here Δ, ⟨rfl⟩⟩
  | (z', .natom m) :: _, _, .there _ s =>
      let res := selInrFromEncRP s
      ⟨(z', .natom m) :: res.1, .there _ res.2.1,
        ⟨congrArg (Prod.map id (encRP sig) (z', .natom m) :: ·) res.2.2.down⟩⟩
  | (z', .pos P) :: _, _, .there _ s =>
      let res := selInrFromEncRP s
      ⟨(z', .pos P) :: res.1, .there _ res.2.1,
        ⟨congrArg (Prod.map id (encRP sig) (z', .pos P) :: ·) res.2.2.down⟩⟩

public theorem selInrFromEncRP_roundtrip {z : sig.Z} {n : NA} :
    ∀ {Δ : List (sig.Z × CPMinus sig.Z PA NA)} {r}
      (s : Select (z, INPlus.patom (.inr n)) (encRPList sig Δ) r),
      let res := selInrFromEncRP s
      (⟨encRPList sig res.1, res.2.1.map (Prod.map id (encRP sig))⟩ :
        Σ l', Select (z, INPlus.patom (.inr n)) (encRPList sig Δ) l') = ⟨r, s⟩
  | [], _, s => nomatch s
  | (_, .natom _) :: _, _, .here _ => rfl
  | (z', .natom m) :: Δ, _, .there _ s => by
      have ih := selInrFromEncRP_roundtrip s
      change (let res := selInrFromEncRP s
        (⟨encRPList sig ((z', CPMinus.natom m) :: res.1),
          (Select.there (z', CPMinus.natom m) res.2.1).map (Prod.map id (encRP sig))⟩ :
          Σ l', Select (z, INPlus.patom (.inr n)) (encRPList sig ((z', .natom m) :: Δ)) l')) = _
      rcases hq : selInrFromEncRP s with ⟨Δ', s', ⟨hEq⟩⟩
      rw [hq] at ih
      have ih' : (⟨encRPList sig Δ', s'.map (Prod.map id (encRP sig))⟩ :
          Σ l', Select (z, INPlus.patom (.inr n)) (encRPList sig Δ) l') = ⟨_, s⟩ := ih
      cases ih'
      rfl
  | (z', .pos P) :: Δ, _, .there _ s => by
      have ih := selInrFromEncRP_roundtrip s
      change (let res := selInrFromEncRP s
        (⟨encRPList sig ((z', CPMinus.pos P) :: res.1),
          (Select.there (z', CPMinus.pos P) res.2.1).map (Prod.map id (encRP sig))⟩ :
          Σ l', Select (z, INPlus.patom (.inr n)) (encRPList sig ((z', .pos P) :: Δ)) l')) = _
      rcases hq : selInrFromEncRP s with ⟨Δ', s', ⟨hEq⟩⟩
      rw [hq] at ih
      have ih' : (⟨encRPList sig Δ', s'.map (Prod.map id (encRP sig))⟩ :
          Σ l', Select (z, INPlus.patom (.inr n)) (encRPList sig Δ) l') = ⟨_, s⟩ := ih
      cases ih'
      rfl

public theorem selInrFromEncRP_map {z : sig.Z} {n : NA} :
    ∀ {Δ Δ' : List (sig.Z × CPMinus sig.Z PA NA)} (s : Select (z, CPMinus.natom n) Δ Δ'),
      selInrFromEncRP (s.map (Prod.map id (encRP sig))) = ⟨Δ', s, ⟨rfl⟩⟩
  | [], _, s => nomatch s
  | _ :: _, _, .here _ => rfl
  | (z', .natom m) :: _, _, .there _ s => by
      have ih := selInrFromEncRP_map s
      have hDef : selInrFromEncRP
          ((Select.there (z', CPMinus.natom m) s).map (Prod.map id (encRP sig))) =
        let res := selInrFromEncRP (s.map (Prod.map id (encRP sig)))
        ⟨(z', .natom m) :: res.1, .there _ res.2.1,
          ⟨congrArg (Prod.map id (encRP sig) (z', .natom m) :: ·) res.2.2.down⟩⟩ := rfl
      rw [hDef, ih]
  | (z', .pos P) :: _, _, .there _ s => by
      have ih := selInrFromEncRP_map s
      have hDef : selInrFromEncRP
          ((Select.there (z', CPMinus.pos P) s).map (Prod.map id (encRP sig))) =
        let res := selInrFromEncRP (s.map (Prod.map id (encRP sig)))
        ⟨(z', .pos P) :: res.1, .there _ res.2.1,
          ⟨congrArg (Prod.map id (encRP sig) (z', .pos P) :: ·) res.2.2.down⟩⟩ := rfl
      rw [hDef, ih]

end Helpers

/-! ### Active-phase decomposition correspondence -/

section ActiveDecomp

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

/-- Relation between a classical active-phase increment `(g, d)` and an intuitionistic left-context
increment `ψ`: `ψ` is a tracked permutation of `encLPList g ++ encRPList d`. -/
public abbrev C2IIncRel (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (p : List (sig.Z × CNPlus sig.Z PA NA) × List (sig.Z × CPMinus sig.Z PA NA))
    (ψ : List (sig.Z × INPlus sig.Z (CslToIslPA PA NA) (CslToIslNA NA))) : Type (max u v w) :=
  PermT (encLPList sig p.1 ++ encRPList sig p.2) ψ

private def permTOfEq {α : Type u} {a b : List α} (h : a = b) : PermT a b :=
  h ▸ PermT.refl a

private def permT_append_swap {α : Type u} (a b c d : List α) :
    PermT ((a ++ b) ++ (c ++ d)) ((a ++ c) ++ (b ++ d)) :=
  PermT.trans (permTOfEq (List.append_assoc a b (c ++ d)))
    (PermT.trans
      (PermT.appendLeft a
        (PermT.trans (permTOfEq (List.append_assoc b c d).symm)
          (PermT.trans ((PermT.appendComm b c).appendRight d)
            (permTOfEq (List.append_assoc c b d)))))
      (permTOfEq (List.append_assoc a c (b ++ d)).symm))

private def forall₂T_prodInc_rel
    {xs : List (List (sig.Z × CNPlus sig.Z PA NA) × List (sig.Z × CPMinus sig.Z PA NA))}
    {ys : List (List (sig.Z × CNPlus sig.Z PA NA) × List (sig.Z × CPMinus sig.Z PA NA))}
    {xs' ys' : List (List (sig.Z × INPlus sig.Z (CslToIslPA PA NA) (CslToIslNA NA)))}
    (hx : Forall₂T (C2IIncRel sig) xs xs') (hy : Forall₂T (C2IIncRel sig) ys ys') :
    Forall₂T (C2IIncRel sig) (prodInc xs ys) (prodIncL xs' ys') :=
  match hx with
  | .nil => .nil
  | .cons p₁ hx' =>
      Forall₂T.append (auxMap p₁ hy) (forall₂T_prodInc_rel hx' hy)
where
  auxMap {x : List (sig.Z × CNPlus sig.Z PA NA) × List (sig.Z × CPMinus sig.Z PA NA)}
      {x' : List (sig.Z × INPlus sig.Z (CslToIslPA PA NA) (CslToIslNA NA))}
      (px : C2IIncRel sig x x') :
      ∀ {ys ys'}, Forall₂T (C2IIncRel sig) ys ys' →
        Forall₂T (C2IIncRel sig)
          (ys.map fun y ↦ (x.1 ++ y.1, x.2 ++ y.2))
          (ys'.map fun y' ↦ x' ++ y')
    | [], [], .nil => .nil
    | y :: _, y' :: _, .cons py hy' =>
        let pStep : C2IIncRel sig (x.1 ++ y.1, x.2 ++ y.2) (x' ++ y') :=
          PermT.trans
            (permTOfEq (by simp only [List.map_append]))
            (PermT.trans (permT_append_swap (encLPList sig x.1) (encLPList sig y.1)
                (encRPList sig x.2) (encRPList sig y.2))
              (PermT.append px py))
        .cons pStep (auxMap px hy')

mutual
  /-- Left-active decomposition correspondence between classical `cDecompPos` and intuitionistic
  `iDecompPos ∘ encLAPos`. -/
  public def cDecompPosEncLAPosRel :
      (P : CPos sig.Z PA NA) →
      Forall₂T (C2IIncRel sig) (cDecompPos sig P) (iDecompPos sig (encLAPos sig P))
    | .atom _ => .cons (PermT.refl _) .nil
    | .tens P Q =>
        forall₂T_prodInc_rel (cDecompPosEncLAPosRel P) (cDecompPosEncLAPosRel Q)
    | .one => .cons .nil .nil
    | .plus P Q =>
        Forall₂T.append (cDecompPosEncLAPosRel P) (cDecompPosEncLAPosRel Q)
    | .zero => .nil
    | .bang _ _ => .cons (PermT.refl _) .nil

  /-- Right-active decomposition correspondence between classical `cDecompNeg` and intuitionistic
  `iDecompPos ∘ encRANeg`. -/
  public def cDecompNegEncRANegRel :
      (N : CNeg sig.Z PA NA) →
      Forall₂T (C2IIncRel sig) (cDecompNeg sig N) (iDecompPos sig (encRANeg sig N))
    | .atom _ => .cons (PermT.refl _) .nil
    | .with_ N M =>
        Forall₂T.append (cDecompNegEncRANegRel N) (cDecompNegEncRANegRel M)
    | .top => .nil
    | .par N M =>
        forall₂T_prodInc_rel (cDecompNegEncRANegRel N) (cDecompNegEncRANegRel M)
    | .bot => .cons .nil .nil
    | .imp P N =>
        forall₂T_prodInc_rel (cDecompPosEncLAPosRel P) (cDecompNegEncRANegRel N)
    | .qmark _ _ => .cons (PermT.refl _) .nil
end

/-- Left-active decomposition correspondence for arbitrary `CPMinus` (including `natom n`). -/
public def cDecompLEncLARel :
    (A : CPMinus sig.Z PA NA) →
    Forall₂T (C2IIncRel sig) (cDecompL sig A) (iDecompPos sig (encLA sig A))
  | .pos P => cDecompPosEncLAPosRel P
  | .natom _ => .cons (PermT.refl _) .nil

/-- Right-active decomposition correspondence for arbitrary `CNPlus` (including `patom p`). -/
public def cDecompREncRARel :
    (A : CNPlus sig.Z PA NA) →
    Forall₂T (C2IIncRel sig) (cDecompR sig A) (iDecompPos sig (encRA sig A))
  | .neg N => cDecompNegEncRANegRel N
  | .patom _ => .cons (PermT.refl _) .nil

/-- Lift an increment-level `Forall₂T (C2IIncRel sig)` to neutral-sequent `INeutralPermT`. -/
public def forall₂TC2iPremises
    {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)} :
    ∀ {ps : List (List (sig.Z × CNPlus sig.Z PA NA) × List (sig.Z × CPMinus sig.Z PA NA))}
      {ψs : List (List (sig.Z × INPlus sig.Z (CslToIslPA PA NA) (CslToIslNA NA)))},
      Forall₂T (C2IIncRel sig) ps ψs →
      Forall₂T INeutralPermT
        ((ps.map fun p ↦ (⟨Γ ++ p.1, Δ ++ p.2⟩ : CNeutral sig PA NA)).map (encCslToIslNeutral sig))
        (ψs.map fun ψ ↦
          (⟨(encLPList sig Γ ++ encRPList sig Δ) ++ ψ, (sig.lin, .natom none)⟩ :
            INeutral sig (CslToIslPA PA NA) (CslToIslNA NA)))
  | [], [], .nil => .nil
  | p :: _, ψ :: _, .cons hrel hrest =>
      let pL : PermT (encLPList sig (Γ ++ p.1) ++ encRPList sig (Δ ++ p.2))
          ((encLPList sig Γ ++ encRPList sig Δ) ++ ψ) :=
        PermT.trans
          (permTOfEq (by simp only [List.map_append]))
          (PermT.trans
            (permT_append_swap (encLPList sig Γ) (encLPList sig p.1)
              (encRPList sig Δ) (encRPList sig p.2))
            (PermT.appendLeft (encLPList sig Γ ++ encRPList sig Δ) hrel))
      .cons (pL, ⟨rfl⟩) (forall₂TC2iPremises hrest)

public theorem iActivePremisesR_c2iNeg
    (Γ : List (sig.Z × INPlus sig.Z (CslToIslPA PA NA) (CslToIslNA NA)))
    (P : IPos sig.Z (CslToIslPA PA NA) (CslToIslNA NA)) :
    iActivePremisesR sig Γ [] (.neg (c2iNeg P)) =
      (iDecompPos sig P).map fun ψ ↦ ⟨Γ ++ ψ, (sig.lin, .natom none)⟩ := by
  rw [iActivePremisesR_nil, iDecompR_neg, c2iNeg, iDecompNeg_imp, iDecompNeg_atom]
  simp only [List.map_cons, List.map_nil, List.append_nil, List.map_flatMap]
  induction iDecompPos sig P with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ih]

end ActiveDecomp

/-! ### Focused-phase bijections (`CFocusR ≃ IFocusR`, `CFocusL ≃ IFocusR`) -/

section FocusBijections

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

/-- Transport a `CtxSplit` on `encLPList Γ ++ encRPList Δ` into a pair of `CtxSplit`s on `Γ` and
`Δ` (without requiring injectivity of `encLP`/`encRP`). -/
@[expose] public def c2iSplitEquiv
    (Γ : List (sig.Z × CNPlus sig.Z PA NA)) (Δ : List (sig.Z × CPMinus sig.Z PA NA)) :
    (Σ (Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA))
       (Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)),
       CtxSplit sig.unr Γ Γ₁ Γ₂ × CtxSplit sig.unr Δ Δ₁ Δ₂) ≃
    (Σ (ψ₁ ψ₂ : List (sig.Z × INPlus sig.Z (CslToIslPA PA NA) (CslToIslNA NA))),
       CtxSplit sig.unr (encLPList sig Γ ++ encRPList sig Δ) ψ₁ ψ₂) :=
  let eL := CtxSplit.mapEquiv (U := sig.unr) (U' := sig.unr) id (encLP sig) (fun _ ↦ Iff.rfl) Γ
  let eR := CtxSplit.mapEquiv (U := sig.unr) (U' := sig.unr) id (encRP sig) (fun _ ↦ Iff.rfl) Δ
  let eA := CtxSplit.appendEquiv (U := sig.unr) (encLPList sig Γ) (encRPList sig Δ)
  { toFun := fun ⟨Γ₁, Γ₂, Δ₁, Δ₂, spL, spR⟩ ↦
      eA.symm (⟨encLPList sig Γ₁, encLPList sig Γ₂, spL.map id (encLP sig) (fun _ ↦ Iff.rfl)⟩,
        ⟨encRPList sig Δ₁, encRPList sig Δ₂, spR.map id (encRP sig) (fun _ ↦ Iff.rfl)⟩)
    invFun := fun s ↦
      let p := eA s
      let l := eL p.1
      let r := eR p.2
      ⟨l.1, l.2.1, r.1, r.2.1, l.2.2, r.2.2⟩
    left_inv := fun ⟨Γ₁, Γ₂, Δ₁, Δ₂, spL, spR⟩ ↦ by
      dsimp only
      rw [eA.apply_symm_apply]
      have hL : eL ⟨encLPList sig Γ₁, encLPList sig Γ₂,
          spL.map id (encLP sig) (fun _ ↦ Iff.rfl)⟩ = ⟨Γ₁, Γ₂, spL⟩ :=
        eL.apply_symm_apply ⟨Γ₁, Γ₂, spL⟩
      have hR : eR ⟨encRPList sig Δ₁, encRPList sig Δ₂,
          spR.map id (encRP sig) (fun _ ↦ Iff.rfl)⟩ = ⟨Δ₁, Δ₂, spR⟩ :=
        eR.apply_symm_apply ⟨Δ₁, Δ₂, spR⟩
      rw [hL, hR]
    right_inv := fun s ↦ by
      dsimp only
      have hL : (⟨encLPList sig (eL (eA s).1).1, encLPList sig (eL (eA s).1).2.1,
          (eL (eA s).1).2.2.map id (encLP sig) (fun _ ↦ Iff.rfl)⟩ :
          Σ a b, CtxSplit sig.unr (encLPList sig Γ) a b) = (eA s).1 :=
        eL.symm_apply_apply (eA s).1
      have hR : (⟨encRPList sig (eR (eA s).2).1, encRPList sig (eR (eA s).2).2.1,
          (eR (eA s).2).2.2.map id (encRP sig) (fun _ ↦ Iff.rfl)⟩ :
          Σ a b, CtxSplit sig.unr (encRPList sig Δ) a b) = (eA s).2 :=
        eR.symm_apply_apply (eA s).2
      rw [hL, hR]
      exact eA.symm_apply_apply s }

public theorem c2iSplitEquiv_symm_apply
    {Γ Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    (spL : CtxSplit sig.unr Γ Γ₁ Γ₂) (spR : CtxSplit sig.unr Δ Δ₁ Δ₂) :
    (c2iSplitEquiv Γ Δ).symm
      ⟨encLPList sig Γ₁ ++ encRPList sig Δ₁, encLPList sig Γ₂ ++ encRPList sig Δ₂,
        (spL.map id (encLP sig) (fun _ ↦ Iff.rfl)).append
          (spR.map id (encRP sig) (fun _ ↦ Iff.rfl))⟩ =
      ⟨Γ₁, Γ₂, Δ₁, Δ₂, spL, spR⟩ :=
  (c2iSplitEquiv Γ Δ).left_inv ⟨Γ₁, Γ₂, Δ₁, Δ₂, spL, spR⟩

public theorem c2iSplitEquiv_symm_spec
    {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
    {ψ₁ ψ₂ : List (sig.Z × INPlus sig.Z (CslToIslPA PA NA) (CslToIslNA NA))}
    (sp : CtxSplit sig.unr (encLPList sig Γ ++ encRPList sig Δ) ψ₁ ψ₂) :
    let res := (c2iSplitEquiv Γ Δ).symm ⟨ψ₁, ψ₂, sp⟩
    encLPList sig res.1 ++ encRPList sig res.2.2.1 = ψ₁ ∧
    encLPList sig res.2.1 ++ encRPList sig res.2.2.2.1 = ψ₂ := by
  have hA := CtxSplit.appendEquiv_spec (U := sig.unr) (encLPList sig Γ) (encRPList sig Δ)
    ⟨ψ₁, ψ₂, sp⟩
  have hL := CtxSplit.mapEquiv_spec (U := sig.unr) (U' := sig.unr) id (encLP sig)
    (fun _ ↦ Iff.rfl) Γ (CtxSplit.appendEquiv (encLPList sig Γ) (encRPList sig Δ) ⟨ψ₁, ψ₂, sp⟩).1
  have hR := CtxSplit.mapEquiv_spec (U := sig.unr) (U' := sig.unr) id (encRP sig)
    (fun _ ↦ Iff.rfl) Δ (CtxSplit.appendEquiv (encLPList sig Γ) (encRPList sig Δ) ⟨ψ₁, ψ₂, sp⟩).2
  dsimp only [c2iSplitEquiv, Equiv.symm, Equiv.coe_fn_mk, encLPList, encRPList] at hA hL hR ⊢
  exact ⟨by rw [hL.1, hR.1, ← hA.1], by rw [hL.2, hR.2, ← hA.2]⟩

public theorem bangSideCond_iff {Γ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ : List (sig.Z × CPMinus sig.Z PA NA)} {z : sig.Z} :
    (∀ x ∈ encLPList sig Γ ++ encRPList sig Δ, sig.preorder.le z x.1) ↔
      (∀ x ∈ Γ, sig.preorder.le z x.1) ∧ (∀ y ∈ Δ, sig.preorder.le z y.1) := by
  constructor
  · intro h
    refine ⟨fun x hx ↦ h (Prod.map id (encLP sig) x)
        (List.mem_append_left _ (List.mem_map_of_mem hx)),
      fun y hy ↦ h (Prod.map id (encRP sig) y)
        (List.mem_append_right _ (List.mem_map_of_mem hy))⟩
  · rintro ⟨hΓ, hΔ⟩ x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩; exact hΓ a ha
    · rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩; exact hΔ b hb

mutual
  /-- Forward map from classical right-focus derivations to intuitionistic right-focus
  derivations (`main.tex:1075-1077`). -/
  @[expose] public def cFocusRToI :
      {Γ : List (sig.Z × CNPlus sig.Z PA NA)} → {P : CPos sig.Z PA NA} →
      {Δ : List (sig.Z × CPMinus sig.Z PA NA)} →
      CFocusR sig Γ P Δ → IFocusR sig (encLPList sig Γ ++ encRPList sig Δ) (encRF sig P)
    | _, _, Δ, .pr sel hΓ hΔ =>
        .pr (selectAppendLeft (encRPList sig Δ) (sel.map (Prod.map id (encLP sig))))
          (AllUnr.append_iff.mpr ⟨allUnr_encLPList.mpr hΓ, allUnr_encRPList.mpr hΔ⟩)
    | _, _, _, .tensR spL spR d₁ d₂ =>
        .tensR ((spL.map id (encLP sig) (fun _ ↦ Iff.rfl)).append
          (spR.map id (encRP sig) (fun _ ↦ Iff.rfl))) (cFocusRToI d₁) (cFocusRToI d₂)
    | _, _, _, .oneR hΓ hΔ =>
        .oneR (AllUnr.append_iff.mpr ⟨allUnr_encLPList.mpr hΓ, allUnr_encRPList.mpr hΔ⟩)
    | _, _, _, .plusR₁ d => .plusR₁ (cFocusRToI d)
    | _, _, _, .plusR₂ d => .plusR₂ (cFocusRToI d)
    | _, _, _, .bangR hΓ hΔ => .bangR (bangSideCond_iff.mpr ⟨hΓ, hΔ⟩)

  /-- Forward map from classical left-focus derivations to intuitionistic right-focus derivations
  (`main.tex:1079-1081`). -/
  @[expose] public def cFocusLToI :
      {Γ : List (sig.Z × CNPlus sig.Z PA NA)} → {N : CNeg sig.Z PA NA} →
      {Δ : List (sig.Z × CPMinus sig.Z PA NA)} →
      CFocusL sig Γ N Δ → IFocusR sig (encLPList sig Γ ++ encRPList sig Δ) (encLF sig N)
    | Γ, _, _, .nl sel hΓ hΔ =>
        .pr (selectAppendRight (encLPList sig Γ) (sel.map (Prod.map id (encRP sig))))
          (AllUnr.append_iff.mpr ⟨allUnr_encLPList.mpr hΓ, allUnr_encRPList.mpr hΔ⟩)
    | _, _, _, .withL₁ d => .plusR₁ (cFocusLToI d)
    | _, _, _, .withL₂ d => .plusR₂ (cFocusLToI d)
    | _, _, _, .parL spL spR d₁ d₂ =>
        .tensR ((spL.map id (encLP sig) (fun _ ↦ Iff.rfl)).append
          (spR.map id (encRP sig) (fun _ ↦ Iff.rfl))) (cFocusLToI d₁) (cFocusLToI d₂)
    | _, _, _, .botL hΓ hΔ =>
        .oneR (AllUnr.append_iff.mpr ⟨allUnr_encLPList.mpr hΓ, allUnr_encRPList.mpr hΔ⟩)
    | _, _, _, .impL spL spR d₁ d₂ =>
        .tensR ((spL.map id (encLP sig) (fun _ ↦ Iff.rfl)).append
          (spR.map id (encRP sig) (fun _ ↦ Iff.rfl))) (cFocusRToI d₁) (cFocusLToI d₂)
    | _, _, _, .qmarkL hΓ hΔ => .bangR (bangSideCond_iff.mpr ⟨hΓ, hΔ⟩)
end

mutual
  /-- Backward map from intuitionistic right-focus derivations on `encRF P` to classical
  right-focus derivations. -/
  @[expose] public def iFocusRToC :
      {Γ : List (sig.Z × CNPlus sig.Z PA NA)} → (P : CPos sig.Z PA NA) →
      {Δ : List (sig.Z × CPMinus sig.Z PA NA)} →
      IFocusR sig (encLPList sig Γ ++ encRPList sig Δ) (encRF sig P) → CFocusR sig Γ P Δ
    | Γ, .atom p, Δ, .pr (z := z) sel hAll =>
        match hApp : Select.appendEquiv (z, INPlus.patom (.inl p))
            (encLPList sig Γ) (encRPList sig Δ) ⟨_, sel⟩ with
        | .inl ⟨rL, sL⟩ =>
            let res := selInlFromEncLP sL
            have hEq : _ = encLPList sig res.1 ++ encRPList sig Δ := by
              have h1 := Select.appendEquiv_left_rest (encLPList sig Γ) (encRPList sig Δ)
                ⟨_, sel⟩ ⟨rL, sL⟩ hApp
              dsimp only at h1
              exact h1.trans (congrArg (· ++ encRPList sig Δ) res.2.2.down)
            have hU : AllUnr sig.unr (encLPList sig res.1 ++ encRPList sig Δ) := hEq ▸ hAll
            .pr res.2.1 (allUnr_encLPList.mp (AllUnr.append_iff.mp hU).1)
              (allUnr_encRPList.mp (AllUnr.append_iff.mp hU).2)
        | .inr ⟨_, sR⟩ => False.elim (no_inl_in_encRPList sR)
    | Γ, .tens P Q, Δ, .tensR sp d₁ d₂ =>
        let res := (c2iSplitEquiv Γ Δ).symm ⟨_, _, sp⟩
        let hSpec := c2iSplitEquiv_symm_spec sp
        .tensR res.2.2.2.2.1 res.2.2.2.2.2
          (iFocusRToC P (hSpec.1.symm ▸ d₁))
          (iFocusRToC Q (hSpec.2.symm ▸ d₂))
    | _, .one, _, .oneR hAll =>
        .oneR (allUnr_encLPList.mp (AllUnr.append_iff.mp hAll).1)
          (allUnr_encRPList.mp (AllUnr.append_iff.mp hAll).2)
    | _, .plus P _, _, .plusR₁ d => .plusR₁ (iFocusRToC P d)
    | _, .plus _ Q, _, .plusR₂ d => .plusR₂ (iFocusRToC Q d)
    | _, .bang _ _, _, .bangR hAll =>
        .bangR (bangSideCond_iff.mp hAll).1 (bangSideCond_iff.mp hAll).2

  /-- Backward map from intuitionistic right-focus derivations on `encLF N` to classical
  left-focus derivations. -/
  @[expose] public def iFocusLToC :
      {Γ : List (sig.Z × CNPlus sig.Z PA NA)} → (N : CNeg sig.Z PA NA) →
      {Δ : List (sig.Z × CPMinus sig.Z PA NA)} →
      IFocusR sig (encLPList sig Γ ++ encRPList sig Δ) (encLF sig N) → CFocusL sig Γ N Δ
    | Γ, .atom n, Δ, .pr (z := z) sel hAll =>
        match hApp : Select.appendEquiv (z, INPlus.patom (.inr n))
            (encLPList sig Γ) (encRPList sig Δ) ⟨_, sel⟩ with
        | .inl ⟨_, sL⟩ => False.elim (no_inr_in_encLPList sL)
        | .inr ⟨rR, sR⟩ =>
            let res := selInrFromEncRP sR
            have hEq : _ = encLPList sig Γ ++ encRPList sig res.1 := by
              have h1 := Select.appendEquiv_right_rest (encLPList sig Γ) (encRPList sig Δ)
                ⟨_, sel⟩ ⟨rR, sR⟩ hApp
              dsimp only at h1
              exact h1.trans (congrArg (encLPList sig Γ ++ ·) res.2.2.down)
            have hU : AllUnr sig.unr (encLPList sig Γ ++ encRPList sig res.1) := hEq ▸ hAll
            .nl res.2.1 (allUnr_encLPList.mp (AllUnr.append_iff.mp hU).1)
              (allUnr_encRPList.mp (AllUnr.append_iff.mp hU).2)
    | _, .with_ N _, _, .plusR₁ d => .withL₁ (iFocusLToC N d)
    | _, .with_ _ M, _, .plusR₂ d => .withL₂ (iFocusLToC M d)
    | Γ, .par N M, Δ, .tensR sp d₁ d₂ =>
        let res := (c2iSplitEquiv Γ Δ).symm ⟨_, _, sp⟩
        let hSpec := c2iSplitEquiv_symm_spec sp
        .parL res.2.2.2.2.1 res.2.2.2.2.2
          (iFocusLToC N (hSpec.1.symm ▸ d₁))
          (iFocusLToC M (hSpec.2.symm ▸ d₂))
    | _, .bot, _, .oneR hAll =>
        .botL (allUnr_encLPList.mp (AllUnr.append_iff.mp hAll).1)
          (allUnr_encRPList.mp (AllUnr.append_iff.mp hAll).2)
    | Γ, .imp P M, Δ, .tensR sp d₁ d₂ =>
        let res := (c2iSplitEquiv Γ Δ).symm ⟨_, _, sp⟩
        let hSpec := c2iSplitEquiv_symm_spec sp
        .impL res.2.2.2.2.1 res.2.2.2.2.2
          (iFocusRToC P (hSpec.1.symm ▸ d₁))
          (iFocusLToC M (hSpec.2.symm ▸ d₂))
    | _, .qmark _ _, _, .bangR hAll =>
        .qmarkL (bangSideCond_iff.mp hAll).1 (bangSideCond_iff.mp hAll).2
end

private theorem c2i_tensR_left_inv_aux {Γ Δ : List _} {P Q : CPos sig.Z PA NA}
    {Γ₁ Γ₂ Γ₁' Γ₂' : List _} {Δ₁ Δ₂ Δ₁' Δ₂' : List _}
    {spL : CtxSplit sig.unr Γ Γ₁ Γ₂} {spL' : CtxSplit sig.unr Γ Γ₁' Γ₂'}
    {spR : CtxSplit sig.unr Δ Δ₁ Δ₂} {spR' : CtxSplit sig.unr Δ Δ₁' Δ₂'}
    (h : (⟨Γ₁', Γ₂', Δ₁', Δ₂', spL', spR'⟩ :
      Σ a b c d, CtxSplit sig.unr Γ a b × CtxSplit sig.unr Δ c d) =
      ⟨Γ₁, Γ₂, Δ₁, Δ₂, spL, spR⟩)
    (h1 : encLPList sig Γ₁' ++ encRPList sig Δ₁' = encLPList sig Γ₁ ++ encRPList sig Δ₁)
    (h2 : encLPList sig Γ₂' ++ encRPList sig Δ₂' = encLPList sig Γ₂ ++ encRPList sig Δ₂)
    {d₁ : CFocusR sig Γ₁ P Δ₁} {d₂ : CFocusR sig Γ₂ Q Δ₂}
    (ih₁ : iFocusRToC P (cFocusRToI d₁) = d₁) (ih₂ : iFocusRToC Q (cFocusRToI d₂) = d₂) :
    CFocusR.tensR spL' spR'
      (iFocusRToC P (h1.symm ▸ cFocusRToI d₁)) (iFocusRToC Q (h2.symm ▸ cFocusRToI d₂)) =
      CFocusR.tensR spL spR d₁ d₂ := by
  cases h; simp only [ih₁, ih₂]

private theorem c2i_parL_left_inv_aux {Γ Δ : List _} {N M : CNeg sig.Z PA NA}
    {Γ₁ Γ₂ Γ₁' Γ₂' : List _} {Δ₁ Δ₂ Δ₁' Δ₂' : List _}
    {spL : CtxSplit sig.unr Γ Γ₁ Γ₂} {spL' : CtxSplit sig.unr Γ Γ₁' Γ₂'}
    {spR : CtxSplit sig.unr Δ Δ₁ Δ₂} {spR' : CtxSplit sig.unr Δ Δ₁' Δ₂'}
    (h : (⟨Γ₁', Γ₂', Δ₁', Δ₂', spL', spR'⟩ :
      Σ a b c d, CtxSplit sig.unr Γ a b × CtxSplit sig.unr Δ c d) =
      ⟨Γ₁, Γ₂, Δ₁, Δ₂, spL, spR⟩)
    (h1 : encLPList sig Γ₁' ++ encRPList sig Δ₁' = encLPList sig Γ₁ ++ encRPList sig Δ₁)
    (h2 : encLPList sig Γ₂' ++ encRPList sig Δ₂' = encLPList sig Γ₂ ++ encRPList sig Δ₂)
    {d₁ : CFocusL sig Γ₁ N Δ₁} {d₂ : CFocusL sig Γ₂ M Δ₂}
    (ih₁ : iFocusLToC N (cFocusLToI d₁) = d₁) (ih₂ : iFocusLToC M (cFocusLToI d₂) = d₂) :
    CFocusL.parL spL' spR'
      (iFocusLToC N (h1.symm ▸ cFocusLToI d₁)) (iFocusLToC M (h2.symm ▸ cFocusLToI d₂)) =
      CFocusL.parL spL spR d₁ d₂ := by
  cases h; simp only [ih₁, ih₂]

private theorem c2i_impL_left_inv_aux {Γ Δ : List _} {P : CPos sig.Z PA NA} {M : CNeg sig.Z PA NA}
    {Γ₁ Γ₂ Γ₁' Γ₂' : List _} {Δ₁ Δ₂ Δ₁' Δ₂' : List _}
    {spL : CtxSplit sig.unr Γ Γ₁ Γ₂} {spL' : CtxSplit sig.unr Γ Γ₁' Γ₂'}
    {spR : CtxSplit sig.unr Δ Δ₁ Δ₂} {spR' : CtxSplit sig.unr Δ Δ₁' Δ₂'}
    (h : (⟨Γ₁', Γ₂', Δ₁', Δ₂', spL', spR'⟩ :
      Σ a b c d, CtxSplit sig.unr Γ a b × CtxSplit sig.unr Δ c d) =
      ⟨Γ₁, Γ₂, Δ₁, Δ₂, spL, spR⟩)
    (h1 : encLPList sig Γ₁' ++ encRPList sig Δ₁' = encLPList sig Γ₁ ++ encRPList sig Δ₁)
    (h2 : encLPList sig Γ₂' ++ encRPList sig Δ₂' = encLPList sig Γ₂ ++ encRPList sig Δ₂)
    {d₁ : CFocusR sig Γ₁ P Δ₁} {d₂ : CFocusL sig Γ₂ M Δ₂}
    (ih₁ : iFocusRToC P (cFocusRToI d₁) = d₁) (ih₂ : iFocusLToC M (cFocusLToI d₂) = d₂) :
    CFocusL.impL spL' spR'
      (iFocusRToC P (h1.symm ▸ cFocusRToI d₁)) (iFocusLToC M (h2.symm ▸ cFocusLToI d₂)) =
      CFocusL.impL spL spR d₁ d₂ := by
  cases h; simp only [ih₁, ih₂]

private theorem c2i_tensR_right_inv_aux {Γ Δ : List _}
    {P₁ P₂ : IPos sig.Z (CslToIslPA PA NA) (CslToIslNA NA)}
    {ψ₁ ψ₂ ψ₁' ψ₂' : List _}
    {sp : CtxSplit sig.unr (encLPList sig Γ ++ encRPList sig Δ) ψ₁ ψ₂}
    {sp' : CtxSplit sig.unr (encLPList sig Γ ++ encRPList sig Δ) ψ₁' ψ₂'}
    (h : (⟨ψ₁', ψ₂', sp'⟩ :
      Σ a b, CtxSplit sig.unr (encLPList sig Γ ++ encRPList sig Δ) a b) = ⟨ψ₁, ψ₂, sp⟩)
    (h1 : ψ₁' = ψ₁) (h2 : ψ₂' = ψ₂)
    {d₁ : IFocusR sig ψ₁ P₁} {d₂ : IFocusR sig ψ₂ P₂}
    {e₁ : IFocusR sig ψ₁' P₁} {e₂ : IFocusR sig ψ₂' P₂}
    (he₁ : e₁ = h1.symm ▸ d₁) (he₂ : e₂ = h2.symm ▸ d₂) :
    IFocusR.tensR sp' e₁ e₂ = IFocusR.tensR sp d₁ d₂ := by
  cases h; subst he₁; subst he₂; rfl

private theorem c2i_pr_right_inv_aux {Γ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ : List (sig.Z × CPMinus sig.Z PA NA)} {z : sig.Z} {a : CslToIslPA PA NA}
    {r₁ r₂ : List (sig.Z × INPlus sig.Z (CslToIslPA PA NA) (CslToIslNA NA))}
    {s₁ : Select (z, INPlus.patom a) (encLPList sig Γ ++ encRPList sig Δ) r₁}
    {s₂ : Select (z, INPlus.patom a) (encLPList sig Γ ++ encRPList sig Δ) r₂}
    {h₁ : AllUnr sig.unr r₁} {h₂ : AllUnr sig.unr r₂}
    (h : (⟨r₁, s₁⟩ : Σ r, Select (z, INPlus.patom a) (encLPList sig Γ ++ encRPList sig Δ) r) =
      ⟨r₂, s₂⟩) :
    IFocusR.pr s₁ h₁ = IFocusR.pr s₂ h₂ := by
  cases h; rfl

private theorem c2i_pr_left_inv_aux {z : sig.Z} {p : PA}
    {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
    {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)}
    {sel₁ : Select (z, CNPlus.patom p) Γ Γ₁} {sel₂ : Select (z, CNPlus.patom p) Γ Γ₂}
    {hΓ₁ : AllUnr sig.unr Γ₁} {hΓ₂ : AllUnr sig.unr Γ₂}
    {hΔ₁ hΔ₂ : AllUnr sig.unr Δ}
    (h : (⟨Γ₁, sel₁⟩ : Σ Γ', Select (z, CNPlus.patom p) Γ Γ') = ⟨Γ₂, sel₂⟩) :
    CFocusR.pr sel₁ hΓ₁ hΔ₁ = CFocusR.pr sel₂ hΓ₂ hΔ₂ := by
  cases h; rfl

private theorem c2i_nl_left_inv_aux {z : sig.Z} {n : NA}
    {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
    {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    {sel₁ : Select (z, CPMinus.natom n) Δ Δ₁} {sel₂ : Select (z, CPMinus.natom n) Δ Δ₂}
    {hΓ₁ hΓ₂ : AllUnr sig.unr Γ}
    {hΔ₁ : AllUnr sig.unr Δ₁} {hΔ₂ : AllUnr sig.unr Δ₂}
    (h : (⟨Δ₁, sel₁⟩ : Σ Δ', Select (z, CPMinus.natom n) Δ Δ') = ⟨Δ₂, sel₂⟩) :
    CFocusL.nl sel₁ hΓ₁ hΔ₁ = CFocusL.nl sel₂ hΓ₂ hΔ₂ := by
  cases h; rfl

mutual
  /-- Left inverse for `cFocusRToI` / `iFocusRToC`. -/
  public theorem iFocusRToC_cFocusRToI :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {P : CPos sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (d : CFocusR sig Γ P Δ),
        iFocusRToC P (cFocusRToI d) = d
    | Γ, .atom p, Δ, .pr (z := z) sel hΓ hΔ => by
        rw [cFocusRToI, iFocusRToC]
        let sel' : Select (z, INPlus.patom (.inl p)) (encLPList sig Γ) _ :=
          sel.map (Prod.map id (encLP sig))
        have hApp : Select.appendEquiv (z, INPlus.patom (.inl p))
            (encLPList sig Γ) (encRPList sig Δ)
            ⟨_, selectAppendLeft (encRPList sig Δ) sel'⟩ = .inl ⟨_, sel'⟩ := by
          rw [← selectAppendBwd_inl]
          exact Select.appendFwd_appendBwd (encLPList sig Γ) (encRPList sig Δ) _
        split
        · rename_i rL sL hEq
          have hEq' : Select.appendEquiv (z, INPlus.patom (.inl p))
              (encLPList sig Γ) (encRPList sig Δ)
              ⟨_, selectAppendLeft (encRPList sig Δ) sel'⟩ = .inl ⟨rL, sL⟩ := hEq
          rw [hApp] at hEq'
          cases hEq'
          exact c2i_pr_left_inv_aux
            (congrArg (fun x ↦ (⟨x.1, x.2.1⟩ : Σ Γ', Select _ Γ Γ')) (selInlFromEncLP_map sel))
        · rename_i rR sR hEq
          have hEq' : Select.appendEquiv (z, INPlus.patom (.inl p))
              (encLPList sig Γ) (encRPList sig Δ)
              ⟨_, selectAppendLeft (encRPList sig Δ) sel'⟩ = .inr ⟨rR, sR⟩ := hEq
          rw [hApp] at hEq'
          cases hEq'
    | Γ, .tens P Q, Δ, .tensR spL spR d₁ d₂ => by
        rw [cFocusRToI, iFocusRToC]
        exact c2i_tensR_left_inv_aux (c2iSplitEquiv_symm_apply spL spR)
          (c2iSplitEquiv_symm_spec _).1 (c2iSplitEquiv_symm_spec _).2
          (iFocusRToC_cFocusRToI d₁) (iFocusRToC_cFocusRToI d₂)
    | _, .one, _, .oneR _ _ => rfl
    | _, .plus _ _, _, .plusR₁ d => congrArg CFocusR.plusR₁ (iFocusRToC_cFocusRToI d)
    | _, .plus _ _, _, .plusR₂ d => congrArg CFocusR.plusR₂ (iFocusRToC_cFocusRToI d)
    | _, .bang _ _, _, .bangR _ _ => rfl

  /-- Left inverse for `cFocusLToI` / `iFocusLToC`. -/
  public theorem iFocusLToC_cFocusLToI :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {N : CNeg sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (d : CFocusL sig Γ N Δ),
        iFocusLToC N (cFocusLToI d) = d
    | Γ, .atom n, Δ, .nl (z := z) sel hΓ hΔ => by
        rw [cFocusLToI, iFocusLToC]
        let sel' : Select (z, INPlus.patom (.inr n)) (encRPList sig Δ) _ :=
          sel.map (Prod.map id (encRP sig))
        have hApp : Select.appendEquiv (z, INPlus.patom (.inr n))
            (encLPList sig Γ) (encRPList sig Δ)
            ⟨_, selectAppendRight (encLPList sig Γ) sel'⟩ = .inr ⟨_, sel'⟩ := by
          rw [← selectAppendBwd_inr]
          exact Select.appendFwd_appendBwd (encLPList sig Γ) (encRPList sig Δ) _
        split
        · rename_i rL sL hEq
          have hEq' : Select.appendEquiv (z, INPlus.patom (.inr n))
              (encLPList sig Γ) (encRPList sig Δ)
              ⟨_, selectAppendRight (encLPList sig Γ) sel'⟩ = .inl ⟨rL, sL⟩ := hEq
          rw [hApp] at hEq'
          cases hEq'
        · rename_i rR sR hEq
          have hEq' : Select.appendEquiv (z, INPlus.patom (.inr n))
              (encLPList sig Γ) (encRPList sig Δ)
              ⟨_, selectAppendRight (encLPList sig Γ) sel'⟩ = .inr ⟨rR, sR⟩ := hEq
          rw [hApp] at hEq'
          cases hEq'
          exact c2i_nl_left_inv_aux
            (congrArg (fun x ↦ (⟨x.1, x.2.1⟩ : Σ Δ', Select _ Δ Δ')) (selInrFromEncRP_map sel))
    | _, .with_ _ _, _, .withL₁ d => congrArg CFocusL.withL₁ (iFocusLToC_cFocusLToI d)
    | _, .with_ _ _, _, .withL₂ d => congrArg CFocusL.withL₂ (iFocusLToC_cFocusLToI d)
    | Γ, .par N M, Δ, .parL spL spR d₁ d₂ => by
        rw [cFocusLToI, iFocusLToC]
        exact c2i_parL_left_inv_aux (c2iSplitEquiv_symm_apply spL spR)
          (c2iSplitEquiv_symm_spec _).1 (c2iSplitEquiv_symm_spec _).2
          (iFocusLToC_cFocusLToI d₁) (iFocusLToC_cFocusLToI d₂)
    | _, .bot, _, .botL _ _ => rfl
    | Γ, .imp P M, Δ, .impL spL spR d₁ d₂ => by
        rw [cFocusLToI, iFocusLToC]
        exact c2i_impL_left_inv_aux (c2iSplitEquiv_symm_apply spL spR)
          (c2iSplitEquiv_symm_spec _).1 (c2iSplitEquiv_symm_spec _).2
          (iFocusRToC_cFocusRToI d₁) (iFocusLToC_cFocusLToI d₂)
    | _, .qmark _ _, _, .qmarkL _ _ => rfl
end

mutual
  /-- Right inverse for `cFocusRToI` / `iFocusRToC`. -/
  public theorem cFocusRToI_iFocusRToC :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} (P : CPos sig.Z PA NA)
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
        (d : IFocusR sig (encLPList sig Γ ++ encRPList sig Δ) (encRF sig P)),
        cFocusRToI (iFocusRToC P d) = d
    | Γ, .atom p, Δ, .pr (z := z) sel hAll => by
        rw [iFocusRToC]
        split
        · rename_i rL sL hApp
          dsimp only [cFocusRToI]
          apply c2i_pr_right_inv_aux
          have h1 := Select.appendBwd_appendFwd (encLPList sig Γ) (encRPList sig Δ) ⟨_, sel⟩
          change Select.appendBwd (encLPList sig Γ) (encRPList sig Δ)
            (Select.appendEquiv (z, INPlus.patom (.inl p))
              (encLPList sig Γ) (encRPList sig Δ) ⟨_, sel⟩) = ⟨_, sel⟩ at h1
          rw [hApp, selectAppendBwd_inl] at h1
          have h2 := selInlFromEncLP_roundtrip sL
          have h3 : (⟨encLPList sig (selInlFromEncLP sL).1 ++ encRPList sig Δ,
              selectAppendLeft (encRPList sig Δ)
                ((selInlFromEncLP sL).2.1.map (Prod.map id (encLP sig)))⟩ :
              Σ r, Select (z, INPlus.patom (.inl p)) (encLPList sig Γ ++ encRPList sig Δ) r) =
              ⟨rL ++ encRPList sig Δ, selectAppendLeft (encRPList sig Δ) sL⟩ := by
            rcases hq : selInlFromEncLP sL with ⟨Γ', s', ⟨hEq⟩⟩
            rw [hq] at h2
            dsimp only at h2 ⊢
            cases h2
            rfl
          exact h3.trans h1
        · rename_i _ sR _
          exact False.elim (no_inl_in_encRPList sR)
    | Γ, .tens P Q, Δ, .tensR sp d₁ d₂ => by
        rw [iFocusRToC, cFocusRToI]
        exact c2i_tensR_right_inv_aux
          ((c2iSplitEquiv Γ Δ).right_inv ⟨_, _, sp⟩)
          (c2iSplitEquiv_symm_spec sp).1 (c2iSplitEquiv_symm_spec sp).2
          (cFocusRToI_iFocusRToC P _) (cFocusRToI_iFocusRToC Q _)
    | _, .one, _, .oneR _ => rfl
    | _, .plus P _, _, .plusR₁ d => congrArg IFocusR.plusR₁ (cFocusRToI_iFocusRToC P d)
    | _, .plus _ Q, _, .plusR₂ d => congrArg IFocusR.plusR₂ (cFocusRToI_iFocusRToC Q d)
    | _, .bang _ _, _, .bangR _ => rfl

  /-- Right inverse for `cFocusLToI` / `iFocusLToC`. -/
  public theorem cFocusLToI_iFocusLToC :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} (N : CNeg sig.Z PA NA)
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
        (d : IFocusR sig (encLPList sig Γ ++ encRPList sig Δ) (encLF sig N)),
        cFocusLToI (iFocusLToC N d) = d
    | Γ, .atom n, Δ, .pr (z := z) sel hAll => by
        rw [iFocusLToC]
        split
        · rename_i _ sL _
          exact False.elim (no_inr_in_encLPList sL)
        · rename_i rR sR hApp
          dsimp only [cFocusLToI]
          apply c2i_pr_right_inv_aux
          have h1 := Select.appendBwd_appendFwd (encLPList sig Γ) (encRPList sig Δ) ⟨_, sel⟩
          change Select.appendBwd (encLPList sig Γ) (encRPList sig Δ)
            (Select.appendEquiv (z, INPlus.patom (.inr n))
              (encLPList sig Γ) (encRPList sig Δ) ⟨_, sel⟩) = ⟨_, sel⟩ at h1
          rw [hApp, selectAppendBwd_inr] at h1
          have h2 := selInrFromEncRP_roundtrip sR
          have h3 : (⟨encLPList sig Γ ++ encRPList sig (selInrFromEncRP sR).1,
              selectAppendRight (encLPList sig Γ)
                ((selInrFromEncRP sR).2.1.map (Prod.map id (encRP sig)))⟩ :
              Σ r, Select (z, INPlus.patom (.inr n)) (encLPList sig Γ ++ encRPList sig Δ) r) =
              ⟨encLPList sig Γ ++ rR, selectAppendRight (encLPList sig Γ) sR⟩ := by
            rcases hq : selInrFromEncRP sR with ⟨Δ', s', ⟨hEq⟩⟩
            rw [hq] at h2
            dsimp only at h2 ⊢
            cases h2
            rfl
          exact h3.trans h1
    | _, .with_ N _, _, .plusR₁ d => congrArg IFocusR.plusR₁ (cFocusLToI_iFocusLToC N d)
    | _, .with_ _ M, _, .plusR₂ d => congrArg IFocusR.plusR₂ (cFocusLToI_iFocusLToC M d)
    | Γ, .par N M, Δ, .tensR sp d₁ d₂ => by
        rw [iFocusLToC, cFocusLToI]
        exact c2i_tensR_right_inv_aux
          ((c2iSplitEquiv Γ Δ).right_inv ⟨_, _, sp⟩)
          (c2iSplitEquiv_symm_spec sp).1 (c2iSplitEquiv_symm_spec sp).2
          (cFocusLToI_iFocusLToC N _) (cFocusLToI_iFocusLToC M _)
    | _, .bot, _, .oneR _ => rfl
    | Γ, .imp P M, Δ, .tensR sp d₁ d₂ => by
        rw [iFocusLToC, cFocusLToI]
        exact c2i_tensR_right_inv_aux
          ((c2iSplitEquiv Γ Δ).right_inv ⟨_, _, sp⟩)
          (c2iSplitEquiv_symm_spec sp).1 (c2iSplitEquiv_symm_spec sp).2
          (cFocusRToI_iFocusRToC P _) (cFocusLToI_iFocusLToC M _)
    | _, .qmark _ _, _, .bangR _ => rfl
end

/-- Exact bijection on right-focused phases under the CSL-to-ISL encoding. -/
@[expose] public def cFocusREquivI
    {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {P : CPos sig.Z PA NA}
    {Δ : List (sig.Z × CPMinus sig.Z PA NA)} :
    CFocusR sig Γ P Δ ≃ IFocusR sig (encLPList sig Γ ++ encRPList sig Δ) (encRF sig P) where
  toFun := cFocusRToI
  invFun := iFocusRToC P
  left_inv := iFocusRToC_cFocusRToI
  right_inv := cFocusRToI_iFocusRToC P

/-- Exact bijection on left-focused phases under the CSL-to-ISL encoding. -/
@[expose] public def cFocusLEquivI
    {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {N : CNeg sig.Z PA NA}
    {Δ : List (sig.Z × CPMinus sig.Z PA NA)} :
    CFocusL sig Γ N Δ ≃ IFocusR sig (encLPList sig Γ ++ encRPList sig Δ) (encLF sig N) where
  toFun := cFocusLToI
  invFun := iFocusLToC N
  left_inv := iFocusLToC_cFocusLToI
  right_inv := cFocusLToI_iFocusLToC N

mutual
  /-- Premise-list correspondence for `cFocusRToI` up to `INeutralPermT`. -/
  public def cFocusRToIPremRel :
      {Γ : List (sig.Z × CNPlus sig.Z PA NA)} → {P : CPos sig.Z PA NA} →
      {Δ : List (sig.Z × CPMinus sig.Z PA NA)} →
      (d : CFocusR sig Γ P Δ) →
      Forall₂T INeutralPermT
        (d.premises.map (encCslToIslNeutral sig))
        (cFocusRToI d).premises
    | _, _, _, .pr _ _ _ => .nil
    | _, _, _, .tensR _ _ d₁ d₂ => by
        simp only [CFocusR.premises, cFocusRToI, IFocusR.premises, List.map_append]
        exact Forall₂T.append (cFocusRToIPremRel d₁) (cFocusRToIPremRel d₂)
    | _, _, _, .oneR _ _ => .nil
    | _, _, _, .plusR₁ d => cFocusRToIPremRel d
    | _, _, _, .plusR₂ d => cFocusRToIPremRel d
    | Γ, .bang _ A, Δ, .bangR _ _ => by
        dsimp only [CFocusR.premises, cFocusRToI, IFocusR.premises, encRF]
        rw [cActivePremises_singleR, iActivePremisesR_c2iNeg]
        exact forall₂TC2iPremises (cDecompREncRARel A)

  /-- Premise-list correspondence for `cFocusLToI` up to `INeutralPermT`. -/
  public def cFocusLToIPremRel :
      {Γ : List (sig.Z × CNPlus sig.Z PA NA)} → {N : CNeg sig.Z PA NA} →
      {Δ : List (sig.Z × CPMinus sig.Z PA NA)} →
      (d : CFocusL sig Γ N Δ) →
      Forall₂T INeutralPermT
        (d.premises.map (encCslToIslNeutral sig))
        (cFocusLToI d).premises
    | _, _, _, .nl _ _ _ => .nil
    | _, _, _, .withL₁ d => cFocusLToIPremRel d
    | _, _, _, .withL₂ d => cFocusLToIPremRel d
    | _, _, _, .parL _ _ d₁ d₂ => by
        simp only [CFocusL.premises, cFocusLToI, IFocusR.premises, List.map_append]
        exact Forall₂T.append (cFocusLToIPremRel d₁) (cFocusLToIPremRel d₂)
    | _, _, _, .botL _ _ => .nil
    | _, _, _, .impL _ _ d₁ d₂ => by
        simp only [CFocusL.premises, cFocusLToI, IFocusR.premises, List.map_append]
        exact Forall₂T.append (cFocusRToIPremRel d₁) (cFocusLToIPremRel d₂)
    | Γ, .qmark _ A, Δ, .qmarkL _ _ => by
        dsimp only [CFocusL.premises, cFocusLToI, IFocusR.premises, encLF]
        rw [cActivePremises_singleL, iActivePremisesR_c2iNeg]
        exact forall₂TC2iPremises (cDecompLEncLARel A)
end

end FocusBijections

end Papers.arxiv_1006_3134

end
