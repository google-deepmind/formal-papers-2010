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

public import Papers.arxiv_1006_3134.Context
public import Papers.arxiv_1006_3134.Syntax

/-!
# Focused Intuitionistic Subexponential Logic (ISL)

This module formalizes the focused sequent calculus for intuitionistic subexponential logic
(`main.tex:776-971`), its synthetic inference rules and derivations,
exact equivalence between raw Figure 2 derivations and synthetic derivations, tracked
passive-context permutation transport, and the unfocused calculus `IUnfocused` (`⊩`) with
unconditional synthetic soundness (Fact part 1, `main.tex:966`).

## Main definitions

- `INeutral`, `IActiveRight`, `ISeq`, `IProof`: all 23 inference rules of Figure 2, with
  unordered left active contexts via `Select`.
- `prodIncL`, `prodIncLList`, `iDecompPos`, `iDecompNeg`, `iDecompL`, `iDecompR`,
  `iActivePremisesL`, `iActivePremisesR`, `iActivePremises`: compositional active-phase
  decomposition.
- `IFocusR`, `IFocusL`, `ISynthRule`, `ISynthProof`, `ISynthPartialDeriv`: focused phases and
  synthetic rules (`dr`, `rdl`, `udl`).
- `iSynthRulePermEquiv`, `iSynthProofPerm`: proof-relevant `PermT` transport on neutral sequents.
- `IUnfocused`: unfocused single-conclusion subexponential sequent calculus (`main.tex:962-964`).

## Main results

- `iProof_nonempty_iff_iSynthProof`: exact provability equivalence between Figure 2 `IProof` and
  `ISynthProof`.
- `isl_synthetic_soundness`: Fact (synthetic soundness for ISL, `main.tex:966`, part 1).
-/

public section

namespace Papers.arxiv_1006_3134

universe u v w

/-! ### Sequents and raw Figure 2 focused calculus -/

/-- Intuitionistic neutral sequent `Γ ; · ⊢ · ; z : Q⁻` (`main.tex:783, 933-949`). -/
@[ext]
public structure INeutral (sig : SubexpSig.{u}) (PA : Type v) (NA : Type w) : Type (max u v w) where
  /-- Left passive context `Γ` of zoned `N⁺` formulas. -/
  left : List (sig.Z × INPlus sig.Z PA NA)
  /-- Single right passive formula `z : Q⁻`. -/
  right : sig.Z × IPMinus sig.Z PA NA

/-- Tracked passive-context permutation between two intuitionistic neutral sequents. -/
public abbrev INeutralPermT {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    (S₁ S₂ : INeutral sig PA NA) : Type (max u v w) :=
  PermT S₁.left S₂.left × PLift (S₁.right = S₂.right)

/-- Right-hand side `γ` of an intuitionistic active sequent (`main.tex:788-790`): either an active
`N⁺` formula `A ; ·` or a passive zoned formula `· ; z : Q⁻`. -/
public abbrev IActiveRight (sig : SubexpSig.{u}) (PA : Type v) (NA : Type w) : Type (max u v w) :=
  INPlus sig.Z PA NA ⊕ (sig.Z × IPMinus sig.Z PA NA)

/-- The four sequent forms of focused intuitionistic subexponential logic (`main.tex:779-784`). -/
public inductive ISeq (sig : SubexpSig.{u}) (PA : Type v) (NA : Type w) : Type (max u v w)
  | focusR (Γ : List (sig.Z × INPlus sig.Z PA NA)) (P : IPos sig.Z PA NA)
  | focusL (Γ : List (sig.Z × INPlus sig.Z PA NA)) (N : INeg sig.Z PA NA)
      (r : sig.Z × IPMinus sig.Z PA NA)
  | active (Γ : List (sig.Z × INPlus sig.Z PA NA)) (Ω : List (IPMinus sig.Z PA NA))
      (γ : IActiveRight sig PA NA)
  | neutral (S : INeutral sig PA NA)

/-- All 23 inference rules of the focused sequent calculus for intuitionistic subexponential logic
(`main.tex:800-954`), with unordered left active contexts via `Select`. -/
public inductive IProof (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
    ISeq sig PA NA → Type (max u v w)
  -- Right focus (`main.tex:801-832`)
  | pr {Γ Γ'} {z : sig.Z} {p : PA}
      (sel : Select (z, .patom p) Γ Γ') (hΓ : AllUnr sig.unr Γ') :
      IProof sig (.focusR Γ (.atom p))
  | tensR {Γ Γ₁ Γ₂} {P Q}
      (spL : CtxSplit sig.unr Γ Γ₁ Γ₂)
      (d₁ : IProof sig (.focusR Γ₁ P)) (d₂ : IProof sig (.focusR Γ₂ Q)) :
      IProof sig (.focusR Γ (.tens P Q))
  | oneR {Γ} (hΓ : AllUnr sig.unr Γ) :
      IProof sig (.focusR Γ .one)
  | plusR₁ {Γ} {P Q} (d : IProof sig (.focusR Γ P)) :
      IProof sig (.focusR Γ (.plus P Q))
  | plusR₂ {Γ} {P Q} (d : IProof sig (.focusR Γ Q)) :
      IProof sig (.focusR Γ (.plus P Q))
  | bangR {Γ} {z : sig.Z} {A : INPlus sig.Z PA NA}
      (hΓ : ∀ x ∈ Γ, sig.preorder.le z x.1)
      (d : IProof sig (.active Γ [] (.inl A))) :
      IProof sig (.focusR Γ (.bang z A))
  -- Left focus (`main.tex:833-860`)
  | nl {Γ} {z : sig.Z} {n : NA} (hΓ : AllUnr sig.unr Γ) :
      IProof sig (.focusL Γ (.atom n) (z, .natom n))
  | withL₁ {Γ r} {N M} (d : IProof sig (.focusL Γ N r)) :
      IProof sig (.focusL Γ (.with_ N M) r)
  | withL₂ {Γ r} {N M} (d : IProof sig (.focusL Γ M r)) :
      IProof sig (.focusL Γ (.with_ N M) r)
  | impL {Γ Γ₁ Γ₂ r} {P M}
      (spL : CtxSplit sig.unr Γ Γ₁ Γ₂)
      (d₁ : IProof sig (.focusR Γ₁ P)) (d₂ : IProof sig (.focusL Γ₂ M r)) :
      IProof sig (.focusL Γ (.imp P M) r)
  | qmarkL {Γ} {z y : sig.Z} {A Q : IPMinus sig.Z PA NA}
      (hΓ : ∀ x ∈ Γ, sig.preorder.le z x.1) (hy : sig.preorder.le z y)
      (d : IProof sig (.active Γ [A] (.inr (y, Q)))) :
      IProof sig (.focusL Γ (.qmark z A) (y, Q))
  -- Right active (`main.tex:861-892`)
  | arPos {Γ Ω} {p : PA}
      (d : IProof sig (.active Γ Ω (.inr (sig.lin, .pos (.atom p))))) :
      IProof sig (.active Γ Ω (.inl (.patom p)))
  | arNeg {Γ Ω} {n : NA}
      (d : IProof sig (.active Γ Ω (.inr (sig.lin, .natom n)))) :
      IProof sig (.active Γ Ω (.inl (.neg (.atom n))))
  | withR {Γ Ω} {N M}
      (d₁ : IProof sig (.active Γ Ω (.inl (.neg N))))
      (d₂ : IProof sig (.active Γ Ω (.inl (.neg M)))) :
      IProof sig (.active Γ Ω (.inl (.neg (.with_ N M))))
  | topR {Γ Ω} :
      IProof sig (.active Γ Ω (.inl (.neg .top)))
  | impR {Γ Ω} {P N}
      (d : IProof sig (.active Γ (.pos P :: Ω) (.inl (.neg N)))) :
      IProof sig (.active Γ Ω (.inl (.neg (.imp P N))))
  | qmarkR {Γ Ω} {z : sig.Z} {A : IPMinus sig.Z PA NA}
      (d : IProof sig (.active Γ Ω (.inr (z, A)))) :
      IProof sig (.active Γ Ω (.inl (.neg (.qmark z A))))
  -- Left active (`main.tex:893-930`)
  | alPos {Γ Ω Ω' γ} {p : PA} (sel : Select (.pos (.atom p)) Ω Ω')
      (d : IProof sig (.active (Γ ++ [(sig.lin, .patom p)]) Ω' γ)) :
      IProof sig (.active Γ Ω γ)
  | alNeg {Γ Ω Ω' γ} {n : NA} (sel : Select (.natom n) Ω Ω')
      (d : IProof sig (.active (Γ ++ [(sig.lin, .neg (.atom n))]) Ω' γ)) :
      IProof sig (.active Γ Ω γ)
  | tensL {Γ Ω Ω' γ} {P Q} (sel : Select (.pos (.tens P Q)) Ω Ω')
      (d : IProof sig (.active Γ (.pos P :: .pos Q :: Ω') γ)) :
      IProof sig (.active Γ Ω γ)
  | oneL {Γ Ω Ω' γ} (sel : Select (.pos .one) Ω Ω')
      (d : IProof sig (.active Γ Ω' γ)) :
      IProof sig (.active Γ Ω γ)
  | plusL {Γ Ω Ω' γ} {P Q} (sel : Select (.pos (.plus P Q)) Ω Ω')
      (d₁ : IProof sig (.active Γ (.pos P :: Ω') γ))
      (d₂ : IProof sig (.active Γ (.pos Q :: Ω') γ)) :
      IProof sig (.active Γ Ω γ)
  | zeroL {Γ Ω Ω' γ} (sel : Select (.pos .zero) Ω Ω') :
      IProof sig (.active Γ Ω γ)
  | bangL {Γ Ω Ω' γ} {z : sig.Z} {A : INPlus sig.Z PA NA}
      (sel : Select (.pos (.bang z A)) Ω Ω')
      (d : IProof sig (.active (Γ ++ [(z, A)]) Ω' γ)) :
      IProof sig (.active Γ Ω γ)
  -- Active-to-neutral boundary & decision (`main.tex:931-950`)
  | activeDone {Γ r} (d : IProof sig (.neutral ⟨Γ, r⟩)) :
      IProof sig (.active Γ [] (.inr r))
  | dr {Γ} {z : sig.Z} {P : IPos sig.Z PA NA}
      (d : IProof sig (.focusR Γ P)) :
      IProof sig (.neutral ⟨Γ, (z, .pos P)⟩)
  | rdl {Γ Γ' r} {z : sig.Z} {N : INeg sig.Z PA NA}
      (sel : Select (z, .neg N) Γ Γ') (hr : z ∉ sig.unr)
      (d : IProof sig (.focusL Γ' N r)) :
      IProof sig (.neutral ⟨Γ, r⟩)
  | udl {Γ r} {z : sig.Z} {N : INeg sig.Z PA NA}
      (mem : MemT (z, .neg N) Γ) (hu : z ∈ sig.unr)
      (d : IProof sig (.focusL Γ N r)) :
      IProof sig (.neutral ⟨Γ, r⟩)

/-! ### Compositional active-phase decomposition -/

/-- Cartesian product of left-context increment lists via list append. -/
@[expose] public def prodIncL {α : Type u} (xs ys : List (List α)) : List (List α) :=
  xs.flatMap fun x ↦ ys.map fun y ↦ x ++ y

/-- Fold `prodIncL` over a list of branch lists. -/
@[expose] public def prodIncLList {α : Type u} : List (List (List α)) → List (List α)
  | [] => [[]]
  | xs :: xss => prodIncL xs (prodIncLList xss)

public theorem mem_prodIncL {α : Type u} {xs ys : List (List α)} {g : List α} :
    g ∈ prodIncL xs ys ↔ ∃ x ∈ xs, ∃ y ∈ ys, x ++ y = g := by
  simp only [prodIncL, List.mem_flatMap, List.mem_map]

public theorem prodIncL_cons {α : Type u} (x : List α) (xs ys : List (List α)) :
    prodIncL (x :: xs) ys = ys.map (fun q ↦ x ++ q) ++ prodIncL xs ys := rfl

public theorem prodIncLList_nil {α : Type u} :
    prodIncLList ([] : List (List (List α))) = [[]] := rfl

public theorem prodIncL_nil_left {α : Type u} (ys : List (List α)) : prodIncL [] ys = [] := rfl

public theorem prodIncL_nil_right {α : Type u} (xs : List (List α)) : prodIncL xs [] = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simpa only [prodIncL, List.flatMap_cons, List.map_nil, List.nil_append] using ih

public theorem prodIncL_singleton_left {α : Type u} (ys : List (List α)) :
    prodIncL [[]] ys = ys := by
  simp only [prodIncL, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
    List.map_id']

public theorem prodIncL_singleton_right {α : Type u} (xs : List (List α)) :
    prodIncL xs [[]] = xs := by
  induction xs with
  | nil => rfl
  | cons x _ ih =>
      simp only [prodIncL, List.flatMap_cons, List.map_cons, List.map_nil, List.append_nil,
        List.singleton_append] at ih ⊢
      exact congrArg (x :: ·) ih

public theorem prodIncL_append_left {α : Type u} (xs₁ xs₂ ys : List (List α)) :
    prodIncL (xs₁ ++ xs₂) ys = prodIncL xs₁ ys ++ prodIncL xs₂ ys :=
  List.flatMap_append

public theorem prodIncL_assoc {α : Type u} (xs ys zs : List (List α)) :
    prodIncL (prodIncL xs ys) zs = prodIncL xs (prodIncL ys zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [prodIncL, List.flatMap_cons, List.flatMap_append] at ih ⊢
      rw [← ih]
      congr 1
      clear ih
      induction ys with
      | nil => rfl
      | cons y ys ihy =>
          simp only [List.map_cons, List.flatMap_cons, List.map_append]
          rw [← ihy]
          congr 1
          clear ihy
          induction zs with
          | nil => rfl
          | cons z zs ihz =>
              simp only [List.map_cons, List.append_assoc] at ihz ⊢
              exact congrArg _ ihz

/-- Permutation invariance of `prodIncLList` up to context permutation. -/
public theorem mem_prodIncLList_perm {α : Type u}
    {l₁ l₂ : List (List (List α))} (h : l₁.Perm l₂) :
    ∀ {g : List α}, g ∈ prodIncLList l₂ → ∃ g' ∈ prodIncLList l₁, g'.Perm g := by
  induction h with
  | nil => intro g hg; exact ⟨g, hg, List.Perm.refl _⟩
  | cons xs _ ih =>
      intro g hg
      rcases mem_prodIncL.mp hg with ⟨x, hx, y, hy, rfl⟩
      rcases ih hy with ⟨y', hy', hperm⟩
      exact ⟨x ++ y', mem_prodIncL.mpr ⟨x, hx, y', hy', rfl⟩, hperm.append_left x⟩
  | swap xs ys zs =>
      intro g hg
      rcases mem_prodIncL.mp hg with ⟨y, hy, r, hr, rfl⟩
      rcases mem_prodIncL.mp hr with ⟨x, hx, z, hz, rfl⟩
      refine ⟨x ++ (y ++ z),
        mem_prodIncL.mpr ⟨x, hx, y ++ z, mem_prodIncL.mpr ⟨y, hy, z, hz, rfl⟩, rfl⟩, ?_⟩
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right z
  | trans _ _ ih₁ ih₂ =>
      intro g hg
      rcases ih₂ hg with ⟨g₁, hg₁, h1⟩
      rcases ih₁ hg₁ with ⟨g₀, hg₀, h0⟩
      exact ⟨g₀, hg₀, h0.trans h1⟩

/-- Left-active decomposition of a positive intuitionistic formula `P` (`main.tex:893-930`). -/
@[expose] public def iDecompPos (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
    IPos sig.Z PA NA → List (List (sig.Z × INPlus sig.Z PA NA))
  | .atom p => [[(sig.lin, .patom p)]]
  | .tens P Q => prodIncL (iDecompPos sig P) (iDecompPos sig Q)
  | .one => [[]]
  | .plus P Q => iDecompPos sig P ++ iDecompPos sig Q
  | .zero => []
  | .bang z A => [[(z, A)]]

/-- Left-active decomposition of a `P⁻` formula. -/
@[expose] public def iDecompL (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
    IPMinus sig.Z PA NA → List (List (sig.Z × INPlus sig.Z PA NA))
  | .pos P => iDecompPos sig P
  | .natom n => [[(sig.lin, .neg (.atom n))]]

/-- Right-active decomposition of a negative intuitionistic formula `N` (`main.tex:861-892`):
returns a list of `(Γ_ext, rhs)` pairs. -/
@[expose] public def iDecompNeg (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
    INeg sig.Z PA NA →
      List (List (sig.Z × INPlus sig.Z PA NA) × (sig.Z × IPMinus sig.Z PA NA))
  | .atom n => [([], (sig.lin, .natom n))]
  | .with_ N M => iDecompNeg sig N ++ iDecompNeg sig M
  | .top => []
  | .imp P N =>
      (iDecompPos sig P).flatMap fun g ↦
        (iDecompNeg sig N).map fun p ↦ (g ++ p.1, p.2)
  | .qmark z A => [([], (z, A))]

/-- Right-active decomposition of an `N⁺` formula. -/
@[expose] public def iDecompR (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
    INPlus sig.Z PA NA →
      List (List (sig.Z × INPlus sig.Z PA NA) × (sig.Z × IPMinus sig.Z PA NA))
  | .neg N => iDecompNeg sig N
  | .patom p => [([], (sig.lin, .pos (.atom p)))]

/-- Neutral premises of a left-active intuitionistic sequent `Γ ; Ω ⊢ · ; r`. -/
@[expose] public def iActivePremisesL (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (Γ : List (sig.Z × INPlus sig.Z PA NA)) (Ω : List (IPMinus sig.Z PA NA))
    (r : sig.Z × IPMinus sig.Z PA NA) : List (INeutral sig PA NA) :=
  (prodIncLList (Ω.map (iDecompL sig))).map fun g ↦ ⟨Γ ++ g, r⟩

/-- Neutral premises of a right-active intuitionistic sequent `Γ ; Ω ⊢ A ; ·`. -/
@[expose] public def iActivePremisesR (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (Γ : List (sig.Z × INPlus sig.Z PA NA)) (Ω : List (IPMinus sig.Z PA NA))
    (A : INPlus sig.Z PA NA) : List (INeutral sig PA NA) :=
  (prodIncLList (Ω.map (iDecompL sig))).flatMap fun g ↦
    (iDecompR sig A).map fun p ↦ ⟨Γ ++ (g ++ p.1), p.2⟩

/-- Neutral premises of any active intuitionistic sequent `Γ ; Ω ⊢ γ`. -/
@[expose] public def iActivePremises (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (Γ : List (sig.Z × INPlus sig.Z PA NA)) (Ω : List (IPMinus sig.Z PA NA)) :
    IActiveRight sig PA NA → List (INeutral sig PA NA)
  | .inl A => iActivePremisesR sig Γ Ω A
  | .inr r => iActivePremisesL sig Γ Ω r

public theorem iDecompNeg_atom (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} (n : NA) :
    iDecompNeg sig (.atom n : INeg sig.Z PA NA) = [([], (sig.lin, .natom n))] := rfl

public theorem iDecompNeg_imp (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (P : IPos sig.Z PA NA) (N : INeg sig.Z PA NA) :
    iDecompNeg sig (.imp P N) =
      (iDecompPos sig P).flatMap fun g ↦ (iDecompNeg sig N).map fun p ↦ (g ++ p.1, p.2) := rfl

public theorem iDecompNeg_qmark (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (z : sig.Z) (A : IPMinus sig.Z PA NA) :
    iDecompNeg sig (.qmark z A) = [([], (z, A))] := rfl

public theorem iDecompR_neg (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (N : INeg sig.Z PA NA) : iDecompR sig (.neg N) = iDecompNeg sig N := rfl

public theorem iDecompR_patom (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} (p : PA) :
    iDecompR sig (.patom p : INPlus sig.Z PA NA) = [([], (sig.lin, .pos (.atom p)))] := rfl

public theorem iActivePremises_inl (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (Γ : List (sig.Z × INPlus sig.Z PA NA)) (Ω : List (IPMinus sig.Z PA NA))
    (A : INPlus sig.Z PA NA) :
    iActivePremises sig Γ Ω (.inl A) = iActivePremisesR sig Γ Ω A := rfl

public theorem iActivePremises_inr (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (Γ : List (sig.Z × INPlus sig.Z PA NA)) (Ω : List (IPMinus sig.Z PA NA))
    (r : sig.Z × IPMinus sig.Z PA NA) :
    iActivePremises sig Γ Ω (.inr r) = iActivePremisesL sig Γ Ω r := rfl

public theorem iActivePremisesL_nil (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (Γ : List (sig.Z × INPlus sig.Z PA NA)) (r : sig.Z × IPMinus sig.Z PA NA) :
    iActivePremisesL sig Γ [] r = [⟨Γ, r⟩] := by
  show iActivePremisesL sig Γ [] r = [⟨Γ, r⟩]
  simp only [iActivePremisesL, List.map_nil, prodIncLList, List.map_cons, List.append_nil]

public theorem iActivePremisesL_single (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (Γ : List (sig.Z × INPlus sig.Z PA NA)) (A : IPMinus sig.Z PA NA)
    (r : sig.Z × IPMinus sig.Z PA NA) :
    iActivePremisesL sig Γ [A] r = (iDecompL sig A).map fun g ↦ ⟨Γ ++ g, r⟩ := by
  show iActivePremisesL sig Γ [A] r = (iDecompL sig A).map fun g ↦ ⟨Γ ++ g, r⟩
  simp only [iActivePremisesL, List.map_cons, List.map_nil, prodIncLList, prodIncL_singleton_right]

public theorem iActivePremisesR_nil (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (Γ : List (sig.Z × INPlus sig.Z PA NA)) (A : INPlus sig.Z PA NA) :
    iActivePremisesR sig Γ [] A = (iDecompR sig A).map fun p ↦ ⟨Γ ++ p.1, p.2⟩ := by
  show iActivePremisesR sig Γ [] A = (iDecompR sig A).map fun p ↦ ⟨Γ ++ p.1, p.2⟩
  simp only [iActivePremisesR, List.map_nil, prodIncLList, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append]

/-! ### Focused phases and synthetic rules for ISL -/

mutual
  /-- Focused right-phase derivation of `Γ ⊢ [P]` down to active boundaries (`main.tex:801-832`). -/
  public inductive IFocusR (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
      List (sig.Z × INPlus sig.Z PA NA) → IPos sig.Z PA NA → Type (max u v w)
    | pr {Γ Γ'} {z : sig.Z} {p : PA}
        (sel : Select (z, .patom p) Γ Γ') (hΓ : AllUnr sig.unr Γ') :
        IFocusR sig Γ (.atom p)
    | tensR {Γ Γ₁ Γ₂} {P Q}
        (spL : CtxSplit sig.unr Γ Γ₁ Γ₂)
        (d₁ : IFocusR sig Γ₁ P) (d₂ : IFocusR sig Γ₂ Q) :
        IFocusR sig Γ (.tens P Q)
    | oneR {Γ} (hΓ : AllUnr sig.unr Γ) :
        IFocusR sig Γ .one
    | plusR₁ {Γ} {P Q} (d : IFocusR sig Γ P) :
        IFocusR sig Γ (.plus P Q)
    | plusR₂ {Γ} {P Q} (d : IFocusR sig Γ Q) :
        IFocusR sig Γ (.plus P Q)
    | bangR {Γ} {z : sig.Z} {A : INPlus sig.Z PA NA}
        (hΓ : ∀ x ∈ Γ, sig.preorder.le z x.1) :
        IFocusR sig Γ (.bang z A)

  /-- Focused left-phase derivation of `Γ ; [N] ⊢ r` down to active boundaries
  (`main.tex:833-860`). -/
  public inductive IFocusL (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
      List (sig.Z × INPlus sig.Z PA NA) → INeg sig.Z PA NA →
      sig.Z × IPMinus sig.Z PA NA → Type (max u v w)
    | nl {Γ} {z : sig.Z} {n : NA} (hΓ : AllUnr sig.unr Γ) :
        IFocusL sig Γ (.atom n) (z, .natom n)
    | withL₁ {Γ r} {N M} (d : IFocusL sig Γ N r) :
        IFocusL sig Γ (.with_ N M) r
    | withL₂ {Γ r} {N M} (d : IFocusL sig Γ M r) :
        IFocusL sig Γ (.with_ N M) r
    | impL {Γ Γ₁ Γ₂ r} {P M}
        (spL : CtxSplit sig.unr Γ Γ₁ Γ₂)
        (d₁ : IFocusR sig Γ₁ P) (d₂ : IFocusL sig Γ₂ M r) :
        IFocusL sig Γ (.imp P M) r
    | qmarkL {Γ} {z y : sig.Z} {A Q : IPMinus sig.Z PA NA}
        (hΓ : ∀ x ∈ Γ, sig.preorder.le z x.1) (hy : sig.preorder.le z y) :
        IFocusL sig Γ (.qmark z A) (y, Q)
end

/-- Neutral premises generated by a focused right-phase derivation. -/
@[expose] public def IFocusR.premises {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w} :
    {Γ : List (sig.Z × INPlus sig.Z PA NA)} → {P : IPos sig.Z PA NA} →
    IFocusR sig Γ P → List (INeutral sig PA NA)
  | _, _, .pr _ _ => []
  | _, _, .tensR _ d₁ d₂ => d₁.premises ++ d₂.premises
  | _, _, .oneR _ => []
  | _, _, .plusR₁ d => d.premises
  | _, _, .plusR₂ d => d.premises
  | Γ, .bang _ A, .bangR _ => iActivePremisesR sig Γ [] A

/-- Neutral premises generated by a focused left-phase derivation. -/
@[expose] public def IFocusL.premises {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w} :
    {Γ : List (sig.Z × INPlus sig.Z PA NA)} → {N : INeg sig.Z PA NA} →
    {r : sig.Z × IPMinus sig.Z PA NA} →
    IFocusL sig Γ N r → List (INeutral sig PA NA)
  | _, _, _, .nl _ => []
  | _, _, _, .withL₁ d => d.premises
  | _, _, _, .withL₂ d => d.premises
  | _, _, _, .impL _ d₁ d₂ => d₁.premises ++ d₂.premises
  | Γ, .qmark _ A, r, .qmarkL _ _ => iActivePremisesL sig Γ [A] r

/-- Synthetic inference rule for an intuitionistic neutral sequent (`main.tex:931-950`): a decision
rule (`dr`, `rdl`, `udl`) paired with its maximal focused phase and active decomposition. -/
public inductive ISynthRule (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
    INeutral sig PA NA → Type (max u v w)
  | dr {Γ} {z : sig.Z} {P : IPos sig.Z PA NA} (d : IFocusR sig Γ P) :
      ISynthRule sig ⟨Γ, (z, .pos P)⟩
  | rdl {Γ Γ' r} {z : sig.Z} {N : INeg sig.Z PA NA}
      (sel : Select (z, .neg N) Γ Γ') (hr : z ∉ sig.unr) (d : IFocusL sig Γ' N r) :
      ISynthRule sig ⟨Γ, r⟩
  | udl {Γ r} {z : sig.Z} {N : INeg sig.Z PA NA}
      (mem : MemT (z, .neg N) Γ) (hu : z ∈ sig.unr) (d : IFocusL sig Γ N r) :
      ISynthRule sig ⟨Γ, r⟩

/-- Neutral premises of an intuitionistic synthetic rule. -/
@[expose] public def ISynthRule.premises {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w} :
    {S : INeutral sig PA NA} → ISynthRule sig S → List (INeutral sig PA NA)
  | _, .dr d => d.premises
  | _, .rdl _ _ d => d.premises
  | _, .udl _ _ d => d.premises

/-- Closed synthetic proof in intuitionistic subexponential logic. -/
public abbrev ISynthProof (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (S : INeutral sig PA NA) : Type (max u v w) :=
  SynthProof (ISynthRule sig) ISynthRule.premises S

/-- Partial synthetic derivation with unexpanded open neutral leaves in ISL. -/
public abbrev ISynthPartialDeriv (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (S : INeutral sig PA NA) : Type (max u v w) :=
  SynthPartialDeriv (ISynthRule sig) ISynthRule.premises S

/-! ### Tracked passive-context permutation transport on ISL synthetic rules -/

section IPermTransport

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

/-- Transport an `IFocusR` derivation across a tracked left-context permutation. -/
@[expose] public def IFocusR.permFwd :
    {Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)} → {P : IPos sig.Z PA NA} →
    PermT Γ₁ Γ₂ → IFocusR sig Γ₁ P → IFocusR sig Γ₂ P
  | _, _, _, pL, .pr sel hΓ =>
      let r := Select.permFwd pL sel
      .pr r.sel (AllUnr.of_perm r.perm.toPerm hΓ)
  | _, _, _, pL, .tensR spL d₁ d₂ =>
      let rL := CtxSplit.permFwd pL spL
      .tensR rL.split (d₁.permFwd rL.permLeft) (d₂.permFwd rL.permRight)
  | _, _, _, pL, .oneR hΓ => .oneR (AllUnr.of_perm pL.toPerm hΓ)
  | _, _, _, pL, .plusR₁ d => .plusR₁ (d.permFwd pL)
  | _, _, _, pL, .plusR₂ d => .plusR₂ (d.permFwd pL)
  | _, _, _, pL, .bangR hΓ => .bangR (fun x hx ↦ hΓ x (pL.mem_iff.mpr hx))

/-- Transport an `IFocusL` derivation across a tracked left-context permutation. -/
@[expose] public def IFocusL.permFwd :
    {Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)} → {N : INeg sig.Z PA NA} →
    {r : sig.Z × IPMinus sig.Z PA NA} →
    PermT Γ₁ Γ₂ → IFocusL sig Γ₁ N r → IFocusL sig Γ₂ N r
  | _, _, _, _, pL, .nl hΓ => .nl (AllUnr.of_perm pL.toPerm hΓ)
  | _, _, _, _, pL, .withL₁ d => .withL₁ (d.permFwd pL)
  | _, _, _, _, pL, .withL₂ d => .withL₂ (d.permFwd pL)
  | _, _, _, _, pL, .impL spL d₁ d₂ =>
      let rL := CtxSplit.permFwd pL spL
      .impL rL.split (d₁.permFwd rL.permLeft) (d₂.permFwd rL.permRight)
  | _, _, _, _, pL, .qmarkL hΓ hy =>
      .qmarkL (fun x hx ↦ hΓ x (pL.mem_iff.mpr hx)) hy

private theorem ipr_eq_of_sigma {Γ : List (sig.Z × INPlus sig.Z PA NA)} {z : sig.Z} {p : PA}
    {Γ₁' Γ₂' : List (sig.Z × INPlus sig.Z PA NA)}
    {s₁ : Select (z, INPlus.patom p) Γ Γ₁'} {s₂ : Select (z, INPlus.patom p) Γ Γ₂'}
    {h₁ : AllUnr sig.unr Γ₁'} {h₂ : AllUnr sig.unr Γ₂'}
    (h : (⟨Γ₁', s₁⟩ : Σ l', Select (z, INPlus.patom p) Γ l') = ⟨Γ₂', s₂⟩) :
    IFocusR.pr s₁ h₁ = IFocusR.pr s₂ h₂ := by
  cases h; rfl

private theorem itensR_perm_roundtrip_aux {Γ : List _} {P Q : IPos sig.Z PA NA}
    {a₁ b₁ a₂ b₂ al₁ bl₁ : List _}
    {spL₁ : CtxSplit sig.unr Γ a₁ b₁} {spL₂ : CtxSplit sig.unr Γ a₂ b₂}
    {pL₁ : PermT al₁ a₁} {pL₂ : PermT al₁ a₂} {qL₁ : PermT bl₁ b₁} {qL₂ : PermT bl₁ b₂}
    (hL : (⟨a₁, b₁, spL₁, pL₁, qL₁⟩ :
      Σ a b, CtxSplit sig.unr Γ a b × PermT al₁ a × PermT bl₁ b) = ⟨a₂, b₂, spL₂, pL₂, qL₂⟩)
    {x₁ : IFocusR sig al₁ P} {x₂ : IFocusR sig bl₁ Q}
    {y₁ : IFocusR sig a₂ P} {y₂ : IFocusR sig b₂ Q}
    (hx₁ : x₁.permFwd pL₂ = y₁) (hx₂ : x₂.permFwd qL₂ = y₂) :
    IFocusR.tensR spL₁ (x₁.permFwd pL₁) (x₂.permFwd qL₁) = IFocusR.tensR spL₂ y₁ y₂ := by
  cases hL; rw [hx₁, hx₂]

private theorem iimpL_perm_roundtrip_aux {Γ : List _} {P : IPos sig.Z PA NA}
    {M : INeg sig.Z PA NA} {r : sig.Z × IPMinus sig.Z PA NA}
    {a₁ b₁ a₂ b₂ al₁ bl₁ : List _}
    {spL₁ : CtxSplit sig.unr Γ a₁ b₁} {spL₂ : CtxSplit sig.unr Γ a₂ b₂}
    {pL₁ : PermT al₁ a₁} {pL₂ : PermT al₁ a₂} {qL₁ : PermT bl₁ b₁} {qL₂ : PermT bl₁ b₂}
    (hL : (⟨a₁, b₁, spL₁, pL₁, qL₁⟩ :
      Σ a b, CtxSplit sig.unr Γ a b × PermT al₁ a × PermT bl₁ b) = ⟨a₂, b₂, spL₂, pL₂, qL₂⟩)
    {x₁ : IFocusR sig al₁ P} {x₂ : IFocusL sig bl₁ M r}
    {y₁ : IFocusR sig a₂ P} {y₂ : IFocusL sig b₂ M r}
    (hx₁ : x₁.permFwd pL₂ = y₁) (hx₂ : x₂.permFwd qL₂ = y₂) :
    IFocusL.impL spL₁ (x₁.permFwd pL₁) (x₂.permFwd qL₁) = IFocusL.impL spL₂ y₁ y₂ := by
  cases hL; rw [hx₁, hx₂]

/-- Round-trip identity for `IFocusR.permFwd`. -/
public theorem IFocusR.permFwd_symm :
    ∀ {Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)} {P : IPos sig.Z PA NA}
      (pL : PermT Γ₁ Γ₂) (d : IFocusR sig Γ₁ P),
      (d.permFwd pL).permFwd pL.symm = d
  | _, _, _, pL, .pr sel _ => by
      simp only [IFocusR.permFwd]
      exact ipr_eq_of_sigma (Select.permFwd_symm_sigma pL sel)
  | _, _, _, pL, .tensR spL d₁ d₂ => by
      simp only [IFocusR.permFwd]
      exact itensR_perm_roundtrip_aux (CtxSplit.permFwd_symm_bundle pL spL)
        (d₁.permFwd_symm _) (d₂.permFwd_symm _)
  | _, _, _, _, .oneR _ => by simp only [IFocusR.permFwd]
  | _, _, _, pL, .plusR₁ d => by simp only [IFocusR.permFwd, d.permFwd_symm pL]
  | _, _, _, pL, .plusR₂ d => by simp only [IFocusR.permFwd, d.permFwd_symm pL]
  | _, _, _, _, .bangR _ => by simp only [IFocusR.permFwd]

/-- Round-trip identity for `IFocusL.permFwd`. -/
public theorem IFocusL.permFwd_symm :
    ∀ {Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)} {N : INeg sig.Z PA NA}
      {r : sig.Z × IPMinus sig.Z PA NA}
      (pL : PermT Γ₁ Γ₂) (d : IFocusL sig Γ₁ N r),
      (d.permFwd pL).permFwd pL.symm = d
  | _, _, _, _, _, .nl _ => by simp only [IFocusL.permFwd]
  | _, _, _, _, pL, .withL₁ d => by simp only [IFocusL.permFwd, d.permFwd_symm pL]
  | _, _, _, _, pL, .withL₂ d => by simp only [IFocusL.permFwd, d.permFwd_symm pL]
  | _, _, _, _, pL, .impL spL d₁ d₂ => by
      simp only [IFocusL.permFwd]
      exact iimpL_perm_roundtrip_aux (CtxSplit.permFwd_symm_bundle pL spL)
        (d₁.permFwd_symm _) (d₂.permFwd_symm _)
  | _, _, _, _, _, .qmarkL _ _ => by simp only [IFocusL.permFwd]

/-- Auxiliary `Forall₂T` transport for right-active ISL premise lists. -/
@[expose] public def forall₂TIActiveRPerm {Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)}
    (pL : PermT Γ₁ Γ₂)
    (ps : List (List (sig.Z × INPlus sig.Z PA NA) × (sig.Z × IPMinus sig.Z PA NA))) :
    Forall₂T INeutralPermT
      (ps.map fun p ↦ (⟨Γ₁ ++ p.1, p.2⟩ : INeutral sig PA NA))
      (ps.map fun p ↦ (⟨Γ₂ ++ p.1, p.2⟩ : INeutral sig PA NA)) :=
  match ps with
  | [] => .nil
  | p :: ps' => .cons (pL.appendRight p.1, ⟨rfl⟩) (forall₂TIActiveRPerm pL ps')

/-- Auxiliary `Forall₂T` transport for left-active ISL premise lists. -/
@[expose] public def forall₂TIActiveLPerm {Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)}
    (pL : PermT Γ₁ Γ₂) (r : sig.Z × IPMinus sig.Z PA NA)
    (gs : List (List (sig.Z × INPlus sig.Z PA NA))) :
    Forall₂T INeutralPermT
      (gs.map fun g ↦ (⟨Γ₁ ++ g, r⟩ : INeutral sig PA NA))
      (gs.map fun g ↦ (⟨Γ₂ ++ g, r⟩ : INeutral sig PA NA)) :=
  match gs with
  | [] => .nil
  | g :: gs' => .cons (pL.appendRight g, ⟨rfl⟩) (forall₂TIActiveLPerm pL r gs')

/-- Premise correspondence for `IFocusR.permFwd`. -/
@[expose] public def IFocusR.permFwdPremRel :
    {Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)} → {P : IPos sig.Z PA NA} →
    (pL : PermT Γ₁ Γ₂) → (d : IFocusR sig Γ₁ P) →
    Forall₂T INeutralPermT d.premises (d.permFwd pL).premises
  | _, _, _, _, .pr _ _ => .nil
  | _, _, _, pL, .tensR spL d₁ d₂ =>
      let rL := CtxSplit.permFwd pL spL
      Forall₂T.append (d₁.permFwdPremRel rL.permLeft) (d₂.permFwdPremRel rL.permRight)
  | _, _, _, _, .oneR _ => .nil
  | _, _, _, pL, .plusR₁ d => d.permFwdPremRel pL
  | _, _, _, pL, .plusR₂ d => d.permFwdPremRel pL
  | Γ₁, Γ₂, .bang _ A, pL, .bangR _ => by
      simp only [IFocusR.premises, IFocusR.permFwd, iActivePremisesR_nil]
      exact forall₂TIActiveRPerm pL (iDecompR sig A)

/-- Premise correspondence for `IFocusL.permFwd`. -/
@[expose] public def IFocusL.permFwdPremRel :
    {Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)} → {N : INeg sig.Z PA NA} →
    {r : sig.Z × IPMinus sig.Z PA NA} →
    (pL : PermT Γ₁ Γ₂) → (d : IFocusL sig Γ₁ N r) →
    Forall₂T INeutralPermT d.premises (d.permFwd pL).premises
  | _, _, _, _, _, .nl _ => .nil
  | _, _, _, _, pL, .withL₁ d => d.permFwdPremRel pL
  | _, _, _, _, pL, .withL₂ d => d.permFwdPremRel pL
  | _, _, _, _, pL, .impL spL d₁ d₂ =>
      let rL := CtxSplit.permFwd pL spL
      Forall₂T.append (d₁.permFwdPremRel rL.permLeft) (d₂.permFwdPremRel rL.permRight)
  | Γ₁, Γ₂, .qmark _ A, (y, Q), pL, .qmarkL _ _ => by
      dsimp only [IFocusL.premises, IFocusL.permFwd]
      rw [iActivePremisesL_single, iActivePremisesL_single]
      exact forall₂TIActiveLPerm pL (y, Q) (iDecompL sig A)

/-- Transport an intuitionistic synthetic rule across a left-context permutation with fixed RHS. -/
@[expose] public def ISynthRule.permFwdSameRight {Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)}
    {rhs : sig.Z × IPMinus sig.Z PA NA} (pL : PermT Γ₁ Γ₂) :
    ISynthRule sig ⟨Γ₁, rhs⟩ → ISynthRule sig ⟨Γ₂, rhs⟩
  | .dr d => .dr (d.permFwd pL)
  | .rdl sel hr d =>
      let res := Select.permFwd pL sel
      .rdl res.sel hr (d.permFwd res.perm)
  | .udl mem hu d =>
      .udl (MemT.permFwd pL mem) hu (d.permFwd pL)

/-- Transport an intuitionistic synthetic rule across a tracked neutral-sequent permutation. -/
@[expose] public def ISynthRule.permFwd {S₁ S₂ : INeutral sig PA NA}
    (π : INeutralPermT S₁ S₂) (r : ISynthRule sig S₁) : ISynthRule sig S₂ :=
  match S₁, S₂, π, r with
  | ⟨_, _⟩, ⟨_, _⟩, (pL, ⟨hR⟩), r => by
      dsimp only at pL hR
      subst hR
      exact r.permFwdSameRight pL

private theorem irdl_perm_roundtrip_aux {Γ Γ₁' Γ₂' Γmid : List _} {r : sig.Z × IPMinus sig.Z PA NA}
    {z : sig.Z} {N : INeg sig.Z PA NA}
    {s₁ : Select (z, .neg N) Γ Γ₁'} {s₂ : Select (z, .neg N) Γ Γ₂'}
    {hr : z ∉ sig.unr} {pL₁ : PermT Γmid Γ₁'} {pL₂ : PermT Γmid Γ₂'}
    (h : (⟨Γ₁', s₁, pL₁⟩ : Σ r', Select (z, .neg N) Γ r' × PermT Γmid r') = ⟨Γ₂', s₂, pL₂⟩)
    {x : IFocusL sig Γmid N r} {y : IFocusL sig Γ₂' N r}
    (hx : x.permFwd pL₂ = y) :
    ISynthRule.rdl s₁ hr (x.permFwd pL₁) = ISynthRule.rdl s₂ hr y := by
  cases h; rw [hx]

/-- Symmetric inverse of a tracked intuitionistic neutral-sequent permutation. -/
@[expose] public def INeutralPermT.symm {S₁ S₂ : INeutral sig PA NA}
    (π : INeutralPermT S₁ S₂) : INeutralPermT S₂ S₁ :=
  (π.1.symm, ⟨π.2.down.symm⟩)

/-- Round-trip identity for `ISynthRule.permFwd`. -/
public theorem ISynthRule.permFwd_symm {S₁ S₂ : INeutral sig PA NA}
    (π : INeutralPermT S₁ S₂) (r : ISynthRule sig S₁) :
    (r.permFwd π).permFwd π.symm = r := by
  rcases S₁ with ⟨Γ₁, rhs₁⟩
  rcases S₂ with ⟨Γ₂, rhs₂⟩
  rcases π with ⟨pL, ⟨hR⟩⟩
  dsimp only at pL hR
  subst hR
  cases r with
  | dr d =>
      simp only [ISynthRule.permFwd, ISynthRule.permFwdSameRight, INeutralPermT.symm,
        d.permFwd_symm]
  | rdl sel hr d =>
      simp only [ISynthRule.permFwd, ISynthRule.permFwdSameRight, INeutralPermT.symm]
      exact irdl_perm_roundtrip_aux (Select.permFwd_symm_bundle pL sel) (d.permFwd_symm _)
  | udl mem hu d =>
      simp only [ISynthRule.permFwd, ISynthRule.permFwdSameRight, INeutralPermT.symm,
        MemT.permFwd_symm, d.permFwd_symm]

/-- Bijection on intuitionistic synthetic rules induced by a tracked neutral permutation. -/
@[expose] public def iSynthRulePermEquiv {S₁ S₂ : INeutral sig PA NA}
    (π : INeutralPermT S₁ S₂) : ISynthRule sig S₁ ≃ ISynthRule sig S₂ where
  toFun := ISynthRule.permFwd π
  invFun := ISynthRule.permFwd π.symm
  left_inv := ISynthRule.permFwd_symm π
  right_inv r := by
    rcases S₁ with ⟨Γ₁, rhs₁⟩
    rcases S₂ with ⟨Γ₂, rhs₂⟩
    rcases π with ⟨pL, ⟨hR⟩⟩
    dsimp only at pL hR
    subst hR
    have h := ISynthRule.permFwd_symm (S₁ := ⟨Γ₂, rhs₁⟩) (S₂ := ⟨Γ₁, rhs₁⟩) (pL.symm, ⟨rfl⟩) r
    simpa only [INeutralPermT.symm, PermT.symm_symm] using h

/-- Premise-list correspondence for `iSynthRulePermEquiv`. -/
@[expose] public def iSynthRulePermEquivPremRel {S₁ S₂ : INeutral sig PA NA}
    (π : INeutralPermT S₁ S₂) (r : ISynthRule sig S₁) :
    Forall₂T INeutralPermT r.premises (iSynthRulePermEquiv π r).premises := by
  rcases S₁ with ⟨Γ₁, rhs₁⟩
  rcases S₂ with ⟨Γ₂, rhs₂⟩
  rcases π with ⟨pL, ⟨hR⟩⟩
  dsimp only at pL hR
  subst hR
  cases r with
  | dr d => exact d.permFwdPremRel pL
  | rdl sel _ d => exact d.permFwdPremRel (Select.permFwd pL sel).perm
  | udl _ _ d => exact d.permFwdPremRel pL

/-- Transport a closed intuitionistic synthetic proof across a tracked neutral permutation. -/
@[expose] public def iSynthProofPerm {S₁ S₂ : INeutral sig PA NA}
    (π : INeutralPermT S₁ S₂) (d : ISynthProof sig S₁) : ISynthProof sig S₂ :=
  focallyAdequateOpenToTarget
    (fa := ⟨fun _ ↦ Equiv.refl _,
      fun _ ↦ Forall₂T.ofEq (fun (S : INeutral sig PA NA) ↦ (PermT.refl S.left, ⟨rfl⟩))
        (List.map_id _)⟩)
    (tr := fun p ↦ iSynthRulePermEquiv p)
    (trPrem := fun p r ↦ iSynthRulePermEquivPremRel p r)
    (rTrans := fun p q ↦ (PermT.trans p.1 q.1, ⟨p.2.down.trans q.2.down⟩))
    π d

/-- Lift a `List.Perm` into `PermT` (classically). -/
private theorem iExists_permT_of_perm {α : Type u} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    Nonempty (PermT l₁ l₂) := by
  induction h with
  | nil => exact ⟨.nil⟩
  | cons x _ ih => exact ih.elim fun p ↦ ⟨.cons x p⟩
  | swap x y l => exact ⟨.swap x y l⟩
  | trans _ _ ih₁ ih₂ => exact ih₁.elim fun p₁ ↦ ih₂.elim fun p₂ ↦ ⟨.trans p₁ p₂⟩

/-- Derivability of intuitionistic synthetic proofs is invariant under Mathlib `List.Perm`. -/
public theorem iSynthProof_nonempty_of_perm {S₁ S₂ : INeutral sig PA NA}
    (hL : S₁.left.Perm S₂.left) (hR : S₁.right = S₂.right)
    (h : Nonempty (ISynthProof sig S₁)) : Nonempty (ISynthProof sig S₂) :=
  (iExists_permT_of_perm hL).elim fun pL ↦
    h.elim fun d ↦ ⟨iSynthProofPerm (pL, ⟨hR⟩) d⟩

end IPermTransport

/-! ### Exact equivalence between raw Figure 2 `IProof` and synthetic `ISynthProof` -/

section IProofEquiv

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

private theorem iActive_of_iDecompPos :
    (P : IPos sig.Z PA NA) →
    ∀ {Γ Ω γ},
      (∀ g ∈ iDecompPos sig P, Nonempty (IProof sig (.active (Γ ++ g) Ω γ))) →
      Nonempty (IProof sig (.active Γ (.pos P :: Ω) γ))
  | .atom p, Γ, Ω, γ, h => (h _ List.mem_cons_self).elim fun d ↦ ⟨.alPos (.here Ω) d⟩
  | .tens P Q, Γ, Ω, γ, h =>
      (iActive_of_iDecompPos P fun g₁ hg₁ ↦
        iActive_of_iDecompPos Q fun g₂ hg₂ ↦ by
          simpa only [List.append_assoc] using
            h (g₁ ++ g₂) (mem_prodIncL.mpr ⟨g₁, hg₁, g₂, hg₂, rfl⟩)).elim
        fun d ↦ ⟨.tensL (.here Ω) d⟩
  | .one, Γ, Ω, γ, h => by
      have hd := h _ List.mem_cons_self
      rw [List.append_nil] at hd
      exact hd.elim fun d ↦ ⟨.oneL (.here Ω) d⟩
  | .plus P Q, Γ, Ω, γ, h =>
      (iActive_of_iDecompPos P fun g hg ↦ h g (List.mem_append_left _ hg)).elim fun d₁ ↦
        (iActive_of_iDecompPos Q fun g hg ↦ h g (List.mem_append_right _ hg)).elim fun d₂ ↦
          ⟨.plusL (.here Ω) d₁ d₂⟩
  | .zero, _, Ω, _, _ => ⟨.zeroL (.here Ω)⟩
  | .bang z A, Γ, Ω, γ, h => (h _ List.mem_cons_self).elim fun d ↦ ⟨.bangL (.here Ω) d⟩

private theorem iActive_of_iDecompNeg :
    (N : INeg sig.Z PA NA) →
    ∀ {Γ},
      (∀ p ∈ iDecompNeg sig N, Nonempty (IProof sig (.neutral ⟨Γ ++ p.1, p.2⟩))) →
      Nonempty (IProof sig (.active Γ [] (.inl (.neg N))))
  | .atom n, Γ, h => by
      have hd := h _ List.mem_cons_self
      rw [List.append_nil] at hd
      exact hd.elim fun d ↦ ⟨.arNeg (.activeDone d)⟩
  | .with_ N M, Γ, h =>
      (iActive_of_iDecompNeg N fun p hp ↦ h p (List.mem_append_left _ hp)).elim fun d₁ ↦
        (iActive_of_iDecompNeg M fun p hp ↦ h p (List.mem_append_right _ hp)).elim fun d₂ ↦
          ⟨.withR d₁ d₂⟩
  | .top, _, _ => ⟨.topR⟩
  | .imp P N, Γ, h =>
      (iActive_of_iDecompPos P fun g hg ↦
        iActive_of_iDecompNeg N fun p hp ↦ by
          simpa only [List.append_assoc] using
            h (g ++ p.1, p.2) (List.mem_flatMap.mpr ⟨g, hg, List.mem_map_of_mem hp⟩)).elim
        fun d ↦ ⟨.impR d⟩
  | .qmark z A, Γ, h => by
      have hd := h _ List.mem_cons_self
      rw [List.append_nil] at hd
      exact hd.elim fun d ↦ ⟨.qmarkR (.activeDone d)⟩

private theorem iActive_of_singleL {Γ r} (A : IPMinus sig.Z PA NA)
    (h : ∀ S' ∈ iActivePremisesL sig Γ [A] r, Nonempty (IProof sig (.neutral S'))) :
    Nonempty (IProof sig (.active Γ [A] (.inr r))) := by
  cases A with
  | pos P =>
      refine iActive_of_iDecompPos P (fun g hg ↦ (h ⟨Γ ++ g, r⟩ ?_).elim fun d ↦
        ⟨.activeDone d⟩)
      rw [iActivePremisesL_single]
      exact List.mem_map_of_mem hg
  | natom n =>
      refine (h ⟨Γ ++ [(sig.lin, .neg (.atom n))], r⟩ ?_).elim fun d ↦
        ⟨.alNeg (.here []) (.activeDone d)⟩
      simp only [iActivePremisesL_single, iDecompL, List.map_cons]
      exact List.mem_cons_self

private theorem iActive_of_singleR {Γ} (A : INPlus sig.Z PA NA)
    (h : ∀ S' ∈ iActivePremisesR sig Γ [] A, Nonempty (IProof sig (.neutral S'))) :
    Nonempty (IProof sig (.active Γ [] (.inl A))) := by
  cases A with
  | neg N =>
      refine iActive_of_iDecompNeg N (fun p hp ↦ h ⟨Γ ++ p.1, p.2⟩ ?_)
      rw [iActivePremisesR_nil]
      exact List.mem_map_of_mem hp
  | patom p =>
      refine (h ⟨Γ, (sig.lin, .pos (.atom p))⟩ ?_).elim fun d ↦ ⟨.arPos (.activeDone d)⟩
      simp only [iActivePremisesR_nil, iDecompR, List.map_cons, List.append_nil]
      exact List.mem_cons_self

private theorem iProof_of_iFocusR :
    {Γ : List (sig.Z × INPlus sig.Z PA NA)} → {P : IPos sig.Z PA NA} →
    (f : IFocusR sig Γ P) →
    (∀ S' ∈ f.premises, Nonempty (IProof sig (.neutral S'))) →
    Nonempty (IProof sig (.focusR Γ P))
  | _, _, .pr sel hΓ, _ => ⟨.pr sel hΓ⟩
  | _, _, .tensR spL d₁ d₂, h =>
      (iProof_of_iFocusR d₁ (fun S hS ↦ h S (List.mem_append_left _ hS))).elim fun p₁ ↦
        (iProof_of_iFocusR d₂ (fun S hS ↦ h S (List.mem_append_right _ hS))).elim fun p₂ ↦
          ⟨.tensR spL p₁ p₂⟩
  | _, _, .oneR hΓ, _ => ⟨.oneR hΓ⟩
  | _, _, .plusR₁ d, h => (iProof_of_iFocusR d h).elim fun p ↦ ⟨.plusR₁ p⟩
  | _, _, .plusR₂ d, h => (iProof_of_iFocusR d h).elim fun p ↦ ⟨.plusR₂ p⟩
  | _, _, .bangR hΓ, h => (iActive_of_singleR _ h).elim fun p ↦ ⟨.bangR hΓ p⟩

private theorem iProof_of_iFocusL :
    {Γ : List (sig.Z × INPlus sig.Z PA NA)} → {N : INeg sig.Z PA NA} →
    {r : sig.Z × IPMinus sig.Z PA NA} →
    (f : IFocusL sig Γ N r) →
    (∀ S' ∈ f.premises, Nonempty (IProof sig (.neutral S'))) →
    Nonempty (IProof sig (.focusL Γ N r))
  | _, _, _, .nl hΓ, _ => ⟨.nl hΓ⟩
  | _, _, _, .withL₁ d, h => (iProof_of_iFocusL d h).elim fun p ↦ ⟨.withL₁ p⟩
  | _, _, _, .withL₂ d, h => (iProof_of_iFocusL d h).elim fun p ↦ ⟨.withL₂ p⟩
  | _, _, _, .impL spL d₁ d₂, h =>
      (iProof_of_iFocusR d₁ (fun S hS ↦ h S (List.mem_append_left _ hS))).elim fun p₁ ↦
        (iProof_of_iFocusL d₂ (fun S hS ↦ h S (List.mem_append_right _ hS))).elim fun p₂ ↦
          ⟨.impL spL p₁ p₂⟩
  | _, _, _, .qmarkL hΓ hy, h => (iActive_of_singleL _ h).elim fun p ↦ ⟨.qmarkL hΓ hy p⟩

mutual
  private theorem iProof_nonempty_of_iSynthProof_aux :
      ∀ {S : INeutral sig PA NA},
        SynthOpenDeriv (ISynthRule sig) ISynthRule.premises (fun _ ↦ PEmpty.{1}) S →
        Nonempty (IProof sig (.neutral S))
    | _, .leaf h => nomatch h
    | _, .step r cs =>
        let ih := iProof_nonempty_of_iSynthList cs
        match r, ih with
        | .dr d, ih => (iProof_of_iFocusR d ih).elim fun p ↦ ⟨.dr p⟩
        | .rdl sel hr d, ih => (iProof_of_iFocusL d ih).elim fun p ↦ ⟨.rdl sel hr p⟩
        | .udl mem hu d, ih => (iProof_of_iFocusL d ih).elim fun p ↦ ⟨.udl mem hu p⟩

  private theorem iProof_nonempty_of_iSynthList :
      ∀ {Ss : List (INeutral sig PA NA)},
        SynthOpenDerivList (ISynthRule sig) ISynthRule.premises (fun _ ↦ PEmpty.{1}) Ss →
        ∀ S' ∈ Ss, Nonempty (IProof sig (.neutral S'))
    | [], .nil => fun _ h ↦ nomatch h
    | _ :: _, .cons hd tl =>
        let ihHd := iProof_nonempty_of_iSynthProof_aux hd
        let ihTl := iProof_nonempty_of_iSynthList tl
        fun S' hS ↦ (List.mem_cons.mp hS).elim (fun h ↦ h ▸ ihHd) (ihTl S')
end

/-- Every closed intuitionistic synthetic proof compiles to a raw Figure 2 `IProof`. -/
public theorem iProof_nonempty_of_iSynthProof {S : INeutral sig PA NA} (d : ISynthProof sig S) :
    Nonempty (IProof sig (.neutral S)) :=
  iProof_nonempty_of_iSynthProof_aux d

private theorem exists_iSynthList_of_forall :
    ∀ {Ss : List (INeutral sig PA NA)},
      (∀ S ∈ Ss, Nonempty (ISynthProof sig S)) →
      Nonempty (SynthOpenDerivList (ISynthRule sig) ISynthRule.premises (fun _ ↦ PEmpty.{1}) Ss)
  | [], _ => ⟨.nil⟩
  | S :: _Ss, h =>
      (h S List.mem_cons_self).elim fun hd ↦
        (exists_iSynthList_of_forall (fun S' hS' ↦ h S' (List.mem_cons_of_mem _ hS'))).elim
          fun tl ↦ ⟨.cons hd tl⟩

private theorem iActivePremises_nonempty_of_perm
    {Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)} {Ω₁ Ω₂ : List (IPMinus sig.Z PA NA)}
    {γ : IActiveRight sig PA NA}
    (hΓ : Γ₁.Perm Γ₂) (hΩ : Ω₁.Perm Ω₂)
    (h : ∀ S ∈ iActivePremises sig Γ₁ Ω₁ γ, Nonempty (ISynthProof sig S)) :
    ∀ S ∈ iActivePremises sig Γ₂ Ω₂ γ, Nonempty (ISynthProof sig S) := by
  cases γ with
  | inl A =>
      intro S hS
      rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
      rcases List.mem_map.mp hp with ⟨p, hp', rfl⟩
      rcases mem_prodIncLList_perm (hΩ.map _) hg with ⟨g', hg', hperm⟩
      exact iSynthProof_nonempty_of_perm (S₁ := ⟨Γ₁ ++ (g' ++ p.1), p.2⟩)
        (hΓ.append (hperm.append_right p.1)) rfl
        (h ⟨Γ₁ ++ (g' ++ p.1), p.2⟩ (List.mem_flatMap.mpr ⟨g', hg', List.mem_map_of_mem hp'⟩))
  | inr r =>
      intro S hS
      rcases List.mem_map.mp hS with ⟨g, hg, rfl⟩
      rcases mem_prodIncLList_perm (hΩ.map _) hg with ⟨g', hg', hperm⟩
      exact iSynthProof_nonempty_of_perm (S₁ := ⟨Γ₁ ++ g', r⟩) (hΓ.append hperm) rfl
        (h ⟨Γ₁ ++ g', r⟩ (List.mem_map_of_mem hg'))

private def IProofInterp : ISeq sig PA NA → Prop
  | .focusR Γ P =>
      ∃ f : IFocusR sig Γ P, ∀ S ∈ f.premises, Nonempty (ISynthProof sig S)
  | .focusL Γ N r =>
      ∃ f : IFocusL sig Γ N r, ∀ S ∈ f.premises, Nonempty (ISynthProof sig S)
  | .active Γ Ω γ =>
      ∀ S ∈ iActivePremises sig Γ Ω γ, Nonempty (ISynthProof sig S)
  | .neutral S => Nonempty (ISynthProof sig S)

private theorem iActive_synth_of_headL {Γ Ω γ} (A : IPMinus sig.Z PA NA)
    (h : ∀ g ∈ iDecompL sig A, ∀ S ∈ iActivePremises sig (Γ ++ g) Ω γ,
      Nonempty (ISynthProof sig S)) :
    ∀ S ∈ iActivePremises sig Γ (A :: Ω) γ, Nonempty (ISynthProof sig S) := by
  cases γ with
  | inl B =>
      intro S hS
      rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
      rcases mem_prodIncL.mp hg with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
      rcases List.mem_map.mp hp with ⟨p, hp', rfl⟩
      have hMem : (⟨(Γ ++ g₁) ++ (g₂ ++ p.1), p.2⟩ : INeutral sig PA NA) ∈
          iActivePremises sig (Γ ++ g₁) Ω (.inl B) :=
        List.mem_flatMap.mpr ⟨g₂, hg₂, List.mem_map_of_mem hp'⟩
      simpa only [List.append_assoc] using h g₁ hg₁ _ hMem
  | inr r =>
      intro S hS
      rcases List.mem_map.mp hS with ⟨g, hg, rfl⟩
      rcases mem_prodIncL.mp hg with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
      have hMem : (⟨(Γ ++ g₁) ++ g₂, r⟩ : INeutral sig PA NA) ∈
          iActivePremises sig (Γ ++ g₁) Ω (.inr r) :=
        List.mem_map_of_mem hg₂
      simpa only [List.append_assoc] using h g₁ hg₁ _ hMem

private theorem iSynthProof_of_iProof_gen {sq : ISeq sig PA NA} (d : IProof sig sq) :
    IProofInterp sq := by
  induction d with
  | pr sel hΓ => exact ⟨.pr sel hΓ, fun _ h ↦ nomatch h⟩
  | tensR spL _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨f₁, hf₁⟩
      rcases ih₂ with ⟨f₂, hf₂⟩
      refine ⟨.tensR spL f₁ f₂, fun S hS ↦ ?_⟩
      rcases List.mem_append.mp hS with hS | hS
      · exact hf₁ S hS
      · exact hf₂ S hS
  | oneR hΓ => exact ⟨.oneR hΓ, fun _ h ↦ nomatch h⟩
  | plusR₁ _ ih => rcases ih with ⟨f, hf⟩; exact ⟨.plusR₁ f, hf⟩
  | plusR₂ _ ih => rcases ih with ⟨f, hf⟩; exact ⟨.plusR₂ f, hf⟩
  | bangR hΓ _ ih => exact ⟨.bangR hΓ, ih⟩
  | nl hΓ => exact ⟨.nl hΓ, fun _ h ↦ nomatch h⟩
  | withL₁ _ ih => rcases ih with ⟨f, hf⟩; exact ⟨.withL₁ f, hf⟩
  | withL₂ _ ih => rcases ih with ⟨f, hf⟩; exact ⟨.withL₂ f, hf⟩
  | impL spL _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨f₁, hf₁⟩
      rcases ih₂ with ⟨f₂, hf₂⟩
      refine ⟨.impL spL f₁ f₂, fun S hS ↦ ?_⟩
      rcases List.mem_append.mp hS with hS | hS
      · exact hf₁ S hS
      · exact hf₂ S hS
  | qmarkL hΓ hy _ ih => exact ⟨.qmarkL hΓ hy, ih⟩
  | arPos _ ih =>
      intro S hS
      rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
      simp only [iDecompR, List.map_cons, List.map_nil, List.mem_singleton] at hp
      subst hp
      simpa only [List.append_nil] using ih _ (List.mem_map_of_mem hg)
  | arNeg _ ih =>
      intro S hS
      rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
      simp only [iDecompR, iDecompNeg, List.map_cons, List.map_nil, List.mem_singleton] at hp
      subst hp
      simpa only [List.append_nil] using ih _ (List.mem_map_of_mem hg)
  | withR _ _ ih₁ ih₂ =>
      intro S hS
      rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
      rcases List.mem_map.mp hp with ⟨p, hp', rfl⟩
      rcases List.mem_append.mp hp' with hp' | hp'
      · exact ih₁ _ (List.mem_flatMap.mpr ⟨g, hg, List.mem_map_of_mem hp'⟩)
      · exact ih₂ _ (List.mem_flatMap.mpr ⟨g, hg, List.mem_map_of_mem hp'⟩)
  | topR =>
      intro S hS
      rcases List.mem_flatMap.mp hS with ⟨_, _, hp⟩
      exact nomatch hp
  | @impR Γ Ω P N _ ih =>
      intro S hS
      rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
      rcases List.mem_map.mp hp with ⟨p, hp', rfl⟩
      rcases List.mem_flatMap.mp hp' with ⟨g₁, hg₁, hp₂⟩
      rcases List.mem_map.mp hp₂ with ⟨q, hq, rfl⟩
      have hMem : (⟨Γ ++ ((g₁ ++ g) ++ q.1), q.2⟩ : INeutral sig PA NA) ∈
          iActivePremises sig Γ (.pos P :: Ω) (.inl (.neg N)) :=
        List.mem_flatMap.mpr ⟨g₁ ++ g, mem_prodIncL.mpr ⟨g₁, hg₁, g, hg, rfl⟩,
          List.mem_map_of_mem hq⟩
      refine iSynthProof_nonempty_of_perm (S₁ := ⟨Γ ++ ((g₁ ++ g) ++ q.1), q.2⟩) ?_ rfl (ih _ hMem)
      refine List.Perm.append_left _ ?_
      rw [List.append_assoc, ← List.append_assoc g₁, ← List.append_assoc g]
      exact List.perm_append_comm.append_right q.1
  | qmarkR _ ih =>
      intro S hS
      rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
      simp only [iDecompR, iDecompNeg, List.map_cons, List.map_nil, List.mem_singleton] at hp
      subst hp
      simpa only [List.append_nil] using ih _ (List.mem_map_of_mem hg)
  | alPos sel _ ih =>
      refine iActivePremises_nonempty_of_perm (List.Perm.refl _) sel.toPerm.symm ?_
      refine iActive_synth_of_headL _ (fun g hg ↦ ?_)
      rcases List.mem_singleton.mp hg with rfl
      exact ih
  | alNeg sel _ ih =>
      refine iActivePremises_nonempty_of_perm (List.Perm.refl _) sel.toPerm.symm ?_
      refine iActive_synth_of_headL _ (fun g hg ↦ ?_)
      rcases List.mem_singleton.mp hg with rfl
      exact ih
  | @tensL Γ Ω Ω' γ P Q sel _ ih =>
      refine iActivePremises_nonempty_of_perm (List.Perm.refl _) sel.toPerm.symm ?_
      intro S hS
      cases γ with
      | inl B =>
          rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
          simp only [List.map_cons, prodIncLList, iDecompL, iDecompPos, prodIncL_assoc] at hg
          exact ih S (List.mem_flatMap.mpr ⟨g, hg, hp⟩)
      | inr r =>
          rcases List.mem_map.mp hS with ⟨g, hg, rfl⟩
          simp only [List.map_cons, prodIncLList, iDecompL, iDecompPos, prodIncL_assoc] at hg
          exact ih _ (List.mem_map_of_mem hg)
  | oneL sel _ ih =>
      refine iActivePremises_nonempty_of_perm (List.Perm.refl _) sel.toPerm.symm ?_
      refine iActive_synth_of_headL _ (fun g hg ↦ ?_)
      rcases List.mem_singleton.mp hg with rfl
      simpa only [IProofInterp, List.append_nil] using ih
  | @plusL Γ Ω Ω' γ P Q sel _ _ ih₁ ih₂ =>
      refine iActivePremises_nonempty_of_perm (List.Perm.refl _) sel.toPerm.symm ?_
      intro S hS
      cases γ with
      | inl B =>
          rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
          simp only [List.map_cons, prodIncLList, iDecompL, iDecompPos,
            prodIncL_append_left, List.mem_append] at hg
          rcases hg with hg | hg
          · exact ih₁ S (List.mem_flatMap.mpr ⟨g, hg, hp⟩)
          · exact ih₂ S (List.mem_flatMap.mpr ⟨g, hg, hp⟩)
      | inr r =>
          rcases List.mem_map.mp hS with ⟨g, hg, rfl⟩
          simp only [List.map_cons, prodIncLList, iDecompL, iDecompPos,
            prodIncL_append_left, List.mem_append] at hg
          rcases hg with hg | hg
          · exact ih₁ _ (List.mem_map_of_mem hg)
          · exact ih₂ _ (List.mem_map_of_mem hg)
  | zeroL sel =>
      refine iActivePremises_nonempty_of_perm (List.Perm.refl _) sel.toPerm.symm ?_
      exact iActive_synth_of_headL _ (fun _ hg ↦ nomatch hg)
  | bangL sel _ ih =>
      refine iActivePremises_nonempty_of_perm (List.Perm.refl _) sel.toPerm.symm ?_
      refine iActive_synth_of_headL _ (fun g hg ↦ ?_)
      rcases List.mem_singleton.mp hg with rfl
      exact ih
  | activeDone _ ih =>
      intro S hS
      simp only [iActivePremises, iActivePremisesL, List.map_nil, prodIncLList, List.map_cons,
        List.append_nil, List.mem_singleton] at hS
      subst hS
      exact ih
  | dr _ ih =>
      rcases ih with ⟨f, hf⟩
      exact (exists_iSynthList_of_forall hf).elim fun cs ↦ ⟨.step (.dr f) cs⟩
  | rdl sel hr _ ih =>
      rcases ih with ⟨f, hf⟩
      exact (exists_iSynthList_of_forall hf).elim fun cs ↦ ⟨.step (.rdl sel hr f) cs⟩
  | udl mem hu _ ih =>
      rcases ih with ⟨f, hf⟩
      exact (exists_iSynthList_of_forall hf).elim fun cs ↦ ⟨.step (.udl mem hu f) cs⟩

/-- Exact provability equivalence between the full unordered Figure 2 focused sequent calculus
and intuitionistic synthetic derivations. -/
public theorem iProof_nonempty_iff_iSynthProof (S : INeutral sig PA NA) :
    Nonempty (IProof sig (.neutral S)) ↔ Nonempty (ISynthProof sig S) :=
  ⟨fun h ↦ h.elim iSynthProof_of_iProof_gen,
   fun h ↦ h.elim iProof_nonempty_of_iSynthProof⟩

end IProofEquiv

/-! ### Unfocused ISL calculus `⊩` and synthetic soundness (Fact part 1, `main.tex:966`) -/

/-- Embed `INPlus` into arbitrary `IFormula`. -/
@[expose] public def INPlus.toFormula {Z : Type u} {PA : Type v} {NA : Type w} :
    INPlus Z PA NA → IFormula Z PA NA
  | .neg N => .inr N
  | .patom p => .inl (.atom p)

public theorem INPlus.toFormula_neg {Z : Type u} {PA : Type v} {NA : Type w} (N : INeg Z PA NA) :
    (INPlus.neg N).toFormula = .inr N := rfl

public theorem INPlus.toFormula_patom {Z : Type u} {PA : Type v} {NA : Type w} (p : PA) :
    (INPlus.patom (Z := Z) (NA := NA) p).toFormula = .inl (.atom p) := rfl

/-- Embed `IPMinus` into arbitrary `IFormula`. -/
@[expose] public def IPMinus.toFormula {Z : Type u} {PA : Type v} {NA : Type w} :
    IPMinus Z PA NA → IFormula Z PA NA
  | .pos P => .inl P
  | .natom n => .inr (.atom n)

/-- Unfocused single-conclusion sequent calculus `Γ ⊩ z : A` for intuitionistic subexponential
logic (`main.tex:962-964`), obtained by placing focused and active formulas in the `sig.lin` zone
and relaxing the focusing discipline. -/
public inductive IUnfocused (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
    List (sig.Z × IFormula sig.Z PA NA) → sig.Z × IFormula sig.Z PA NA → Prop
  | perm {Γ₁ Γ₂ r} (hL : Γ₁.Perm Γ₂) : IUnfocused sig Γ₁ r → IUnfocused sig Γ₂ r
  | weakL {Γ r} {u : sig.Z} (A : IFormula sig.Z PA NA) (hu : u ∈ sig.unr) :
      IUnfocused sig Γ r → IUnfocused sig ((u, A) :: Γ) r
  | contrL {Γ r} {u : sig.Z} (A : IFormula sig.Z PA NA) (hu : u ∈ sig.unr) :
      IUnfocused sig ((u, A) :: (u, A) :: Γ) r → IUnfocused sig ((u, A) :: Γ) r
  | derL {Γ r} {z : sig.Z} (N : INeg sig.Z PA NA) :
      IUnfocused sig ((sig.lin, .inr N) :: Γ) r → IUnfocused sig ((z, .inr N) :: Γ) r
  | derR {Γ} {z : sig.Z} (P : IPos sig.Z PA NA) :
      IUnfocused sig Γ (sig.lin, .inl P) → IUnfocused sig Γ (z, .inl P)
  | idPos {z : sig.Z} (p : PA) :
      IUnfocused sig [(z, .inl (.atom p))] (sig.lin, .inl (.atom p))
  | idNeg {z : sig.Z} (n : NA) :
      IUnfocused sig [(sig.lin, .inr (.atom n))] (z, .inr (.atom n))
  | tensR {Γ₁ Γ₂} {P Q} :
      IUnfocused sig Γ₁ (sig.lin, .inl P) →
      IUnfocused sig Γ₂ (sig.lin, .inl Q) →
      IUnfocused sig (Γ₁ ++ Γ₂) (sig.lin, .inl (.tens P Q))
  | tensL {Γ r} {P Q} :
      IUnfocused sig ((sig.lin, .inl P) :: (sig.lin, .inl Q) :: Γ) r →
      IUnfocused sig ((sig.lin, .inl (.tens P Q)) :: Γ) r
  | oneR : IUnfocused sig [] (sig.lin, .inl .one)
  | oneL {Γ r} : IUnfocused sig Γ r → IUnfocused sig ((sig.lin, .inl .one) :: Γ) r
  | plusR₁ {Γ} {P Q} :
      IUnfocused sig Γ (sig.lin, .inl P) → IUnfocused sig Γ (sig.lin, .inl (.plus P Q))
  | plusR₂ {Γ} {P Q} :
      IUnfocused sig Γ (sig.lin, .inl Q) → IUnfocused sig Γ (sig.lin, .inl (.plus P Q))
  | plusL {Γ r} {P Q} :
      IUnfocused sig ((sig.lin, .inl P) :: Γ) r →
      IUnfocused sig ((sig.lin, .inl Q) :: Γ) r →
      IUnfocused sig ((sig.lin, .inl (.plus P Q)) :: Γ) r
  | zeroL {Γ r} : IUnfocused sig ((sig.lin, .inl .zero) :: Γ) r
  | bangR {Γ} {z : sig.Z} {A : INPlus sig.Z PA NA}
      (hΓ : ∀ x ∈ Γ, sig.preorder.le z x.1) :
      IUnfocused sig Γ (sig.lin, A.toFormula) →
      IUnfocused sig Γ (sig.lin, .inl (.bang z A))
  | bangL {Γ r} {z : sig.Z} {A : INPlus sig.Z PA NA} :
      IUnfocused sig ((z, A.toFormula) :: Γ) r →
      IUnfocused sig ((sig.lin, .inl (.bang z A)) :: Γ) r
  | withR {Γ} {N M} :
      IUnfocused sig Γ (sig.lin, .inr N) →
      IUnfocused sig Γ (sig.lin, .inr M) →
      IUnfocused sig Γ (sig.lin, .inr (.with_ N M))
  | withL₁ {Γ r} {N M} :
      IUnfocused sig ((sig.lin, .inr N) :: Γ) r →
      IUnfocused sig ((sig.lin, .inr (.with_ N M)) :: Γ) r
  | withL₂ {Γ r} {N M} :
      IUnfocused sig ((sig.lin, .inr M) :: Γ) r →
      IUnfocused sig ((sig.lin, .inr (.with_ N M)) :: Γ) r
  | topR {Γ} : IUnfocused sig Γ (sig.lin, .inr .top)
  | impR {Γ} {P N} :
      IUnfocused sig ((sig.lin, .inl P) :: Γ) (sig.lin, .inr N) →
      IUnfocused sig Γ (sig.lin, .inr (.imp P N))
  | impL {Γ₁ Γ₂ r} {P M} :
      IUnfocused sig Γ₁ (sig.lin, .inl P) →
      IUnfocused sig ((sig.lin, .inr M) :: Γ₂) r →
      IUnfocused sig ((sig.lin, .inr (.imp P M)) :: (Γ₁ ++ Γ₂)) r
  | qmarkR {Γ} {z : sig.Z} {A : IPMinus sig.Z PA NA} :
      IUnfocused sig Γ (z, A.toFormula) →
      IUnfocused sig Γ (sig.lin, .inr (.qmark z A))
  | qmarkL {Γ} {z y : sig.Z} {A : IPMinus sig.Z PA NA} {B : IFormula sig.Z PA NA}
      (hΓ : ∀ x ∈ Γ, sig.preorder.le z x.1) (hy : sig.preorder.le z y) :
      IUnfocused sig ((sig.lin, A.toFormula) :: Γ) (y, B) →
      IUnfocused sig ((sig.lin, .inr (.qmark z A)) :: Γ) (y, B)

private theorem iUnfocused_weakL_list {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {Γ₀ Γ : List (sig.Z × IFormula sig.Z PA NA)} {r : sig.Z × IFormula sig.Z PA NA}
    (hU : AllUnr sig.unr Γ₀) (h : IUnfocused sig Γ r) : IUnfocused sig (Γ₀ ++ Γ) r := by
  induction Γ₀ with
  | nil => exact h
  | cons x _ ih =>
      exact .weakL x.2 (hU x List.mem_cons_self)
        (ih (fun y hy ↦ hU y (List.mem_cons_of_mem _ hy)))

private theorem iUnfocused_of_ctxSplitL_acc {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {Γ Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)} (sp : CtxSplit sig.unr Γ Γ₁ Γ₂) :
    ∀ {P : List (sig.Z × IFormula sig.Z PA NA)} {r : sig.Z × IFormula sig.Z PA NA},
      IUnfocused sig (P ++ (Γ₁.map (Prod.map id INPlus.toFormula) ++
        Γ₂.map (Prod.map id INPlus.toFormula))) r →
      IUnfocused sig (P ++ Γ.map (Prod.map id INPlus.toFormula)) r := by
  induction sp with
  | nil =>
      intro P r h
      simpa only [List.map_nil, List.append_nil] using h
  | @unr z a l l₁ l₂ hz sp' ih =>
      intro P r h
      let f := Prod.map (id : sig.Z → sig.Z) (INPlus.toFormula (Z := sig.Z) (PA := PA) (NA := NA))
      have h1 : IUnfocused sig (((z, a.toFormula) :: P) ++ (l₁.map f ++ l₂.map f)) r := by
        refine .contrL a.toFormula hz (.perm ?_ h)
        change (P ++ ((z, a.toFormula) :: l₁.map f ++ (z, a.toFormula) :: l₂.map f)).Perm
          ((z, a.toFormula) :: (z, a.toFormula) :: (P ++ (l₁.map f ++ l₂.map f)))
        rw [List.cons_append]
        refine List.perm_middle.trans (List.Perm.cons _ ?_)
        rw [← List.append_assoc]
        exact List.perm_middle.trans (by rw [List.append_assoc])
      refine .perm ?_ (ih h1)
      change ((z, a.toFormula) :: (P ++ l.map f)).Perm (P ++ (z, a.toFormula) :: l.map f)
      exact List.perm_middle.symm
  | @left z a l l₁ l₂ _ sp' ih =>
      intro P r h
      let f := Prod.map (id : sig.Z → sig.Z) (INPlus.toFormula (Z := sig.Z) (PA := PA) (NA := NA))
      have h1 : IUnfocused sig (((z, a.toFormula) :: P) ++ (l₁.map f ++ l₂.map f)) r := by
        refine .perm ?_ h
        change (P ++ ((z, a.toFormula) :: l₁.map f ++ l₂.map f)).Perm
          ((z, a.toFormula) :: (P ++ (l₁.map f ++ l₂.map f)))
        rw [List.cons_append]
        exact List.perm_middle
      refine .perm ?_ (ih h1)
      change ((z, a.toFormula) :: (P ++ l.map f)).Perm (P ++ (z, a.toFormula) :: l.map f)
      exact List.perm_middle.symm
  | @right z a l l₁ l₂ _ sp' ih =>
      intro P r h
      let f := Prod.map (id : sig.Z → sig.Z) (INPlus.toFormula (Z := sig.Z) (PA := PA) (NA := NA))
      have h1 : IUnfocused sig (((z, a.toFormula) :: P) ++ (l₁.map f ++ l₂.map f)) r := by
        refine .perm ?_ h
        change (P ++ (l₁.map f ++ (z, a.toFormula) :: l₂.map f)).Perm
          ((z, a.toFormula) :: (P ++ (l₁.map f ++ l₂.map f)))
        rw [← List.append_assoc]
        exact List.perm_middle.trans (by rw [List.append_assoc])
      refine .perm ?_ (ih h1)
      change ((z, a.toFormula) :: (P ++ l.map f)).Perm (P ++ (z, a.toFormula) :: l.map f)
      exact List.perm_middle.symm

/-- Map an intuitionistic right-hand active form to its unfocused right-hand formula. -/
@[expose] public def IActiveRight.toUnfocused {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w} :
    IActiveRight sig PA NA → sig.Z × IFormula sig.Z PA NA
  | .inl A => (sig.lin, A.toFormula)
  | .inr (z, Q) => (z, Q.toFormula)

/-- Map an intuitionistic sequent to its unfocused counterpart (`main.tex:962-970`). -/
@[expose] public def ISeq.toUnfocused {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w} :
    ISeq sig PA NA → List (sig.Z × IFormula sig.Z PA NA) × (sig.Z × IFormula sig.Z PA NA)
  | .focusR Γ P => (Γ.map (Prod.map id INPlus.toFormula), (sig.lin, .inl P))
  | .focusL Γ N (z, Q) =>
      ((sig.lin, .inr N) :: Γ.map (Prod.map id INPlus.toFormula), (z, Q.toFormula))
  | .active Γ Ω γ =>
      (Γ.map (Prod.map id INPlus.toFormula) ++ Ω.map (fun A ↦ (sig.lin, A.toFormula)),
        γ.toUnfocused)
  | .neutral ⟨Γ, (z, Q)⟩ => (Γ.map (Prod.map id INPlus.toFormula), (z, Q.toFormula))

private theorem isl_soundness_aux {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w} :
    ∀ {sq : ISeq sig PA NA}, IProof sig sq → IUnfocused sig sq.toUnfocused.1 sq.toUnfocused.2 := by
  classical
  intro sq d
  induction d with
  | @pr Γ Γ' z p sel hΓ =>
      dsimp only [ISeq.toUnfocused]
      refine .perm (sel.toPerm.map (Prod.map id INPlus.toFormula)).symm ?_
      have hUΓ : AllUnr sig.unr (Γ'.map (Prod.map id INPlus.toFormula)) :=
        (AllUnr.map_iff (fun _ ↦ Iff.rfl)).mpr hΓ
      refine .perm (List.perm_append_singleton _ _) ?_
      exact iUnfocused_weakL_list hUΓ (@IUnfocused.idPos sig PA NA z p)
  | @tensR Γ Γ₁ Γ₂ P Q spL _ _ ih₁ ih₂ =>
      dsimp only [ISeq.toUnfocused] at ih₁ ih₂ ⊢
      have h := IUnfocused.tensR ih₁ ih₂
      have h1 := iUnfocused_of_ctxSplitL_acc spL (P := [])
        (by simpa only [List.nil_append] using h)
      simpa only [List.nil_append] using h1
  | oneR hΓ =>
      dsimp only [ISeq.toUnfocused]
      have hUΓ : AllUnr sig.unr (List.map (Prod.map id INPlus.toFormula) _) :=
        (AllUnr.map_iff (fun _ ↦ Iff.rfl)).mpr hΓ
      refine .perm (List.Perm.of_eq (List.append_nil _)) ?_
      exact iUnfocused_weakL_list hUΓ .oneR
  | plusR₁ _ ih => exact .plusR₁ ih
  | plusR₂ _ ih => exact .plusR₂ ih
  | bangR hΓ _ ih =>
      refine .bangR ?_ (by simpa only [ISeq.toUnfocused, IActiveRight.toUnfocused, List.map_nil,
        List.append_nil] using ih)
      intro x hx; rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact hΓ y hy
  | @nl Γ z n hΓ =>
      dsimp only [ISeq.toUnfocused]
      have hUΓ : AllUnr sig.unr (Γ.map (Prod.map id INPlus.toFormula)) :=
        (AllUnr.map_iff (fun _ ↦ Iff.rfl)).mpr hΓ
      refine .perm (List.perm_append_singleton _ _) ?_
      exact iUnfocused_weakL_list hUΓ (@IUnfocused.idNeg sig PA NA z n)
  | withL₁ _ ih => exact .withL₁ ih
  | withL₂ _ ih => exact .withL₂ ih
  | @impL Γ Γ₁ Γ₂ r P M spL _ _ ih₁ ih₂ =>
      rcases r with ⟨z, Q⟩
      dsimp only [ISeq.toUnfocused] at ih₁ ih₂ ⊢
      have h := IUnfocused.impL ih₁ ih₂
      have h1 := iUnfocused_of_ctxSplitL_acc spL (P := [(sig.lin, .inr (.imp P M))])
        (by simpa only [List.singleton_append] using h)
      simpa only [List.singleton_append] using h1
  | qmarkL hΓ hy _ ih =>
      dsimp only [ISeq.toUnfocused, IActiveRight.toUnfocused, List.map_cons, List.map_nil] at ih ⊢
      refine .qmarkL ?_ hy (.perm (List.perm_append_singleton _ _) ih)
      intro x hx; rcases List.mem_map.mp hx with ⟨y, hy', rfl⟩; exact hΓ y hy'
  | arPos _ ih => exact ih
  | arNeg _ ih => exact ih
  | withR _ _ ih₁ ih₂ => exact .withR ih₁ ih₂
  | topR => exact .topR
  | impR _ ih =>
      refine .impR (.perm List.perm_middle ih)
  | qmarkR _ ih => exact .qmarkR ih
  | alPos sel _ ih =>
      dsimp only [ISeq.toUnfocused] at ih ⊢
      rw [List.map_append] at ih
      refine .perm ?_ ih
      refine ((List.perm_append_singleton _ _).append_right _).trans ?_
      refine List.perm_middle.symm.trans ?_
      exact (List.Perm.refl _).append
        (sel.toPerm.map (fun (A : IPMinus sig.Z PA NA) ↦ (sig.lin, A.toFormula))).symm
  | alNeg sel _ ih =>
      dsimp only [ISeq.toUnfocused] at ih ⊢
      rw [List.map_append] at ih
      refine .perm ?_ ih
      refine ((List.perm_append_singleton _ _).append_right _).trans ?_
      refine List.perm_middle.symm.trans ?_
      exact (List.Perm.refl _).append
        (sel.toPerm.map (fun (A : IPMinus sig.Z PA NA) ↦ (sig.lin, A.toFormula))).symm
  | tensL sel _ ih =>
      refine .perm ((List.Perm.refl _).append (sel.toPerm.map _).symm) ?_
      refine .perm List.perm_middle.symm (.tensL ?_)
      exact .perm (List.perm_middle.trans (List.Perm.cons _ List.perm_middle)) ih
  | oneL sel _ ih =>
      refine .perm ((List.Perm.refl _).append (sel.toPerm.map _).symm) ?_
      exact .perm List.perm_middle.symm (.oneL ih)
  | plusL sel _ _ ih₁ ih₂ =>
      refine .perm ((List.Perm.refl _).append (sel.toPerm.map _).symm) ?_
      refine .perm List.perm_middle.symm (.plusL ?_ ?_)
      · exact .perm List.perm_middle ih₁
      · exact .perm List.perm_middle ih₂
  | zeroL sel =>
      refine .perm ((List.Perm.refl _).append (sel.toPerm.map _).symm) ?_
      exact .perm List.perm_middle.symm .zeroL
  | bangL sel _ ih =>
      dsimp only [ISeq.toUnfocused] at ih ⊢
      rw [List.map_append] at ih
      refine .perm ((List.Perm.refl _).append (sel.toPerm.map _).symm) ?_
      refine .perm List.perm_middle.symm (.bangL ?_)
      exact .perm ((List.perm_append_singleton _ _).append_right _) ih
  | activeDone _ ih =>
      simpa only [ISeq.toUnfocused, IActiveRight.toUnfocused, List.map_nil,
        List.append_nil] using ih
  | dr _ ih => exact .derR _ ih
  | rdl sel _ _ ih =>
      exact .perm (sel.toPerm.map (Prod.map id INPlus.toFormula)).symm (.derL _ ih)
  | udl mem hu _ ih =>
      have hPerm := List.perm_cons_erase
        (List.mem_map_of_mem (f := Prod.map id INPlus.toFormula) mem.mem)
      refine .perm hPerm.symm (.contrL _ hu ?_)
      exact .derL _ (.perm (List.Perm.cons _ hPerm) ih)

/-- **Fact 9** (synthetic soundness for ISL, `main.tex:961-971`, part 1): every focused ISL
derivation of a neutral sequent `Γ ; · ⊢ · ; z : Q⁻` translates to an unfocused derivation
`Γ ⊩ z : Q⁻`. Holds unconditionally for every subexponential signature `sig`. -/
public theorem isl_synthetic_soundness {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    {Γ : List (sig.Z × INPlus sig.Z PA NA)} {z : sig.Z} {Q : IPMinus sig.Z PA NA}
    (d : IProof sig (.neutral ⟨Γ, (z, Q)⟩)) :
    IUnfocused sig (Γ.map (Prod.map id INPlus.toFormula)) (z, Q.toFormula) :=
  isl_soundness_aux d

end Papers.arxiv_1006_3134

end
