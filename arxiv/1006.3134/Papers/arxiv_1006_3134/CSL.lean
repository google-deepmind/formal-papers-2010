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

import Mathlib.Tactic.Common

/-!
# Classical Subexponential Logic (CSL): Focused Calculus, Synthetic Rules, and Unfocused Calculus

This module formalizes Section 2 of Kaustuv Chaudhuri,
*"Classical and Intuitionistic Subexponential Logics are Equally Expressive"*
(`arXiv:1006.3134v1`, `main.tex:394-755`).

## Main definitions

- `CNeutral`, `CSeq`, `CProof`: neutral sequents, all four sequent forms, and all 28 inference
  rules of the focused sequent calculus for classical subexponential logic
  (`main.tex:450-667`), permitting arbitrary ordering of active rules.
- `cDecompL`, `cDecompR`, `cActivePremises`: compositional structural active-phase decomposition
  producing the canonical neutral premises of an active sequent (`main.tex:704-709`).
- `CFocusR`, `CFocusL`, `CSynthRule`, `CSynthProof`, `CSynthPartialDeriv`: focused phases and
  synthetic inference rules (bipoles) on neutral sequents (`main.tex:672-715`).
- `CUnfocused`: Gentzen-style two-sided unfocused variant `⊩` (`main.tex:723-733`).

## Main results

- `cSynthRulePermEquiv`: tracked-permutation invariance of classical synthetic rules.
- `cProof_nonempty_iff_cSynthProof`: exact provability equivalence between the full unordered
  Figure 1 focused sequent calculus (`CProof`) and synthetic derivations (`CSynthProof`).
- `csl_synthetic_soundness`: synthetic soundness (`main.tex:729`, Fact part 1), proved
  unconditionally for every subexponential signature.
- `csl_unrestricted_weakening_counterexample` and `csl_cut_counterexample_nonminimal_lin`:
  compiling counterexamples under standard Lean axioms showing that literal Figure 1 fails
  unrestricted weakening when `¬sig.IsUnrTop` and fails cut when `¬sig.IsLinMinimal`.
-/

public section

namespace Papers.arxiv_1006_3134

universe u v w

/-! ### Classical neutral sequents and Figure 1 focused sequent calculus (`main.tex:450-667`) -/

/-- Classical neutral sequent `Γ ; · ⊢ · ; Δ` (`main.tex:456, 673`). -/
@[ext]
public structure CNeutral (sig : SubexpSig.{u}) (PA : Type v) (NA : Type w) : Type (max u v w) where
  /-- Left passive context `Γ` of zoned `N⁺` formulas. -/
  left : List (sig.Z × CNPlus sig.Z PA NA)
  /-- Right passive context `Δ` of zoned `P⁻` formulas. -/
  right : List (sig.Z × CPMinus sig.Z PA NA)

/-- Tracked passive-context permutation between two classical neutral sequents. -/
public abbrev CNeutralPermT {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}
    (S₁ S₂ : CNeutral sig PA NA) : Type (max u v w) :=
  PermT S₁.left S₂.left × PermT S₁.right S₂.right

/-- The four sequent forms of focused classical subexponential logic (`main.tex:453-457`). -/
public inductive CSeq (sig : SubexpSig.{u}) (PA : Type v) (NA : Type w) : Type (max u v w)
  | focusR (Γ : List (sig.Z × CNPlus sig.Z PA NA)) (P : CPos sig.Z PA NA)
      (Δ : List (sig.Z × CPMinus sig.Z PA NA))
  | focusL (Γ : List (sig.Z × CNPlus sig.Z PA NA)) (N : CNeg sig.Z PA NA)
      (Δ : List (sig.Z × CPMinus sig.Z PA NA))
  | active (Γ : List (sig.Z × CNPlus sig.Z PA NA)) (Ω : List (CPMinus sig.Z PA NA))
      (Ξ : List (CNPlus sig.Z PA NA)) (Δ : List (sig.Z × CPMinus sig.Z PA NA))
  | neutral (S : CNeutral sig PA NA)

/-- All 28 inference rules of the focused sequent calculus for classical subexponential logic
(`main.tex:480-667`), with unordered active contexts via `Select`. -/
public inductive CProof (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
    CSeq sig PA NA → Type (max u v w)
  -- Right focus (`main.tex:481-514`)
  | pr {Γ Γ' Δ} {z : sig.Z} {p : PA}
      (sel : Select (z, .patom p) Γ Γ') (hΓ : AllUnr sig.unr Γ') (hΔ : AllUnr sig.unr Δ) :
      CProof sig (.focusR Γ (.atom p) Δ)
  | tensR {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂} {P Q}
      (spL : CtxSplit sig.unr Γ Γ₁ Γ₂) (spR : CtxSplit sig.unr Δ Δ₁ Δ₂)
      (d₁ : CProof sig (.focusR Γ₁ P Δ₁)) (d₂ : CProof sig (.focusR Γ₂ Q Δ₂)) :
      CProof sig (.focusR Γ (.tens P Q) Δ)
  | oneR {Γ Δ} (hΓ : AllUnr sig.unr Γ) (hΔ : AllUnr sig.unr Δ) :
      CProof sig (.focusR Γ .one Δ)
  | plusR₁ {Γ Δ} {P Q} (d : CProof sig (.focusR Γ P Δ)) :
      CProof sig (.focusR Γ (.plus P Q) Δ)
  | plusR₂ {Γ Δ} {P Q} (d : CProof sig (.focusR Γ Q Δ)) :
      CProof sig (.focusR Γ (.plus P Q) Δ)
  | bangR {Γ Δ} {z : sig.Z} {A}
      (hΓ : ∀ x ∈ Γ, sig.preorder.le z x.1) (hΔ : ∀ y ∈ Δ, sig.preorder.le z y.1)
      (d : CProof sig (.active Γ [] [A] Δ)) :
      CProof sig (.focusR Γ (.bang z A) Δ)
  -- Left focus (`main.tex:515-556`)
  | nl {Γ Δ Δ'} {z : sig.Z} {n : NA}
      (sel : Select (z, .natom n) Δ Δ') (hΓ : AllUnr sig.unr Γ) (hΔ : AllUnr sig.unr Δ') :
      CProof sig (.focusL Γ (.atom n) Δ)
  | withL₁ {Γ Δ} {N M} (d : CProof sig (.focusL Γ N Δ)) :
      CProof sig (.focusL Γ (.with_ N M) Δ)
  | withL₂ {Γ Δ} {N M} (d : CProof sig (.focusL Γ M Δ)) :
      CProof sig (.focusL Γ (.with_ N M) Δ)
  | parL {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂} {N M}
      (spL : CtxSplit sig.unr Γ Γ₁ Γ₂) (spR : CtxSplit sig.unr Δ Δ₁ Δ₂)
      (d₁ : CProof sig (.focusL Γ₁ N Δ₁)) (d₂ : CProof sig (.focusL Γ₂ M Δ₂)) :
      CProof sig (.focusL Γ (.par N M) Δ)
  | botL {Γ Δ} (hΓ : AllUnr sig.unr Γ) (hΔ : AllUnr sig.unr Δ) :
      CProof sig (.focusL Γ .bot Δ)
  | impL {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂} {P M}
      (spL : CtxSplit sig.unr Γ Γ₁ Γ₂) (spR : CtxSplit sig.unr Δ Δ₁ Δ₂)
      (d₁ : CProof sig (.focusR Γ₁ P Δ₁)) (d₂ : CProof sig (.focusL Γ₂ M Δ₂)) :
      CProof sig (.focusL Γ (.imp P M) Δ)
  | qmarkL {Γ Δ} {z : sig.Z} {A}
      (hΓ : ∀ x ∈ Γ, sig.preorder.le z x.1) (hΔ : ∀ y ∈ Δ, sig.preorder.le z y.1)
      (d : CProof sig (.active Γ [A] [] Δ)) :
      CProof sig (.focusL Γ (.qmark z A) Δ)
  -- Right active (`main.tex:557-600`)
  | arPos {Γ Ω Ξ Ξ' Δ} {p : PA} (sel : Select (.patom p) Ξ Ξ')
      (d : CProof sig (.active Γ Ω Ξ' (Δ ++ [(sig.lin, .pos (.atom p))]))) :
      CProof sig (.active Γ Ω Ξ Δ)
  | arNeg {Γ Ω Ξ Ξ' Δ} {n : NA} (sel : Select (.neg (.atom n)) Ξ Ξ')
      (d : CProof sig (.active Γ Ω Ξ' (Δ ++ [(sig.lin, .natom n)]))) :
      CProof sig (.active Γ Ω Ξ Δ)
  | withR {Γ Ω Ξ Ξ' Δ} {N M} (sel : Select (.neg (.with_ N M)) Ξ Ξ')
      (d₁ : CProof sig (.active Γ Ω (.neg N :: Ξ') Δ))
      (d₂ : CProof sig (.active Γ Ω (.neg M :: Ξ') Δ)) :
      CProof sig (.active Γ Ω Ξ Δ)
  | topR {Γ Ω Ξ Ξ' Δ} (sel : Select (.neg .top) Ξ Ξ') :
      CProof sig (.active Γ Ω Ξ Δ)
  | parR {Γ Ω Ξ Ξ' Δ} {N M} (sel : Select (.neg (.par N M)) Ξ Ξ')
      (d : CProof sig (.active Γ Ω (.neg N :: .neg M :: Ξ') Δ)) :
      CProof sig (.active Γ Ω Ξ Δ)
  | botR {Γ Ω Ξ Ξ' Δ} (sel : Select (.neg .bot) Ξ Ξ')
      (d : CProof sig (.active Γ Ω Ξ' Δ)) :
      CProof sig (.active Γ Ω Ξ Δ)
  | impR {Γ Ω Ξ Ξ' Δ} {P N} (sel : Select (.neg (.imp P N)) Ξ Ξ')
      (d : CProof sig (.active Γ (.pos P :: Ω) (.neg N :: Ξ') Δ)) :
      CProof sig (.active Γ Ω Ξ Δ)
  | qmarkR {Γ Ω Ξ Ξ' Δ} {z : sig.Z} {A} (sel : Select (.neg (.qmark z A)) Ξ Ξ')
      (d : CProof sig (.active Γ Ω Ξ' (Δ ++ [(z, A)]))) :
      CProof sig (.active Γ Ω Ξ Δ)
  -- Left active (`main.tex:601-638`)
  | alPos {Γ Ω Ω' Ξ Δ} {p : PA} (sel : Select (.pos (.atom p)) Ω Ω')
      (d : CProof sig (.active (Γ ++ [(sig.lin, .patom p)]) Ω' Ξ Δ)) :
      CProof sig (.active Γ Ω Ξ Δ)
  | alNeg {Γ Ω Ω' Ξ Δ} {n : NA} (sel : Select (.natom n) Ω Ω')
      (d : CProof sig (.active (Γ ++ [(sig.lin, .neg (.atom n))]) Ω' Ξ Δ)) :
      CProof sig (.active Γ Ω Ξ Δ)
  | tensL {Γ Ω Ω' Ξ Δ} {P Q} (sel : Select (.pos (.tens P Q)) Ω Ω')
      (d : CProof sig (.active Γ (.pos P :: .pos Q :: Ω') Ξ Δ)) :
      CProof sig (.active Γ Ω Ξ Δ)
  | oneL {Γ Ω Ω' Ξ Δ} (sel : Select (.pos .one) Ω Ω')
      (d : CProof sig (.active Γ Ω' Ξ Δ)) :
      CProof sig (.active Γ Ω Ξ Δ)
  | plusL {Γ Ω Ω' Ξ Δ} {P Q} (sel : Select (.pos (.plus P Q)) Ω Ω')
      (d₁ : CProof sig (.active Γ (.pos P :: Ω') Ξ Δ))
      (d₂ : CProof sig (.active Γ (.pos Q :: Ω') Ξ Δ)) :
      CProof sig (.active Γ Ω Ξ Δ)
  | zeroL {Γ Ω Ω' Ξ Δ} (sel : Select (.pos .zero) Ω Ω') :
      CProof sig (.active Γ Ω Ξ Δ)
  | bangL {Γ Ω Ω' Ξ Δ} {z : sig.Z} {A} (sel : Select (.pos (.bang z A)) Ω Ω')
      (d : CProof sig (.active (Γ ++ [(z, A)]) Ω' Ξ Δ)) :
      CProof sig (.active Γ Ω Ξ Δ)
  -- Phase boundary (empty active zones → neutral sequent)
  | activeDone {Γ Δ} (d : CProof sig (.neutral ⟨Γ, Δ⟩)) :
      CProof sig (.active Γ [] [] Δ)
  -- Decision (`main.tex:639-664`)
  | rdr {Γ Δ Δ'} {r : sig.Z} {P} (sel : Select (r, .pos P) Δ Δ') (hr : r ∉ sig.unr)
      (d : CProof sig (.focusR Γ P Δ')) :
      CProof sig (.neutral ⟨Γ, Δ⟩)
  | udr {Γ Δ} {u : sig.Z} {P} (mem : MemT (u, .pos P) Δ) (hu : u ∈ sig.unr)
      (d : CProof sig (.focusR Γ P Δ)) :
      CProof sig (.neutral ⟨Γ, Δ⟩)
  | rdl {Γ Γ' Δ} {r : sig.Z} {N} (sel : Select (r, .neg N) Γ Γ') (hr : r ∉ sig.unr)
      (d : CProof sig (.focusL Γ' N Δ)) :
      CProof sig (.neutral ⟨Γ, Δ⟩)
  | udl {Γ Δ} {u : sig.Z} {N} (mem : MemT (u, .neg N) Γ) (hu : u ∈ sig.unr)
      (d : CProof sig (.focusL Γ N Δ)) :
      CProof sig (.neutral ⟨Γ, Δ⟩)

/-! ### Compositional active-phase decomposition (`main.tex:704-709`) -/

/-- Pairwise concatenation of two lists of passive-context increments `(Γ_new, Δ_new)`. -/
@[expose] public def prodInc {α : Type u} {β : Type v}
    (xs ys : List (List α × List β)) : List (List α × List β) :=
  xs.flatMap (fun p ↦ ys.map (fun q ↦ (p.1 ++ q.1, p.2 ++ q.2)))

/-- Fold a list of increment lists into their combined Cartesian product. -/
@[expose] public def prodIncList {α : Type u} {β : Type v} :
    List (List (List α × List β)) → List (List α × List β)
  | [] => [([], [])]
  | xs :: xss => prodInc xs (prodIncList xss)

public theorem mem_prodInc {α : Type u} {β : Type v}
    {xs ys : List (List α × List β)} {p : List α × List β} :
    p ∈ prodInc xs ys ↔ ∃ x ∈ xs, ∃ y ∈ ys, p = (x.1 ++ y.1, x.2 ++ y.2) := by
  simp only [prodInc, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩

public theorem prodInc_cons {α : Type u} {β : Type v}
    (x : List α × List β) (xs ys : List (List α × List β)) :
    prodInc (x :: xs) ys = ys.map (fun q ↦ (x.1 ++ q.1, x.2 ++ q.2)) ++ prodInc xs ys := rfl

public theorem prodIncList_nil {α : Type u} {β : Type v} :
    prodIncList ([] : List (List (List α × List β))) = [([], [])] := rfl

public theorem prodInc_nil_left {α : Type u} {β : Type v} (ys : List (List α × List β)) :
    prodInc [] ys = [] := rfl

public theorem prodInc_nil_right {α : Type u} {β : Type v} (xs : List (List α × List β)) :
    prodInc xs [] = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simpa only [prodInc, List.flatMap_cons, List.map_nil, List.nil_append] using ih

public theorem prodInc_singleton_left {α : Type u} {β : Type v} (ys : List (List α × List β)) :
    prodInc [([], [])] ys = ys := by
  simp only [prodInc, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
  induction ys with
  | nil => rfl
  | cons y _ ih => exact congrArg (y :: ·) ih

public theorem prodInc_singleton_right {α : Type u} {β : Type v} (xs : List (List α × List β)) :
    prodInc xs [([], [])] = xs := by
  induction xs with
  | nil => rfl
  | cons x _ ih =>
      simp only [prodInc, List.flatMap_cons, List.map_cons, List.map_nil, List.append_nil,
        List.singleton_append] at ih ⊢
      exact congrArg (x :: ·) ih

public theorem prodInc_append_left {α : Type u} {β : Type v}
    (xs₁ xs₂ ys : List (List α × List β)) :
    prodInc (xs₁ ++ xs₂) ys = prodInc xs₁ ys ++ prodInc xs₂ ys :=
  List.flatMap_append

public theorem prodInc_assoc {α : Type u} {β : Type v}
    (xs ys zs : List (List α × List β)) :
    prodInc (prodInc xs ys) zs = prodInc xs (prodInc ys zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [prodInc, List.flatMap_cons, List.flatMap_append] at ih ⊢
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

/-- Elementwise permutation-preservation of `prodInc` under swapping its two factors. -/
public theorem mem_prodInc_comm {α : Type u} {β : Type v}
    {xs ys : List (List α × List β)} {p : List α × List β} (hp : p ∈ prodInc xs ys) :
    ∃ q ∈ prodInc ys xs, q.1.Perm p.1 ∧ q.2.Perm p.2 := by
  rcases mem_prodInc.mp hp with ⟨x, hx, y, hy, rfl⟩
  refine ⟨(y.1 ++ x.1, y.2 ++ x.2), mem_prodInc.mpr ⟨y, hy, x, hx, rfl⟩,
    List.perm_append_comm, List.perm_append_comm⟩

/-- Permutation invariance of `prodIncList` up to passive-context permutation. -/
public theorem mem_prodIncList_perm {α : Type u} {β : Type v}
    {l₁ l₂ : List (List (List α × List β))} (h : l₁.Perm l₂) :
    ∀ {p : List α × List β}, p ∈ prodIncList l₂ →
      ∃ q ∈ prodIncList l₁, q.1.Perm p.1 ∧ q.2.Perm p.2 := by
  induction h with
  | nil =>
      intro p hp; exact ⟨p, hp, List.Perm.refl _, List.Perm.refl _⟩
  | cons xs _ ih =>
      intro p hp
      rcases mem_prodInc.mp hp with ⟨x, hx, y, hy, rfl⟩
      rcases ih hy with ⟨q, hq, hq1, hq2⟩
      exact ⟨(x.1 ++ q.1, x.2 ++ q.2), mem_prodInc.mpr ⟨x, hx, q, hq, rfl⟩,
        hq1.append_left x.1, hq2.append_left x.2⟩
  | swap xs ys ls =>
      intro p hp
      rw [prodIncList, prodIncList, ← prodInc_assoc] at hp
      rcases mem_prodInc.mp hp with ⟨xy, hxy, z, hz, rfl⟩
      rcases mem_prodInc_comm hxy with ⟨yx, hyx, h1, h2⟩
      refine ⟨(yx.1 ++ z.1, yx.2 ++ z.2), ?_, h1.append_right z.1, h2.append_right z.2⟩
      rw [prodIncList, prodIncList, ← prodInc_assoc]
      exact mem_prodInc.mpr ⟨yx, hyx, z, hz, rfl⟩
  | trans _ _ ih₁ ih₂ =>
      intro p hp
      rcases ih₂ hp with ⟨q, hq, h1, h2⟩
      rcases ih₁ hq with ⟨r, hr, h3, h4⟩
      exact ⟨r, hr, h3.trans h1, h4.trans h2⟩

mutual
  /-- Compositional active decomposition of a single left-active `CPos` formula into passive
  context increments `(Γ_new, Δ_new)`. -/
  @[expose] public def cDecompPos (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
      CPos sig.Z PA NA →
      List (List (sig.Z × CNPlus sig.Z PA NA) × List (sig.Z × CPMinus sig.Z PA NA))
    | .atom p => [([(sig.lin, .patom p)], [])]
    | .tens P Q => prodInc (cDecompPos sig P) (cDecompPos sig Q)
    | .one => [([], [])]
    | .plus P Q => cDecompPos sig P ++ cDecompPos sig Q
    | .zero => []
    | .bang z A => [([(z, A)], [])]

  /-- Compositional active decomposition of a single right-active `CNeg` formula into passive
  context increments `(Γ_new, Δ_new)`. -/
  @[expose] public def cDecompNeg (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
      CNeg sig.Z PA NA →
      List (List (sig.Z × CNPlus sig.Z PA NA) × List (sig.Z × CPMinus sig.Z PA NA))
    | .atom n => [([], [(sig.lin, .natom n)])]
    | .with_ N M => cDecompNeg sig N ++ cDecompNeg sig M
    | .top => []
    | .par N M => prodInc (cDecompNeg sig N) (cDecompNeg sig M)
    | .bot => [([], [])]
    | .imp P N => prodInc (cDecompPos sig P) (cDecompNeg sig N)
    | .qmark z A => [([], [(z, A)])]
end

/-- Active decomposition of a single left-active `CPMinus` formula. -/
@[expose] public def cDecompL (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
    CPMinus sig.Z PA NA →
    List (List (sig.Z × CNPlus sig.Z PA NA) × List (sig.Z × CPMinus sig.Z PA NA))
  | .pos P => cDecompPos sig P
  | .natom n => [([(sig.lin, .neg (.atom n))], [])]

/-- Active decomposition of a single right-active `CNPlus` formula. -/
@[expose] public def cDecompR (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
    CNPlus sig.Z PA NA →
    List (List (sig.Z × CNPlus sig.Z PA NA) × List (sig.Z × CPMinus sig.Z PA NA))
  | .neg N => cDecompNeg sig N
  | .patom p => [([], [(sig.lin, .pos (.atom p))])]

/-- Canonical neutral sequent premises produced by actively decomposing `Γ ; Ω ⊢ Ξ ; Δ`. -/
@[expose] public def cActivePremises (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (Γ : List (sig.Z × CNPlus sig.Z PA NA)) (Ω : List (CPMinus sig.Z PA NA))
    (Ξ : List (CNPlus sig.Z PA NA)) (Δ : List (sig.Z × CPMinus sig.Z PA NA)) :
    List (CNeutral sig PA NA) :=
  (prodIncList (Ω.map (cDecompL sig) ++ Ξ.map (cDecompR sig))).map
    (fun p ↦ ⟨Γ ++ p.1, Δ ++ p.2⟩)

public theorem cDecompR_patom (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} (p : PA) :
    cDecompR sig (.patom p : CNPlus sig.Z PA NA) = [([], [(sig.lin, .pos (.atom p))])] := rfl

/-- Helper expressing `cActivePremises` with empty active zones. -/
public theorem cActivePremises_nil (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (Γ : List (sig.Z × CNPlus sig.Z PA NA)) (Δ : List (sig.Z × CPMinus sig.Z PA NA)) :
    cActivePremises sig Γ [] [] Δ = [⟨Γ, Δ⟩] := by
  show cActivePremises sig Γ [] [] Δ = [⟨Γ, Δ⟩]
  simp only [cActivePremises, List.map_nil, List.append_nil, prodIncList, List.map_cons]

/-- Helper expressing `cActivePremises` for a single left-active formula `A`. -/
public theorem cActivePremises_singleL (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (Γ : List (sig.Z × CNPlus sig.Z PA NA)) (A : CPMinus sig.Z PA NA)
    (Δ : List (sig.Z × CPMinus sig.Z PA NA)) :
    cActivePremises sig Γ [A] [] Δ =
      (cDecompL sig A).map (fun p ↦ ⟨Γ ++ p.1, Δ ++ p.2⟩) := by
  show cActivePremises sig Γ [A] [] Δ = (cDecompL sig A).map (fun p ↦ ⟨Γ ++ p.1, Δ ++ p.2⟩)
  simp only [cActivePremises, List.map_cons, List.map_nil, List.append_nil, prodIncList,
    prodInc_singleton_right]

/-- Helper expressing `cActivePremises` for a single right-active formula `A`. -/
public theorem cActivePremises_singleR (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (Γ : List (sig.Z × CNPlus sig.Z PA NA)) (A : CNPlus sig.Z PA NA)
    (Δ : List (sig.Z × CPMinus sig.Z PA NA)) :
    cActivePremises sig Γ [] [A] Δ =
      (cDecompR sig A).map (fun p ↦ ⟨Γ ++ p.1, Δ ++ p.2⟩) := by
  show cActivePremises sig Γ [] [A] Δ = (cDecompR sig A).map (fun p ↦ ⟨Γ ++ p.1, Δ ++ p.2⟩)
  simp only [cActivePremises, List.map_nil, List.nil_append, List.map_cons, prodIncList,
    prodInc_singleton_right]

/-! ### Classical focused phases and synthetic inference rules (`main.tex:672-715`) -/

mutual
  /-- Focused right-phase derivation tree (`Γ ⊢ [P] ; Δ`) ending at axioms or `!_z R`. -/
  public inductive CFocusR (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
      List (sig.Z × CNPlus sig.Z PA NA) → CPos sig.Z PA NA →
      List (sig.Z × CPMinus sig.Z PA NA) → Type (max u v w)
    | pr {Γ Γ' Δ} {z : sig.Z} {p : PA}
        (sel : Select (z, .patom p) Γ Γ') (hΓ : AllUnr sig.unr Γ') (hΔ : AllUnr sig.unr Δ) :
        CFocusR sig Γ (.atom p) Δ
    | tensR {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂} {P Q}
        (spL : CtxSplit sig.unr Γ Γ₁ Γ₂) (spR : CtxSplit sig.unr Δ Δ₁ Δ₂)
        (d₁ : CFocusR sig Γ₁ P Δ₁) (d₂ : CFocusR sig Γ₂ Q Δ₂) :
        CFocusR sig Γ (.tens P Q) Δ
    | oneR {Γ Δ} (hΓ : AllUnr sig.unr Γ) (hΔ : AllUnr sig.unr Δ) :
        CFocusR sig Γ .one Δ
    | plusR₁ {Γ Δ} {P Q} (d : CFocusR sig Γ P Δ) :
        CFocusR sig Γ (.plus P Q) Δ
    | plusR₂ {Γ Δ} {P Q} (d : CFocusR sig Γ Q Δ) :
        CFocusR sig Γ (.plus P Q) Δ
    | bangR {Γ Δ} {z : sig.Z} {A}
        (hΓ : ∀ x ∈ Γ, sig.preorder.le z x.1) (hΔ : ∀ y ∈ Δ, sig.preorder.le z y.1) :
        CFocusR sig Γ (.bang z A) Δ

  /-- Focused left-phase derivation tree (`Γ ; [N] ⊢ Δ`) ending at axioms or `?_z L`. -/
  public inductive CFocusL (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
      List (sig.Z × CNPlus sig.Z PA NA) → CNeg sig.Z PA NA →
      List (sig.Z × CPMinus sig.Z PA NA) → Type (max u v w)
    | nl {Γ Δ Δ'} {z : sig.Z} {n : NA}
        (sel : Select (z, .natom n) Δ Δ') (hΓ : AllUnr sig.unr Γ) (hΔ : AllUnr sig.unr Δ') :
        CFocusL sig Γ (.atom n) Δ
    | withL₁ {Γ Δ} {N M} (d : CFocusL sig Γ N Δ) :
        CFocusL sig Γ (.with_ N M) Δ
    | withL₂ {Γ Δ} {N M} (d : CFocusL sig Γ M Δ) :
        CFocusL sig Γ (.with_ N M) Δ
    | parL {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂} {N M}
        (spL : CtxSplit sig.unr Γ Γ₁ Γ₂) (spR : CtxSplit sig.unr Δ Δ₁ Δ₂)
        (d₁ : CFocusL sig Γ₁ N Δ₁) (d₂ : CFocusL sig Γ₂ M Δ₂) :
        CFocusL sig Γ (.par N M) Δ
    | botL {Γ Δ} (hΓ : AllUnr sig.unr Γ) (hΔ : AllUnr sig.unr Δ) :
        CFocusL sig Γ .bot Δ
    | impL {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂} {P M}
        (spL : CtxSplit sig.unr Γ Γ₁ Γ₂) (spR : CtxSplit sig.unr Δ Δ₁ Δ₂)
        (d₁ : CFocusR sig Γ₁ P Δ₁) (d₂ : CFocusL sig Γ₂ M Δ₂) :
        CFocusL sig Γ (.imp P M) Δ
    | qmarkL {Γ Δ} {z : sig.Z} {A}
        (hΓ : ∀ x ∈ Γ, sig.preorder.le z x.1) (hΔ : ∀ y ∈ Δ, sig.preorder.le z y.1) :
        CFocusL sig Γ (.qmark z A) Δ
end

mutual
  /-- Neutral sequent premises of a classical right-focus phase. -/
  @[expose] public def CFocusR.premises {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w} :
      {Γ : List (sig.Z × CNPlus sig.Z PA NA)} → {P : CPos sig.Z PA NA} →
      {Δ : List (sig.Z × CPMinus sig.Z PA NA)} → CFocusR sig Γ P Δ →
      List (CNeutral sig PA NA)
    | _, _, _, .pr _ _ _ => []
    | _, _, _, .tensR _ _ d₁ d₂ => d₁.premises ++ d₂.premises
    | _, _, _, .oneR _ _ => []
    | _, _, _, .plusR₁ d => d.premises
    | _, _, _, .plusR₂ d => d.premises
    | Γ, .bang _ A, Δ, .bangR _ _ => cActivePremises sig Γ [] [A] Δ

  /-- Neutral sequent premises of a classical left-focus phase. -/
  @[expose] public def CFocusL.premises {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w} :
      {Γ : List (sig.Z × CNPlus sig.Z PA NA)} → {N : CNeg sig.Z PA NA} →
      {Δ : List (sig.Z × CPMinus sig.Z PA NA)} → CFocusL sig Γ N Δ →
      List (CNeutral sig PA NA)
    | _, _, _, .nl _ _ _ => []
    | _, _, _, .withL₁ d => d.premises
    | _, _, _, .withL₂ d => d.premises
    | _, _, _, .parL _ _ d₁ d₂ => d₁.premises ++ d₂.premises
    | _, _, _, .botL _ _ => []
    | _, _, _, .impL _ _ d₁ d₂ => d₁.premises ++ d₂.premises
    | Γ, .qmark _ A, Δ, .qmarkL _ _ => cActivePremises sig Γ [A] [] Δ
end

/-- Classical synthetic inference rule (bipole) concluding a neutral sequent `S`: one decision
rule (`rdr`, `udr`, `rdl`, or `udl`) followed by a complete focused phase (`main.tex:672-715`). -/
public inductive CSynthRule (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
    CNeutral sig PA NA → Type (max u v w)
  | rdr {Γ Δ Δ'} {r : sig.Z} {P} (sel : Select (r, .pos P) Δ Δ') (hr : r ∉ sig.unr)
      (d : CFocusR sig Γ P Δ') :
      CSynthRule sig ⟨Γ, Δ⟩
  | udr {Γ Δ} {u : sig.Z} {P} (mem : MemT (u, .pos P) Δ) (hu : u ∈ sig.unr)
      (d : CFocusR sig Γ P Δ) :
      CSynthRule sig ⟨Γ, Δ⟩
  | rdl {Γ Γ' Δ} {r : sig.Z} {N} (sel : Select (r, .neg N) Γ Γ') (hr : r ∉ sig.unr)
      (d : CFocusL sig Γ' N Δ) :
      CSynthRule sig ⟨Γ, Δ⟩
  | udl {Γ Δ} {u : sig.Z} {N} (mem : MemT (u, .neg N) Γ) (hu : u ∈ sig.unr)
      (d : CFocusL sig Γ N Δ) :
      CSynthRule sig ⟨Γ, Δ⟩

/-- Neutral sequent premises of a classical synthetic inference rule. -/
@[expose] public def CSynthRule.premises {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w} :
    {S : CNeutral sig PA NA} → CSynthRule sig S → List (CNeutral sig PA NA)
  | _, .rdr _ _ d => d.premises
  | _, .udr _ _ d => d.premises
  | _, .rdl _ _ d => d.premises
  | _, .udl _ _ d => d.premises

/-- Closed classical synthetic proof. -/
public abbrev CSynthProof (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (S : CNeutral sig PA NA) : Type (max u v w) :=
  SynthProof (CSynthRule sig) CSynthRule.premises S

/-- Partial (open) classical synthetic derivation. -/
public abbrev CSynthPartialDeriv (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (S : CNeutral sig PA NA) : Type (max u v w) :=
  SynthPartialDeriv (CSynthRule sig) CSynthRule.premises S

/-! ### Tracked permutation transport on classical focused phases and synthetic rules -/

section CPermTransport

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

mutual
  /-- Transport `CFocusR` forward along tracked permutations of `Γ` and `Δ`. -/
  @[expose] public def CFocusR.permFwd :
      {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)} → {P : CPos sig.Z PA NA} →
      {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)} →
      PermT Γ₁ Γ₂ → PermT Δ₁ Δ₂ → CFocusR sig Γ₁ P Δ₁ → CFocusR sig Γ₂ P Δ₂
    | _, _, _, _, _, pL, pR, .pr sel hΓ hΔ =>
        let r := Select.permFwd pL sel
        .pr r.sel (AllUnr.of_perm r.perm.toPerm hΓ) (AllUnr.of_perm pR.toPerm hΔ)
    | _, _, _, _, _, pL, pR, .tensR spL spR d₁ d₂ =>
        let rL := CtxSplit.permFwd pL spL
        let rR := CtxSplit.permFwd pR spR
        .tensR rL.split rR.split (d₁.permFwd rL.permLeft rR.permLeft)
          (d₂.permFwd rL.permRight rR.permRight)
    | _, _, _, _, _, pL, pR, .oneR hΓ hΔ =>
        .oneR (AllUnr.of_perm pL.toPerm hΓ) (AllUnr.of_perm pR.toPerm hΔ)
    | _, _, _, _, _, pL, pR, .plusR₁ d => .plusR₁ (d.permFwd pL pR)
    | _, _, _, _, _, pL, pR, .plusR₂ d => .plusR₂ (d.permFwd pL pR)
    | _, _, _, _, _, pL, pR, .bangR hΓ hΔ =>
        .bangR (fun x hx ↦ hΓ x (pL.mem_iff.mpr hx)) (fun y hy ↦ hΔ y (pR.mem_iff.mpr hy))

  /-- Transport `CFocusL` forward along tracked permutations of `Γ` and `Δ`. -/
  @[expose] public def CFocusL.permFwd :
      {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)} → {N : CNeg sig.Z PA NA} →
      {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)} →
      PermT Γ₁ Γ₂ → PermT Δ₁ Δ₂ → CFocusL sig Γ₁ N Δ₁ → CFocusL sig Γ₂ N Δ₂
    | _, _, _, _, _, pL, pR, .nl sel hΓ hΔ =>
        let r := Select.permFwd pR sel
        .nl r.sel (AllUnr.of_perm pL.toPerm hΓ) (AllUnr.of_perm r.perm.toPerm hΔ)
    | _, _, _, _, _, pL, pR, .withL₁ d => .withL₁ (d.permFwd pL pR)
    | _, _, _, _, _, pL, pR, .withL₂ d => .withL₂ (d.permFwd pL pR)
    | _, _, _, _, _, pL, pR, .parL spL spR d₁ d₂ =>
        let rL := CtxSplit.permFwd pL spL
        let rR := CtxSplit.permFwd pR spR
        .parL rL.split rR.split (d₁.permFwd rL.permLeft rR.permLeft)
          (d₂.permFwd rL.permRight rR.permRight)
    | _, _, _, _, _, pL, pR, .botL hΓ hΔ =>
        .botL (AllUnr.of_perm pL.toPerm hΓ) (AllUnr.of_perm pR.toPerm hΔ)
    | _, _, _, _, _, pL, pR, .impL spL spR d₁ d₂ =>
        let rL := CtxSplit.permFwd pL spL
        let rR := CtxSplit.permFwd pR spR
        .impL rL.split rR.split (d₁.permFwd rL.permLeft rR.permLeft)
          (d₂.permFwd rL.permRight rR.permRight)
    | _, _, _, _, _, pL, pR, .qmarkL hΓ hΔ =>
        .qmarkL (fun x hx ↦ hΓ x (pL.mem_iff.mpr hx)) (fun y hy ↦ hΔ y (pR.mem_iff.mpr hy))
end

private theorem pr_eq_of_sigma {Γ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ : List (sig.Z × CPMinus sig.Z PA NA)} {z : sig.Z} {p : PA}
    {Γ₁' Γ₂' : List (sig.Z × CNPlus sig.Z PA NA)}
    {s₁ : Select (z, CNPlus.patom p) Γ Γ₁'} {s₂ : Select (z, CNPlus.patom p) Γ Γ₂'}
    {h₁ : AllUnr sig.unr Γ₁'} {h₂ : AllUnr sig.unr Γ₂'} {hΔ₁ hΔ₂ : AllUnr sig.unr Δ}
    (h : (⟨Γ₁', s₁⟩ : Σ l', Select (z, CNPlus.patom p) Γ l') = ⟨Γ₂', s₂⟩) :
    CFocusR.pr s₁ h₁ hΔ₁ = CFocusR.pr s₂ h₂ hΔ₂ := by
  cases h; rfl

private theorem nl_eq_of_sigma {Γ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ : List (sig.Z × CPMinus sig.Z PA NA)} {z : sig.Z} {n : NA}
    {Δ₁' Δ₂' : List (sig.Z × CPMinus sig.Z PA NA)}
    {s₁ : Select (z, CPMinus.natom n) Δ Δ₁'} {s₂ : Select (z, CPMinus.natom n) Δ Δ₂'}
    {hΓ₁ hΓ₂ : AllUnr sig.unr Γ} {h₁ : AllUnr sig.unr Δ₁'} {h₂ : AllUnr sig.unr Δ₂'}
    (h : (⟨Δ₁', s₁⟩ : Σ l', Select (z, CPMinus.natom n) Δ l') = ⟨Δ₂', s₂⟩) :
    CFocusL.nl s₁ hΓ₁ h₁ = CFocusL.nl s₂ hΓ₂ h₂ := by
  cases h; rfl

private theorem tensR_perm_roundtrip_aux {Γ Δ : List _} {P Q : CPos sig.Z PA NA}
    {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : List _}
    {spL₁ : CtxSplit sig.unr Γ a₁ b₁} {spL₂ : CtxSplit sig.unr Γ a₂ b₂}
    {spR₁ : CtxSplit sig.unr Δ c₁ d₁} {spR₂ : CtxSplit sig.unr Δ c₂ d₂}
    {al₁ bl₁ cl₁ dl₁ : List _}
    {pL₁ : PermT al₁ a₁} {pL₂ : PermT al₁ a₂} {qL₁ : PermT bl₁ b₁} {qL₂ : PermT bl₁ b₂}
    {pR₁ : PermT cl₁ c₁} {pR₂ : PermT cl₁ c₂} {qR₁ : PermT dl₁ d₁} {qR₂ : PermT dl₁ d₂}
    (hL : (⟨a₁, b₁, spL₁, pL₁, qL₁⟩ :
      Σ a b, CtxSplit sig.unr Γ a b × PermT al₁ a × PermT bl₁ b) = ⟨a₂, b₂, spL₂, pL₂, qL₂⟩)
    (hR : (⟨c₁, d₁, spR₁, pR₁, qR₁⟩ :
      Σ c d, CtxSplit sig.unr Δ c d × PermT cl₁ c × PermT dl₁ d) = ⟨c₂, d₂, spR₂, pR₂, qR₂⟩)
    {x₁ : CFocusR sig al₁ P cl₁} {x₂ : CFocusR sig bl₁ Q dl₁}
    {y₁ : CFocusR sig a₂ P c₂} {y₂ : CFocusR sig b₂ Q d₂}
    (hx₁ : x₁.permFwd pL₂ pR₂ = y₁) (hx₂ : x₂.permFwd qL₂ qR₂ = y₂) :
    CFocusR.tensR spL₁ spR₁ (x₁.permFwd pL₁ pR₁) (x₂.permFwd qL₁ qR₁) =
      CFocusR.tensR spL₂ spR₂ y₁ y₂ := by
  cases hL; cases hR; rw [hx₁, hx₂]

private theorem parL_perm_roundtrip_aux {Γ Δ : List _} {N M : CNeg sig.Z PA NA}
    {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : List _}
    {spL₁ : CtxSplit sig.unr Γ a₁ b₁} {spL₂ : CtxSplit sig.unr Γ a₂ b₂}
    {spR₁ : CtxSplit sig.unr Δ c₁ d₁} {spR₂ : CtxSplit sig.unr Δ c₂ d₂}
    {al₁ bl₁ cl₁ dl₁ : List _}
    {pL₁ : PermT al₁ a₁} {pL₂ : PermT al₁ a₂} {qL₁ : PermT bl₁ b₁} {qL₂ : PermT bl₁ b₂}
    {pR₁ : PermT cl₁ c₁} {pR₂ : PermT cl₁ c₂} {qR₁ : PermT dl₁ d₁} {qR₂ : PermT dl₁ d₂}
    (hL : (⟨a₁, b₁, spL₁, pL₁, qL₁⟩ :
      Σ a b, CtxSplit sig.unr Γ a b × PermT al₁ a × PermT bl₁ b) = ⟨a₂, b₂, spL₂, pL₂, qL₂⟩)
    (hR : (⟨c₁, d₁, spR₁, pR₁, qR₁⟩ :
      Σ c d, CtxSplit sig.unr Δ c d × PermT cl₁ c × PermT dl₁ d) = ⟨c₂, d₂, spR₂, pR₂, qR₂⟩)
    {x₁ : CFocusL sig al₁ N cl₁} {x₂ : CFocusL sig bl₁ M dl₁}
    {y₁ : CFocusL sig a₂ N c₂} {y₂ : CFocusL sig b₂ M d₂}
    (hx₁ : x₁.permFwd pL₂ pR₂ = y₁) (hx₂ : x₂.permFwd qL₂ qR₂ = y₂) :
    CFocusL.parL spL₁ spR₁ (x₁.permFwd pL₁ pR₁) (x₂.permFwd qL₁ qR₁) =
      CFocusL.parL spL₂ spR₂ y₁ y₂ := by
  cases hL; cases hR; rw [hx₁, hx₂]

private theorem impL_perm_roundtrip_aux {Γ Δ : List _} {P : CPos sig.Z PA NA} {M : CNeg sig.Z PA NA}
    {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : List _}
    {spL₁ : CtxSplit sig.unr Γ a₁ b₁} {spL₂ : CtxSplit sig.unr Γ a₂ b₂}
    {spR₁ : CtxSplit sig.unr Δ c₁ d₁} {spR₂ : CtxSplit sig.unr Δ c₂ d₂}
    {al₁ bl₁ cl₁ dl₁ : List _}
    {pL₁ : PermT al₁ a₁} {pL₂ : PermT al₁ a₂} {qL₁ : PermT bl₁ b₁} {qL₂ : PermT bl₁ b₂}
    {pR₁ : PermT cl₁ c₁} {pR₂ : PermT cl₁ c₂} {qR₁ : PermT dl₁ d₁} {qR₂ : PermT dl₁ d₂}
    (hL : (⟨a₁, b₁, spL₁, pL₁, qL₁⟩ :
      Σ a b, CtxSplit sig.unr Γ a b × PermT al₁ a × PermT bl₁ b) = ⟨a₂, b₂, spL₂, pL₂, qL₂⟩)
    (hR : (⟨c₁, d₁, spR₁, pR₁, qR₁⟩ :
      Σ c d, CtxSplit sig.unr Δ c d × PermT cl₁ c × PermT dl₁ d) = ⟨c₂, d₂, spR₂, pR₂, qR₂⟩)
    {x₁ : CFocusR sig al₁ P cl₁} {x₂ : CFocusL sig bl₁ M dl₁}
    {y₁ : CFocusR sig a₂ P c₂} {y₂ : CFocusL sig b₂ M d₂}
    (hx₁ : x₁.permFwd pL₂ pR₂ = y₁) (hx₂ : x₂.permFwd qL₂ qR₂ = y₂) :
    CFocusL.impL spL₁ spR₁ (x₁.permFwd pL₁ pR₁) (x₂.permFwd qL₁ qR₁) =
      CFocusL.impL spL₂ spR₂ y₁ y₂ := by
  cases hL; cases hR; rw [hx₁, hx₂]

mutual
  /-- Round-trip identity for `CFocusR.permFwd`. -/
  public theorem CFocusR.permFwd_symm :
      ∀ {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)} {P : CPos sig.Z PA NA}
        {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
        (pL : PermT Γ₁ Γ₂) (pR : PermT Δ₁ Δ₂) (d : CFocusR sig Γ₁ P Δ₁),
        (d.permFwd pL pR).permFwd pL.symm pR.symm = d
    | _, _, _, _, _, pL, _, .pr sel _ _ => by
        simp only [CFocusR.permFwd]
        exact pr_eq_of_sigma (Select.permFwd_symm_sigma pL sel)
    | _, _, _, _, _, pL, pR, .tensR spL spR d₁ d₂ => by
        simp only [CFocusR.permFwd]
        exact tensR_perm_roundtrip_aux (CtxSplit.permFwd_symm_bundle pL spL)
          (CtxSplit.permFwd_symm_bundle pR spR)
          (d₁.permFwd_symm _ _) (d₂.permFwd_symm _ _)
    | _, _, _, _, _, _, _, .oneR _ _ => by simp only [CFocusR.permFwd]
    | _, _, _, _, _, pL, pR, .plusR₁ d => by
        simp only [CFocusR.permFwd, d.permFwd_symm pL pR]
    | _, _, _, _, _, pL, pR, .plusR₂ d => by
        simp only [CFocusR.permFwd, d.permFwd_symm pL pR]
    | _, _, _, _, _, _, _, .bangR _ _ => by simp only [CFocusR.permFwd]

  /-- Round-trip identity for `CFocusL.permFwd`. -/
  public theorem CFocusL.permFwd_symm :
      ∀ {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)} {N : CNeg sig.Z PA NA}
        {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
        (pL : PermT Γ₁ Γ₂) (pR : PermT Δ₁ Δ₂) (d : CFocusL sig Γ₁ N Δ₁),
        (d.permFwd pL pR).permFwd pL.symm pR.symm = d
    | _, _, _, _, _, _, pR, .nl sel _ _ => by
        simp only [CFocusL.permFwd]
        exact nl_eq_of_sigma (Select.permFwd_symm_sigma pR sel)
    | _, _, _, _, _, pL, pR, .withL₁ d => by
        simp only [CFocusL.permFwd, d.permFwd_symm pL pR]
    | _, _, _, _, _, pL, pR, .withL₂ d => by
        simp only [CFocusL.permFwd, d.permFwd_symm pL pR]
    | _, _, _, _, _, pL, pR, .parL spL spR d₁ d₂ => by
        simp only [CFocusL.permFwd]
        exact parL_perm_roundtrip_aux (CtxSplit.permFwd_symm_bundle pL spL)
          (CtxSplit.permFwd_symm_bundle pR spR)
          (d₁.permFwd_symm _ _) (d₂.permFwd_symm _ _)
    | _, _, _, _, _, _, _, .botL _ _ => by simp only [CFocusL.permFwd]
    | _, _, _, _, _, pL, pR, .impL spL spR d₁ d₂ => by
        simp only [CFocusL.permFwd]
        exact impL_perm_roundtrip_aux (CtxSplit.permFwd_symm_bundle pL spL)
          (CtxSplit.permFwd_symm_bundle pR spR)
          (d₁.permFwd_symm _ _) (d₂.permFwd_symm _ _)
    | _, _, _, _, _, _, _, .qmarkL _ _ => by simp only [CFocusL.permFwd]
end

/-- Pointwise tracked permutation on `cActivePremises` induced by passive-context permutations. -/
@[expose] public def cActivePremisesPermRel
    {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)} {Ω : List (CPMinus sig.Z PA NA)}
    {Ξ : List (CNPlus sig.Z PA NA)} {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    (pL : PermT Γ₁ Γ₂) (pR : PermT Δ₁ Δ₂) :
    Forall₂T CNeutralPermT (cActivePremises sig Γ₁ Ω Ξ Δ₁) (cActivePremises sig Γ₂ Ω Ξ Δ₂) := by
  dsimp only [cActivePremises]
  generalize prodIncList (Ω.map (cDecompL sig) ++ Ξ.map (cDecompR sig)) = ps
  induction ps with
  | nil => exact .nil
  | cons q _ ih => exact .cons (pL.appendRight q.1, pR.appendRight q.2) ih

mutual
  /-- Premise-list correspondence for `CFocusR.permFwd`. -/
  @[expose] public def CFocusR.permFwdPremRel :
      {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)} → {P : CPos sig.Z PA NA} →
      {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)} →
      (pL : PermT Γ₁ Γ₂) → (pR : PermT Δ₁ Δ₂) → (d : CFocusR sig Γ₁ P Δ₁) →
      Forall₂T CNeutralPermT d.premises (d.permFwd pL pR).premises
    | _, _, _, _, _, _, _, .pr _ _ _ => .nil
    | _, _, _, _, _, pL, pR, .tensR spL spR d₁ d₂ => by
        simp only [CFocusR.permFwd, CFocusR.premises]
        exact (d₁.permFwdPremRel _ _).append (d₂.permFwdPremRel _ _)
    | _, _, _, _, _, _, _, .oneR _ _ => .nil
    | _, _, _, _, _, pL, pR, .plusR₁ d => by
        simpa only [CFocusR.permFwd, CFocusR.premises] using d.permFwdPremRel pL pR
    | _, _, _, _, _, pL, pR, .plusR₂ d => by
        simpa only [CFocusR.permFwd, CFocusR.premises] using d.permFwdPremRel pL pR
    | _, _, _, _, _, pL, pR, .bangR _ _ => by
        simpa only [CFocusR.permFwd, CFocusR.premises] using cActivePremisesPermRel pL pR

  /-- Premise-list correspondence for `CFocusL.permFwd`. -/
  @[expose] public def CFocusL.permFwdPremRel :
      {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)} → {N : CNeg sig.Z PA NA} →
      {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)} →
      (pL : PermT Γ₁ Γ₂) → (pR : PermT Δ₁ Δ₂) → (d : CFocusL sig Γ₁ N Δ₁) →
      Forall₂T CNeutralPermT d.premises (d.permFwd pL pR).premises
    | _, _, _, _, _, _, _, .nl _ _ _ => .nil
    | _, _, _, _, _, pL, pR, .withL₁ d => by
        simpa only [CFocusL.permFwd, CFocusL.premises] using d.permFwdPremRel pL pR
    | _, _, _, _, _, pL, pR, .withL₂ d => by
        simpa only [CFocusL.permFwd, CFocusL.premises] using d.permFwdPremRel pL pR
    | _, _, _, _, _, pL, pR, .parL spL spR d₁ d₂ => by
        simp only [CFocusL.permFwd, CFocusL.premises]
        exact (d₁.permFwdPremRel _ _).append (d₂.permFwdPremRel _ _)
    | _, _, _, _, _, _, _, .botL _ _ => .nil
    | _, _, _, _, _, pL, pR, .impL spL spR d₁ d₂ => by
        simp only [CFocusL.permFwd, CFocusL.premises]
        exact (d₁.permFwdPremRel _ _).append (d₂.permFwdPremRel _ _)
    | _, _, _, _, _, pL, pR, .qmarkL _ _ => by
        simpa only [CFocusL.permFwd, CFocusL.premises] using cActivePremisesPermRel pL pR
end

/-- Transport a classical synthetic rule across a tracked neutral-sequent permutation. -/
@[expose] public def CSynthRule.permFwd {S₁ S₂ : CNeutral sig PA NA}
    (π : CNeutralPermT S₁ S₂) : CSynthRule sig S₁ → CSynthRule sig S₂
  | .rdr sel hr d =>
      let r := Select.permFwd π.2 sel
      .rdr r.sel hr (d.permFwd π.1 r.perm)
  | .udr mem hu d => .udr (MemT.permFwd π.2 mem) hu (d.permFwd π.1 π.2)
  | .rdl sel hr d =>
      let r := Select.permFwd π.1 sel
      .rdl r.sel hr (d.permFwd r.perm π.2)
  | .udl mem hu d => .udl (MemT.permFwd π.1 mem) hu (d.permFwd π.1 π.2)

/-- Premises of an `rdr` synthetic rule equal the premises of its focused derivation. -/
public theorem CSynthRule.premises_rdr {Γ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ Δ' : List (sig.Z × CPMinus sig.Z PA NA)} {r : sig.Z} {P : CPos sig.Z PA NA}
    (sel : Select (r, .pos P) Δ Δ') (hr : r ∉ sig.unr) (d : CFocusR sig Γ P Δ') :
    (CSynthRule.rdr sel hr d).premises = d.premises := rfl

/-- Premises of a `bangR` right-focused derivation equal the corresponding active premises. -/
public theorem CFocusR.premises_bangR {Γ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ : List (sig.Z × CPMinus sig.Z PA NA)} {z : sig.Z} {A : CNPlus sig.Z PA NA}
    (hΓ : ∀ x ∈ Γ, sig.preorder.le z x.1) (hΔ : ∀ y ∈ Δ, sig.preorder.le z y.1) :
    (CFocusR.bangR (A := A) hΓ hΔ).premises = cActivePremises sig Γ [] [A] Δ := rfl

private theorem rdr_perm_roundtrip_aux {Γ₁ Γ₂ Δ Δ₁' Δ₂' Δmid : List _} {r : sig.Z}
    {P : CPos sig.Z PA NA} {s₁ : Select (r, .pos P) Δ Δ₁'} {s₂ : Select (r, .pos P) Δ Δ₂'}
    {hr : r ∉ sig.unr} {pR₁ : PermT Δmid Δ₁'} {pR₂ : PermT Δmid Δ₂'}
    (h : (⟨Δ₁', s₁, pR₁⟩ : Σ r', Select (r, .pos P) Δ r' × PermT Δmid r') = ⟨Δ₂', s₂, pR₂⟩)
    {pL : PermT Γ₂ Γ₁} {x : CFocusR sig Γ₂ P Δmid} {y : CFocusR sig Γ₁ P Δ₂'}
    (hx : x.permFwd pL pR₂ = y) :
    CSynthRule.rdr s₁ hr (x.permFwd pL pR₁) = CSynthRule.rdr s₂ hr y := by
  cases h; rw [hx]

private theorem rdl_perm_roundtrip_aux {Γ Γ₁' Γ₂' Γmid Δ₁ Δ₂ : List _} {r : sig.Z}
    {N : CNeg sig.Z PA NA} {s₁ : Select (r, .neg N) Γ Γ₁'} {s₂ : Select (r, .neg N) Γ Γ₂'}
    {hr : r ∉ sig.unr} {pL₁ : PermT Γmid Γ₁'} {pL₂ : PermT Γmid Γ₂'}
    (h : (⟨Γ₁', s₁, pL₁⟩ : Σ r', Select (r, .neg N) Γ r' × PermT Γmid r') = ⟨Γ₂', s₂, pL₂⟩)
    {pR : PermT Δ₂ Δ₁} {x : CFocusL sig Γmid N Δ₂} {y : CFocusL sig Γ₂' N Δ₁}
    (hx : x.permFwd pL₂ pR = y) :
    CSynthRule.rdl s₁ hr (x.permFwd pL₁ pR) = CSynthRule.rdl s₂ hr y := by
  cases h; rw [hx]

/-- Round-trip identity for `CSynthRule.permFwd`. -/
public theorem CSynthRule.permFwd_symm {S₁ S₂ : CNeutral sig PA NA}
    (π : CNeutralPermT S₁ S₂) (r : CSynthRule sig S₁) :
    (r.permFwd π).permFwd (π.1.symm, π.2.symm) = r := by
  cases r with
  | rdr sel hr d =>
      simp only [CSynthRule.permFwd]
      exact rdr_perm_roundtrip_aux (Select.permFwd_symm_bundle π.2 sel) (d.permFwd_symm _ _)
  | udr mem hu d =>
      simp only [CSynthRule.permFwd, MemT.permFwd_symm, d.permFwd_symm]
  | rdl sel hr d =>
      simp only [CSynthRule.permFwd]
      exact rdl_perm_roundtrip_aux (Select.permFwd_symm_bundle π.1 sel) (d.permFwd_symm _ _)
  | udl mem hu d =>
      simp only [CSynthRule.permFwd, MemT.permFwd_symm, d.permFwd_symm]

/-- Bijection on classical synthetic rules induced by a tracked passive-context permutation. -/
@[expose] public def cSynthRulePermEquiv {S₁ S₂ : CNeutral sig PA NA}
    (π : CNeutralPermT S₁ S₂) : CSynthRule sig S₁ ≃ CSynthRule sig S₂ where
  toFun := CSynthRule.permFwd π
  invFun := CSynthRule.permFwd (π.1.symm, π.2.symm)
  left_inv := CSynthRule.permFwd_symm π
  right_inv r := by
    have h := CSynthRule.permFwd_symm (π.1.symm, π.2.symm) r
    simpa only [PermT.symm_symm] using h

/-- Premise-list correspondence for `cSynthRulePermEquiv`. -/
@[expose] public def cSynthRulePermEquivPremRel {S₁ S₂ : CNeutral sig PA NA}
    (π : CNeutralPermT S₁ S₂) (r : CSynthRule sig S₁) :
    Forall₂T CNeutralPermT r.premises (cSynthRulePermEquiv π r).premises := by
  cases r with
  | rdr sel _ d => exact d.permFwdPremRel π.1 (Select.permFwd π.2 sel).perm
  | udr _ _ d => exact d.permFwdPremRel π.1 π.2
  | rdl sel _ d => exact d.permFwdPremRel (Select.permFwd π.1 sel).perm π.2
  | udl _ _ d => exact d.permFwdPremRel π.1 π.2

/-- Transport a closed classical synthetic proof across a tracked passive-context permutation. -/
@[expose] public def cSynthProofPerm {S₁ S₂ : CNeutral sig PA NA}
    (π : CNeutralPermT S₁ S₂) (d : CSynthProof sig S₁) : CSynthProof sig S₂ :=
  focallyAdequateOpenToTarget
    (fa := ⟨fun _ ↦ Equiv.refl _,
      fun _ ↦ Forall₂T.ofEq (fun (S : CNeutral sig PA NA) ↦ (PermT.refl S.left, PermT.refl S.right))
        (List.map_id _)⟩)
    (tr := fun p ↦ cSynthRulePermEquiv p)
    (trPrem := fun p r ↦ cSynthRulePermEquivPremRel p r)
    (rTrans := fun p q ↦ (PermT.trans p.1 q.1, PermT.trans p.2 q.2))
    π d

/-- Lift a `List.Perm` on passive contexts into a `PermT` (classically). -/
public theorem exists_permT_of_perm {α : Type u} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    Nonempty (PermT l₁ l₂) := by
  induction h with
  | nil => exact ⟨.nil⟩
  | cons x _ ih => exact ih.elim fun p ↦ ⟨.cons x p⟩
  | swap x y l => exact ⟨.swap x y l⟩
  | trans _ _ ih₁ ih₂ => exact ih₁.elim fun p₁ ↦ ih₂.elim fun p₂ ↦ ⟨.trans p₁ p₂⟩

/-- Derivability of classical synthetic proofs is invariant under Mathlib `List.Perm`. -/
public theorem cSynthProof_nonempty_of_perm {S₁ S₂ : CNeutral sig PA NA}
    (hL : S₁.left.Perm S₂.left) (hR : S₁.right.Perm S₂.right)
    (h : Nonempty (CSynthProof sig S₁)) : Nonempty (CSynthProof sig S₂) :=
  (exists_permT_of_perm hL).elim fun pL ↦
    (exists_permT_of_perm hR).elim fun pR ↦
      h.elim fun d ↦ ⟨cSynthProofPerm (pL, pR) d⟩

end CPermTransport

/-! ### Exact equivalence between raw Figure 1 `CProof` and synthetic `CSynthProof` -/

section CProofEquiv

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

mutual
  private theorem cActive_of_cDecompPos :
      (P : CPos sig.Z PA NA) →
      ∀ {Γ Ω Ξ Δ},
        (∀ p ∈ cDecompPos sig P, Nonempty (CProof sig (.active (Γ ++ p.1) Ω Ξ (Δ ++ p.2)))) →
        Nonempty (CProof sig (.active Γ (.pos P :: Ω) Ξ Δ))
    | .atom p, Γ, Ω, Ξ, Δ, h => by
        have hd := h _ List.mem_cons_self
        rw [List.append_nil] at hd
        exact hd.elim fun d ↦ ⟨.alPos (.here Ω) d⟩
    | .tens P Q, Γ, Ω, Ξ, Δ, h =>
        (cActive_of_cDecompPos P fun p₁ hp₁ ↦
          cActive_of_cDecompPos Q fun p₂ hp₂ ↦ by
            simpa only [List.append_assoc] using
              h (p₁.1 ++ p₂.1, p₁.2 ++ p₂.2) (mem_prodInc.mpr ⟨p₁, hp₁, p₂, hp₂, rfl⟩)).elim
          fun d ↦ ⟨.tensL (.here Ω) d⟩
    | .one, Γ, Ω, Ξ, Δ, h => by
        have hd := h _ List.mem_cons_self
        rw [List.append_nil, List.append_nil] at hd
        exact hd.elim fun d ↦ ⟨.oneL (.here Ω) d⟩
    | .plus P Q, Γ, Ω, Ξ, Δ, h =>
        (cActive_of_cDecompPos P fun p hp ↦ h p (List.mem_append_left _ hp)).elim fun d₁ ↦
          (cActive_of_cDecompPos Q fun p hp ↦ h p (List.mem_append_right _ hp)).elim fun d₂ ↦
            ⟨.plusL (.here Ω) d₁ d₂⟩
    | .zero, _, Ω, _, _, _ => ⟨.zeroL (.here Ω)⟩
    | .bang z A, Γ, Ω, Ξ, Δ, h => by
        have hd := h _ List.mem_cons_self
        rw [List.append_nil] at hd
        exact hd.elim fun d ↦ ⟨.bangL (.here Ω) d⟩

  private theorem cActive_of_cDecompNeg :
      (N : CNeg sig.Z PA NA) →
      ∀ {Γ Ω Ξ Δ},
        (∀ p ∈ cDecompNeg sig N, Nonempty (CProof sig (.active (Γ ++ p.1) Ω Ξ (Δ ++ p.2)))) →
        Nonempty (CProof sig (.active Γ Ω (.neg N :: Ξ) Δ))
    | .atom n, Γ, Ω, Ξ, Δ, h => by
        have hd := h _ List.mem_cons_self
        rw [List.append_nil] at hd
        exact hd.elim fun d ↦ ⟨.arNeg (.here Ξ) d⟩
    | .with_ N M, Γ, Ω, Ξ, Δ, h =>
        (cActive_of_cDecompNeg N fun p hp ↦ h p (List.mem_append_left _ hp)).elim fun d₁ ↦
          (cActive_of_cDecompNeg M fun p hp ↦ h p (List.mem_append_right _ hp)).elim fun d₂ ↦
            ⟨.withR (.here Ξ) d₁ d₂⟩
    | .top, _, _, Ξ, _, _ => ⟨.topR (.here Ξ)⟩
    | .par N M, Γ, Ω, Ξ, Δ, h =>
        (cActive_of_cDecompNeg N fun p₁ hp₁ ↦
          cActive_of_cDecompNeg M fun p₂ hp₂ ↦ by
            simpa only [List.append_assoc] using
              h (p₁.1 ++ p₂.1, p₁.2 ++ p₂.2) (mem_prodInc.mpr ⟨p₁, hp₁, p₂, hp₂, rfl⟩)).elim
          fun d ↦ ⟨.parR (.here Ξ) d⟩
    | .bot, Γ, Ω, Ξ, Δ, h => by
        have hd := h _ List.mem_cons_self
        rw [List.append_nil, List.append_nil] at hd
        exact hd.elim fun d ↦ ⟨.botR (.here Ξ) d⟩
    | .imp P N, Γ, Ω, Ξ, Δ, h =>
        (cActive_of_cDecompPos P fun p₁ hp₁ ↦
          cActive_of_cDecompNeg N fun p₂ hp₂ ↦ by
            simpa only [List.append_assoc] using
              h (p₁.1 ++ p₂.1, p₁.2 ++ p₂.2) (mem_prodInc.mpr ⟨p₁, hp₁, p₂, hp₂, rfl⟩)).elim
          fun d ↦ ⟨.impR (.here Ξ) d⟩
    | .qmark z A, Γ, Ω, Ξ, Δ, h => by
        have hd := h _ List.mem_cons_self
        rw [List.append_nil] at hd
        exact hd.elim fun d ↦ ⟨.qmarkR (.here Ξ) d⟩
end

private theorem cActive_of_singleL {Γ Δ} (A : CPMinus sig.Z PA NA)
    (h : ∀ S' ∈ cActivePremises sig Γ [A] [] Δ, Nonempty (CProof sig (.neutral S'))) :
    Nonempty (CProof sig (.active Γ [A] [] Δ)) := by
  cases A with
  | pos P =>
      refine cActive_of_cDecompPos P (fun p hp ↦ (h ⟨Γ ++ p.1, Δ ++ p.2⟩ ?_).elim fun d ↦
        ⟨.activeDone d⟩)
      rw [cActivePremises_singleL]
      exact List.mem_map_of_mem hp
  | natom n =>
      refine (h ⟨Γ ++ [(sig.lin, .neg (.atom n))], Δ⟩ ?_).elim fun d ↦
        ⟨.alNeg (.here []) (.activeDone d)⟩
      simp only [cActivePremises_singleL, cDecompL, List.map_cons, List.append_nil]
      exact List.mem_cons_self

private theorem cActive_of_singleR {Γ Δ} (A : CNPlus sig.Z PA NA)
    (h : ∀ S' ∈ cActivePremises sig Γ [] [A] Δ, Nonempty (CProof sig (.neutral S'))) :
    Nonempty (CProof sig (.active Γ [] [A] Δ)) := by
  cases A with
  | neg N =>
      refine cActive_of_cDecompNeg N (fun p hp ↦ (h ⟨Γ ++ p.1, Δ ++ p.2⟩ ?_).elim fun d ↦
        ⟨.activeDone d⟩)
      rw [cActivePremises_singleR]
      exact List.mem_map_of_mem hp
  | patom p =>
      refine (h ⟨Γ, Δ ++ [(sig.lin, .pos (.atom p))]⟩ ?_).elim fun d ↦
        ⟨.arPos (.here []) (.activeDone d)⟩
      simp only [cActivePremises_singleR, cDecompR, List.map_cons, List.append_nil]
      exact List.mem_cons_self

mutual
  private theorem cProof_of_cFocusR :
      {Γ : List (sig.Z × CNPlus sig.Z PA NA)} → {P : CPos sig.Z PA NA} →
      {Δ : List (sig.Z × CPMinus sig.Z PA NA)} →
      (f : CFocusR sig Γ P Δ) →
      (∀ S' ∈ f.premises, Nonempty (CProof sig (.neutral S'))) →
      Nonempty (CProof sig (.focusR Γ P Δ))
    | _, _, _, .pr sel hΓ hΔ, _ => ⟨.pr sel hΓ hΔ⟩
    | _, _, _, .tensR spL spR d₁ d₂, h =>
        (cProof_of_cFocusR d₁ (fun S hS ↦ h S (List.mem_append_left _ hS))).elim fun p₁ ↦
          (cProof_of_cFocusR d₂ (fun S hS ↦ h S (List.mem_append_right _ hS))).elim fun p₂ ↦
            ⟨.tensR spL spR p₁ p₂⟩
    | _, _, _, .oneR hΓ hΔ, _ => ⟨.oneR hΓ hΔ⟩
    | _, _, _, .plusR₁ d, h => (cProof_of_cFocusR d h).elim fun p ↦ ⟨.plusR₁ p⟩
    | _, _, _, .plusR₂ d, h => (cProof_of_cFocusR d h).elim fun p ↦ ⟨.plusR₂ p⟩
    | _, _, _, .bangR hΓ hΔ, h => (cActive_of_singleR _ h).elim fun p ↦ ⟨.bangR hΓ hΔ p⟩

  private theorem cProof_of_cFocusL :
      {Γ : List (sig.Z × CNPlus sig.Z PA NA)} → {N : CNeg sig.Z PA NA} →
      {Δ : List (sig.Z × CPMinus sig.Z PA NA)} →
      (f : CFocusL sig Γ N Δ) →
      (∀ S' ∈ f.premises, Nonempty (CProof sig (.neutral S'))) →
      Nonempty (CProof sig (.focusL Γ N Δ))
    | _, _, _, .nl sel hΓ hΔ, _ => ⟨.nl sel hΓ hΔ⟩
    | _, _, _, .withL₁ d, h => (cProof_of_cFocusL d h).elim fun p ↦ ⟨.withL₁ p⟩
    | _, _, _, .withL₂ d, h => (cProof_of_cFocusL d h).elim fun p ↦ ⟨.withL₂ p⟩
    | _, _, _, .parL spL spR d₁ d₂, h =>
        (cProof_of_cFocusL d₁ (fun S hS ↦ h S (List.mem_append_left _ hS))).elim fun p₁ ↦
          (cProof_of_cFocusL d₂ (fun S hS ↦ h S (List.mem_append_right _ hS))).elim fun p₂ ↦
            ⟨.parL spL spR p₁ p₂⟩
    | _, _, _, .botL hΓ hΔ, _ => ⟨.botL hΓ hΔ⟩
    | _, _, _, .impL spL spR d₁ d₂, h =>
        (cProof_of_cFocusR d₁ (fun S hS ↦ h S (List.mem_append_left _ hS))).elim fun p₁ ↦
          (cProof_of_cFocusL d₂ (fun S hS ↦ h S (List.mem_append_right _ hS))).elim fun p₂ ↦
            ⟨.impL spL spR p₁ p₂⟩
    | _, _, _, .qmarkL hΓ hΔ, h => (cActive_of_singleL _ h).elim fun p ↦ ⟨.qmarkL hΓ hΔ p⟩
end

mutual
  private theorem cProof_nonempty_of_cSynthProof_aux :
      ∀ {S : CNeutral sig PA NA},
        SynthOpenDeriv (CSynthRule sig) CSynthRule.premises (fun _ ↦ PEmpty.{1}) S →
        Nonempty (CProof sig (.neutral S))
    | _, .leaf h => nomatch h
    | _, .step r cs =>
        let ih := cProof_nonempty_of_cSynthList cs
        match r, ih with
        | .rdr sel hr d, ih => (cProof_of_cFocusR d ih).elim fun p ↦ ⟨.rdr sel hr p⟩
        | .udr mem hu d, ih => (cProof_of_cFocusR d ih).elim fun p ↦ ⟨.udr mem hu p⟩
        | .rdl sel hr d, ih => (cProof_of_cFocusL d ih).elim fun p ↦ ⟨.rdl sel hr p⟩
        | .udl mem hu d, ih => (cProof_of_cFocusL d ih).elim fun p ↦ ⟨.udl mem hu p⟩

  private theorem cProof_nonempty_of_cSynthList :
      ∀ {Ss : List (CNeutral sig PA NA)},
        SynthOpenDerivList (CSynthRule sig) CSynthRule.premises (fun _ ↦ PEmpty.{1}) Ss →
        ∀ S' ∈ Ss, Nonempty (CProof sig (.neutral S'))
    | [], .nil => fun _ h ↦ nomatch h
    | _ :: _, .cons hd tl =>
        let ihHd := cProof_nonempty_of_cSynthProof_aux hd
        let ihTl := cProof_nonempty_of_cSynthList tl
        fun S' hS ↦ (List.mem_cons.mp hS).elim (fun h ↦ h ▸ ihHd) (ihTl S')
end

/-- Every closed classical synthetic proof compiles to a raw Figure 1 `CProof`. -/
public theorem cProof_nonempty_of_cSynthProof {S : CNeutral sig PA NA} (d : CSynthProof sig S) :
    Nonempty (CProof sig (.neutral S)) :=
  cProof_nonempty_of_cSynthProof_aux d

private theorem exists_synthList_of_forall :
    ∀ {Ss : List (CNeutral sig PA NA)},
      (∀ S ∈ Ss, Nonempty (CSynthProof sig S)) →
      Nonempty (SynthOpenDerivList (CSynthRule sig) CSynthRule.premises (fun _ ↦ PEmpty.{1}) Ss)
  | [], _ => ⟨.nil⟩
  | S :: _Ss, h =>
      (h S List.mem_cons_self).elim fun hd ↦
        (exists_synthList_of_forall (fun S' hS' ↦ h S' (List.mem_cons_of_mem _ hS'))).elim
          fun tl ↦ ⟨.cons hd tl⟩

private theorem cActivePremises_nonempty_of_perm
    {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Ω₁ Ω₂ : List (CPMinus sig.Z PA NA)}
    {Ξ₁ Ξ₂ : List (CNPlus sig.Z PA NA)}
    {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    (hΓ : Γ₁.Perm Γ₂) (hΩ : Ω₁.Perm Ω₂) (hΞ : Ξ₁.Perm Ξ₂) (hΔ : Δ₁.Perm Δ₂)
    (h : ∀ S ∈ cActivePremises sig Γ₁ Ω₁ Ξ₁ Δ₁, Nonempty (CSynthProof sig S)) :
    ∀ S ∈ cActivePremises sig Γ₂ Ω₂ Ξ₂ Δ₂, Nonempty (CSynthProof sig S) := by
  intro S hS
  rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
  have hPerm : (Ω₁.map (cDecompL sig) ++ Ξ₁.map (cDecompR sig)).Perm
      (Ω₂.map (cDecompL sig) ++ Ξ₂.map (cDecompR sig)) :=
    (hΩ.map _).append (hΞ.map _)
  rcases mem_prodIncList_perm hPerm hp with ⟨q, hq, hq1, hq2⟩
  exact cSynthProof_nonempty_of_perm (hΓ.append hq1) (hΔ.append hq2)
    (h ⟨Γ₁ ++ q.1, Δ₁ ++ q.2⟩ (List.mem_map_of_mem hq))

private theorem cActive_decomp_step
    {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
    {xs : List (List (sig.Z × CNPlus sig.Z PA NA) × List (sig.Z × CPMinus sig.Z PA NA))}
    {ls : List (List (List (sig.Z × CNPlus sig.Z PA NA) × List (sig.Z × CPMinus sig.Z PA NA)))}
    (h : ∀ S ∈ (prodIncList (xs :: ls)).map (fun p ↦ ⟨Γ ++ p.1, Δ ++ p.2⟩),
      Nonempty (CSynthProof sig S)) :
    ∀ p ∈ xs, ∀ S ∈ (prodIncList ls).map (fun q ↦ ⟨(Γ ++ p.1) ++ q.1, (Δ ++ p.2) ++ q.2⟩),
      Nonempty (CSynthProof sig S) := by
  intro p hp S hS
  rcases List.mem_map.mp hS with ⟨q, hq, rfl⟩
  have hmem : (p.1 ++ q.1, p.2 ++ q.2) ∈ prodIncList (xs :: ls) :=
    mem_prodInc.mpr ⟨p, hp, q, hq, rfl⟩
  have h0 := h ⟨Γ ++ (p.1 ++ q.1), Δ ++ (p.2 ++ q.2)⟩ (List.mem_map_of_mem hmem)
  simpa only [List.append_assoc] using h0

private theorem cActive_synth_of_headL {Γ Ω Ξ Δ} (A : CPMinus sig.Z PA NA)
    (h : ∀ p ∈ cDecompL sig A,
      ∀ S ∈ cActivePremises sig (Γ ++ p.1) Ω Ξ (Δ ++ p.2), Nonempty (CSynthProof sig S)) :
    ∀ S ∈ cActivePremises sig Γ (A :: Ω) Ξ Δ, Nonempty (CSynthProof sig S) := by
  intro S hS
  rcases List.mem_map.mp hS with ⟨pq, hpq, rfl⟩
  rcases mem_prodInc.mp hpq with ⟨p, hp, q, hq, rfl⟩
  have h0 := h p hp ⟨(Γ ++ p.1) ++ q.1, (Δ ++ p.2) ++ q.2⟩ (List.mem_map_of_mem hq)
  simpa only [List.append_assoc] using h0

private theorem cActive_synth_of_headR {Γ Ω Ξ Δ} (A : CNPlus sig.Z PA NA)
    (h : ∀ p ∈ cDecompR sig A,
      ∀ S ∈ cActivePremises sig (Γ ++ p.1) Ω Ξ (Δ ++ p.2), Nonempty (CSynthProof sig S)) :
    ∀ S ∈ cActivePremises sig Γ Ω (A :: Ξ) Δ, Nonempty (CSynthProof sig S) := by
  intro S hS
  rcases List.mem_map.mp hS with ⟨pq, hpq, rfl⟩
  have hPerm : (cDecompR sig A :: (Ω.map (cDecompL sig) ++ Ξ.map (cDecompR sig))).Perm
      (Ω.map (cDecompL sig) ++ cDecompR sig A :: Ξ.map (cDecompR sig)) :=
    (List.perm_middle).symm
  rcases mem_prodIncList_perm hPerm hpq with ⟨pq', hpq', h1, h2⟩
  rcases mem_prodInc.mp hpq' with ⟨p, hp, q, hq, rfl⟩
  have h0 := h p hp ⟨(Γ ++ p.1) ++ q.1, (Δ ++ p.2) ++ q.2⟩ (List.mem_map_of_mem hq)
  rw [List.append_assoc, List.append_assoc] at h0
  exact cSynthProof_nonempty_of_perm (h1.append_left Γ) (h2.append_left Δ) h0

/-- Target interpretation of every Figure 1 sequent in terms of synthetic proofs. -/
private def CProofInterp : CSeq sig PA NA → Prop
  | .neutral S => Nonempty (CSynthProof sig S)
  | .focusR Γ P Δ => ∃ f : CFocusR sig Γ P Δ, ∀ S ∈ f.premises, Nonempty (CSynthProof sig S)
  | .focusL Γ N Δ => ∃ f : CFocusL sig Γ N Δ, ∀ S ∈ f.premises, Nonempty (CSynthProof sig S)
  | .active Γ Ω Ξ Δ => ∀ S ∈ cActivePremises sig Γ Ω Ξ Δ, Nonempty (CSynthProof sig S)

/-- Every raw Figure 1 `CProof` yields synthetic proofs for its underlying phase interpretation
(proving active-phase confluence across arbitrary active rule orderings). -/
private theorem cSynthProof_of_cProof_gen :
    ∀ {sq : CSeq sig PA NA}, CProof sig sq → CProofInterp sq := by
  intro sq d
  induction d with
  | pr sel hΓ hΔ => exact ⟨.pr sel hΓ hΔ, fun _ h ↦ nomatch h⟩
  | tensR spL spR _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨f₁, hf₁⟩
      rcases ih₂ with ⟨f₂, hf₂⟩
      refine ⟨.tensR spL spR f₁ f₂, fun S hS ↦ ?_⟩
      rcases List.mem_append.mp hS with hS | hS
      · exact hf₁ S hS
      · exact hf₂ S hS
  | oneR hΓ hΔ => exact ⟨.oneR hΓ hΔ, fun _ h ↦ nomatch h⟩
  | plusR₁ _ ih => rcases ih with ⟨f, hf⟩; exact ⟨.plusR₁ f, hf⟩
  | plusR₂ _ ih => rcases ih with ⟨f, hf⟩; exact ⟨.plusR₂ f, hf⟩
  | bangR hΓ hΔ _ ih => exact ⟨.bangR hΓ hΔ, ih⟩
  | nl sel hΓ hΔ => exact ⟨.nl sel hΓ hΔ, fun _ h ↦ nomatch h⟩
  | withL₁ _ ih => rcases ih with ⟨f, hf⟩; exact ⟨.withL₁ f, hf⟩
  | withL₂ _ ih => rcases ih with ⟨f, hf⟩; exact ⟨.withL₂ f, hf⟩
  | parL spL spR _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨f₁, hf₁⟩
      rcases ih₂ with ⟨f₂, hf₂⟩
      refine ⟨.parL spL spR f₁ f₂, fun S hS ↦ ?_⟩
      rcases List.mem_append.mp hS with hS | hS
      · exact hf₁ S hS
      · exact hf₂ S hS
  | botL hΓ hΔ => exact ⟨.botL hΓ hΔ, fun _ h ↦ nomatch h⟩
  | impL spL spR _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨f₁, hf₁⟩
      rcases ih₂ with ⟨f₂, hf₂⟩
      refine ⟨.impL spL spR f₁ f₂, fun S hS ↦ ?_⟩
      rcases List.mem_append.mp hS with hS | hS
      · exact hf₁ S hS
      · exact hf₂ S hS
  | qmarkL hΓ hΔ _ ih => exact ⟨.qmarkL hΓ hΔ, ih⟩
  | arPos sel _ ih =>
      refine cActivePremises_nonempty_of_perm (List.Perm.refl _) (List.Perm.refl _)
        sel.toPerm.symm (List.Perm.refl _) ?_
      refine cActive_synth_of_headR _ (fun p hp ↦ ?_)
      rcases List.mem_singleton.mp hp with rfl
      simpa only [CProofInterp, List.append_nil] using ih
  | arNeg sel _ ih =>
      refine cActivePremises_nonempty_of_perm (List.Perm.refl _) (List.Perm.refl _)
        sel.toPerm.symm (List.Perm.refl _) ?_
      refine cActive_synth_of_headR _ (fun p hp ↦ ?_)
      rcases List.mem_singleton.mp hp with rfl
      simpa only [CProofInterp, List.append_nil] using ih
  | @withR Γ Ω Ξ Ξ' Δ N M sel _ _ ih₁ ih₂ =>
      refine cActivePremises_nonempty_of_perm (List.Perm.refl _) (List.Perm.refl _)
        sel.toPerm.symm (List.Perm.refl _) ?_
      intro S hS
      rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
      have hPerm₁ : (cDecompR sig (.neg (.with_ N M)) ::
          (Ω.map (cDecompL sig) ++ Ξ'.map (cDecompR sig))).Perm
          (Ω.map (cDecompL sig) ++ cDecompR sig (.neg (.with_ N M)) :: Ξ'.map (cDecompR sig)) :=
        List.perm_middle.symm
      rcases mem_prodIncList_perm hPerm₁ hp with ⟨q, hq, hq1, hq2⟩
      rw [prodIncList, cDecompR, cDecompNeg, prodInc_append_left, List.mem_append] at hq
      rcases hq with hq | hq
      · have hPerm₂ : (cDecompR sig (.neg N) ::
            (Ω.map (cDecompL sig) ++ Ξ'.map (cDecompR sig))).Perm
            (Ω.map (cDecompL sig) ++ cDecompR sig (.neg N) :: Ξ'.map (cDecompR sig)) :=
          List.perm_middle.symm
        rcases mem_prodIncList_perm hPerm₂.symm hq with ⟨r, hr, hr1, hr2⟩
        exact cSynthProof_nonempty_of_perm ((hr1.trans hq1).append_left _)
          ((hr2.trans hq2).append_left _) (ih₁ _ (List.mem_map_of_mem hr))
      · have hPerm₂ : (cDecompR sig (.neg M) ::
            (Ω.map (cDecompL sig) ++ Ξ'.map (cDecompR sig))).Perm
            (Ω.map (cDecompL sig) ++ cDecompR sig (.neg M) :: Ξ'.map (cDecompR sig)) :=
          List.perm_middle.symm
        rcases mem_prodIncList_perm hPerm₂.symm hq with ⟨r, hr, hr1, hr2⟩
        exact cSynthProof_nonempty_of_perm ((hr1.trans hq1).append_left _)
          ((hr2.trans hq2).append_left _) (ih₂ _ (List.mem_map_of_mem hr))
  | topR sel =>
      refine cActivePremises_nonempty_of_perm (List.Perm.refl _) (List.Perm.refl _)
        sel.toPerm.symm (List.Perm.refl _) ?_
      exact cActive_synth_of_headR _ (fun _ hp ↦ nomatch hp)
  | @parR Γ Ω Ξ Ξ' Δ N M sel _ ih =>
      refine cActivePremises_nonempty_of_perm (List.Perm.refl _) (List.Perm.refl _)
        sel.toPerm.symm (List.Perm.refl _) ?_
      intro S hS
      rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
      have hPerm₁ : (cDecompR sig (.neg (.par N M)) ::
          (Ω.map (cDecompL sig) ++ Ξ'.map (cDecompR sig))).Perm
          (Ω.map (cDecompL sig) ++ cDecompR sig (.neg (.par N M)) :: Ξ'.map (cDecompR sig)) :=
        List.perm_middle.symm
      rcases mem_prodIncList_perm hPerm₁ hp with ⟨q, hq, hq1, hq2⟩
      rw [prodIncList, cDecompR, cDecompNeg, prodInc_assoc] at hq
      have hPerm₂ : (cDecompR sig (.neg N) :: cDecompR sig (.neg M) ::
          (Ω.map (cDecompL sig) ++ Ξ'.map (cDecompR sig))).Perm
          (Ω.map (cDecompL sig) ++
            cDecompR sig (.neg N) :: cDecompR sig (.neg M) :: Ξ'.map (cDecompR sig)) :=
        ((List.perm_middle.symm.cons _).trans (List.perm_middle.symm))
      rcases mem_prodIncList_perm hPerm₂.symm hq with ⟨r, hr, hr1, hr2⟩
      exact cSynthProof_nonempty_of_perm ((hr1.trans hq1).append_left _)
        ((hr2.trans hq2).append_left _) (ih _ (List.mem_map_of_mem hr))
  | botR sel _ ih =>
      refine cActivePremises_nonempty_of_perm (List.Perm.refl _) (List.Perm.refl _)
        sel.toPerm.symm (List.Perm.refl _) ?_
      refine cActive_synth_of_headR _ (fun p hp ↦ ?_)
      rcases List.mem_singleton.mp hp with rfl
      simpa only [CProofInterp, List.append_nil] using ih
  | @impR Γ Ω Ξ Ξ' Δ P N sel _ ih =>
      refine cActivePremises_nonempty_of_perm (List.Perm.refl _) (List.Perm.refl _)
        sel.toPerm.symm (List.Perm.refl _) ?_
      intro S hS
      rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
      have hPerm₁ : (cDecompR sig (.neg (.imp P N)) ::
          (Ω.map (cDecompL sig) ++ Ξ'.map (cDecompR sig))).Perm
          (Ω.map (cDecompL sig) ++ cDecompR sig (.neg (.imp P N)) :: Ξ'.map (cDecompR sig)) :=
        List.perm_middle.symm
      rcases mem_prodIncList_perm hPerm₁ hp with ⟨q, hq, hq1, hq2⟩
      rw [prodIncList, cDecompR, cDecompNeg, prodInc_assoc] at hq
      have hPerm₂ : (cDecompL sig (.pos P) :: cDecompR sig (.neg N) ::
          (Ω.map (cDecompL sig) ++ Ξ'.map (cDecompR sig))).Perm
          (cDecompL sig (.pos P) ::
            (Ω.map (cDecompL sig) ++ cDecompR sig (.neg N) :: Ξ'.map (cDecompR sig))) :=
        List.Perm.cons _ List.perm_middle.symm
      rcases mem_prodIncList_perm hPerm₂.symm hq with ⟨r, hr, hr1, hr2⟩
      exact cSynthProof_nonempty_of_perm ((hr1.trans hq1).append_left _)
        ((hr2.trans hq2).append_left _) (ih _ (List.mem_map_of_mem hr))
  | qmarkR sel _ ih =>
      refine cActivePremises_nonempty_of_perm (List.Perm.refl _) (List.Perm.refl _)
        sel.toPerm.symm (List.Perm.refl _) ?_
      refine cActive_synth_of_headR _ (fun p hp ↦ ?_)
      rcases List.mem_singleton.mp hp with rfl
      simpa only [CProofInterp, List.append_nil] using ih
  | alPos sel _ ih =>
      refine cActivePremises_nonempty_of_perm (List.Perm.refl _) sel.toPerm.symm
        (List.Perm.refl _) (List.Perm.refl _) ?_
      refine cActive_synth_of_headL _ (fun p hp ↦ ?_)
      rcases List.mem_singleton.mp hp with rfl
      simpa only [CProofInterp, List.append_nil] using ih
  | alNeg sel _ ih =>
      refine cActivePremises_nonempty_of_perm (List.Perm.refl _) sel.toPerm.symm
        (List.Perm.refl _) (List.Perm.refl _) ?_
      refine cActive_synth_of_headL _ (fun p hp ↦ ?_)
      rcases List.mem_singleton.mp hp with rfl
      simpa only [CProofInterp, List.append_nil] using ih
  | tensL sel _ ih =>
      refine cActivePremises_nonempty_of_perm (List.Perm.refl _) sel.toPerm.symm
        (List.Perm.refl _) (List.Perm.refl _) ?_
      intro S hS
      rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
      simp only [List.map_cons, List.cons_append, prodIncList, cDecompL, cDecompPos,
        prodInc_assoc] at hp
      exact ih _ (List.mem_map_of_mem hp)
  | oneL sel _ ih =>
      refine cActivePremises_nonempty_of_perm (List.Perm.refl _) sel.toPerm.symm
        (List.Perm.refl _) (List.Perm.refl _) ?_
      refine cActive_synth_of_headL _ (fun p hp ↦ ?_)
      rcases List.mem_singleton.mp hp with rfl
      simpa only [CProofInterp, List.append_nil] using ih
  | plusL sel _ _ ih₁ ih₂ =>
      refine cActivePremises_nonempty_of_perm (List.Perm.refl _) sel.toPerm.symm
        (List.Perm.refl _) (List.Perm.refl _) ?_
      intro S hS
      rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
      simp only [List.map_cons, List.cons_append, prodIncList, cDecompL, cDecompPos,
        prodInc_append_left, List.mem_append] at hp
      rcases hp with hp | hp
      · exact ih₁ _ (List.mem_map_of_mem hp)
      · exact ih₂ _ (List.mem_map_of_mem hp)
  | zeroL sel =>
      refine cActivePremises_nonempty_of_perm (List.Perm.refl _) sel.toPerm.symm
        (List.Perm.refl _) (List.Perm.refl _) ?_
      exact cActive_synth_of_headL _ (fun _ hp ↦ nomatch hp)
  | bangL sel _ ih =>
      refine cActivePremises_nonempty_of_perm (List.Perm.refl _) sel.toPerm.symm
        (List.Perm.refl _) (List.Perm.refl _) ?_
      refine cActive_synth_of_headL _ (fun p hp ↦ ?_)
      rcases List.mem_singleton.mp hp with rfl
      simpa only [CProofInterp, List.append_nil] using ih
  | activeDone _ ih =>
      intro S hS
      simp only [cActivePremises, List.map_nil, List.append_nil, prodIncList, List.map_cons,
        List.mem_singleton] at hS
      subst hS
      simpa only [CProofInterp, List.append_nil] using ih
  | rdr sel hr _ ih =>
      rcases ih with ⟨f, hf⟩
      exact (exists_synthList_of_forall hf).elim fun cs ↦ ⟨.step (.rdr sel hr f) cs⟩
  | udr mem hu _ ih =>
      rcases ih with ⟨f, hf⟩
      exact (exists_synthList_of_forall hf).elim fun cs ↦ ⟨.step (.udr mem hu f) cs⟩
  | rdl sel hr _ ih =>
      rcases ih with ⟨f, hf⟩
      exact (exists_synthList_of_forall hf).elim fun cs ↦ ⟨.step (.rdl sel hr f) cs⟩
  | udl mem hu _ ih =>
      rcases ih with ⟨f, hf⟩
      exact (exists_synthList_of_forall hf).elim fun cs ↦ ⟨.step (.udl mem hu f) cs⟩

/-- Exact provability equivalence between the full unordered Figure 1 focused sequent calculus
and synthetic derivations. -/
public theorem cProof_nonempty_iff_cSynthProof (S : CNeutral sig PA NA) :
    Nonempty (CProof sig (.neutral S)) ↔ Nonempty (CSynthProof sig S) :=
  ⟨fun h ↦ h.elim cSynthProof_of_cProof_gen,
   fun h ↦ h.elim cProof_nonempty_of_cSynthProof⟩

end CProofEquiv

end Papers.arxiv_1006_3134

end
