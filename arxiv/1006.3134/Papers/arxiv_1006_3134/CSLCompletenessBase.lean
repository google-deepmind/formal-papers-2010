module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaustuv Chaudhuri, "Classical and
   Intuitionistic Subexponential Logics are Equally Expressive", arXiv:1006.3134,
   https://arxiv.org/abs/1006.3134. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1006_3134.CSLSoundness

/-!
# Structural Rules and Focused Identity for Classical Subexponential Logic

This module establishes the height-preserving structural rules and focused `η`-identity lemmas for
focused classical subexponential logic (`CSL`) required for cut admissibility and synthetic
completeness (`main.tex:729-733`):

- Height-indexed synthetic provability `CProvN` and its equivalence with `Nonempty (CSynthProof)`.
- Associativity, commutativity, and selection/membership transport for `CtxSplit`.
- Height-preserving permutation, passive unrestricted weakening (requiring `SubexpSig.IsUnrTop`),
  passive unrestricted contraction, and zone monotonicity (`z₁ ≤ z₂`).
- Focused `η`-identity (`cFocusR_id` and `cFocusL_id`).

## Main definitions

- `CProvN`: height-indexed classical synthetic provability.
- `CProv`: classical synthetic provability `Nonempty (CSynthProof sig S)`.
- `CActiveProv`: active-phase provability `∀ S ∈ cActivePremises sig Γ Ω Ξ Δ, CProv sig S`.

## Main results

- `cProvN_iff_cProv`: exact equivalence between `∃ n, CProvN sig n S` and `CProv sig S`.
- `cProvN_perm`, `cProvN_weakL`, `cProvN_weakR`, `cProvN_contrL`, `cProvN_contrR`,
  `cProvN_liftL`, `cProvN_liftR`: height-preserving structural admissibility.
- `cFocusR_id`, `cFocusL_id`: focused `η`-identity for arbitrary positive and negative formulas.
-/

public section

namespace Papers.arxiv_1006_3134

universe u v w

/-! ### `CtxSplit` structural helpers -/

section CtxSplitStructural

variable {Z : Type u} {α : Type v} {U : Set Z}

/-- Commutativity of `CtxSplit`. -/
@[expose] public def CtxSplit.comm {l l₁ l₂ : List (Z × α)} :
    CtxSplit U l l₁ l₂ → CtxSplit U l l₂ l₁
  | .nil => .nil
  | .unr a hu sp => .unr a hu sp.comm
  | .left a hr sp => .right a hr sp.comm
  | .right a hr sp => .left a hr sp.comm

/-- Left associativity of `CtxSplit`: splitting `l` into `(l₁, l₂)` and `l₁` into `(l₁a, l₁b)`
yields an intermediate context `m` splitting `l` into `(l₁a, m)` and `m` into `(l₁b, l₂)`. -/
public theorem ctxSplit_assoc_left {l l₁ l₂ l₁a l₁b : List (Z × α)}
    (sp : CtxSplit U l l₁ l₂) (sp₁ : CtxSplit U l₁ l₁a l₁b) :
    ∃ m : List (Z × α), Nonempty (CtxSplit U l l₁a m) ∧ Nonempty (CtxSplit U m l₁b l₂) := by
  induction sp generalizing l₁a l₁b with
  | nil =>
      cases sp₁
      exact ⟨[], ⟨.nil⟩, ⟨.nil⟩⟩
  | @unr z a l' l₁' l₂' hu sp' ih =>
      cases sp₁ with
      | unr _ _ sp₁' =>
          rcases ih sp₁' with ⟨m, ⟨s₁⟩, ⟨s₂⟩⟩
          exact ⟨(z, a) :: m, ⟨.unr a hu s₁⟩, ⟨.unr a hu s₂⟩⟩
      | left _ hr _ => exact absurd hu hr
      | right _ hr _ => exact absurd hu hr
  | @left z a l' l₁' l₂' hr sp' ih =>
      cases sp₁ with
      | unr _ hu _ => exact absurd hu hr
      | left _ _ sp₁' =>
          rcases ih sp₁' with ⟨m, ⟨s₁⟩, ⟨s₂⟩⟩
          exact ⟨m, ⟨.left a hr s₁⟩, ⟨s₂⟩⟩
      | right _ _ sp₁' =>
          rcases ih sp₁' with ⟨m, ⟨s₁⟩, ⟨s₂⟩⟩
          exact ⟨(z, a) :: m, ⟨.right a hr s₁⟩, ⟨.left a hr s₂⟩⟩
  | @right z a l' l₁' l₂' hr sp' ih =>
      rcases ih sp₁ with ⟨m, ⟨s₁⟩, ⟨s₂⟩⟩
      exact ⟨(z, a) :: m, ⟨.right a hr s₁⟩, ⟨.right a hr s₂⟩⟩

/-- Right associativity of `CtxSplit`: splitting `l` into `(l₁, l₂)` and `l₂` into `(l₂a, l₂b)`
yields `m` splitting `l` into `(m, l₂b)` and `m` into `(l₁, l₂a)`. -/
public theorem ctxSplit_assoc_right {l l₁ l₂ l₂a l₂b : List (Z × α)}
    (sp : CtxSplit U l l₁ l₂) (sp₂ : CtxSplit U l₂ l₂a l₂b) :
    ∃ m : List (Z × α), Nonempty (CtxSplit U l m l₂b) ∧ Nonempty (CtxSplit U m l₁ l₂a) := by
  rcases ctxSplit_assoc_left sp.comm sp₂.comm with ⟨m, ⟨s₁⟩, ⟨s₂⟩⟩
  exact ⟨m, ⟨s₁.comm⟩, ⟨s₂.comm⟩⟩

/-- If the left branch of `CtxSplit U l l₁ l₂` is unrestricted, then `l = l₂`. -/
public theorem ctxSplit_eq_right_of_allUnrLeft {l l₁ l₂ : List (Z × α)}
    (sp : CtxSplit U l l₁ l₂) (h₁ : AllUnr U l₁) : l = l₂ := by
  induction sp with
  | nil => rfl
  | unr _ _ _ ih =>
      exact congrArg _ (ih (fun x hx ↦ h₁ x (List.mem_cons_of_mem _ hx)))
  | left _ hr _ => exact absurd (h₁ _ List.mem_cons_self) hr
  | right _ _ _ ih => exact congrArg _ (ih h₁)

/-- If the right branch of `CtxSplit U l l₁ l₂` is unrestricted, then `l = l₁`. -/
public theorem ctxSplit_eq_left_of_allUnrRight {l l₁ l₂ : List (Z × α)}
    (sp : CtxSplit U l l₁ l₂) (h₂ : AllUnr U l₂) : l = l₁ :=
  ctxSplit_eq_right_of_allUnrLeft sp.comm h₂

/-- Every element of `l₁` in `CtxSplit U l l₁ l₂` belongs to `l`. -/
public theorem ctxSplit_mem_of_left {l l₁ l₂ : List (Z × α)}
    (sp : CtxSplit U l l₁ l₂) : ∀ {x}, x ∈ l₁ → x ∈ l := by
  induction sp with
  | nil => intro _ h; exact nomatch h
  | unr _ _ _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hx)
  | left _ _ _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hx)
  | right _ _ _ ih =>
      intro x hx
      exact List.mem_cons_of_mem _ (ih hx)

/-- Every element of `l` in `CtxSplit U l l₁ l₂` belongs to `l₁` or `l₂`. -/
public theorem ctxSplit_mem_or {l l₁ l₂ : List (Z × α)}
    (sp : CtxSplit U l l₁ l₂) : ∀ {x}, x ∈ l → x ∈ l₁ ∨ x ∈ l₂ := by
  induction sp with
  | nil => intro _ h; exact nomatch h
  | unr _ _ _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl List.mem_cons_self
      · exact (ih hx).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
  | left _ _ _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl List.mem_cons_self
      · exact (ih hx).imp (List.mem_cons_of_mem _) id
  | right _ _ _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr List.mem_cons_self
      · exact (ih hx).imp id (List.mem_cons_of_mem _)

/-- Lift a `MemT` from the left branch of a `CtxSplit` into the combined context. -/
@[expose] public def CtxSplit.memLeft {x : Z × α} {l l₁ l₂ : List (Z × α)} :
    CtxSplit U l l₁ l₂ → MemT x l₁ → MemT x l
  | .unr _ _ _, .here _ => .here _
  | .unr (z := z) a _ sp, .there _ m => .there (z, a) (sp.memLeft m)
  | .left _ _ _, .here _ => .here _
  | .left (z := z) a _ sp, .there _ m => .there (z, a) (sp.memLeft m)
  | .right (z := z) a _ sp, m => .there (z, a) (sp.memLeft m)

/-- Lift a `MemT` from the right branch of a `CtxSplit` into the combined context. -/
@[expose] public def CtxSplit.memRight {x : Z × α} {l l₁ l₂ : List (Z × α)}
    (sp : CtxSplit U l l₁ l₂) (m : MemT x l₂) : MemT x l :=
  sp.comm.memLeft m

/-- Lift a restricted selection from the left branch of a `CtxSplit` into the combined context. -/
public theorem ctxSplit_select_left {z : Z} {a : α} {l l₁ l₁' l₂ : List (Z × α)}
    (sp : CtxSplit U l l₁ l₂) (sel : Select (z, a) l₁ l₁') (hr : z ∉ U) :
    ∃ l', Nonempty (Select (z, a) l l') ∧ Nonempty (CtxSplit U l' l₁' l₂) := by
  induction sp generalizing l₁' with
  | nil => exact nomatch sel
  | @unr z' a' l_t l₁_t l₂_t hu sp' ih =>
      cases sel with
      | here _ => exact absurd hu hr
      | there _ sel' =>
          rcases ih sel' with ⟨l', ⟨s'⟩, ⟨sp''⟩⟩
          exact ⟨(z', a') :: l', ⟨.there (z', a') s'⟩, ⟨.unr a' hu sp''⟩⟩
  | @left z' a' l_t l₁_t l₂_t hr' sp' ih =>
      cases sel with
      | here _ => exact ⟨l_t, ⟨.here l_t⟩, ⟨sp'⟩⟩
      | there _ sel' =>
          rcases ih sel' with ⟨l', ⟨s'⟩, ⟨sp''⟩⟩
          exact ⟨(z', a') :: l', ⟨.there (z', a') s'⟩, ⟨.left a' hr' sp''⟩⟩
  | @right z' a' l_t l₁_t l₂_t hr' sp' ih =>
      rcases ih sel with ⟨l', ⟨s'⟩, ⟨sp''⟩⟩
      exact ⟨(z', a') :: l', ⟨.there (z', a') s'⟩, ⟨.right a' hr' sp''⟩⟩

/-- Lift a restricted selection from the right branch of a `CtxSplit` into the combined context. -/
public theorem ctxSplit_select_right {z : Z} {a : α} {l l₁ l₂ l₂' : List (Z × α)}
    (sp : CtxSplit U l l₁ l₂) (sel : Select (z, a) l₂ l₂') (hr : z ∉ U) :
    ∃ l', Nonempty (Select (z, a) l l') ∧ Nonempty (CtxSplit U l' l₁ l₂') := by
  rcases ctxSplit_select_left sp.comm sel hr with ⟨l', ⟨s'⟩, ⟨sp''⟩⟩
  exact ⟨l', ⟨s'⟩, ⟨sp''.comm⟩⟩

/-- If `CtxSplit U l l₁ l₂` has `AllUnr U l₁`, then `l₁` also splits against both branches of any
splitting `CtxSplit U l₂ a b`. -/
public theorem ctxSplit_unr_sub_branches {l l₁ l₂ a b : List (Z × α)}
    (sp : CtxSplit U l l₁ l₂) (h₁ : AllUnr U l₁) (sp₂ : CtxSplit U l₂ a b) :
    Nonempty (CtxSplit U a l₁ a) ∧ Nonempty (CtxSplit U b l₁ b) := by
  induction sp generalizing a b with
  | nil =>
      cases sp₂
      exact ⟨⟨.nil⟩, ⟨.nil⟩⟩
  | @unr z x _ _ _ hu sp' ih =>
      have h₁' : AllUnr U _ := fun y hy ↦ h₁ y (List.mem_cons_of_mem _ hy)
      cases sp₂ with
      | unr _ _ sp₂' =>
          rcases ih h₁' sp₂' with ⟨⟨sa⟩, ⟨sb⟩⟩
          exact ⟨⟨.unr x hu sa⟩, ⟨.unr x hu sb⟩⟩
      | left _ hr _ => exact absurd hu hr
      | right _ hr _ => exact absurd hu hr
  | left _ hr _ => exact absurd (h₁ _ List.mem_cons_self) hr
  | @right z x _ _ _ hr sp' ih =>
      cases sp₂ with
      | unr _ hu _ => exact absurd hu hr
      | left _ _ sp₂' =>
          rcases ih h₁ sp₂' with ⟨⟨sa⟩, ⟨sb⟩⟩
          exact ⟨⟨.right x hr sa⟩, ⟨sb⟩⟩
      | right _ _ sp₂' =>
          rcases ih h₁ sp₂' with ⟨⟨sa⟩, ⟨sb⟩⟩
          exact ⟨⟨sa⟩, ⟨.right x hr sb⟩⟩

/-- Unrestricted elements in `l₁` of `CtxSplit U l l₁ l₂` also appear in `l₂`. -/
public theorem ctxSplit_mem_right_of_unr_left {l l₁ l₂ : List (Z × α)}
    (sp : CtxSplit U l l₁ l₂) : ∀ {x}, x ∈ l₁ → x.1 ∈ U → x ∈ l₂ := by
  induction sp with
  | nil => intro _ h; exact nomatch h
  | unr _ _ _ ih =>
      intro x hx hu
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hx hu)
  | left _ hr _ ih =>
      intro x hx hu
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hu hr
      · exact ih hx hu
  | right _ _ _ ih =>
      intro x hx hu
      exact List.mem_cons_of_mem _ (ih hx hu)

/-- If `CtxSplit U l l₁ l₂`, `Select (z, a) l₁ l₁'`, `z ∉ U`, and `AllUnr U l₁'`, then
`l.Perm ((z, a) :: l₂)`. -/
public theorem ctxSplit_perm_of_select_allUnrL {z : Z} {a : α} {l l₁ l₁' l₂ : List (Z × α)}
    (sp : CtxSplit U l l₁ l₂) (sel : Select (z, a) l₁ l₁') (hr : z ∉ U) (hU : AllUnr U l₁') :
    l.Perm ((z, a) :: l₂) := by
  rcases ctxSplit_select_left sp sel hr with ⟨l', ⟨s'⟩, ⟨sp'⟩⟩
  have hEq : l' = l₂ := ctxSplit_eq_right_of_allUnrLeft sp' hU
  subst hEq
  exact s'.toPerm

end CtxSplitStructural

/-! ### Height-indexed synthetic provability `CProvN` -/

section CProvNDef

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

/-- Height-bounded classical synthetic provability. -/
public inductive CProvN (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
    ℕ → CNeutral sig PA NA → Prop
  | step {n : ℕ} {S : CNeutral sig PA NA} (r : CSynthRule sig S) :
      (∀ S' ∈ r.premises, CProvN sig n S') → CProvN sig (n + 1) S
  | mono {n : ℕ} {S : CNeutral sig PA NA} :
      CProvN sig n S → CProvN sig (n + 1) S

/-- Classical synthetic provability of a neutral sequent. -/
@[expose] public def CProv (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (S : CNeutral sig PA NA) : Prop :=
  Nonempty (CSynthProof sig S)

/-- Active-phase provability of a classical active sequent. -/
@[expose] public def CActiveProv (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (Γ : List (sig.Z × CNPlus sig.Z PA NA)) (Ω : List (CPMinus sig.Z PA NA))
    (Ξ : List (CNPlus sig.Z PA NA)) (Δ : List (sig.Z × CPMinus sig.Z PA NA)) : Prop :=
  ∀ S ∈ cActivePremises sig Γ Ω Ξ Δ, CProv sig S

/-- Monotonicity of `CProvN` in the height bound. -/
public theorem cProvN_mono {n₁ n₂ : ℕ} {S : CNeutral sig PA NA} (hle : n₁ ≤ n₂)
    (h : CProvN sig n₁ S) : CProvN sig n₂ S := by
  induction hle with
  | refl => exact h
  | step _ ih => exact .mono ih

private theorem exists_synthList_of_forall_cProv :
    ∀ {Ss : List (CNeutral sig PA NA)},
      (∀ S ∈ Ss, CProv sig S) →
      Nonempty (SynthOpenDerivList (CSynthRule sig) CSynthRule.premises (fun _ ↦ PEmpty.{1}) Ss)
  | [], _ => ⟨.nil⟩
  | S :: _, h =>
      (h S List.mem_cons_self).elim fun hd ↦
        (exists_synthList_of_forall_cProv (fun S' hS' ↦ h S' (List.mem_cons_of_mem _ hS'))).elim
          fun tl ↦ ⟨.cons hd tl⟩

/-- Build a `CProv` from a synthetic rule and proofs of all its premises. -/
public theorem cProv_step {S : CNeutral sig PA NA} (r : CSynthRule sig S)
    (h : ∀ S' ∈ r.premises, CProv sig S') : CProv sig S :=
  (exists_synthList_of_forall_cProv h).elim fun cs ↦ ⟨.step r cs⟩

/-- Every `CProvN` yields a `CProv`. -/
public theorem cProv_of_cProvN {n : ℕ} {S : CNeutral sig PA NA} (h : CProvN sig n S) :
    CProv sig S := by
  induction h with
  | step r _ ih => exact cProv_step r ih
  | mono _ ih => exact ih

mutual
  private theorem exists_cProvN_of_synth :
      ∀ {S : CNeutral sig PA NA},
        SynthOpenDeriv (CSynthRule sig) CSynthRule.premises (fun _ ↦ PEmpty.{1}) S →
        ∃ n, CProvN sig n S
    | _, .leaf h => nomatch h
    | _, .step r cs =>
        let ⟨n, hn⟩ := exists_cProvN_of_synthList cs
        ⟨n + 1, .step r hn⟩

  private theorem exists_cProvN_of_synthList :
      ∀ {Ss : List (CNeutral sig PA NA)},
        SynthOpenDerivList (CSynthRule sig) CSynthRule.premises (fun _ ↦ PEmpty.{1}) Ss →
        ∃ n, ∀ S ∈ Ss, CProvN sig n S
    | [], .nil => ⟨0, fun _ h ↦ nomatch h⟩
    | _ :: _, .cons hd tl =>
        let ⟨n₁, h₁⟩ := exists_cProvN_of_synth hd
        let ⟨n₂, h₂⟩ := exists_cProvN_of_synthList tl
        ⟨max n₁ n₂, fun S hS ↦
          (List.mem_cons.mp hS).elim
            (fun hEq ↦ hEq ▸ cProvN_mono (Nat.le_max_left _ _) h₁)
            (fun hTl ↦ cProvN_mono (Nat.le_max_right _ _) (h₂ S hTl))⟩
end

/-- Exact equivalence between height-bounded `CProvN` and `CProv`. -/
public theorem cProvN_iff_cProv (S : CNeutral sig PA NA) :
    (∃ n, CProvN sig n S) ↔ CProv sig S :=
  ⟨fun ⟨_, h⟩ ↦ cProv_of_cProvN h, fun h ↦ h.elim exists_cProvN_of_synth⟩

/-- Membership projection from `Forall₂T` on the right list. -/
public theorem forall₂T_mem_right {α : Type u} {R : α → α → Type v} :
    ∀ {xs ys : List α}, Forall₂T R xs ys → ∀ y ∈ ys, ∃ x ∈ xs, Nonempty (R x y)
  | [], [], .nil, _, hy => nomatch hy
  | _ :: _, _ :: _, .cons h tl, y, hy =>
      (List.mem_cons.mp hy).elim
        (fun hEq ↦ ⟨_, List.mem_cons_self, hEq ▸ ⟨h⟩⟩)
        (fun hTl ↦ by
          rcases forall₂T_mem_right tl y hTl with ⟨x, hx, hr⟩
          exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩)

/-- Height-preserving passive-context permutation on `CProvN`. -/
public theorem cProvN_perm :
    ∀ {n : ℕ} {S₁ S₂ : CNeutral sig PA NA},
      S₁.left.Perm S₂.left → S₁.right.Perm S₂.right →
      CProvN sig n S₁ → CProvN sig n S₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro S₁ S₂ hL hR hd
      cases hd with
      | mono h => exact .mono (ih _ (Nat.lt_succ_self _) hL hR h)
      | @step n₀ _ r hp =>
          exact (exists_permT_of_perm hL).elim fun pL ↦
            (exists_permT_of_perm hR).elim fun pR ↦ by
              refine .step (cSynthRule_permEquiv (pL, pR) r) (fun S₂' hS₂' ↦ ?_)
              have hRel := cSynthRule_permEquiv_premRel (pL, pR) r
              rcases forall₂T_mem_right hRel S₂' hS₂' with ⟨S₁', hS₁', ⟨π'⟩⟩
              exact ih n₀ (Nat.lt_succ_self _) π'.1.toPerm π'.2.toPerm (hp S₁' hS₁')

/-- Permutation invariance on `CProv`. -/
public theorem cProv_perm {S₁ S₂ : CNeutral sig PA NA}
    (hL : S₁.left.Perm S₂.left) (hR : S₁.right.Perm S₂.right)
    (h : CProv sig S₁) : CProv sig S₂ :=
  cSynthProof_nonempty_of_perm hL hR h

/-- Componentwise permutation invariance on `CProv`. -/
public theorem cProv_perm_lr {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    (hL : Γ₁.Perm Γ₂) (hR : Δ₁.Perm Δ₂)
    (h : CProv sig ⟨Γ₁, Δ₁⟩) : CProv sig ⟨Γ₂, Δ₂⟩ :=
  cSynthProof_nonempty_of_perm hL hR h

end CProvNDef

/-! ### Height-preserving passive weakening (requiring `SubexpSig.IsUnrTop`) -/

section Weakening

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

mutual
  /-- Weaken a right-focused derivation on the left by an unrestricted formula. -/
  @[expose] public def cFocusR_weakL (hTop : sig.IsUnrTop)
      {u : sig.Z} (A : CNPlus sig.Z PA NA) (hu : u ∈ sig.unr) :
      {Γ : List (sig.Z × CNPlus sig.Z PA NA)} → {P : CPos sig.Z PA NA} →
      {Δ : List (sig.Z × CPMinus sig.Z PA NA)} →
      CFocusR sig Γ P Δ → CFocusR sig ((u, A) :: Γ) P Δ
    | _, _, _, .pr sel hΓ hΔ => .pr (.there (u, A) sel) (AllUnr.cons hu hΓ) hΔ
    | _, _, _, .tensR spL spR d₁ d₂ =>
        .tensR (.unr A hu spL) spR (cFocusR_weakL hTop A hu d₁) (cFocusR_weakL hTop A hu d₂)
    | _, _, _, .oneR hΓ hΔ => .oneR (AllUnr.cons hu hΓ) hΔ
    | _, _, _, .plusR₁ d => .plusR₁ (cFocusR_weakL hTop A hu d)
    | _, _, _, .plusR₂ d => .plusR₂ (cFocusR_weakL hTop A hu d)
    | _, _, _, .bangR hΓ hΔ =>
        .bangR (fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hTop _ u hu) (hΓ x)) hΔ

  /-- Weaken a left-focused derivation on the left by an unrestricted formula. -/
  @[expose] public def cFocusL_weakL (hTop : sig.IsUnrTop)
      {u : sig.Z} (A : CNPlus sig.Z PA NA) (hu : u ∈ sig.unr) :
      {Γ : List (sig.Z × CNPlus sig.Z PA NA)} → {N : CNeg sig.Z PA NA} →
      {Δ : List (sig.Z × CPMinus sig.Z PA NA)} →
      CFocusL sig Γ N Δ → CFocusL sig ((u, A) :: Γ) N Δ
    | _, _, _, .nl sel hΓ hΔ => .nl sel (AllUnr.cons hu hΓ) hΔ
    | _, _, _, .withL₁ d => .withL₁ (cFocusL_weakL hTop A hu d)
    | _, _, _, .withL₂ d => .withL₂ (cFocusL_weakL hTop A hu d)
    | _, _, _, .parL spL spR d₁ d₂ =>
        .parL (.unr A hu spL) spR (cFocusL_weakL hTop A hu d₁) (cFocusL_weakL hTop A hu d₂)
    | _, _, _, .botL hΓ hΔ => .botL (AllUnr.cons hu hΓ) hΔ
    | _, _, _, .impL spL spR d₁ d₂ =>
        .impL (.unr A hu spL) spR (cFocusR_weakL hTop A hu d₁) (cFocusL_weakL hTop A hu d₂)
    | _, _, _, .qmarkL hΓ hΔ =>
        .qmarkL (fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hTop _ u hu) (hΓ x)) hΔ
end

mutual
  public theorem cFocusR_weakL_premises (hTop : sig.IsUnrTop)
      {u : sig.Z} (A : CNPlus sig.Z PA NA) (hu : u ∈ sig.unr) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {P : CPos sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (d : CFocusR sig Γ P Δ),
        (cFocusR_weakL hTop A hu d).premises =
          d.premises.map (fun S ↦ ⟨(u, A) :: S.left, S.right⟩)
    | _, _, _, .pr _ _ _ => rfl
    | _, _, _, .tensR _ _ d₁ d₂ => by
        change (cFocusR_weakL hTop A hu d₁).premises ++ (cFocusR_weakL hTop A hu d₂).premises =
          (d₁.premises ++ d₂.premises).map _
        rw [cFocusR_weakL_premises hTop A hu d₁, cFocusR_weakL_premises hTop A hu d₂,
          List.map_append]
    | _, _, _, .oneR _ _ => rfl
    | _, _, _, .plusR₁ d => cFocusR_weakL_premises hTop A hu d
    | _, _, _, .plusR₂ d => cFocusR_weakL_premises hTop A hu d
    | Γ, .bang _ B, Δ, .bangR _ _ => by
        change cActivePremises sig ((u, A) :: Γ) [] [B] Δ =
          (cActivePremises sig Γ [] [B] Δ).map _
        simp only [cActivePremises_singleR, List.map_map, Function.comp_def, List.cons_append]

  public theorem cFocusL_weakL_premises (hTop : sig.IsUnrTop)
      {u : sig.Z} (A : CNPlus sig.Z PA NA) (hu : u ∈ sig.unr) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {N : CNeg sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (d : CFocusL sig Γ N Δ),
        (cFocusL_weakL hTop A hu d).premises =
          d.premises.map (fun S ↦ ⟨(u, A) :: S.left, S.right⟩)
    | _, _, _, .nl _ _ _ => rfl
    | _, _, _, .withL₁ d => cFocusL_weakL_premises hTop A hu d
    | _, _, _, .withL₂ d => cFocusL_weakL_premises hTop A hu d
    | _, _, _, .parL _ _ d₁ d₂ => by
        change (cFocusL_weakL hTop A hu d₁).premises ++ (cFocusL_weakL hTop A hu d₂).premises =
          (d₁.premises ++ d₂.premises).map _
        rw [cFocusL_weakL_premises hTop A hu d₁, cFocusL_weakL_premises hTop A hu d₂,
          List.map_append]
    | _, _, _, .botL _ _ => rfl
    | _, _, _, .impL _ _ d₁ d₂ => by
        change (cFocusR_weakL hTop A hu d₁).premises ++ (cFocusL_weakL hTop A hu d₂).premises =
          (d₁.premises ++ d₂.premises).map _
        rw [cFocusR_weakL_premises hTop A hu d₁, cFocusL_weakL_premises hTop A hu d₂,
          List.map_append]
    | Γ, .qmark _ B, Δ, .qmarkL _ _ => by
        change cActivePremises sig ((u, A) :: Γ) [B] [] Δ =
          (cActivePremises sig Γ [B] [] Δ).map _
        simp only [cActivePremises_singleL, List.map_map, Function.comp_def, List.cons_append]
end

mutual
  /-- Weaken a right-focused derivation on the right by an unrestricted formula. -/
  @[expose] public def cFocusR_weakR (hTop : sig.IsUnrTop)
      {u : sig.Z} (B : CPMinus sig.Z PA NA) (hu : u ∈ sig.unr) :
      {Γ : List (sig.Z × CNPlus sig.Z PA NA)} → {P : CPos sig.Z PA NA} →
      {Δ : List (sig.Z × CPMinus sig.Z PA NA)} →
      CFocusR sig Γ P Δ → CFocusR sig Γ P ((u, B) :: Δ)
    | _, _, _, .pr sel hΓ hΔ => .pr sel hΓ (AllUnr.cons hu hΔ)
    | _, _, _, .tensR spL spR d₁ d₂ =>
        .tensR spL (.unr B hu spR) (cFocusR_weakR hTop B hu d₁) (cFocusR_weakR hTop B hu d₂)
    | _, _, _, .oneR hΓ hΔ => .oneR hΓ (AllUnr.cons hu hΔ)
    | _, _, _, .plusR₁ d => .plusR₁ (cFocusR_weakR hTop B hu d)
    | _, _, _, .plusR₂ d => .plusR₂ (cFocusR_weakR hTop B hu d)
    | _, _, _, .bangR hΓ hΔ =>
        .bangR hΓ (fun y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hTop _ u hu) (hΔ y))

  /-- Weaken a left-focused derivation on the right by an unrestricted formula. -/
  @[expose] public def cFocusL_weakR (hTop : sig.IsUnrTop)
      {u : sig.Z} (B : CPMinus sig.Z PA NA) (hu : u ∈ sig.unr) :
      {Γ : List (sig.Z × CNPlus sig.Z PA NA)} → {N : CNeg sig.Z PA NA} →
      {Δ : List (sig.Z × CPMinus sig.Z PA NA)} →
      CFocusL sig Γ N Δ → CFocusL sig Γ N ((u, B) :: Δ)
    | _, _, _, .nl sel hΓ hΔ => .nl (.there (u, B) sel) hΓ (AllUnr.cons hu hΔ)
    | _, _, _, .withL₁ d => .withL₁ (cFocusL_weakR hTop B hu d)
    | _, _, _, .withL₂ d => .withL₂ (cFocusL_weakR hTop B hu d)
    | _, _, _, .parL spL spR d₁ d₂ =>
        .parL spL (.unr B hu spR) (cFocusL_weakR hTop B hu d₁) (cFocusL_weakR hTop B hu d₂)
    | _, _, _, .botL hΓ hΔ => .botL hΓ (AllUnr.cons hu hΔ)
    | _, _, _, .impL spL spR d₁ d₂ =>
        .impL spL (.unr B hu spR) (cFocusR_weakR hTop B hu d₁) (cFocusL_weakR hTop B hu d₂)
    | _, _, _, .qmarkL hΓ hΔ =>
        .qmarkL hΓ (fun y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hTop _ u hu) (hΔ y))
end

mutual
  public theorem cFocusR_weakR_premises (hTop : sig.IsUnrTop)
      {u : sig.Z} (B : CPMinus sig.Z PA NA) (hu : u ∈ sig.unr) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {P : CPos sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (d : CFocusR sig Γ P Δ),
        (cFocusR_weakR hTop B hu d).premises =
          d.premises.map (fun S ↦ ⟨S.left, (u, B) :: S.right⟩)
    | _, _, _, .pr _ _ _ => rfl
    | _, _, _, .tensR _ _ d₁ d₂ => by
        change (cFocusR_weakR hTop B hu d₁).premises ++ (cFocusR_weakR hTop B hu d₂).premises =
          (d₁.premises ++ d₂.premises).map _
        rw [cFocusR_weakR_premises hTop B hu d₁, cFocusR_weakR_premises hTop B hu d₂,
          List.map_append]
    | _, _, _, .oneR _ _ => rfl
    | _, _, _, .plusR₁ d => cFocusR_weakR_premises hTop B hu d
    | _, _, _, .plusR₂ d => cFocusR_weakR_premises hTop B hu d
    | Γ, .bang _ A, Δ, .bangR _ _ => by
        change cActivePremises sig Γ [] [A] ((u, B) :: Δ) =
          (cActivePremises sig Γ [] [A] Δ).map _
        simp only [cActivePremises_singleR, List.map_map, Function.comp_def, List.cons_append]

  public theorem cFocusL_weakR_premises (hTop : sig.IsUnrTop)
      {u : sig.Z} (B : CPMinus sig.Z PA NA) (hu : u ∈ sig.unr) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {N : CNeg sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (d : CFocusL sig Γ N Δ),
        (cFocusL_weakR hTop B hu d).premises =
          d.premises.map (fun S ↦ ⟨S.left, (u, B) :: S.right⟩)
    | _, _, _, .nl _ _ _ => rfl
    | _, _, _, .withL₁ d => cFocusL_weakR_premises hTop B hu d
    | _, _, _, .withL₂ d => cFocusL_weakR_premises hTop B hu d
    | _, _, _, .parL _ _ d₁ d₂ => by
        change (cFocusL_weakR hTop B hu d₁).premises ++ (cFocusL_weakR hTop B hu d₂).premises =
          (d₁.premises ++ d₂.premises).map _
        rw [cFocusL_weakR_premises hTop B hu d₁, cFocusL_weakR_premises hTop B hu d₂,
          List.map_append]
    | _, _, _, .botL _ _ => rfl
    | _, _, _, .impL _ _ d₁ d₂ => by
        change (cFocusR_weakR hTop B hu d₁).premises ++ (cFocusL_weakR hTop B hu d₂).premises =
          (d₁.premises ++ d₂.premises).map _
        rw [cFocusR_weakR_premises hTop B hu d₁, cFocusL_weakR_premises hTop B hu d₂,
          List.map_append]
    | Γ, .qmark _ A, Δ, .qmarkL _ _ => by
        change cActivePremises sig Γ [A] [] ((u, B) :: Δ) =
          (cActivePremises sig Γ [A] [] Δ).map _
        simp only [cActivePremises_singleL, List.map_map, Function.comp_def, List.cons_append]
end

/-- Height-preserving left passive unrestricted weakening on `CProvN`. -/
public theorem cProvN_weakL (hTop : sig.IsUnrTop)
    {u : sig.Z} (A : CNPlus sig.Z PA NA) (hu : u ∈ sig.unr) :
    ∀ {n : ℕ} {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)},
      CProvN sig n ⟨Γ, Δ⟩ → CProvN sig n ⟨(u, A) :: Γ, Δ⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro Γ Δ hd
      cases hd with
      | mono h => exact .mono (ih _ (Nat.lt_succ_self _) h)
      | @step n₀ _ r hp =>
          cases r with
          | rdr sel hr f =>
              refine .step (.rdr sel hr (cFocusR_weakL hTop A hu f)) (fun S' hS' ↦ ?_)
              change S' ∈ (cFocusR_weakL hTop A hu f).premises at hS'
              rw [cFocusR_weakL_premises] at hS'
              rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
              exact ih n₀ (Nat.lt_succ_self _) (hp S hS)
          | udr mem hu' f =>
              refine .step (.udr mem hu' (cFocusR_weakL hTop A hu f)) (fun S' hS' ↦ ?_)
              change S' ∈ (cFocusR_weakL hTop A hu f).premises at hS'
              rw [cFocusR_weakL_premises] at hS'
              rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
              exact ih n₀ (Nat.lt_succ_self _) (hp S hS)
          | rdl sel hr f =>
              refine .step (.rdl (.there (u, A) sel) hr (cFocusL_weakL hTop A hu f))
                (fun S' hS' ↦ ?_)
              change S' ∈ (cFocusL_weakL hTop A hu f).premises at hS'
              rw [cFocusL_weakL_premises] at hS'
              rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
              exact ih n₀ (Nat.lt_succ_self _) (hp S hS)
          | udl mem hu' f =>
              refine .step (.udl (.there (u, A) mem) hu' (cFocusL_weakL hTop A hu f))
                (fun S' hS' ↦ ?_)
              change S' ∈ (cFocusL_weakL hTop A hu f).premises at hS'
              rw [cFocusL_weakL_premises] at hS'
              rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
              exact ih n₀ (Nat.lt_succ_self _) (hp S hS)

/-- Height-preserving right passive unrestricted weakening on `CProvN`. -/
public theorem cProvN_weakR (hTop : sig.IsUnrTop)
    {u : sig.Z} (B : CPMinus sig.Z PA NA) (hu : u ∈ sig.unr) :
    ∀ {n : ℕ} {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)},
      CProvN sig n ⟨Γ, Δ⟩ → CProvN sig n ⟨Γ, (u, B) :: Δ⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro Γ Δ hd
      cases hd with
      | mono h => exact .mono (ih _ (Nat.lt_succ_self _) h)
      | @step n₀ _ r hp =>
          cases r with
          | rdr sel hr f =>
              refine .step (.rdr (.there (u, B) sel) hr (cFocusR_weakR hTop B hu f))
                (fun S' hS' ↦ ?_)
              change S' ∈ (cFocusR_weakR hTop B hu f).premises at hS'
              rw [cFocusR_weakR_premises] at hS'
              rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
              exact ih n₀ (Nat.lt_succ_self _) (hp S hS)
          | udr mem hu' f =>
              refine .step (.udr (.there (u, B) mem) hu' (cFocusR_weakR hTop B hu f))
                (fun S' hS' ↦ ?_)
              change S' ∈ (cFocusR_weakR hTop B hu f).premises at hS'
              rw [cFocusR_weakR_premises] at hS'
              rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
              exact ih n₀ (Nat.lt_succ_self _) (hp S hS)
          | rdl sel hr f =>
              refine .step (.rdl sel hr (cFocusL_weakR hTop B hu f)) (fun S' hS' ↦ ?_)
              change S' ∈ (cFocusL_weakR hTop B hu f).premises at hS'
              rw [cFocusL_weakR_premises] at hS'
              rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
              exact ih n₀ (Nat.lt_succ_self _) (hp S hS)
          | udl mem hu' f =>
              refine .step (.udl mem hu' (cFocusL_weakR hTop B hu f)) (fun S' hS' ↦ ?_)
              change S' ∈ (cFocusL_weakR hTop B hu f).premises at hS'
              rw [cFocusL_weakR_premises] at hS'
              rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
              exact ih n₀ (Nat.lt_succ_self _) (hp S hS)

/-- Left passive unrestricted weakening on `CProv`. -/
public theorem cProv_weakL (hTop : sig.IsUnrTop)
    {u : sig.Z} (A : CNPlus sig.Z PA NA) (hu : u ∈ sig.unr) {Γ Δ}
    (h : CProv sig ⟨Γ, Δ⟩) : CProv sig ⟨(u, A) :: Γ, Δ⟩ :=
  (cProvN_iff_cProv _).mp <|
    ((cProvN_iff_cProv _).mpr h).elim fun n hn ↦ ⟨n, cProvN_weakL hTop A hu hn⟩

/-- Right passive unrestricted weakening on `CProv`. -/
public theorem cProv_weakR (hTop : sig.IsUnrTop)
    {u : sig.Z} (B : CPMinus sig.Z PA NA) (hu : u ∈ sig.unr) {Γ Δ}
    (h : CProv sig ⟨Γ, Δ⟩) : CProv sig ⟨Γ, (u, B) :: Δ⟩ :=
  (cProvN_iff_cProv _).mp <|
    ((cProvN_iff_cProv _).mpr h).elim fun n hn ↦ ⟨n, cProvN_weakR hTop B hu hn⟩

/-- List left passive unrestricted weakening on `CProv`. -/
public theorem cProv_weakL_list (hTop : sig.IsUnrTop)
    {Γ₀ Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
    (hU : AllUnr sig.unr Γ₀) (h : CProv sig ⟨Γ, Δ⟩) : CProv sig ⟨Γ₀ ++ Γ, Δ⟩ := by
  induction Γ₀ with
  | nil => exact h
  | cons x _ ih =>
      exact cProv_weakL hTop x.2 (hU x List.mem_cons_self)
        (ih (fun y hy ↦ hU y (List.mem_cons_of_mem _ hy)))

/-- List right passive unrestricted weakening on `CProv`. -/
public theorem cProv_weakR_list (hTop : sig.IsUnrTop)
    {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ₀ Δ : List (sig.Z × CPMinus sig.Z PA NA)}
    (hU : AllUnr sig.unr Δ₀) (h : CProv sig ⟨Γ, Δ⟩) : CProv sig ⟨Γ, Δ₀ ++ Δ⟩ := by
  induction Δ₀ with
  | nil => exact h
  | cons x _ ih =>
      exact cProv_weakR hTop x.2 (hU x List.mem_cons_self)
        (ih (fun y hy ↦ hU y (List.mem_cons_of_mem _ hy)))

/-- List left weakening of a right-focused derivation along with `CProv` premises. -/
public theorem cFocusR_weakL_list (hTop : sig.IsUnrTop)
    {Γ₀ Γ : List (sig.Z × CNPlus sig.Z PA NA)} {P : CPos sig.Z PA NA}
    {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (hU : AllUnr sig.unr Γ₀)
    (f : CFocusR sig Γ P Δ) (hf : ∀ S ∈ f.premises, CProv sig S) :
    ∃ f' : CFocusR sig (Γ₀ ++ Γ) P Δ, ∀ S ∈ f'.premises, CProv sig S := by
  induction Γ₀ with
  | nil => exact ⟨f, hf⟩
  | cons x xs ih =>
      rcases ih (fun y hy ↦ hU y (List.mem_cons_of_mem _ hy)) with ⟨f₁, hf₁⟩
      refine ⟨cFocusR_weakL hTop x.2 (hU x List.mem_cons_self) f₁, fun S' hS' ↦ ?_⟩
      rw [cFocusR_weakL_premises] at hS'
      rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
      exact cProv_weakL hTop x.2 (hU x List.mem_cons_self) (hf₁ S hS)

/-- List right weakening of a right-focused derivation along with `CProv` premises. -/
public theorem cFocusR_weakR_list (hTop : sig.IsUnrTop)
    {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {P : CPos sig.Z PA NA}
    {Δ₀ Δ : List (sig.Z × CPMinus sig.Z PA NA)} (hU : AllUnr sig.unr Δ₀)
    (f : CFocusR sig Γ P Δ) (hf : ∀ S ∈ f.premises, CProv sig S) :
    ∃ f' : CFocusR sig Γ P (Δ₀ ++ Δ), ∀ S ∈ f'.premises, CProv sig S := by
  induction Δ₀ with
  | nil => exact ⟨f, hf⟩
  | cons x xs ih =>
      rcases ih (fun y hy ↦ hU y (List.mem_cons_of_mem _ hy)) with ⟨f₁, hf₁⟩
      refine ⟨cFocusR_weakR hTop x.2 (hU x List.mem_cons_self) f₁, fun S' hS' ↦ ?_⟩
      rw [cFocusR_weakR_premises] at hS'
      rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
      exact cProv_weakR hTop x.2 (hU x List.mem_cons_self) (hf₁ S hS)

/-- List left weakening of a left-focused derivation along with `CProv` premises. -/
public theorem cFocusL_weakL_list (hTop : sig.IsUnrTop)
    {Γ₀ Γ : List (sig.Z × CNPlus sig.Z PA NA)} {N : CNeg sig.Z PA NA}
    {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (hU : AllUnr sig.unr Γ₀)
    (f : CFocusL sig Γ N Δ) (hf : ∀ S ∈ f.premises, CProv sig S) :
    ∃ f' : CFocusL sig (Γ₀ ++ Γ) N Δ, ∀ S ∈ f'.premises, CProv sig S := by
  induction Γ₀ with
  | nil => exact ⟨f, hf⟩
  | cons x xs ih =>
      rcases ih (fun y hy ↦ hU y (List.mem_cons_of_mem _ hy)) with ⟨f₁, hf₁⟩
      refine ⟨cFocusL_weakL hTop x.2 (hU x List.mem_cons_self) f₁, fun S' hS' ↦ ?_⟩
      rw [cFocusL_weakL_premises] at hS'
      rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
      exact cProv_weakL hTop x.2 (hU x List.mem_cons_self) (hf₁ S hS)

/-- List right weakening of a left-focused derivation along with `CProv` premises. -/
public theorem cFocusL_weakR_list (hTop : sig.IsUnrTop)
    {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {N : CNeg sig.Z PA NA}
    {Δ₀ Δ : List (sig.Z × CPMinus sig.Z PA NA)} (hU : AllUnr sig.unr Δ₀)
    (f : CFocusL sig Γ N Δ) (hf : ∀ S ∈ f.premises, CProv sig S) :
    ∃ f' : CFocusL sig Γ N (Δ₀ ++ Δ), ∀ S ∈ f'.premises, CProv sig S := by
  induction Δ₀ with
  | nil => exact ⟨f, hf⟩
  | cons x xs ih =>
      rcases ih (fun y hy ↦ hU y (List.mem_cons_of_mem _ hy)) with ⟨f₁, hf₁⟩
      refine ⟨cFocusL_weakR hTop x.2 (hU x List.mem_cons_self) f₁, fun S' hS' ↦ ?_⟩
      rw [cFocusL_weakR_premises] at hS'
      rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
      exact cProv_weakR hTop x.2 (hU x List.mem_cons_self) (hf₁ S hS)

end Weakening

/-! ### Height-preserving passive unrestricted contraction -/

section Contraction

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

private def cFocusR_contrL_pr {u : sig.Z} {A : CNPlus sig.Z PA NA} {p : PA}
    {Γ Γ' : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
    {w : sig.Z} (sel : Select (w, .patom p) ((u, A) :: (u, A) :: Γ) Γ')
    (hΓ : AllUnr sig.unr Γ') (hΔ : AllUnr sig.unr Δ) :
    CFocusR sig ((u, A) :: Γ) (.atom p) Δ :=
  match sel with
  | .here _ => .pr (.here Γ) (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx)) hΔ
  | .there _ (.here _) => .pr (.here Γ) (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx)) hΔ
  | .there _ (.there _ sel') =>
      .pr (.there (u, A) sel')
        (AllUnr.cons (hΓ _ List.mem_cons_self)
          (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))
        hΔ

private def cFocusL_contrR_nl {u : sig.Z} {B : CPMinus sig.Z PA NA} {n : NA}
    {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ Δ' : List (sig.Z × CPMinus sig.Z PA NA)}
    {w : sig.Z} (sel : Select (w, .natom n) ((u, B) :: (u, B) :: Δ) Δ')
    (hΓ : AllUnr sig.unr Γ) (hΔ : AllUnr sig.unr Δ') :
    CFocusL sig Γ (.atom n) ((u, B) :: Δ) :=
  match sel with
  | .here _ => .nl (.here Δ) hΓ (fun x hx ↦ hΔ x (List.mem_cons_of_mem _ hx))
  | .there _ (.here _) => .nl (.here Δ) hΓ (fun x hx ↦ hΔ x (List.mem_cons_of_mem _ hx))
  | .there _ (.there _ sel') =>
      .nl (.there (u, B) sel') hΓ
        (AllUnr.cons (hΔ _ List.mem_cons_self)
          (fun x hx ↦ hΔ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))

mutual
  private theorem cFocusR_contrL {u : sig.Z} {A : CNPlus sig.Z PA NA} (hu : u ∈ sig.unr) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {P : CPos sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
        (d : CFocusR sig ((u, A) :: (u, A) :: Γ) P Δ),
        ∃ d' : CFocusR sig ((u, A) :: Γ) P Δ,
          ∀ S' ∈ d'.premises, ∃ Γ₀, S'.left = (u, A) :: Γ₀ ∧
            ⟨(u, A) :: (u, A) :: Γ₀, S'.right⟩ ∈ d.premises
    | _, _, _, .pr sel hΓ hΔ =>
        ⟨cFocusR_contrL_pr sel hΓ hΔ, fun _ h ↦ by
          cases sel with
          | here _ => exact nomatch h
          | there _ s => cases s <;> exact nomatch h⟩
    | _, _, _, .tensR spL spR d₁ d₂ => by
        cases spL with
        | left _ hr _ => exact absurd hu hr
        | right _ hr _ => exact absurd hu hr
        | unr _ _ spL₁ =>
            cases spL₁ with
            | left _ hr _ => exact absurd hu hr
            | right _ hr _ => exact absurd hu hr
            | unr _ _ spL' =>
                rcases cFocusR_contrL hu d₁ with ⟨d₁', h₁⟩
                rcases cFocusR_contrL hu d₂ with ⟨d₂', h₂⟩
                refine ⟨.tensR (.unr A hu spL') spR d₁' d₂', fun S' hS' ↦ ?_⟩
                rcases List.mem_append.mp hS' with hS' | hS'
                · rcases h₁ S' hS' with ⟨Γ₀, hEq, hMem⟩
                  exact ⟨Γ₀, hEq, List.mem_append_left _ hMem⟩
                · rcases h₂ S' hS' with ⟨Γ₀, hEq, hMem⟩
                  exact ⟨Γ₀, hEq, List.mem_append_right _ hMem⟩
    | _, _, _, .oneR hΓ hΔ =>
        ⟨.oneR (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx)) hΔ, fun _ h ↦ nomatch h⟩
    | _, _, _, .plusR₁ d =>
        let ⟨d', h⟩ := cFocusR_contrL hu d
        ⟨.plusR₁ d', h⟩
    | _, _, _, .plusR₂ d =>
        let ⟨d', h⟩ := cFocusR_contrL hu d
        ⟨.plusR₂ d', h⟩
    | Γ, .bang _ B, Δ, .bangR hΓ hΔ =>
        ⟨.bangR (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx)) hΔ, fun S' hS' ↦ by
          change S' ∈ cActivePremises sig ((u, A) :: Γ) [] [B] Δ at hS'
          rw [cActivePremises_singleR] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          refine ⟨Γ ++ p.1, rfl, ?_⟩
          change ⟨((u, A) :: (u, A) :: Γ) ++ p.1, Δ ++ p.2⟩ ∈
            cActivePremises sig ((u, A) :: (u, A) :: Γ) [] [B] Δ
          rw [cActivePremises_singleR]
          exact List.mem_map_of_mem hp⟩

  private theorem cFocusL_contrL {u : sig.Z} {A : CNPlus sig.Z PA NA} (hu : u ∈ sig.unr) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {N : CNeg sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
        (d : CFocusL sig ((u, A) :: (u, A) :: Γ) N Δ),
        ∃ d' : CFocusL sig ((u, A) :: Γ) N Δ,
          ∀ S' ∈ d'.premises, ∃ Γ₀, S'.left = (u, A) :: Γ₀ ∧
            ⟨(u, A) :: (u, A) :: Γ₀, S'.right⟩ ∈ d.premises
    | _, _, _, .nl sel hΓ hΔ =>
        ⟨.nl sel (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx)) hΔ, fun _ h ↦ nomatch h⟩
    | _, _, _, .withL₁ d =>
        let ⟨d', h⟩ := cFocusL_contrL hu d
        ⟨.withL₁ d', h⟩
    | _, _, _, .withL₂ d =>
        let ⟨d', h⟩ := cFocusL_contrL hu d
        ⟨.withL₂ d', h⟩
    | _, _, _, .parL spL spR d₁ d₂ => by
        cases spL with
        | left _ hr _ => exact absurd hu hr
        | right _ hr _ => exact absurd hu hr
        | unr _ _ spL₁ =>
            cases spL₁ with
            | left _ hr _ => exact absurd hu hr
            | right _ hr _ => exact absurd hu hr
            | unr _ _ spL' =>
                rcases cFocusL_contrL hu d₁ with ⟨d₁', h₁⟩
                rcases cFocusL_contrL hu d₂ with ⟨d₂', h₂⟩
                refine ⟨.parL (.unr A hu spL') spR d₁' d₂', fun S' hS' ↦ ?_⟩
                rcases List.mem_append.mp hS' with hS' | hS'
                · rcases h₁ S' hS' with ⟨Γ₀, hEq, hMem⟩
                  exact ⟨Γ₀, hEq, List.mem_append_left _ hMem⟩
                · rcases h₂ S' hS' with ⟨Γ₀, hEq, hMem⟩
                  exact ⟨Γ₀, hEq, List.mem_append_right _ hMem⟩
    | _, _, _, .botL hΓ hΔ =>
        ⟨.botL (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx)) hΔ, fun _ h ↦ nomatch h⟩
    | _, _, _, .impL spL spR d₁ d₂ => by
        cases spL with
        | left _ hr _ => exact absurd hu hr
        | right _ hr _ => exact absurd hu hr
        | unr _ _ spL₁ =>
            cases spL₁ with
            | left _ hr _ => exact absurd hu hr
            | right _ hr _ => exact absurd hu hr
            | unr _ _ spL' =>
                rcases cFocusR_contrL hu d₁ with ⟨d₁', h₁⟩
                rcases cFocusL_contrL hu d₂ with ⟨d₂', h₂⟩
                refine ⟨.impL (.unr A hu spL') spR d₁' d₂', fun S' hS' ↦ ?_⟩
                rcases List.mem_append.mp hS' with hS' | hS'
                · rcases h₁ S' hS' with ⟨Γ₀, hEq, hMem⟩
                  exact ⟨Γ₀, hEq, List.mem_append_left _ hMem⟩
                · rcases h₂ S' hS' with ⟨Γ₀, hEq, hMem⟩
                  exact ⟨Γ₀, hEq, List.mem_append_right _ hMem⟩
    | Γ, .qmark _ B, Δ, .qmarkL hΓ hΔ =>
        ⟨.qmarkL (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx)) hΔ, fun S' hS' ↦ by
          change S' ∈ cActivePremises sig ((u, A) :: Γ) [B] [] Δ at hS'
          rw [cActivePremises_singleL] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          refine ⟨Γ ++ p.1, rfl, ?_⟩
          change ⟨((u, A) :: (u, A) :: Γ) ++ p.1, Δ ++ p.2⟩ ∈
            cActivePremises sig ((u, A) :: (u, A) :: Γ) [B] [] Δ
          rw [cActivePremises_singleL]
          exact List.mem_map_of_mem hp⟩
end

mutual
  private theorem cFocusR_contrR {u : sig.Z} {B : CPMinus sig.Z PA NA} (hu : u ∈ sig.unr) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {P : CPos sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
        (d : CFocusR sig Γ P ((u, B) :: (u, B) :: Δ)),
        ∃ d' : CFocusR sig Γ P ((u, B) :: Δ),
          ∀ S' ∈ d'.premises, ∃ Δ₀, S'.right = (u, B) :: Δ₀ ∧
            ⟨S'.left, (u, B) :: (u, B) :: Δ₀⟩ ∈ d.premises
    | _, _, _, .pr sel hΓ hΔ =>
        ⟨.pr sel hΓ (fun x hx ↦ hΔ x (List.mem_cons_of_mem _ hx)), fun _ h ↦ nomatch h⟩
    | _, _, _, .tensR spL spR d₁ d₂ => by
        cases spR with
        | left _ hr _ => exact absurd hu hr
        | right _ hr _ => exact absurd hu hr
        | unr _ _ spR₁ =>
            cases spR₁ with
            | left _ hr _ => exact absurd hu hr
            | right _ hr _ => exact absurd hu hr
            | unr _ _ spR' =>
                rcases cFocusR_contrR hu d₁ with ⟨d₁', h₁⟩
                rcases cFocusR_contrR hu d₂ with ⟨d₂', h₂⟩
                refine ⟨.tensR spL (.unr B hu spR') d₁' d₂', fun S' hS' ↦ ?_⟩
                rcases List.mem_append.mp hS' with hS' | hS'
                · rcases h₁ S' hS' with ⟨Δ₀, hEq, hMem⟩
                  exact ⟨Δ₀, hEq, List.mem_append_left _ hMem⟩
                · rcases h₂ S' hS' with ⟨Δ₀, hEq, hMem⟩
                  exact ⟨Δ₀, hEq, List.mem_append_right _ hMem⟩
    | _, _, _, .oneR hΓ hΔ =>
        ⟨.oneR hΓ (fun x hx ↦ hΔ x (List.mem_cons_of_mem _ hx)), fun _ h ↦ nomatch h⟩
    | _, _, _, .plusR₁ d =>
        let ⟨d', h⟩ := cFocusR_contrR hu d
        ⟨.plusR₁ d', h⟩
    | _, _, _, .plusR₂ d =>
        let ⟨d', h⟩ := cFocusR_contrR hu d
        ⟨.plusR₂ d', h⟩
    | Γ, .bang _ A, Δ, .bangR hΓ hΔ =>
        ⟨.bangR hΓ (fun y hy ↦ hΔ y (List.mem_cons_of_mem _ hy)), fun S' hS' ↦ by
          change S' ∈ cActivePremises sig Γ [] [A] ((u, B) :: Δ) at hS'
          rw [cActivePremises_singleR] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          refine ⟨Δ ++ p.2, rfl, ?_⟩
          change ⟨Γ ++ p.1, ((u, B) :: (u, B) :: Δ) ++ p.2⟩ ∈
            cActivePremises sig Γ [] [A] ((u, B) :: (u, B) :: Δ)
          rw [cActivePremises_singleR]
          exact List.mem_map_of_mem hp⟩

  private theorem cFocusL_contrR {u : sig.Z} {B : CPMinus sig.Z PA NA} (hu : u ∈ sig.unr) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {N : CNeg sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
        (d : CFocusL sig Γ N ((u, B) :: (u, B) :: Δ)),
        ∃ d' : CFocusL sig Γ N ((u, B) :: Δ),
          ∀ S' ∈ d'.premises, ∃ Δ₀, S'.right = (u, B) :: Δ₀ ∧
            ⟨S'.left, (u, B) :: (u, B) :: Δ₀⟩ ∈ d.premises
    | _, _, _, .nl sel hΓ hΔ =>
        ⟨cFocusL_contrR_nl sel hΓ hΔ, fun _ h ↦ by
          cases sel with
          | here _ => exact nomatch h
          | there _ s => cases s <;> exact nomatch h⟩
    | _, _, _, .withL₁ d =>
        let ⟨d', h⟩ := cFocusL_contrR hu d
        ⟨.withL₁ d', h⟩
    | _, _, _, .withL₂ d =>
        let ⟨d', h⟩ := cFocusL_contrR hu d
        ⟨.withL₂ d', h⟩
    | _, _, _, .parL spL spR d₁ d₂ => by
        cases spR with
        | left _ hr _ => exact absurd hu hr
        | right _ hr _ => exact absurd hu hr
        | unr _ _ spR₁ =>
            cases spR₁ with
            | left _ hr _ => exact absurd hu hr
            | right _ hr _ => exact absurd hu hr
            | unr _ _ spR' =>
                rcases cFocusL_contrR hu d₁ with ⟨d₁', h₁⟩
                rcases cFocusL_contrR hu d₂ with ⟨d₂', h₂⟩
                refine ⟨.parL spL (.unr B hu spR') d₁' d₂', fun S' hS' ↦ ?_⟩
                rcases List.mem_append.mp hS' with hS' | hS'
                · rcases h₁ S' hS' with ⟨Δ₀, hEq, hMem⟩
                  exact ⟨Δ₀, hEq, List.mem_append_left _ hMem⟩
                · rcases h₂ S' hS' with ⟨Δ₀, hEq, hMem⟩
                  exact ⟨Δ₀, hEq, List.mem_append_right _ hMem⟩
    | _, _, _, .botL hΓ hΔ =>
        ⟨.botL hΓ (fun x hx ↦ hΔ x (List.mem_cons_of_mem _ hx)), fun _ h ↦ nomatch h⟩
    | _, _, _, .impL spL spR d₁ d₂ => by
        cases spR with
        | left _ hr _ => exact absurd hu hr
        | right _ hr _ => exact absurd hu hr
        | unr _ _ spR₁ =>
            cases spR₁ with
            | left _ hr _ => exact absurd hu hr
            | right _ hr _ => exact absurd hu hr
            | unr _ _ spR' =>
                rcases cFocusR_contrR hu d₁ with ⟨d₁', h₁⟩
                rcases cFocusL_contrR hu d₂ with ⟨d₂', h₂⟩
                refine ⟨.impL spL (.unr B hu spR') d₁' d₂', fun S' hS' ↦ ?_⟩
                rcases List.mem_append.mp hS' with hS' | hS'
                · rcases h₁ S' hS' with ⟨Δ₀, hEq, hMem⟩
                  exact ⟨Δ₀, hEq, List.mem_append_left _ hMem⟩
                · rcases h₂ S' hS' with ⟨Δ₀, hEq, hMem⟩
                  exact ⟨Δ₀, hEq, List.mem_append_right _ hMem⟩
    | Γ, .qmark _ A, Δ, .qmarkL hΓ hΔ =>
        ⟨.qmarkL hΓ (fun y hy ↦ hΔ y (List.mem_cons_of_mem _ hy)), fun S' hS' ↦ by
          change S' ∈ cActivePremises sig Γ [A] [] ((u, B) :: Δ) at hS'
          rw [cActivePremises_singleL] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          refine ⟨Δ ++ p.2, rfl, ?_⟩
          change ⟨Γ ++ p.1, ((u, B) :: (u, B) :: Δ) ++ p.2⟩ ∈
            cActivePremises sig Γ [A] [] ((u, B) :: (u, B) :: Δ)
          rw [cActivePremises_singleL]
          exact List.mem_map_of_mem hp⟩
end

/-- Height-preserving left passive unrestricted contraction on `CProvN`. -/
public theorem cProvN_contrL {u : sig.Z} (A : CNPlus sig.Z PA NA) (hu : u ∈ sig.unr) :
    ∀ {n : ℕ} {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)},
      CProvN sig n ⟨(u, A) :: (u, A) :: Γ, Δ⟩ → CProvN sig n ⟨(u, A) :: Γ, Δ⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro Γ Δ hd
      cases hd with
      | mono h => exact .mono (ih _ (Nat.lt_succ_self _) h)
      | @step n₀ _ r hp =>
          cases r with
          | rdr sel hr f =>
              rcases cFocusR_contrL hu f with ⟨f', hf'⟩
              refine .step (.rdr sel hr f') (fun S' hS' ↦ ?_)
              rcases hf' S' hS' with ⟨Γ₀, hEq, hMem⟩
              rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
              exact ih n₀ (Nat.lt_succ_self _) (hp _ hMem)
          | udr mem hu' f =>
              rcases cFocusR_contrL hu f with ⟨f', hf'⟩
              refine .step (.udr mem hu' f') (fun S' hS' ↦ ?_)
              rcases hf' S' hS' with ⟨Γ₀, hEq, hMem⟩
              rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
              exact ih n₀ (Nat.lt_succ_self _) (hp _ hMem)
          | rdl sel hr f =>
              cases sel with
              | here _ => exact absurd hu hr
              | there _ s =>
                  cases s with
                  | here _ => exact absurd hu hr
                  | there _ sel' =>
                      rcases cFocusL_contrL hu f with ⟨f', hf'⟩
                      refine .step (.rdl (.there (u, A) sel') hr f') (fun S' hS' ↦ ?_)
                      rcases hf' S' hS' with ⟨Γ₀, hEq, hMem⟩
                      rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
                      exact ih n₀ (Nat.lt_succ_self _) (hp _ hMem)
          | udl mem hu' f =>
              rcases cFocusL_contrL hu f with ⟨f', hf'⟩
              have mem' : MemT _ ((u, A) :: Γ) :=
                match mem with
                | .here _ => .here Γ
                | .there _ (.here _) => .here Γ
                | .there _ (.there _ m') => .there (u, A) m'
              refine .step (.udl mem' hu' f') (fun S' hS' ↦ ?_)
              rcases hf' S' hS' with ⟨Γ₀, hEq, hMem⟩
              rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
              exact ih n₀ (Nat.lt_succ_self _) (hp _ hMem)

/-- Height-preserving right passive unrestricted contraction on `CProvN`. -/
public theorem cProvN_contrR {u : sig.Z} (B : CPMinus sig.Z PA NA) (hu : u ∈ sig.unr) :
    ∀ {n : ℕ} {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)},
      CProvN sig n ⟨Γ, (u, B) :: (u, B) :: Δ⟩ → CProvN sig n ⟨Γ, (u, B) :: Δ⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro Γ Δ hd
      cases hd with
      | mono h => exact .mono (ih _ (Nat.lt_succ_self _) h)
      | @step n₀ _ r hp =>
          cases r with
          | rdr sel hr f =>
              cases sel with
              | here _ => exact absurd hu hr
              | there _ s =>
                  cases s with
                  | here _ => exact absurd hu hr
                  | there _ sel' =>
                      rcases cFocusR_contrR hu f with ⟨f', hf'⟩
                      refine .step (.rdr (.there (u, B) sel') hr f') (fun S' hS' ↦ ?_)
                      rcases hf' S' hS' with ⟨Δ₀, hEq, hMem⟩
                      rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
                      exact ih n₀ (Nat.lt_succ_self _) (hp _ hMem)
          | udr mem hu' f =>
              rcases cFocusR_contrR hu f with ⟨f', hf'⟩
              have mem' : MemT _ ((u, B) :: Δ) :=
                match mem with
                | .here _ => .here Δ
                | .there _ (.here _) => .here Δ
                | .there _ (.there _ m') => .there (u, B) m'
              refine .step (.udr mem' hu' f') (fun S' hS' ↦ ?_)
              rcases hf' S' hS' with ⟨Δ₀, hEq, hMem⟩
              rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
              exact ih n₀ (Nat.lt_succ_self _) (hp _ hMem)
          | rdl sel hr f =>
              rcases cFocusL_contrR hu f with ⟨f', hf'⟩
              refine .step (.rdl sel hr f') (fun S' hS' ↦ ?_)
              rcases hf' S' hS' with ⟨Δ₀, hEq, hMem⟩
              rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
              exact ih n₀ (Nat.lt_succ_self _) (hp _ hMem)
          | udl mem hu' f =>
              rcases cFocusL_contrR hu f with ⟨f', hf'⟩
              refine .step (.udl mem hu' f') (fun S' hS' ↦ ?_)
              rcases hf' S' hS' with ⟨Δ₀, hEq, hMem⟩
              rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
              exact ih n₀ (Nat.lt_succ_self _) (hp _ hMem)

/-- Left passive unrestricted contraction on `CProv`. -/
public theorem cProv_contrL {u : sig.Z} (A : CNPlus sig.Z PA NA) (hu : u ∈ sig.unr) {Γ Δ}
    (h : CProv sig ⟨(u, A) :: (u, A) :: Γ, Δ⟩) : CProv sig ⟨(u, A) :: Γ, Δ⟩ :=
  (cProvN_iff_cProv _).mp <|
    ((cProvN_iff_cProv _).mpr h).elim fun n hn ↦ ⟨n, cProvN_contrL A hu hn⟩

/-- Right passive unrestricted contraction on `CProv`. -/
public theorem cProv_contrR {u : sig.Z} (B : CPMinus sig.Z PA NA) (hu : u ∈ sig.unr) {Γ Δ}
    (h : CProv sig ⟨Γ, (u, B) :: (u, B) :: Δ⟩) : CProv sig ⟨Γ, (u, B) :: Δ⟩ :=
  (cProvN_iff_cProv _).mp <|
    ((cProvN_iff_cProv _).mpr h).elim fun n hn ↦ ⟨n, cProvN_contrR B hu hn⟩

/-- List left passive unrestricted contraction on `CProv`. -/
public theorem cProv_contrL_list {Γ₀ Γ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (hU : AllUnr sig.unr Γ₀)
    (h : CProv sig ⟨Γ₀ ++ Γ₀ ++ Γ, Δ⟩) : CProv sig ⟨Γ₀ ++ Γ, Δ⟩ := by
  induction Γ₀ generalizing Γ with
  | nil => exact h
  | cons x xs ih =>
      have hxU : x.1 ∈ sig.unr := hU x List.mem_cons_self
      have hxsU : AllUnr sig.unr xs := fun y hy ↦ hU y (List.mem_cons_of_mem _ hy)
      have h1 : CProv sig ⟨x :: x :: (xs ++ xs ++ Γ), Δ⟩ :=
        cProv_perm_lr (by
          simp only [List.append_assoc, List.cons_append]
          exact List.Perm.cons x List.perm_middle)
          (List.Perm.refl _) h
      have h2 : CProv sig ⟨xs ++ xs ++ (x :: Γ), Δ⟩ :=
        cProv_perm_lr List.perm_middle.symm (List.Perm.refl _) (cProv_contrL x.2 hxU h1)
      exact cProv_perm_lr List.perm_middle (List.Perm.refl _) (ih hxsU h2)

/-- List right passive unrestricted contraction on `CProv`. -/
public theorem cProv_contrR_list {Γ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ₀ Δ : List (sig.Z × CPMinus sig.Z PA NA)} (hU : AllUnr sig.unr Δ₀)
    (h : CProv sig ⟨Γ, Δ₀ ++ Δ₀ ++ Δ⟩) : CProv sig ⟨Γ, Δ₀ ++ Δ⟩ := by
  induction Δ₀ generalizing Δ with
  | nil => exact h
  | cons x xs ih =>
      have hxU : x.1 ∈ sig.unr := hU x List.mem_cons_self
      have hxsU : AllUnr sig.unr xs := fun y hy ↦ hU y (List.mem_cons_of_mem _ hy)
      have h1 : CProv sig ⟨Γ, x :: x :: (xs ++ xs ++ Δ)⟩ :=
        cProv_perm_lr (List.Perm.refl _) (by
          simp only [List.append_assoc, List.cons_append]
          exact List.Perm.cons x List.perm_middle) h
      have h2 : CProv sig ⟨Γ, xs ++ xs ++ (x :: Δ)⟩ :=
        cProv_perm_lr (List.Perm.refl _) List.perm_middle.symm (cProv_contrR x.2 hxU h1)
      exact cProv_perm_lr (List.Perm.refl _) List.perm_middle (ih hxsU h2)

/-- Combined `CtxSplit` + `Select` + `AllUnr` left elimination on `CProv`. -/
public theorem cProv_of_ctxSplit_select_allUnrL {z : sig.Z} {A : CNPlus sig.Z PA NA}
    {Γ Γ₁ Γ₁' Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
    (sp : CtxSplit sig.unr Γ Γ₁ Γ₂) (sel : Select (z, A) Γ₁ Γ₁') (hU : AllUnr sig.unr Γ₁')
    (h : CProv sig ⟨(z, A) :: Γ₂, Δ⟩) : CProv sig ⟨Γ, Δ⟩ := by
  by_cases hz : z ∈ sig.unr
  · have hU₁ : AllUnr sig.unr Γ₁ := fun x hx ↦ by
      rcases List.mem_cons.mp (sel.toPerm.mem_iff.mp hx) with rfl | hx'
      · exact hz
      · exact hU x hx'
    have hEq : Γ = Γ₂ := ctxSplit_eq_right_of_allUnrLeft sp hU₁
    subst hEq
    have hMem : (z, A) ∈ Γ := ctxSplit_mem_right_of_unr_left sp sel.mem hz
    rcases List.mem_iff_append.mp hMem with ⟨l₁, l₂, rfl⟩
    have hPerm : ((z, A) :: (l₁ ++ (z, A) :: l₂)).Perm ((z, A) :: (z, A) :: (l₁ ++ l₂)) :=
      List.Perm.cons _ List.perm_middle
    have hC := cProv_contrL A hz (cProv_perm_lr hPerm (List.Perm.refl _) h)
    exact cProv_perm_lr List.perm_middle.symm (List.Perm.refl _) hC
  · exact cProv_perm_lr (ctxSplit_perm_of_select_allUnrL sp sel hz hU).symm (List.Perm.refl _) h

/-- Combined `CtxSplit` + `Select` + `AllUnr` right elimination on `CProv`. -/
public theorem cProv_of_ctxSplit_select_allUnrR {z : sig.Z} {B : CPMinus sig.Z PA NA}
    {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ Δ₁ Δ₁' Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    (sp : CtxSplit sig.unr Δ Δ₁ Δ₂) (sel : Select (z, B) Δ₁ Δ₁') (hU : AllUnr sig.unr Δ₁')
    (h : CProv sig ⟨Γ, (z, B) :: Δ₂⟩) : CProv sig ⟨Γ, Δ⟩ := by
  by_cases hz : z ∈ sig.unr
  · have hU₁ : AllUnr sig.unr Δ₁ := fun x hx ↦ by
      rcases List.mem_cons.mp (sel.toPerm.mem_iff.mp hx) with rfl | hx'
      · exact hz
      · exact hU x hx'
    have hEq : Δ = Δ₂ := ctxSplit_eq_right_of_allUnrLeft sp hU₁
    subst hEq
    have hMem : (z, B) ∈ Δ := ctxSplit_mem_right_of_unr_left sp sel.mem hz
    rcases List.mem_iff_append.mp hMem with ⟨l₁, l₂, rfl⟩
    have hPerm : ((z, B) :: (l₁ ++ (z, B) :: l₂)).Perm ((z, B) :: (z, B) :: (l₁ ++ l₂)) :=
      List.Perm.cons _ List.perm_middle
    have hC := cProv_contrR B hz (cProv_perm_lr (List.Perm.refl _) hPerm h)
    exact cProv_perm_lr (List.Perm.refl _) List.perm_middle.symm hC
  · exact cProv_perm_lr (List.Perm.refl _) (ctxSplit_perm_of_select_allUnrL sp sel hz hU).symm h

end Contraction

end Papers.arxiv_1006_3134

end
