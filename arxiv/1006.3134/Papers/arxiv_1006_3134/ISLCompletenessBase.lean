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

public import Papers.arxiv_1006_3134.ISL
public import Papers.arxiv_1006_3134.CSLCompletenessBase

/-!
# Structural Rules and Unary Synchronous Admissibility for ISL

This module establishes height-indexed synthetic provability `IProvN` and height-preserving
structural rules (permutation, unrestricted left weakening under `SubexpSig.IsUnrTop`,
unrestricted left contraction, left and right zone monotonicity), together with unary synchronous
rule admissibility (`plusR₁`, `plusR₂`, `withL₁`, `withL₂`) and all-unrestricted left replacement
helpers for intuitionistic subexponential logic (`ISL`).

## Main definitions

- `IProvN`: height-bounded intuitionistic synthetic provability.
- `IProv`: intuitionistic synthetic provability `Nonempty (ISynthProof sig S)`.
- `IActiveProv`: active-phase provability `∀ S ∈ iActivePremises sig Γ Ω γ, IProv sig S`.

## Main results

- `iProvN_iff_iProv`: exact equivalence between `∃ n, IProvN sig n S` and `IProv sig S`.
- `iProvN_perm`, `iProvN_weakL`, `iProvN_contrL`, `iProvN_liftL`, `iProvN_liftR`:
  height-preserving structural rules.
- `iProv_plusR₁`, `iProv_plusR₂`, `iProv_withL₁`, `iProv_withL₂`: unary focused rule
  admissibility.
-/

public section

namespace Papers.arxiv_1006_3134

universe u v w

/-! ### Height-indexed synthetic provability `IProvN` -/

section IProvNDef

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

/-- Height-bounded intuitionistic synthetic provability. -/
public inductive IProvN (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w} :
    ℕ → INeutral sig PA NA → Prop
  | step {n : ℕ} {S : INeutral sig PA NA} (r : ISynthRule sig S) :
      (∀ S' ∈ r.premises, IProvN sig n S') → IProvN sig (n + 1) S
  | mono {n : ℕ} {S : INeutral sig PA NA} :
      IProvN sig n S → IProvN sig (n + 1) S

/-- Intuitionistic synthetic provability of a neutral sequent. -/
@[expose] public def IProv (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (S : INeutral sig PA NA) : Prop :=
  Nonempty (ISynthProof sig S)

/-- Active-phase provability of an intuitionistic active sequent. -/
@[expose] public def IActiveProv (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (Γ : List (sig.Z × INPlus sig.Z PA NA)) (Ω : List (IPMinus sig.Z PA NA))
    (γ : IActiveRight sig PA NA) : Prop :=
  ∀ S ∈ iActivePremises sig Γ Ω γ, IProv sig S

/-- Monotonicity of `IProvN` in the height bound. -/
public theorem iProvN_mono {n₁ n₂ : ℕ} {S : INeutral sig PA NA} (hle : n₁ ≤ n₂)
    (h : IProvN sig n₁ S) : IProvN sig n₂ S := by
  induction hle with
  | refl => exact h
  | step _ ih => exact .mono ih

private theorem exists_iSynthList_of_forall_iProv :
    ∀ {Ss : List (INeutral sig PA NA)},
      (∀ S ∈ Ss, IProv sig S) →
      Nonempty (SynthOpenDerivList (ISynthRule sig) ISynthRule.premises (fun _ ↦ PEmpty.{1}) Ss)
  | [], _ => ⟨.nil⟩
  | S :: _, h =>
      (h S List.mem_cons_self).elim fun hd ↦
        (exists_iSynthList_of_forall_iProv (fun S' hS' ↦ h S' (List.mem_cons_of_mem _ hS'))).elim
          fun tl ↦ ⟨.cons hd tl⟩

/-- Build an `IProv` from an intuitionistic synthetic rule and proofs of all its premises. -/
public theorem iProv_step {S : INeutral sig PA NA} (r : ISynthRule sig S)
    (h : ∀ S' ∈ r.premises, IProv sig S') : IProv sig S :=
  (exists_iSynthList_of_forall_iProv h).elim fun cs ↦ ⟨.step r cs⟩

/-- Every `IProvN` yields an `IProv`. -/
public theorem iProv_of_iProvN {n : ℕ} {S : INeutral sig PA NA} (h : IProvN sig n S) :
    IProv sig S := by
  induction h with
  | step r _ ih => exact iProv_step r ih
  | mono _ ih => exact ih

mutual
  private theorem exists_iProvN_of_synth :
      ∀ {S : INeutral sig PA NA},
        SynthOpenDeriv (ISynthRule sig) ISynthRule.premises (fun _ ↦ PEmpty.{1}) S →
        ∃ n, IProvN sig n S
    | _, .leaf h => nomatch h
    | _, .step r cs =>
        let ⟨n, hn⟩ := exists_iProvN_of_synthList cs
        ⟨n + 1, .step r hn⟩

  private theorem exists_iProvN_of_synthList :
      ∀ {Ss : List (INeutral sig PA NA)},
        SynthOpenDerivList (ISynthRule sig) ISynthRule.premises (fun _ ↦ PEmpty.{1}) Ss →
        ∃ n, ∀ S ∈ Ss, IProvN sig n S
    | [], .nil => ⟨0, fun _ h ↦ nomatch h⟩
    | _ :: _, .cons hd tl =>
        let ⟨n₁, h₁⟩ := exists_iProvN_of_synth hd
        let ⟨n₂, h₂⟩ := exists_iProvN_of_synthList tl
        ⟨max n₁ n₂, fun S hS ↦
          (List.mem_cons.mp hS).elim
            (fun hEq ↦ hEq ▸ iProvN_mono (Nat.le_max_left _ _) h₁)
            (fun hTl ↦ iProvN_mono (Nat.le_max_right _ _) (h₂ S hTl))⟩
end

/-- Exact equivalence between height-bounded `IProvN` and `IProv`. -/
public theorem iProvN_iff_iProv (S : INeutral sig PA NA) :
    (∃ n, IProvN sig n S) ↔ IProv sig S :=
  ⟨fun ⟨_, h⟩ ↦ iProv_of_iProvN h, fun h ↦ h.elim exists_iProvN_of_synth⟩

/-- Height-preserving left-context permutation on `IProvN`. -/
public theorem iProvN_perm :
    ∀ {n : ℕ} {S₁ S₂ : INeutral sig PA NA},
      S₁.left.Perm S₂.left → S₁.right = S₂.right →
      IProvN sig n S₁ → IProvN sig n S₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro S₁ S₂ hL hR hd
      cases hd with
      | mono h => exact .mono (ih _ (Nat.lt_succ_self _) hL hR h)
      | @step n₀ _ r hp =>
          exact (exists_permT_of_perm hL).elim fun pL ↦ by
            refine .step (iSynthRule_permEquiv ⟨pL, ⟨hR⟩⟩ r) (fun S₂' hS₂' ↦ ?_)
            have hRel := iSynthRule_permEquiv_premRel ⟨pL, ⟨hR⟩⟩ r
            rcases forall₂T_mem_right hRel S₂' hS₂' with ⟨S₁', hS₁', ⟨π'⟩⟩
            exact ih n₀ (Nat.lt_succ_self _) π'.1.toPerm π'.2.down (hp S₁' hS₁')

/-- Componentwise left-context permutation invariance on `IProvN`. -/
public theorem iProvN_perm_l {n : ℕ} {Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)}
    {r : sig.Z × IPMinus sig.Z PA NA} (hL : Γ₁.Perm Γ₂)
    (h : IProvN sig n ⟨Γ₁, r⟩) : IProvN sig n ⟨Γ₂, r⟩ :=
  iProvN_perm (S₁ := ⟨Γ₁, r⟩) (S₂ := ⟨Γ₂, r⟩) hL rfl h

/-- Componentwise left-context permutation invariance on `IProv`. -/
public theorem iProv_perm_l {Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)}
    {r : sig.Z × IPMinus sig.Z PA NA} (hL : Γ₁.Perm Γ₂)
    (h : IProv sig ⟨Γ₁, r⟩) : IProv sig ⟨Γ₂, r⟩ :=
  iSynthProof_nonempty_of_perm (S₁ := ⟨Γ₁, r⟩) (S₂ := ⟨Γ₂, r⟩) hL rfl h

end IProvNDef

/-! ### Height-preserving left unrestricted weakening (`SubexpSig.IsUnrTop`) -/

section IWeakening

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

/-- Weaken a right-focused ISL derivation on the left by an unrestricted formula. -/
@[expose] public def iFocusR_weakL (hTop : sig.IsUnrTop)
    {u : sig.Z} (A : INPlus sig.Z PA NA) (hu : u ∈ sig.unr) :
    {Γ : List (sig.Z × INPlus sig.Z PA NA)} → {P : IPos sig.Z PA NA} →
    IFocusR sig Γ P → IFocusR sig ((u, A) :: Γ) P
  | _, _, .pr sel hΓ => .pr (.there (u, A) sel) (AllUnr.cons hu hΓ)
  | _, _, .tensR spL d₁ d₂ =>
      .tensR (.unr A hu spL) (iFocusR_weakL hTop A hu d₁) (iFocusR_weakL hTop A hu d₂)
  | _, _, .oneR hΓ => .oneR (AllUnr.cons hu hΓ)
  | _, _, .plusR₁ d => .plusR₁ (iFocusR_weakL hTop A hu d)
  | _, _, .plusR₂ d => .plusR₂ (iFocusR_weakL hTop A hu d)
  | _, _, .bangR hΓ =>
      .bangR (fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hTop _ u hu) (hΓ x))

/-- Weaken a left-focused ISL derivation on the left by an unrestricted formula. -/
@[expose] public def iFocusL_weakL (hTop : sig.IsUnrTop)
    {u : sig.Z} (A : INPlus sig.Z PA NA) (hu : u ∈ sig.unr) :
    {Γ : List (sig.Z × INPlus sig.Z PA NA)} → {N : INeg sig.Z PA NA} →
    {r : sig.Z × IPMinus sig.Z PA NA} →
    IFocusL sig Γ N r → IFocusL sig ((u, A) :: Γ) N r
  | _, _, _, .nl hΓ => .nl (AllUnr.cons hu hΓ)
  | _, _, _, .withL₁ d => .withL₁ (iFocusL_weakL hTop A hu d)
  | _, _, _, .withL₂ d => .withL₂ (iFocusL_weakL hTop A hu d)
  | _, _, _, .impL spL d₁ d₂ =>
      .impL (.unr A hu spL) (iFocusR_weakL hTop A hu d₁) (iFocusL_weakL hTop A hu d₂)
  | _, _, _, .qmarkL hΓ hy =>
      .qmarkL (fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hTop _ u hu) (hΓ x)) hy

public theorem iFocusR_weakL_premises (hTop : sig.IsUnrTop)
    {u : sig.Z} (A : INPlus sig.Z PA NA) (hu : u ∈ sig.unr) :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {P : IPos sig.Z PA NA} (d : IFocusR sig Γ P),
      (iFocusR_weakL hTop A hu d).premises =
        d.premises.map (fun S ↦ ⟨(u, A) :: S.left, S.right⟩)
  | _, _, .pr _ _ => rfl
  | _, _, .tensR _ d₁ d₂ => by
      change (iFocusR_weakL hTop A hu d₁).premises ++ (iFocusR_weakL hTop A hu d₂).premises =
        (d₁.premises ++ d₂.premises).map _
      rw [iFocusR_weakL_premises hTop A hu d₁, iFocusR_weakL_premises hTop A hu d₂, List.map_append]
  | _, _, .oneR _ => rfl
  | _, _, .plusR₁ d => iFocusR_weakL_premises hTop A hu d
  | _, _, .plusR₂ d => iFocusR_weakL_premises hTop A hu d
  | Γ, .bang _ B, .bangR _ => by
      change iActivePremisesR sig ((u, A) :: Γ) [] B = (iActivePremisesR sig Γ [] B).map _
      simp only [iActivePremisesR_nil, List.map_map, Function.comp_def, List.cons_append]

public theorem iFocusL_weakL_premises (hTop : sig.IsUnrTop)
    {u : sig.Z} (A : INPlus sig.Z PA NA) (hu : u ∈ sig.unr) :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {N : INeg sig.Z PA NA}
      {r : sig.Z × IPMinus sig.Z PA NA} (d : IFocusL sig Γ N r),
      (iFocusL_weakL hTop A hu d).premises =
        d.premises.map (fun S ↦ ⟨(u, A) :: S.left, S.right⟩)
  | _, _, _, .nl _ => rfl
  | _, _, _, .withL₁ d => iFocusL_weakL_premises hTop A hu d
  | _, _, _, .withL₂ d => iFocusL_weakL_premises hTop A hu d
  | _, _, _, .impL _ d₁ d₂ => by
      change (iFocusR_weakL hTop A hu d₁).premises ++ (iFocusL_weakL hTop A hu d₂).premises =
        (d₁.premises ++ d₂.premises).map _
      rw [iFocusR_weakL_premises hTop A hu d₁, iFocusL_weakL_premises hTop A hu d₂, List.map_append]
  | Γ, .qmark _ B, r, .qmarkL _ _ => by
      change iActivePremisesL sig ((u, A) :: Γ) [B] r = (iActivePremisesL sig Γ [B] r).map _
      simp only [iActivePremisesL_single, List.map_map, Function.comp_def, List.cons_append]

/-- Height-preserving left passive unrestricted weakening on `IProvN`. -/
public theorem iProvN_weakL (hTop : sig.IsUnrTop)
    {u : sig.Z} (A : INPlus sig.Z PA NA) (hu : u ∈ sig.unr) :
    ∀ {n : ℕ} {Γ : List (sig.Z × INPlus sig.Z PA NA)} {r : sig.Z × IPMinus sig.Z PA NA},
      IProvN sig n ⟨Γ, r⟩ → IProvN sig n ⟨(u, A) :: Γ, r⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro Γ r hd
      cases hd with
      | mono h => exact .mono (ih _ (Nat.lt_succ_self _) h)
      | @step n₀ _ rule hp =>
          cases rule with
          | dr f =>
              refine .step (.dr (iFocusR_weakL hTop A hu f)) (fun S' hS' ↦ ?_)
              change S' ∈ (iFocusR_weakL hTop A hu f).premises at hS'
              rw [iFocusR_weakL_premises] at hS'
              rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
              exact ih n₀ (Nat.lt_succ_self _) (hp S hS)
          | rdl sel hr f =>
              refine .step (.rdl (.there (u, A) sel) hr (iFocusL_weakL hTop A hu f))
                (fun S' hS' ↦ ?_)
              change S' ∈ (iFocusL_weakL hTop A hu f).premises at hS'
              rw [iFocusL_weakL_premises] at hS'
              rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
              exact ih n₀ (Nat.lt_succ_self _) (hp S hS)
          | udl mem hu' f =>
              refine .step (.udl (.there (u, A) mem) hu' (iFocusL_weakL hTop A hu f))
                (fun S' hS' ↦ ?_)
              change S' ∈ (iFocusL_weakL hTop A hu f).premises at hS'
              rw [iFocusL_weakL_premises] at hS'
              rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
              exact ih n₀ (Nat.lt_succ_self _) (hp S hS)

/-- Left passive unrestricted weakening on `IProv`. -/
public theorem iProv_weakL (hTop : sig.IsUnrTop)
    {u : sig.Z} (A : INPlus sig.Z PA NA) (hu : u ∈ sig.unr) {Γ r}
    (h : IProv sig ⟨Γ, r⟩) : IProv sig ⟨(u, A) :: Γ, r⟩ :=
  (iProvN_iff_iProv _).mp <|
    ((iProvN_iff_iProv _).mpr h).elim fun n hn ↦ ⟨n, iProvN_weakL hTop A hu hn⟩

/-- Height-preserving list left passive unrestricted weakening on `IProvN`. -/
public theorem iProvN_weakL_list (hTop : sig.IsUnrTop)
    {n : ℕ} {Γ₀ Γ : List (sig.Z × INPlus sig.Z PA NA)} {r : sig.Z × IPMinus sig.Z PA NA}
    (hU : AllUnr sig.unr Γ₀) (h : IProvN sig n ⟨Γ, r⟩) : IProvN sig n ⟨Γ₀ ++ Γ, r⟩ := by
  induction Γ₀ with
  | nil => exact h
  | cons x _ ih =>
      exact iProvN_weakL hTop x.2 (hU x List.mem_cons_self)
        (ih (fun y hy ↦ hU y (List.mem_cons_of_mem _ hy)))

/-- List left passive unrestricted weakening on `IProv`. -/
public theorem iProv_weakL_list (hTop : sig.IsUnrTop)
    {Γ₀ Γ : List (sig.Z × INPlus sig.Z PA NA)} {r : sig.Z × IPMinus sig.Z PA NA}
    (hU : AllUnr sig.unr Γ₀) (h : IProv sig ⟨Γ, r⟩) : IProv sig ⟨Γ₀ ++ Γ, r⟩ := by
  induction Γ₀ with
  | nil => exact h
  | cons x _ ih =>
      exact iProv_weakL hTop x.2 (hU x List.mem_cons_self)
        (ih (fun y hy ↦ hU y (List.mem_cons_of_mem _ hy)))

end IWeakening

/-! ### Height-preserving left unrestricted contraction -/

section IContraction

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

private def iFocusR_contrL_pr {u : sig.Z} {A : INPlus sig.Z PA NA} {p : PA}
    {Γ Γ' : List (sig.Z × INPlus sig.Z PA NA)} {w : sig.Z}
    (sel : Select (w, .patom p) ((u, A) :: (u, A) :: Γ) Γ')
    (hΓ : AllUnr sig.unr Γ') : IFocusR sig ((u, A) :: Γ) (.atom p) :=
  match sel with
  | .here _ => .pr (.here Γ) (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx))
  | .there _ (.here _) => .pr (.here Γ) (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx))
  | .there _ (.there _ sel') =>
      .pr (.there (u, A) sel')
        (AllUnr.cons (hΓ _ List.mem_cons_self)
          (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))

private theorem iFocusR_contrL {u : sig.Z} {A : INPlus sig.Z PA NA} (hu : u ∈ sig.unr) :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {P : IPos sig.Z PA NA}
      (d : IFocusR sig ((u, A) :: (u, A) :: Γ) P),
      ∃ d' : IFocusR sig ((u, A) :: Γ) P,
        ∀ S' ∈ d'.premises, ∃ Γ₀, S'.left = (u, A) :: Γ₀ ∧
          ⟨(u, A) :: (u, A) :: Γ₀, S'.right⟩ ∈ d.premises
  | _, _, .pr sel hΓ =>
      ⟨iFocusR_contrL_pr sel hΓ, fun _ h ↦ by
        cases sel with
        | here _ => exact nomatch h
        | there _ s => cases s <;> exact nomatch h⟩
  | _, _, .tensR spL d₁ d₂ => by
      cases spL with
      | left _ hr _ => exact absurd hu hr
      | right _ hr _ => exact absurd hu hr
      | unr _ _ spL₁ =>
          cases spL₁ with
          | left _ hr _ => exact absurd hu hr
          | right _ hr _ => exact absurd hu hr
          | unr _ _ spL' =>
              rcases iFocusR_contrL hu d₁ with ⟨d₁', h₁⟩
              rcases iFocusR_contrL hu d₂ with ⟨d₂', h₂⟩
              refine ⟨.tensR (.unr A hu spL') d₁' d₂', fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · rcases h₁ S' hS' with ⟨Γ₀, hEq, hm⟩; exact ⟨Γ₀, hEq, List.mem_append_left _ hm⟩
              · rcases h₂ S' hS' with ⟨Γ₀, hEq, hm⟩; exact ⟨Γ₀, hEq, List.mem_append_right _ hm⟩
  | _, _, .oneR hΓ => ⟨.oneR (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx)), fun _ h ↦ nomatch h⟩
  | _, _, .plusR₁ d => let ⟨d', h⟩ := iFocusR_contrL hu d; ⟨.plusR₁ d', h⟩
  | _, _, .plusR₂ d => let ⟨d', h⟩ := iFocusR_contrL hu d; ⟨.plusR₂ d', h⟩
  | Γ, .bang _ B, .bangR hΓ =>
      ⟨.bangR (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx)), fun S' hS' ↦ by
        change S' ∈ iActivePremisesR sig ((u, A) :: Γ) [] B at hS'
        rw [iActivePremisesR_nil] at hS'
        rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
        refine ⟨Γ ++ p.1, rfl, ?_⟩
        change ⟨((u, A) :: (u, A) :: Γ) ++ p.1, p.2⟩ ∈
          iActivePremisesR sig ((u, A) :: (u, A) :: Γ) [] B
        rw [iActivePremisesR_nil]
        exact List.mem_map_of_mem hp⟩

private theorem iFocusL_contrL {u : sig.Z} {A : INPlus sig.Z PA NA} (hu : u ∈ sig.unr) :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {N : INeg sig.Z PA NA}
      {r : sig.Z × IPMinus sig.Z PA NA} (d : IFocusL sig ((u, A) :: (u, A) :: Γ) N r),
      ∃ d' : IFocusL sig ((u, A) :: Γ) N r,
        ∀ S' ∈ d'.premises, ∃ Γ₀, S'.left = (u, A) :: Γ₀ ∧
          ⟨(u, A) :: (u, A) :: Γ₀, S'.right⟩ ∈ d.premises
  | _, _, _, .nl hΓ => ⟨.nl (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx)), fun _ h ↦ nomatch h⟩
  | _, _, _, .withL₁ d => let ⟨d', h⟩ := iFocusL_contrL hu d; ⟨.withL₁ d', h⟩
  | _, _, _, .withL₂ d => let ⟨d', h⟩ := iFocusL_contrL hu d; ⟨.withL₂ d', h⟩
  | _, _, _, .impL spL d₁ d₂ => by
      cases spL with
      | left _ hr _ => exact absurd hu hr
      | right _ hr _ => exact absurd hu hr
      | unr _ _ spL₁ =>
          cases spL₁ with
          | left _ hr _ => exact absurd hu hr
          | right _ hr _ => exact absurd hu hr
          | unr _ _ spL' =>
              rcases iFocusR_contrL hu d₁ with ⟨d₁', h₁⟩
              rcases iFocusL_contrL hu d₂ with ⟨d₂', h₂⟩
              refine ⟨.impL (.unr A hu spL') d₁' d₂', fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · rcases h₁ S' hS' with ⟨Γ₀, hEq, hm⟩; exact ⟨Γ₀, hEq, List.mem_append_left _ hm⟩
              · rcases h₂ S' hS' with ⟨Γ₀, hEq, hm⟩; exact ⟨Γ₀, hEq, List.mem_append_right _ hm⟩
  | Γ, .qmark _ B, r, .qmarkL hΓ hy =>
      ⟨.qmarkL (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx)) hy, fun S' hS' ↦ by
        change S' ∈ iActivePremisesL sig ((u, A) :: Γ) [B] r at hS'
        rw [iActivePremisesL_single] at hS'
        rcases List.mem_map.mp hS' with ⟨g, hg, rfl⟩
        refine ⟨Γ ++ g, rfl, ?_⟩
        change ⟨((u, A) :: (u, A) :: Γ) ++ g, r⟩ ∈
          iActivePremisesL sig ((u, A) :: (u, A) :: Γ) [B] r
        rw [iActivePremisesL_single]
        exact List.mem_map_of_mem hg⟩

/-- Height-preserving left passive unrestricted contraction on `IProvN`. -/
public theorem iProvN_contrL {u : sig.Z} (A : INPlus sig.Z PA NA) (hu : u ∈ sig.unr) :
    ∀ {n : ℕ} {Γ : List (sig.Z × INPlus sig.Z PA NA)} {r : sig.Z × IPMinus sig.Z PA NA},
      IProvN sig n ⟨(u, A) :: (u, A) :: Γ, r⟩ → IProvN sig n ⟨(u, A) :: Γ, r⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro Γ r hd
      cases hd with
      | mono h => exact .mono (ih _ (Nat.lt_succ_self _) h)
      | @step n₀ _ rule hp =>
          cases rule with
          | dr f =>
              rcases iFocusR_contrL hu f with ⟨f', hf'⟩
              refine .step (.dr f') (fun S' hS' ↦ ?_)
              rcases hf' S' hS' with ⟨Γ₀, hEq, hm⟩
              rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
              exact ih n₀ (Nat.lt_succ_self _) (hp _ hm)
          | rdl sel hr f =>
              cases sel with
              | here _ => exact absurd hu hr
              | there _ s =>
                  cases s with
                  | here _ => exact absurd hu hr
                  | there _ sel' =>
                      rcases iFocusL_contrL hu f with ⟨f', hf'⟩
                      refine .step (.rdl (.there (u, A) sel') hr f') (fun S' hS' ↦ ?_)
                      rcases hf' S' hS' with ⟨Γ₀, hEq, hm⟩
                      rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
                      exact ih n₀ (Nat.lt_succ_self _) (hp _ hm)
          | udl mem hu' f =>
              rcases iFocusL_contrL hu f with ⟨f', hf'⟩
              have mem' : MemT _ ((u, A) :: Γ) :=
                match mem with
                | .here _ => .here Γ
                | .there _ (.here _) => .here Γ
                | .there _ (.there _ m') => .there (u, A) m'
              refine .step (.udl mem' hu' f') (fun S' hS' ↦ ?_)
              rcases hf' S' hS' with ⟨Γ₀, hEq, hm⟩
              rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
              exact ih n₀ (Nat.lt_succ_self _) (hp _ hm)

/-- Left passive unrestricted contraction on `IProv`. -/
public theorem iProv_contrL {u : sig.Z} (A : INPlus sig.Z PA NA) (hu : u ∈ sig.unr) {Γ r}
    (h : IProv sig ⟨(u, A) :: (u, A) :: Γ, r⟩) : IProv sig ⟨(u, A) :: Γ, r⟩ :=
  (iProvN_iff_iProv _).mp <|
    ((iProvN_iff_iProv _).mpr h).elim fun n hn ↦ ⟨n, iProvN_contrL A hu hn⟩

/-- List left passive unrestricted contraction on `IProv`. -/
public theorem iProv_contrL_list {Γ₀ Γ : List (sig.Z × INPlus sig.Z PA NA)}
    {r : sig.Z × IPMinus sig.Z PA NA} (hU : AllUnr sig.unr Γ₀)
    (h : IProv sig ⟨Γ₀ ++ Γ₀ ++ Γ, r⟩) : IProv sig ⟨Γ₀ ++ Γ, r⟩ := by
  induction Γ₀ generalizing Γ with
  | nil => exact h
  | cons x xs ih =>
      have hxU : x.1 ∈ sig.unr := hU x List.mem_cons_self
      have hxsU : AllUnr sig.unr xs := fun y hy ↦ hU y (List.mem_cons_of_mem _ hy)
      have h1 : IProv sig ⟨x :: x :: (xs ++ xs ++ Γ), r⟩ :=
        iProv_perm_l (by
          simp only [List.append_assoc, List.cons_append]
          exact List.Perm.cons x List.perm_middle) h
      have h2 : IProv sig ⟨xs ++ xs ++ (x :: Γ), r⟩ :=
        iProv_perm_l List.perm_middle.symm (iProv_contrL x.2 hxU h1)
      exact iProv_perm_l List.perm_middle (ih hxsU h2)

end IContraction

/-! ### Height-preserving left and right zone monotonicity (`z₁ ≤ z₂`) -/

section IZoneLifting

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

private def ILiftLPrem (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (z₁ z₂ : sig.Z) (A : INPlus sig.Z PA NA)
    (prems : List (INeutral sig PA NA)) (S' : INeutral sig PA NA) : Prop :=
  S' ∈ prems ∨
  (∃ Γ₀, S'.left = (z₂, A) :: Γ₀ ∧ ⟨(z₁, A) :: Γ₀, S'.right⟩ ∈ prems) ∨
  (z₂ ∈ sig.unr ∧ ∃ Γ₀, S'.left = (z₂, A) :: Γ₀ ∧ ⟨Γ₀, S'.right⟩ ∈ prems)

private theorem iLiftLPrem_mono {z₁ z₂ : sig.Z} {A : INPlus sig.Z PA NA}
    {ps₁ ps₂ : List (INeutral sig PA NA)} (hsub : ∀ S ∈ ps₁, S ∈ ps₂) {S' : INeutral sig PA NA}
    (h : ILiftLPrem sig z₁ z₂ A ps₁ S') : ILiftLPrem sig z₁ z₂ A ps₂ S' := by
  rcases h with h | ⟨Γ₀, hEq, hm⟩ | ⟨hu, Γ₀, hEq, hm⟩
  · exact Or.inl (hsub _ h)
  · exact Or.inr (Or.inl ⟨Γ₀, hEq, hsub _ hm⟩)
  · exact Or.inr (Or.inr ⟨hu, Γ₀, hEq, hsub _ hm⟩)

private theorem iFocusR_liftL (hTop : sig.IsUnrTop) {z₁ z₂ : sig.Z}
    (hle : sig.preorder.le z₁ z₂) (A : INPlus sig.Z PA NA) :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {P : IPos sig.Z PA NA}
      (d : IFocusR sig ((z₁, A) :: Γ) P),
      ∃ d' : IFocusR sig ((z₂, A) :: Γ) P,
        ∀ S' ∈ d'.premises, ILiftLPrem sig z₁ z₂ A d.premises S'
  | _, _, .pr sel hΓ => by
      cases sel with
      | here _ => exact ⟨.pr (.here _) hΓ, fun _ h ↦ nomatch h⟩
      | there _ sel' =>
          have hz₂ : z₂ ∈ sig.unr := sig.unr_upward hle (hΓ _ List.mem_cons_self)
          exact ⟨.pr (.there (z₂, A) sel')
            (AllUnr.cons hz₂ (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx))), fun _ h ↦ nomatch h⟩
  | _, _, .tensR spL d₁ d₂ => by
      cases spL with
      | unr _ hu spL' =>
          have hz₂ : z₂ ∈ sig.unr := sig.unr_upward hle hu
          rcases iFocusR_liftL hTop hle A d₁ with ⟨d₁', h₁⟩
          rcases iFocusR_liftL hTop hle A d₂ with ⟨d₂', h₂⟩
          refine ⟨.tensR (.unr A hz₂ spL') d₁' d₂', fun S' hS' ↦ ?_⟩
          rcases List.mem_append.mp hS' with hS' | hS'
          · exact iLiftLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
          · exact iLiftLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
      | left _ _ spL' =>
          rcases iFocusR_liftL hTop hle A d₁ with ⟨d₁', h₁⟩
          by_cases hz₂ : z₂ ∈ sig.unr
          · refine ⟨.tensR (.unr A hz₂ spL') d₁' (iFocusR_weakL hTop A hz₂ d₂), fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact iLiftLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · rw [iFocusR_weakL_premises] at hS'
              rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
              exact Or.inr (Or.inr ⟨hz₂, S.left, rfl, List.mem_append_right _ hS⟩)
          · refine ⟨.tensR (.left A hz₂ spL') d₁' d₂, fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact iLiftLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact Or.inl (List.mem_append_right _ hS')
      | right _ _ spL' =>
          rcases iFocusR_liftL hTop hle A d₂ with ⟨d₂', h₂⟩
          by_cases hz₂ : z₂ ∈ sig.unr
          · refine ⟨.tensR (.unr A hz₂ spL') (iFocusR_weakL hTop A hz₂ d₁) d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · rw [iFocusR_weakL_premises] at hS'
              rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
              exact Or.inr (Or.inr ⟨hz₂, S.left, rfl, List.mem_append_left _ hS⟩)
            · exact iLiftLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
          · refine ⟨.tensR (.right A hz₂ spL') d₁ d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact Or.inl (List.mem_append_left _ hS')
            · exact iLiftLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
  | _, _, .oneR hΓ =>
      have hz₂ : z₂ ∈ sig.unr := sig.unr_upward hle (hΓ _ List.mem_cons_self)
      ⟨.oneR (AllUnr.cons hz₂ (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx))), fun _ h ↦ nomatch h⟩
  | _, _, .plusR₁ d => let ⟨d', h⟩ := iFocusR_liftL hTop hle A d; ⟨.plusR₁ d', h⟩
  | _, _, .plusR₂ d => let ⟨d', h⟩ := iFocusR_liftL hTop hle A d; ⟨.plusR₂ d', h⟩
  | Γ, .bang _ B, .bangR hΓ =>
      have hΓ' : ∀ x ∈ (z₂, A) :: Γ, sig.preorder.le _ x.1 := fun x hx ↦
        (List.mem_cons.mp hx).elim
          (fun h ↦ h ▸ sig.preorder.le_trans _ _ _ (hΓ _ List.mem_cons_self) hle)
          (fun h ↦ hΓ x (List.mem_cons_of_mem _ h))
      ⟨.bangR hΓ', fun S' hS' ↦ by
        change S' ∈ iActivePremisesR sig ((z₂, A) :: Γ) [] B at hS'
        rw [iActivePremisesR_nil] at hS'
        rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
        refine Or.inr (Or.inl ⟨Γ ++ p.1, rfl, ?_⟩)
        change ⟨((z₁, A) :: Γ) ++ p.1, p.2⟩ ∈ iActivePremisesR sig ((z₁, A) :: Γ) [] B
        rw [iActivePremisesR_nil]
        exact List.mem_map_of_mem hp⟩

private theorem iFocusL_liftL (hTop : sig.IsUnrTop) {z₁ z₂ : sig.Z}
    (hle : sig.preorder.le z₁ z₂) (A : INPlus sig.Z PA NA) :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {N : INeg sig.Z PA NA}
      {r : sig.Z × IPMinus sig.Z PA NA} (d : IFocusL sig ((z₁, A) :: Γ) N r),
      ∃ d' : IFocusL sig ((z₂, A) :: Γ) N r,
        ∀ S' ∈ d'.premises, ILiftLPrem sig z₁ z₂ A d.premises S'
  | _, _, _, .nl hΓ =>
      have hz₂ : z₂ ∈ sig.unr := sig.unr_upward hle (hΓ _ List.mem_cons_self)
      ⟨.nl (AllUnr.cons hz₂ (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx))), fun _ h ↦ nomatch h⟩
  | _, _, _, .withL₁ d => let ⟨d', h⟩ := iFocusL_liftL hTop hle A d; ⟨.withL₁ d', h⟩
  | _, _, _, .withL₂ d => let ⟨d', h⟩ := iFocusL_liftL hTop hle A d; ⟨.withL₂ d', h⟩
  | _, _, _, .impL spL d₁ d₂ => by
      cases spL with
      | unr _ hu spL' =>
          have hz₂ : z₂ ∈ sig.unr := sig.unr_upward hle hu
          rcases iFocusR_liftL hTop hle A d₁ with ⟨d₁', h₁⟩
          rcases iFocusL_liftL hTop hle A d₂ with ⟨d₂', h₂⟩
          refine ⟨.impL (.unr A hz₂ spL') d₁' d₂', fun S' hS' ↦ ?_⟩
          rcases List.mem_append.mp hS' with hS' | hS'
          · exact iLiftLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
          · exact iLiftLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
      | left _ _ spL' =>
          rcases iFocusR_liftL hTop hle A d₁ with ⟨d₁', h₁⟩
          by_cases hz₂ : z₂ ∈ sig.unr
          · refine ⟨.impL (.unr A hz₂ spL') d₁' (iFocusL_weakL hTop A hz₂ d₂), fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact iLiftLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · rw [iFocusL_weakL_premises] at hS'
              rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
              exact Or.inr (Or.inr ⟨hz₂, S.left, rfl, List.mem_append_right _ hS⟩)
          · refine ⟨.impL (.left A hz₂ spL') d₁' d₂, fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact iLiftLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact Or.inl (List.mem_append_right _ hS')
      | right _ _ spL' =>
          rcases iFocusL_liftL hTop hle A d₂ with ⟨d₂', h₂⟩
          by_cases hz₂ : z₂ ∈ sig.unr
          · refine ⟨.impL (.unr A hz₂ spL') (iFocusR_weakL hTop A hz₂ d₁) d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · rw [iFocusR_weakL_premises] at hS'
              rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
              exact Or.inr (Or.inr ⟨hz₂, S.left, rfl, List.mem_append_left _ hS⟩)
            · exact iLiftLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
          · refine ⟨.impL (.right A hz₂ spL') d₁ d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact Or.inl (List.mem_append_left _ hS')
            · exact iLiftLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
  | Γ, .qmark _ B, r, .qmarkL hΓ hy =>
      have hΓ' : ∀ x ∈ (z₂, A) :: Γ, sig.preorder.le _ x.1 := fun x hx ↦
        (List.mem_cons.mp hx).elim
          (fun h ↦ h ▸ sig.preorder.le_trans _ _ _ (hΓ _ List.mem_cons_self) hle)
          (fun h ↦ hΓ x (List.mem_cons_of_mem _ h))
      ⟨.qmarkL hΓ' hy, fun S' hS' ↦ by
        change S' ∈ iActivePremisesL sig ((z₂, A) :: Γ) [B] r at hS'
        rw [iActivePremisesL_single] at hS'
        rcases List.mem_map.mp hS' with ⟨g, hg, rfl⟩
        refine Or.inr (Or.inl ⟨Γ ++ g, rfl, ?_⟩)
        change ⟨((z₁, A) :: Γ) ++ g, r⟩ ∈ iActivePremisesL sig ((z₁, A) :: Γ) [B] r
        rw [iActivePremisesL_single]
        exact List.mem_map_of_mem hg⟩

/-- Height-preserving left zone monotonicity (`z₁ ≤ z₂`) on `IProvN`. -/
public theorem iProvN_liftL (hTop : sig.IsUnrTop) {z₁ z₂ : sig.Z}
    (hle : sig.preorder.le z₁ z₂) (A : INPlus sig.Z PA NA) :
    ∀ {n : ℕ} {Γ : List (sig.Z × INPlus sig.Z PA NA)} {r : sig.Z × IPMinus sig.Z PA NA},
      IProvN sig n ⟨(z₁, A) :: Γ, r⟩ → IProvN sig n ⟨(z₂, A) :: Γ, r⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro Γ r hd
      cases hd with
      | mono h => exact .mono (ih _ (Nat.lt_succ_self _) h)
      | @step n₀ _ rule hp =>
          have solve : ∀ {ps : List (INeutral sig PA NA)},
              (∀ S ∈ ps, IProvN sig n₀ S) →
              ∀ {S'}, ILiftLPrem sig z₁ z₂ A ps S' → IProvN sig n₀ S' := by
            intro ps hps S' hL
            rcases hL with hm | ⟨Γ₀, hEq, hm⟩ | ⟨hz₂, Γ₀, hEq, hm⟩
            · exact hps S' hm
            · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
              exact ih n₀ (Nat.lt_succ_self _) (hps _ hm)
            · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
              exact iProvN_weakL hTop A hz₂ (hps _ hm)
          cases rule with
          | dr f =>
              rcases iFocusR_liftL hTop hle A f with ⟨f', hf'⟩
              exact .step (.dr f') (fun S' hS' ↦ solve hp (hf' S' hS'))
          | rdl sel hr f =>
              cases sel with
              | here _ =>
                  by_cases hz₂ : z₂ ∈ sig.unr
                  · refine .step (.udl (.here Γ) hz₂ (iFocusL_weakL hTop (.neg _) hz₂ f))
                      (fun S' hS' ↦ ?_)
                    change S' ∈ (iFocusL_weakL hTop (.neg _) hz₂ f).premises at hS'
                    rw [iFocusL_weakL_premises] at hS'
                    rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
                    exact iProvN_weakL hTop (.neg _) hz₂ (hp S hS)
                  · exact .step (.rdl (.here Γ) hz₂ f) hp
              | there _ sel' =>
                  rcases iFocusL_liftL hTop hle A f with ⟨f', hf'⟩
                  exact .step (.rdl (.there (z₂, A) sel') hr f')
                    (fun S' hS' ↦ solve hp (hf' S' hS'))
          | udl mem hu f =>
              rcases iFocusL_liftL hTop hle A f with ⟨f', hf'⟩
              cases mem with
              | here _ =>
                  exact .step (.udl (.here Γ) (sig.unr_upward hle hu) f')
                    (fun S' hS' ↦ solve hp (hf' S' hS'))
              | there _ mem' =>
                  exact .step (.udl (.there (z₂, A) mem') hu f')
                    (fun S' hS' ↦ solve hp (hf' S' hS'))

private theorem iFocusL_liftR {z₁ z₂ : sig.Z} (hle : sig.preorder.le z₁ z₂)
    (Q : IPMinus sig.Z PA NA) :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {N : INeg sig.Z PA NA}
      (d : IFocusL sig Γ N (z₁, Q)),
      ∃ d' : IFocusL sig Γ N (z₂, Q),
        ∀ S' ∈ d'.premises, S' ∈ d.premises ∨
          (S'.right = (z₂, Q) ∧ ⟨S'.left, (z₁, Q)⟩ ∈ d.premises)
  | _, _, .nl hΓ => ⟨.nl hΓ, fun _ h ↦ nomatch h⟩
  | _, _, .withL₁ d => let ⟨d', h⟩ := iFocusL_liftR hle Q d; ⟨.withL₁ d', h⟩
  | _, _, .withL₂ d => let ⟨d', h⟩ := iFocusL_liftR hle Q d; ⟨.withL₂ d', h⟩
  | _, _, .impL spL d₁ d₂ => by
      rcases iFocusL_liftR hle Q d₂ with ⟨d₂', h₂⟩
      refine ⟨.impL spL d₁ d₂', fun S' hS' ↦ ?_⟩
      rcases List.mem_append.mp hS' with hS' | hS'
      · exact Or.inl (List.mem_append_left _ hS')
      · rcases h₂ S' hS' with hm | ⟨hEq, hm⟩
        · exact Or.inl (List.mem_append_right _ hm)
        · exact Or.inr ⟨hEq, List.mem_append_right _ hm⟩
  | Γ, .qmark _ B, .qmarkL hΓ hy =>
      ⟨.qmarkL hΓ (sig.preorder.le_trans _ _ _ hy hle), fun S' hS' ↦ by
        change S' ∈ iActivePremisesL sig Γ [B] (z₂, Q) at hS'
        rw [iActivePremisesL_single] at hS'
        rcases List.mem_map.mp hS' with ⟨g, hg, rfl⟩
        refine Or.inr ⟨rfl, ?_⟩
        change ⟨Γ ++ g, (z₁, Q)⟩ ∈ iActivePremisesL sig Γ [B] (z₁, Q)
        rw [iActivePremisesL_single]
        exact List.mem_map_of_mem hg⟩

/-- Height-preserving right zone monotonicity (`z₁ ≤ z₂`) on `IProvN`. -/
public theorem iProvN_liftR {z₁ z₂ : sig.Z} (hle : sig.preorder.le z₁ z₂)
    (Q : IPMinus sig.Z PA NA) :
    ∀ {n : ℕ} {Γ : List (sig.Z × INPlus sig.Z PA NA)},
      IProvN sig n ⟨Γ, (z₁, Q)⟩ → IProvN sig n ⟨Γ, (z₂, Q)⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro Γ hd
      cases hd with
      | mono h => exact .mono (ih _ (Nat.lt_succ_self _) h)
      | @step n₀ _ rule hp =>
          cases rule with
          | dr f => exact .step (.dr f) hp
          | rdl sel hr f =>
              rcases iFocusL_liftR hle Q f with ⟨f', hf'⟩
              refine .step (.rdl sel hr f') (fun S' hS' ↦ ?_)
              rcases hf' S' hS' with hm | ⟨hEq, hm⟩
              · exact hp S' hm
              · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
                exact ih n₀ (Nat.lt_succ_self _) (hp _ hm)
          | udl mem hu f =>
              rcases iFocusL_liftR hle Q f with ⟨f', hf'⟩
              refine .step (.udl mem hu f') (fun S' hS' ↦ ?_)
              rcases hf' S' hS' with hm | ⟨hEq, hm⟩
              · exact hp S' hm
              · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
                exact ih n₀ (Nat.lt_succ_self _) (hp _ hm)

/-- Left zone monotonicity on `IProv`. -/
public theorem iProv_liftL (hTop : sig.IsUnrTop) {z₁ z₂ : sig.Z}
    (hle : sig.preorder.le z₁ z₂) (A : INPlus sig.Z PA NA) {Γ r}
    (h : IProv sig ⟨(z₁, A) :: Γ, r⟩) : IProv sig ⟨(z₂, A) :: Γ, r⟩ :=
  (iProvN_iff_iProv _).mp <|
    ((iProvN_iff_iProv _).mpr h).elim fun n hn ↦ ⟨n, iProvN_liftL hTop hle A hn⟩

/-- Right zone monotonicity on `IProv`. -/
public theorem iProv_liftR {z₁ z₂ : sig.Z} (hle : sig.preorder.le z₁ z₂)
    (Q : IPMinus sig.Z PA NA) {Γ} (h : IProv sig ⟨Γ, (z₁, Q)⟩) :
    IProv sig ⟨Γ, (z₂, Q)⟩ :=
  (iProvN_iff_iProv _).mp <|
    ((iProvN_iff_iProv _).mpr h).elim fun n hn ↦ ⟨n, iProvN_liftR hle Q hn⟩

end IZoneLifting

/-! ### Same-zone replacement, unary synchronous rules, and all-unrestricted helpers -/

section IUnaryAndAllUnr

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

private theorem iFocusL_replacePosR {z : sig.Z} (P₁ P₂ : IPos sig.Z PA NA) :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {N : INeg sig.Z PA NA}
      (d : IFocusL sig Γ N (z, .pos P₁)),
      ∃ d' : IFocusL sig Γ N (z, .pos P₂),
        ∀ S' ∈ d'.premises, S' ∈ d.premises ∨
          (S'.right = (z, .pos P₂) ∧ ⟨S'.left, (z, .pos P₁)⟩ ∈ d.premises)
  | _, _, .withL₁ d => let ⟨d', h⟩ := iFocusL_replacePosR P₁ P₂ d; ⟨.withL₁ d', h⟩
  | _, _, .withL₂ d => let ⟨d', h⟩ := iFocusL_replacePosR P₁ P₂ d; ⟨.withL₂ d', h⟩
  | _, _, .impL spL d₁ d₂ => by
      rcases iFocusL_replacePosR P₁ P₂ d₂ with ⟨d₂', h₂⟩
      refine ⟨.impL spL d₁ d₂', fun S' hS' ↦ ?_⟩
      rcases List.mem_append.mp hS' with hS' | hS'
      · exact Or.inl (List.mem_append_left _ hS')
      · rcases h₂ S' hS' with hm | ⟨hEq, hm⟩
        · exact Or.inl (List.mem_append_right _ hm)
        · exact Or.inr ⟨hEq, List.mem_append_right _ hm⟩
  | Γ, .qmark _ B, .qmarkL hΓ hy =>
      ⟨.qmarkL hΓ hy, fun S' hS' ↦ by
        change S' ∈ iActivePremisesL sig Γ [B] (z, .pos P₂) at hS'
        rw [iActivePremisesL_single] at hS'
        rcases List.mem_map.mp hS' with ⟨g, hg, rfl⟩
        refine Or.inr ⟨rfl, ?_⟩
        change ⟨Γ ++ g, (z, .pos P₁)⟩ ∈ iActivePremisesL sig Γ [B] (z, .pos P₁)
        rw [iActivePremisesL_single]
        exact List.mem_map_of_mem hg⟩

private theorem iProvN_mapPosR {z : sig.Z} {P₁ P₂ : IPos sig.Z PA NA}
    (wrap : ∀ {Γ}, IFocusR sig Γ P₁ → IFocusR sig Γ P₂)
    (hprem : ∀ {Γ} (f : IFocusR sig Γ P₁), (wrap f).premises = f.premises) :
    ∀ {n : ℕ} {Γ : List (sig.Z × INPlus sig.Z PA NA)},
      IProvN sig n ⟨Γ, (z, .pos P₁)⟩ → IProvN sig n ⟨Γ, (z, .pos P₂)⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro Γ hd
      cases hd with
      | mono h => exact .mono (ih _ (Nat.lt_succ_self _) h)
      | @step n₀ _ rule hp =>
          cases rule with
          | dr f =>
              refine .step (.dr (wrap f)) (fun S' hS' ↦ ?_)
              change S' ∈ (wrap f).premises at hS'
              rw [hprem] at hS'
              exact hp S' hS'
          | rdl sel hr f =>
              rcases iFocusL_replacePosR P₁ P₂ f with ⟨f', hf'⟩
              refine .step (.rdl sel hr f') (fun S' hS' ↦ ?_)
              rcases hf' S' hS' with hm | ⟨hEq, hm⟩
              · exact hp S' hm
              · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
                exact ih n₀ (Nat.lt_succ_self _) (hp _ hm)
          | udl mem hu f =>
              rcases iFocusL_replacePosR P₁ P₂ f with ⟨f', hf'⟩
              refine .step (.udl mem hu f') (fun S' hS' ↦ ?_)
              rcases hf' S' hS' with hm | ⟨hEq, hm⟩
              · exact hp S' hm
              · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
                exact ih n₀ (Nat.lt_succ_self _) (hp _ hm)

private def IReplaceLPrem (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (z : sig.Z) (N₁ N₂ : INeg sig.Z PA NA)
    (prems : List (INeutral sig PA NA)) (S' : INeutral sig PA NA) : Prop :=
  S' ∈ prems ∨
  ∃ Γ₀, S'.left = (z, .neg N₂) :: Γ₀ ∧ ⟨(z, .neg N₁) :: Γ₀, S'.right⟩ ∈ prems

private theorem iReplaceLPrem_mono {z : sig.Z} {N₁ N₂ : INeg sig.Z PA NA}
    {ps₁ ps₂ : List (INeutral sig PA NA)} (hsub : ∀ S ∈ ps₁, S ∈ ps₂) {S'}
    (h : IReplaceLPrem sig z N₁ N₂ ps₁ S') : IReplaceLPrem sig z N₁ N₂ ps₂ S' :=
  h.elim (fun hm ↦ Or.inl (hsub _ hm)) (fun ⟨Γ₀, hEq, hm⟩ ↦ Or.inr ⟨Γ₀, hEq, hsub _ hm⟩)

private theorem iFocusR_replaceNegL {z : sig.Z} (N₁ N₂ : INeg sig.Z PA NA) :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {P : IPos sig.Z PA NA}
      (d : IFocusR sig ((z, .neg N₁) :: Γ) P),
      ∃ d' : IFocusR sig ((z, .neg N₂) :: Γ) P,
        ∀ S' ∈ d'.premises, IReplaceLPrem sig z N₁ N₂ d.premises S'
  | _, _, .pr sel hΓ => by
      cases sel with
      | there _ sel' =>
          exact ⟨.pr (.there (z, INPlus.neg N₂) sel')
            (AllUnr.cons (hΓ _ List.mem_cons_self)
              (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx))), fun _ h ↦ nomatch h⟩
  | _, _, .tensR spL d₁ d₂ => by
      cases spL with
      | unr _ hu spL' =>
          rcases iFocusR_replaceNegL N₁ N₂ d₁ with ⟨d₁', h₁⟩
          rcases iFocusR_replaceNegL N₁ N₂ d₂ with ⟨d₂', h₂⟩
          refine ⟨.tensR (.unr (.neg N₂) hu spL') d₁' d₂', fun S' hS' ↦ ?_⟩
          rcases List.mem_append.mp hS' with hS' | hS'
          · exact iReplaceLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
          · exact iReplaceLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
      | left _ hr spL' =>
          rcases iFocusR_replaceNegL N₁ N₂ d₁ with ⟨d₁', h₁⟩
          refine ⟨.tensR (.left (.neg N₂) hr spL') d₁' d₂, fun S' hS' ↦ ?_⟩
          rcases List.mem_append.mp hS' with hS' | hS'
          · exact iReplaceLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
          · exact Or.inl (List.mem_append_right _ hS')
      | right _ hr spL' =>
          rcases iFocusR_replaceNegL N₁ N₂ d₂ with ⟨d₂', h₂⟩
          refine ⟨.tensR (.right (.neg N₂) hr spL') d₁ d₂', fun S' hS' ↦ ?_⟩
          rcases List.mem_append.mp hS' with hS' | hS'
          · exact Or.inl (List.mem_append_left _ hS')
          · exact iReplaceLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
  | _, _, .oneR hΓ =>
      ⟨.oneR (AllUnr.cons (hΓ _ List.mem_cons_self)
        (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx))), fun _ h ↦ nomatch h⟩
  | _, _, .plusR₁ d => let ⟨d', h⟩ := iFocusR_replaceNegL N₁ N₂ d; ⟨.plusR₁ d', h⟩
  | _, _, .plusR₂ d => let ⟨d', h⟩ := iFocusR_replaceNegL N₁ N₂ d; ⟨.plusR₂ d', h⟩
  | Γ, .bang _ B, .bangR hΓ =>
      have hΓ' : ∀ x ∈ (z, INPlus.neg N₂) :: Γ, sig.preorder.le _ x.1 := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hΓ (z, INPlus.neg N₁) List.mem_cons_self)
          (fun h ↦ hΓ x (List.mem_cons_of_mem _ h))
      ⟨.bangR hΓ', fun S' hS' ↦ by
        change S' ∈ iActivePremisesR sig ((z, .neg N₂) :: Γ) [] B at hS'
        rw [iActivePremisesR_nil] at hS'
        rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
        refine Or.inr ⟨Γ ++ p.1, rfl, ?_⟩
        change ⟨((z, .neg N₁) :: Γ) ++ p.1, p.2⟩ ∈ iActivePremisesR sig ((z, .neg N₁) :: Γ) [] B
        rw [iActivePremisesR_nil]
        exact List.mem_map_of_mem hp⟩

private theorem iFocusL_replaceNegL {z : sig.Z} (N₁ N₂ : INeg sig.Z PA NA) :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {M : INeg sig.Z PA NA}
      {r : sig.Z × IPMinus sig.Z PA NA} (d : IFocusL sig ((z, .neg N₁) :: Γ) M r),
      ∃ d' : IFocusL sig ((z, .neg N₂) :: Γ) M r,
        ∀ S' ∈ d'.premises, IReplaceLPrem sig z N₁ N₂ d.premises S'
  | _, _, _, .nl hΓ =>
      ⟨.nl (AllUnr.cons (hΓ _ List.mem_cons_self)
        (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx))), fun _ h ↦ nomatch h⟩
  | _, _, _, .withL₁ d => let ⟨d', h⟩ := iFocusL_replaceNegL N₁ N₂ d; ⟨.withL₁ d', h⟩
  | _, _, _, .withL₂ d => let ⟨d', h⟩ := iFocusL_replaceNegL N₁ N₂ d; ⟨.withL₂ d', h⟩
  | _, _, _, .impL spL d₁ d₂ => by
      cases spL with
      | unr _ hu spL' =>
          rcases iFocusR_replaceNegL N₁ N₂ d₁ with ⟨d₁', h₁⟩
          rcases iFocusL_replaceNegL N₁ N₂ d₂ with ⟨d₂', h₂⟩
          refine ⟨.impL (.unr (.neg N₂) hu spL') d₁' d₂', fun S' hS' ↦ ?_⟩
          rcases List.mem_append.mp hS' with hS' | hS'
          · exact iReplaceLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
          · exact iReplaceLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
      | left _ hr spL' =>
          rcases iFocusR_replaceNegL N₁ N₂ d₁ with ⟨d₁', h₁⟩
          refine ⟨.impL (.left (.neg N₂) hr spL') d₁' d₂, fun S' hS' ↦ ?_⟩
          rcases List.mem_append.mp hS' with hS' | hS'
          · exact iReplaceLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
          · exact Or.inl (List.mem_append_right _ hS')
      | right _ hr spL' =>
          rcases iFocusL_replaceNegL N₁ N₂ d₂ with ⟨d₂', h₂⟩
          refine ⟨.impL (.right (.neg N₂) hr spL') d₁ d₂', fun S' hS' ↦ ?_⟩
          rcases List.mem_append.mp hS' with hS' | hS'
          · exact Or.inl (List.mem_append_left _ hS')
          · exact iReplaceLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
  | Γ, .qmark _ B, r, .qmarkL hΓ hy =>
      have hΓ' : ∀ x ∈ (z, INPlus.neg N₂) :: Γ, sig.preorder.le _ x.1 := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hΓ (z, INPlus.neg N₁) List.mem_cons_self)
          (fun h ↦ hΓ x (List.mem_cons_of_mem _ h))
      ⟨.qmarkL hΓ' hy, fun S' hS' ↦ by
        change S' ∈ iActivePremisesL sig ((z, .neg N₂) :: Γ) [B] r at hS'
        rw [iActivePremisesL_single] at hS'
        rcases List.mem_map.mp hS' with ⟨g, hg, rfl⟩
        refine Or.inr ⟨Γ ++ g, rfl, ?_⟩
        change ⟨((z, .neg N₁) :: Γ) ++ g, r⟩ ∈ iActivePremisesL sig ((z, .neg N₁) :: Γ) [B] r
        rw [iActivePremisesL_single]
        exact List.mem_map_of_mem hg⟩

private theorem iProvN_mapNegL {z : sig.Z} {N₁ N₂ : INeg sig.Z PA NA}
    (wrap : ∀ {Γ r}, IFocusL sig Γ N₁ r → IFocusL sig Γ N₂ r)
    (hprem : ∀ {Γ r} (f : IFocusL sig Γ N₁ r), (wrap f).premises = f.premises) :
    ∀ {n : ℕ} {Γ : List (sig.Z × INPlus sig.Z PA NA)} {r : sig.Z × IPMinus sig.Z PA NA},
      IProvN sig n ⟨(z, .neg N₁) :: Γ, r⟩ → IProvN sig n ⟨(z, .neg N₂) :: Γ, r⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro Γ r hd
      cases hd with
      | mono h => exact .mono (ih _ (Nat.lt_succ_self _) h)
      | @step n₀ _ rule hp =>
          have solve : ∀ {ps : List (INeutral sig PA NA)},
              (∀ S ∈ ps, IProvN sig n₀ S) →
              ∀ {S'}, IReplaceLPrem sig z N₁ N₂ ps S' → IProvN sig n₀ S' := by
            intro ps hps S' hL
            rcases hL with hm | ⟨Γ₀, hEq, hm⟩
            · exact hps S' hm
            · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
              exact ih n₀ (Nat.lt_succ_self _) (hps _ hm)
          cases rule with
          | dr f =>
              rcases iFocusR_replaceNegL N₁ N₂ f with ⟨f', hf'⟩
              exact .step (.dr f') (fun S' hS' ↦ solve hp (hf' S' hS'))
          | rdl sel hr f =>
              cases sel with
              | here _ =>
                  refine .step (.rdl (.here Γ) hr (wrap f)) (fun S' hS' ↦ ?_)
                  change S' ∈ (wrap f).premises at hS'
                  rw [hprem] at hS'
                  exact hp S' hS'
              | there _ sel' =>
                  rcases iFocusL_replaceNegL N₁ N₂ f with ⟨f', hf'⟩
                  exact .step (.rdl (.there (z, INPlus.neg N₂) sel') hr f')
                    (fun S' hS' ↦ solve hp (hf' S' hS'))
          | udl mem hu f =>
              rcases iFocusL_replaceNegL N₁ N₂ f with ⟨f', hf'⟩
              cases mem with
              | here _ =>
                  refine .step (.udl (.here Γ) hu (wrap f')) (fun S' hS' ↦ ?_)
                  change S' ∈ (wrap f').premises at hS'
                  rw [hprem] at hS'
                  exact solve hp (hf' S' hS')
              | there _ mem' =>
                  exact .step (.udl (.there (z, INPlus.neg N₂) mem') hu f')
                    (fun S' hS' ↦ solve hp (hf' S' hS'))

/-- Focused admissibility of `plusR₁` on `IProv`. -/
public theorem iProv_plusR₁ {z : sig.Z} {P Q : IPos sig.Z PA NA} {Γ}
    (h : IProv sig ⟨Γ, (z, .pos P)⟩) : IProv sig ⟨Γ, (z, .pos (.plus P Q))⟩ :=
  (iProvN_iff_iProv _).mp <|
    ((iProvN_iff_iProv _).mpr h).elim fun n hn ↦
      ⟨n, iProvN_mapPosR (fun f ↦ .plusR₁ f) (fun _ ↦ rfl) hn⟩

/-- Focused admissibility of `plusR₂` on `IProv`. -/
public theorem iProv_plusR₂ {z : sig.Z} {P Q : IPos sig.Z PA NA} {Γ}
    (h : IProv sig ⟨Γ, (z, .pos Q)⟩) : IProv sig ⟨Γ, (z, .pos (.plus P Q))⟩ :=
  (iProvN_iff_iProv _).mp <|
    ((iProvN_iff_iProv _).mpr h).elim fun n hn ↦
      ⟨n, iProvN_mapPosR (fun f ↦ .plusR₂ f) (fun _ ↦ rfl) hn⟩

/-- Focused admissibility of `withL₁` on `IProv`. -/
public theorem iProv_withL₁ {z : sig.Z} {N M : INeg sig.Z PA NA} {Γ r}
    (h : IProv sig ⟨(z, .neg N) :: Γ, r⟩) : IProv sig ⟨(z, .neg (.with_ N M)) :: Γ, r⟩ :=
  (iProvN_iff_iProv _).mp <|
    ((iProvN_iff_iProv _).mpr h).elim fun n hn ↦
      ⟨n, iProvN_mapNegL (fun f ↦ .withL₁ f) (fun _ ↦ rfl) hn⟩

/-- Focused admissibility of `withL₂` on `IProv`. -/
public theorem iProv_withL₂ {z : sig.Z} {N M : INeg sig.Z PA NA} {Γ r}
    (h : IProv sig ⟨(z, .neg M) :: Γ, r⟩) : IProv sig ⟨(z, .neg (.with_ N M)) :: Γ, r⟩ :=
  (iProvN_iff_iProv _).mp <|
    ((iProvN_iff_iProv _).mpr h).elim fun n hn ↦
      ⟨n, iProvN_mapNegL (fun f ↦ .withL₂ f) (fun _ ↦ rfl) hn⟩

/-- All-unrestricted left replacement on `IFocusR`. -/
public theorem iFocusR_replaceNegL_allUnr (hAll : ∀ w : sig.Z, w ∈ sig.unr)
    {z : sig.Z} (N₁ N₂ : INeg sig.Z PA NA) :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {P : IPos sig.Z PA NA}
      (d : IFocusR sig ((z, .neg N₁) :: Γ) P),
      ∃ d' : IFocusR sig ((z, .neg N₂) :: Γ) P,
        ∀ S' ∈ d'.premises, ∃ Γe,
          S' = ⟨(z, .neg N₂) :: (Γ ++ Γe), S'.right⟩ ∧
          ⟨(z, .neg N₁) :: (Γ ++ Γe), S'.right⟩ ∈ d.premises
  | _, _, .pr sel _ => by
      cases sel with
      | there _ sel' =>
          exact ⟨.pr (.there (z, INPlus.neg N₂) sel') (fun x _ ↦ hAll x.1), fun _ h ↦ nomatch h⟩
  | _, _, .tensR spL d₁ d₂ => by
      cases spL with
      | left _ hr _ => exact absurd (hAll z) hr
      | right _ hr _ => exact absurd (hAll z) hr
      | unr _ hu spL' =>
          have hEq₁ := ctxSplit_eq_left_of_allUnrRight spL' (fun x _ ↦ hAll x.1)
          have hEq₂ := ctxSplit_eq_right_of_allUnrLeft spL' (fun x _ ↦ hAll x.1)
          subst hEq₁; subst hEq₂
          rcases iFocusR_replaceNegL_allUnr hAll N₁ N₂ d₁ with ⟨d₁', h₁⟩
          rcases iFocusR_replaceNegL_allUnr hAll N₁ N₂ d₂ with ⟨d₂', h₂⟩
          refine ⟨.tensR (.unr (.neg N₂) hu spL') d₁' d₂', fun S' hS' ↦ ?_⟩
          rcases List.mem_append.mp hS' with hS' | hS'
          · rcases h₁ S' hS' with ⟨Γe, hEq, hm⟩; exact ⟨Γe, hEq, List.mem_append_left _ hm⟩
          · rcases h₂ S' hS' with ⟨Γe, hEq, hm⟩; exact ⟨Γe, hEq, List.mem_append_right _ hm⟩
  | _, _, .oneR _ => ⟨.oneR (fun x _ ↦ hAll x.1), fun _ h ↦ nomatch h⟩
  | _, _, .plusR₁ d => let ⟨d', h⟩ := iFocusR_replaceNegL_allUnr hAll N₁ N₂ d; ⟨.plusR₁ d', h⟩
  | _, _, .plusR₂ d => let ⟨d', h⟩ := iFocusR_replaceNegL_allUnr hAll N₁ N₂ d; ⟨.plusR₂ d', h⟩
  | Γ, .bang _ B, .bangR hΓ =>
      have hΓ' : ∀ x ∈ (z, INPlus.neg N₂) :: Γ, sig.preorder.le _ x.1 := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hΓ (z, INPlus.neg N₁) List.mem_cons_self)
          (fun h ↦ hΓ x (List.mem_cons_of_mem _ h))
      ⟨.bangR hΓ', fun S' hS' ↦ by
        change S' ∈ iActivePremisesR sig ((z, .neg N₂) :: Γ) [] B at hS'
        rw [iActivePremisesR_nil] at hS'
        rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
        refine ⟨p.1, rfl, ?_⟩
        change ⟨((z, .neg N₁) :: Γ) ++ p.1, p.2⟩ ∈ iActivePremisesR sig ((z, .neg N₁) :: Γ) [] B
        rw [iActivePremisesR_nil]
        exact List.mem_map_of_mem hp⟩

/-- All-unrestricted left replacement on `IFocusL`. -/
public theorem iFocusL_replaceNegL_allUnr (hAll : ∀ w : sig.Z, w ∈ sig.unr)
    {z : sig.Z} (N₁ N₂ : INeg sig.Z PA NA) :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {M : INeg sig.Z PA NA}
      {r : sig.Z × IPMinus sig.Z PA NA} (d : IFocusL sig ((z, .neg N₁) :: Γ) M r),
      ∃ d' : IFocusL sig ((z, .neg N₂) :: Γ) M r,
        ∀ S' ∈ d'.premises, ∃ Γe,
          S' = ⟨(z, .neg N₂) :: (Γ ++ Γe), S'.right⟩ ∧
          ⟨(z, .neg N₁) :: (Γ ++ Γe), S'.right⟩ ∈ d.premises
  | _, _, _, .nl _ => ⟨.nl (fun x _ ↦ hAll x.1), fun _ h ↦ nomatch h⟩
  | _, _, _, .withL₁ d => let ⟨d', h⟩ := iFocusL_replaceNegL_allUnr hAll N₁ N₂ d; ⟨.withL₁ d', h⟩
  | _, _, _, .withL₂ d => let ⟨d', h⟩ := iFocusL_replaceNegL_allUnr hAll N₁ N₂ d; ⟨.withL₂ d', h⟩
  | _, _, _, .impL spL d₁ d₂ => by
      cases spL with
      | left _ hr _ => exact absurd (hAll z) hr
      | right _ hr _ => exact absurd (hAll z) hr
      | unr _ hu spL' =>
          have hEq₁ := ctxSplit_eq_left_of_allUnrRight spL' (fun x _ ↦ hAll x.1)
          have hEq₂ := ctxSplit_eq_right_of_allUnrLeft spL' (fun x _ ↦ hAll x.1)
          subst hEq₁; subst hEq₂
          rcases iFocusR_replaceNegL_allUnr hAll N₁ N₂ d₁ with ⟨d₁', h₁⟩
          rcases iFocusL_replaceNegL_allUnr hAll N₁ N₂ d₂ with ⟨d₂', h₂⟩
          refine ⟨.impL (.unr (.neg N₂) hu spL') d₁' d₂', fun S' hS' ↦ ?_⟩
          rcases List.mem_append.mp hS' with hS' | hS'
          · rcases h₁ S' hS' with ⟨Γe, hEq, hm⟩; exact ⟨Γe, hEq, List.mem_append_left _ hm⟩
          · rcases h₂ S' hS' with ⟨Γe, hEq, hm⟩; exact ⟨Γe, hEq, List.mem_append_right _ hm⟩
  | Γ, .qmark _ B, r, .qmarkL hΓ hy =>
      have hΓ' : ∀ x ∈ (z, INPlus.neg N₂) :: Γ, sig.preorder.le _ x.1 := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hΓ (z, INPlus.neg N₁) List.mem_cons_self)
          (fun h ↦ hΓ x (List.mem_cons_of_mem _ h))
      ⟨.qmarkL hΓ' hy, fun S' hS' ↦ by
        change S' ∈ iActivePremisesL sig ((z, .neg N₂) :: Γ) [B] r at hS'
        rw [iActivePremisesL_single] at hS'
        rcases List.mem_map.mp hS' with ⟨g, hg, rfl⟩
        refine ⟨g, rfl, ?_⟩
        change ⟨((z, .neg N₁) :: Γ) ++ g, r⟩ ∈ iActivePremisesL sig ((z, .neg N₁) :: Γ) [B] r
        rw [iActivePremisesL_single]
        exact List.mem_map_of_mem hg⟩

end IUnaryAndAllUnr

end Papers.arxiv_1006_3134

end
