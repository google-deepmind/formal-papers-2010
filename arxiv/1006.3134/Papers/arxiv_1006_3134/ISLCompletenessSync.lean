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

public import Papers.arxiv_1006_3134.ISLCompletenessBase

/-!
# Binary Synchronous Rule Admissibility for Intuitionistic Subexponential Logic

This module proves height-based admissibility of the binary synchronous rules (`tensR` and `impL`)
for intuitionistic synthetic provability `IProv`, under `SubexpSig.IsLinMinimal` and
`SubexpSig.IsUnrTop`.

## Main results

- `iProv_tensR`, `iProv_tensR_append`: focused admissibility of `tensR` on `IProv`.
- `iProv_impL`, `iProv_impL_append`: focused admissibility of `impL` on `IProv`.
-/

public section

namespace Papers.arxiv_1006_3134

universe u v w

/-! ### `tensR` admissibility on `IProv` -/

section ITensR

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

private def ISubstPosRPrem (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (P R : IPos sig.Z PA NA) (Γ₂ : List (sig.Z × INPlus sig.Z PA NA))
    (prems : List (INeutral sig PA NA)) (S' : INeutral sig PA NA) : Prop :=
  S' ∈ prems ∨
  ∃ Γ₁' Γw,
    AllUnr sig.unr Γw ∧
    Nonempty (CtxSplit sig.unr S'.left Γ₁' (Γ₂ ++ Γw)) ∧
    S'.right = (sig.lin, .pos R) ∧
    ⟨Γ₁', (sig.lin, .pos P)⟩ ∈ prems

private theorem iSubstPosRPrem_mono {P R : IPos sig.Z PA NA} {Γ₂ ps₁ ps₂}
    (hsub : ∀ S ∈ ps₁, S ∈ ps₂) {S'} (h : ISubstPosRPrem sig P R Γ₂ ps₁ S') :
    ISubstPosRPrem sig P R Γ₂ ps₂ S' :=
  h.elim (fun hm ↦ Or.inl (hsub _ hm))
    (fun ⟨Γ₁', Γw, h1, h2, h3, hm⟩ ↦ Or.inr ⟨Γ₁', Γw, h1, h2, h3, hsub _ hm⟩)

private theorem iFocusL_substPosR (hMin : sig.IsLinMinimal) (P R : IPos sig.Z PA NA) {Γ₂} :
    ∀ {Γ Γ₁} {N : INeg sig.Z PA NA},
      CtxSplit sig.unr Γ Γ₁ Γ₂ →
      (d : IFocusL sig Γ₁ N (sig.lin, .pos P)) →
      ∃ d' : IFocusL sig Γ N (sig.lin, .pos R),
        ∀ S' ∈ d'.premises, ISubstPosRPrem sig P R Γ₂ d.premises S'
  | _, _, _, spL, .withL₁ d =>
      let ⟨d', h⟩ := iFocusL_substPosR hMin P R spL d; ⟨.withL₁ d', h⟩
  | _, _, _, spL, .withL₂ d =>
      let ⟨d', h⟩ := iFocusL_substPosR hMin P R spL d; ⟨.withL₂ d', h⟩
  | _, _, _, spL, .impL spL₁ d₁ d₂ => by
      rcases ctxSplit_assoc_left spL spL₁ with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
      rcases iFocusL_substPosR hMin P R sL₂ d₂ with ⟨d₂', h₂⟩
      refine ⟨.impL sL₁ d₁ d₂', fun S' hS' ↦ ?_⟩
      rcases List.mem_append.mp hS' with hS' | hS'
      · exact Or.inl (List.mem_append_left _ hS')
      · exact iSubstPosRPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
  | Γ, Γ₁, .qmark w A, spL, .qmarkL _ hy =>
      have hw : ∀ z, sig.preorder.le w z := fun z ↦
        sig.preorder.le_trans w sig.lin z hy (hMin z)
      ⟨.qmarkL (fun x _ ↦ hw x.1) (hw sig.lin), fun S' hS' ↦ by
        change S' ∈ iActivePremisesL sig Γ [A] (sig.lin, .pos R) at hS'
        rw [iActivePremisesL_single] at hS'
        rcases List.mem_map.mp hS' with ⟨g, hg, rfl⟩
        let spg := CtxSplit.allLeft (U := sig.unr) g
        refine Or.inr ⟨Γ₁ ++ g, spg.1, CtxSplit.allLeft_allUnr g,
          ⟨spL.append spg.2⟩, rfl, ?_⟩
        change ⟨Γ₁ ++ g, (sig.lin, .pos P)⟩ ∈ iActivePremisesL sig Γ₁ [A] (sig.lin, .pos P)
        rw [iActivePremisesL_single]
        exact List.mem_map_of_mem hg⟩

private theorem iProv_tensR_aux (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    (P Q : IPos sig.Z PA NA) :
    ∀ k n₁ n₂, n₁ + n₂ = k →
      ∀ {Γ Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)},
        CtxSplit sig.unr Γ Γ₁ Γ₂ →
        IProvN sig n₁ ⟨Γ₁, (sig.lin, .pos P)⟩ →
        IProvN sig n₂ ⟨Γ₂, (sig.lin, .pos Q)⟩ →
        IProv sig ⟨Γ, (sig.lin, .pos (.tens P Q))⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro n₁ n₂ hk Γ Γ₁ Γ₂ spL d₁ d₂
      have solve₁ : ∀ {n₁₀ : ℕ} (hlt : n₁₀ < n₁) {ps : List (INeutral sig PA NA)},
          (∀ S ∈ ps, IProvN sig n₁₀ S) →
          ∀ {S'}, ISubstPosRPrem sig P (.tens P Q) Γ₂ ps S' → IProv sig S' := by
        intro n₁₀ hlt ps hps S' hS'
        rcases hS' with hm | ⟨Γ₁', Γw, hUw, ⟨spL'⟩, hEq, hm⟩
        · exact iProv_of_iProvN (hps S' hm)
        · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
          have d₂w : IProvN sig n₂ ⟨Γ₂ ++ Γw, (sig.lin, .pos Q)⟩ :=
            iProvN_perm_l List.perm_append_comm (iProvN_weakL_list hTop hUw d₂)
          exact ih (n₁₀ + n₂) (by omega) n₁₀ n₂ rfl spL' (hps _ hm) d₂w
      have solve₂ : ∀ {n₂₀ : ℕ} (hlt : n₂₀ < n₂) {ps : List (INeutral sig PA NA)},
          (∀ S ∈ ps, IProvN sig n₂₀ S) →
          ∀ {S'}, ISubstPosRPrem sig Q (.tens P Q) Γ₁ ps S' → IProv sig S' := by
        intro n₂₀ hlt ps hps S' hS'
        rcases hS' with hm | ⟨Γ₂', Γw, hUw, ⟨spL'⟩, hEq, hm⟩
        · exact iProv_of_iProvN (hps S' hm)
        · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
          have d₁w : IProvN sig n₁ ⟨Γ₁ ++ Γw, (sig.lin, .pos P)⟩ :=
            iProvN_perm_l List.perm_append_comm (iProvN_weakL_list hTop hUw d₁)
          exact ih (n₁ + n₂₀) (by omega) n₁ n₂₀ rfl spL'.comm d₁w (hps _ hm)
      cases d₁ with
      | mono h₁ => exact ih _ (by omega) _ _ rfl spL h₁ d₂
      | @step n₁₀ _ r₁ hp₁ =>
          cases r₁ with
          | rdl sel hr f₁ =>
              rcases ctxSplit_select_left spL sel hr with ⟨Γ', ⟨sel'⟩, ⟨spL'⟩⟩
              rcases iFocusL_substPosR hMin P (.tens P Q) spL' f₁ with ⟨f₁', hf₁'⟩
              exact iProv_step (.rdl sel' hr f₁')
                (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
          | udl mem hu f₁ =>
              rcases iFocusL_substPosR hMin P (.tens P Q) spL f₁ with ⟨f₁', hf₁'⟩
              exact iProv_step (.udl (spL.memLeft mem) hu f₁')
                (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
          | dr f₁ =>
              cases d₂ with
              | mono h₂ => exact ih _ (by omega) _ _ rfl spL (.step (.dr f₁) hp₁) h₂
              | @step n₂₀ _ r₂ hp₂ =>
                  cases r₂ with
                  | rdl sel₂ hr₂ f₂ =>
                      rcases ctxSplit_select_right spL sel₂ hr₂ with ⟨Γ', ⟨sel'⟩, ⟨spL'⟩⟩
                      rcases iFocusL_substPosR hMin Q (.tens P Q) spL'.comm f₂ with ⟨f₂', hf₂'⟩
                      exact iProv_step (.rdl sel' hr₂ f₂')
                        (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                  | udl mem₂ hu₂ f₂ =>
                      rcases iFocusL_substPosR hMin Q (.tens P Q) spL.comm f₂ with ⟨f₂', hf₂'⟩
                      exact iProv_step (.udl (spL.memRight mem₂) hu₂ f₂')
                        (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                  | dr f₂ =>
                      refine iProv_step (.dr (.tensR spL f₁ f₂)) (fun S' hS' ↦ ?_)
                      rcases List.mem_append.mp hS' with hS' | hS'
                      · exact iProv_of_iProvN (hp₁ S' hS')
                      · exact iProv_of_iProvN (hp₂ S' hS')

/-- Focused admissibility of `tensR` on `IProv`. -/
public theorem iProv_tensR (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    {Γ Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)} {P Q : IPos sig.Z PA NA}
    (spL : CtxSplit sig.unr Γ Γ₁ Γ₂)
    (h₁ : IProv sig ⟨Γ₁, (sig.lin, .pos P)⟩)
    (h₂ : IProv sig ⟨Γ₂, (sig.lin, .pos Q)⟩) :
    IProv sig ⟨Γ, (sig.lin, .pos (.tens P Q))⟩ := by
  rcases (iProvN_iff_iProv _).mpr h₁ with ⟨n₁, d₁⟩
  rcases (iProvN_iff_iProv _).mpr h₂ with ⟨n₂, d₂⟩
  exact iProv_tensR_aux hMin hTop P Q (n₁ + n₂) n₁ n₂ rfl spL d₁ d₂

/-- Context-concatenation form of `tensR` admissibility on `IProv`. -/
public theorem iProv_tensR_append (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    {Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)} {P Q : IPos sig.Z PA NA}
    (h₁ : IProv sig ⟨Γ₁, (sig.lin, .pos P)⟩)
    (h₂ : IProv sig ⟨Γ₂, (sig.lin, .pos Q)⟩) :
    IProv sig ⟨Γ₁ ++ Γ₂, (sig.lin, .pos (.tens P Q))⟩ := by
  let spL₁ := CtxSplit.allLeft (U := sig.unr) Γ₁
  let spL₂ := CtxSplit.allRight (U := sig.unr) Γ₂
  have h₁' : IProv sig ⟨Γ₁ ++ spL₂.1, (sig.lin, .pos P)⟩ :=
    iProv_perm_l List.perm_append_comm (iProv_weakL_list hTop (CtxSplit.allRight_allUnr Γ₂) h₁)
  have h₂' : IProv sig ⟨spL₁.1 ++ Γ₂, (sig.lin, .pos Q)⟩ :=
    iProv_weakL_list hTop (CtxSplit.allLeft_allUnr Γ₁) h₂
  exact iProv_tensR hMin hTop (spL₁.2.append spL₂.2) h₁' h₂'

end ITensR

/-! ### `impL` admissibility on `IProv` -/

section IImpL

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

private def IReplacePosRToNegLPrem (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (P : IPos sig.Z PA NA) (M : INeg sig.Z PA NA)
    (Γ : List (sig.Z × INPlus sig.Z PA NA)) (r : sig.Z × IPMinus sig.Z PA NA)
    (prems : List (INeutral sig PA NA)) (S' : INeutral sig PA NA) : Prop :=
  (∃ S₀ ∈ prems, S' = ⟨(sig.lin, .neg M) :: S₀.left, S₀.right⟩) ∨
  (∃ Γe, S' = ⟨(sig.lin, .neg M) :: (Γ ++ Γe), r⟩ ∧ ⟨Γ ++ Γe, (sig.lin, .pos P)⟩ ∈ prems)

private theorem iReplacePosRToNegLPrem_mono {P : IPos sig.Z PA NA} {M : INeg sig.Z PA NA}
    {Γ r ps₁ ps₂} (hsub : ∀ S ∈ ps₁, S ∈ ps₂) {S'}
    (h : IReplacePosRToNegLPrem sig P M Γ r ps₁ S') :
    IReplacePosRToNegLPrem sig P M Γ r ps₂ S' :=
  h.elim (fun ⟨S₀, hm, hEq⟩ ↦ Or.inl ⟨S₀, hsub _ hm, hEq⟩)
    (fun ⟨Γe, hEq, hm⟩ ↦ Or.inr ⟨Γe, hEq, hsub _ hm⟩)

private theorem iFocusL_replacePosRToNegL_allUnr (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    (hAll : ∀ w : sig.Z, w ∈ sig.unr) (P : IPos sig.Z PA NA) (M : INeg sig.Z PA NA)
    (r : sig.Z × IPMinus sig.Z PA NA) :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {K : INeg sig.Z PA NA}
      (d : IFocusL sig Γ K (sig.lin, .pos P)),
      ∃ d' : IFocusL sig ((sig.lin, .neg M) :: Γ) K r,
        ∀ S' ∈ d'.premises, IReplacePosRToNegLPrem sig P M Γ r d.premises S'
  | _, _, .withL₁ d =>
      let ⟨d', h⟩ := iFocusL_replacePosRToNegL_allUnr hMin hTop hAll P M r d; ⟨.withL₁ d', h⟩
  | _, _, .withL₂ d =>
      let ⟨d', h⟩ := iFocusL_replacePosRToNegL_allUnr hMin hTop hAll P M r d; ⟨.withL₂ d', h⟩
  | _, _, .impL spL d₁ d₂ => by
      have hEq₁ := ctxSplit_eq_left_of_allUnrRight spL (fun x _ ↦ hAll x.1)
      have hEq₂ := ctxSplit_eq_right_of_allUnrLeft spL (fun x _ ↦ hAll x.1)
      subst hEq₁; subst hEq₂
      rcases iFocusL_replacePosRToNegL_allUnr hMin hTop hAll P M r d₂ with ⟨d₂', h₂⟩
      refine ⟨.impL (.unr (.neg M) (hAll sig.lin) spL)
        (iFocusR_weakL hTop (.neg M) (hAll sig.lin) d₁) d₂', fun S' hS' ↦ ?_⟩
      rcases List.mem_append.mp hS' with hS' | hS'
      · rw [iFocusR_weakL_premises] at hS'
        rcases List.mem_map.mp hS' with ⟨S₀, hS₀, rfl⟩
        exact Or.inl ⟨S₀, List.mem_append_left _ hS₀, rfl⟩
      · exact iReplacePosRToNegLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
  | Γ, .qmark w A, .qmarkL _ hy =>
      have hw : ∀ z, sig.preorder.le w z := fun z ↦
        sig.preorder.le_trans w sig.lin z hy (hMin z)
      ⟨.qmarkL (fun x _ ↦ hw x.1) (hw r.1), fun S' hS' ↦ by
        change S' ∈ iActivePremisesL sig ((sig.lin, .neg M) :: Γ) [A] r at hS'
        rw [iActivePremisesL_single] at hS'
        rcases List.mem_map.mp hS' with ⟨g, hg, rfl⟩
        refine Or.inr ⟨g, rfl, ?_⟩
        change ⟨Γ ++ g, (sig.lin, .pos P)⟩ ∈ iActivePremisesL sig Γ [A] (sig.lin, .pos P)
        rw [iActivePremisesL_single]
        exact List.mem_map_of_mem hg⟩

private def ISubstPosRToNegLPrem (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (P : IPos sig.Z PA NA) (M : INeg sig.Z PA NA)
    (Γ₂ : List (sig.Z × INPlus sig.Z PA NA)) (r : sig.Z × IPMinus sig.Z PA NA)
    (prems : List (INeutral sig PA NA)) (S' : INeutral sig PA NA) : Prop :=
  S' ∈ prems ∨
  ∃ Γ₁' Γw Γ₀,
    AllUnr sig.unr Γw ∧
    S'.left = (sig.lin, .neg M) :: Γ₀ ∧
    Nonempty (CtxSplit sig.unr Γ₀ Γ₁' (Γ₂ ++ Γw)) ∧
    S'.right = r ∧
    ⟨Γ₁', (sig.lin, .pos P)⟩ ∈ prems

private theorem iSubstPosRToNegLPrem_mono {P : IPos sig.Z PA NA} {M : INeg sig.Z PA NA}
    {Γ₂ r ps₁ ps₂} (hsub : ∀ S ∈ ps₁, S ∈ ps₂) {S'}
    (h : ISubstPosRToNegLPrem sig P M Γ₂ r ps₁ S') :
    ISubstPosRToNegLPrem sig P M Γ₂ r ps₂ S' :=
  h.elim (fun hm ↦ Or.inl (hsub _ hm))
    (fun ⟨Γ₁', Γw, Γ₀, h1, h2, h3, h4, hm⟩ ↦ Or.inr ⟨Γ₁', Γw, Γ₀, h1, h2, h3, h4, hsub _ hm⟩)

private theorem iFocusL_substPosRToNegL_lin (hMin : sig.IsLinMinimal) (hlin : sig.lin ∉ sig.unr)
    (P : IPos sig.Z PA NA) (M : INeg sig.Z PA NA) {Γ₂} (r : sig.Z × IPMinus sig.Z PA NA) :
    ∀ {Γ Γ₁} {K : INeg sig.Z PA NA},
      CtxSplit sig.unr Γ Γ₁ Γ₂ →
      (d : IFocusL sig Γ₁ K (sig.lin, .pos P)) →
      ∃ d' : IFocusL sig ((sig.lin, .neg M) :: Γ) K r,
        ∀ S' ∈ d'.premises, ISubstPosRToNegLPrem sig P M Γ₂ r d.premises S'
  | _, _, _, spL, .withL₁ d =>
      let ⟨d', h⟩ := iFocusL_substPosRToNegL_lin hMin hlin P M r spL d; ⟨.withL₁ d', h⟩
  | _, _, _, spL, .withL₂ d =>
      let ⟨d', h⟩ := iFocusL_substPosRToNegL_lin hMin hlin P M r spL d; ⟨.withL₂ d', h⟩
  | _, _, _, spL, .impL spL₁ d₁ d₂ => by
      rcases ctxSplit_assoc_left spL spL₁ with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
      rcases iFocusL_substPosRToNegL_lin hMin hlin P M r sL₂ d₂ with ⟨d₂', h₂⟩
      refine ⟨.impL (.right (.neg M) hlin sL₁) d₁ d₂', fun S' hS' ↦ ?_⟩
      rcases List.mem_append.mp hS' with hS' | hS'
      · exact Or.inl (List.mem_append_left _ hS')
      · exact iSubstPosRToNegLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
  | Γ, Γ₁, .qmark w A, spL, .qmarkL _ hy =>
      have hw : ∀ z, sig.preorder.le w z := fun z ↦
        sig.preorder.le_trans w sig.lin z hy (hMin z)
      ⟨.qmarkL (fun x _ ↦ hw x.1) (hw r.1), fun S' hS' ↦ by
        change S' ∈ iActivePremisesL sig ((sig.lin, .neg M) :: Γ) [A] r at hS'
        rw [iActivePremisesL_single] at hS'
        rcases List.mem_map.mp hS' with ⟨g, hg, rfl⟩
        let spg := CtxSplit.allLeft (U := sig.unr) g
        refine Or.inr ⟨Γ₁ ++ g, spg.1, Γ ++ g, CtxSplit.allLeft_allUnr g,
          rfl, ⟨spL.append spg.2⟩, rfl, ?_⟩
        change ⟨Γ₁ ++ g, (sig.lin, .pos P)⟩ ∈ iActivePremisesL sig Γ₁ [A] (sig.lin, .pos P)
        rw [iActivePremisesL_single]
        exact List.mem_map_of_mem hg⟩

private def ISubstLinLPrem (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (N M : INeg sig.Z PA NA) (Γ₂ : List (sig.Z × INPlus sig.Z PA NA))
    (prems : List (INeutral sig PA NA)) (S' : INeutral sig PA NA) : Prop :=
  S' ∈ prems ∨
  ∃ Γ₁' Γw Γ₀,
    AllUnr sig.unr Γw ∧
    S'.left = (sig.lin, .neg M) :: Γ₀ ∧
    Nonempty (CtxSplit sig.unr Γ₀ Γ₁' (Γ₂ ++ Γw)) ∧
    ⟨(sig.lin, .neg N) :: Γ₁', S'.right⟩ ∈ prems

private theorem iSubstLinLPrem_mono {N M : INeg sig.Z PA NA} {Γ₂ ps₁ ps₂}
    (hsub : ∀ S ∈ ps₁, S ∈ ps₂) {S'} (h : ISubstLinLPrem sig N M Γ₂ ps₁ S') :
    ISubstLinLPrem sig N M Γ₂ ps₂ S' :=
  h.elim (fun hm ↦ Or.inl (hsub _ hm))
    (fun ⟨Γ₁', Γw, Γ₀, h1, h2, h3, hm⟩ ↦ Or.inr ⟨Γ₁', Γw, Γ₀, h1, h2, h3, hsub _ hm⟩)

private theorem iFocusR_substLinL (hMin : sig.IsLinMinimal) (hlin : sig.lin ∉ sig.unr)
    (N M : INeg sig.Z PA NA) {Γ₂} :
    ∀ {Γ Γ₁} {P : IPos sig.Z PA NA},
      CtxSplit sig.unr Γ Γ₁ Γ₂ →
      (d : IFocusR sig ((sig.lin, .neg N) :: Γ₁) P) →
      ∃ d' : IFocusR sig ((sig.lin, .neg M) :: Γ) P,
        ∀ S' ∈ d'.premises, ISubstLinLPrem sig N M Γ₂ d.premises S'
  | _, _, _, _, .pr sel hΓ => by
      cases sel with
      | there _ _ => exact absurd (hΓ _ List.mem_cons_self) hlin
  | _, _, _, _, .oneR hΓ => absurd (hΓ _ List.mem_cons_self) hlin
  | _, _, _, spL, .plusR₁ d =>
      let ⟨d', h⟩ := iFocusR_substLinL hMin hlin N M spL d; ⟨.plusR₁ d', h⟩
  | _, _, _, spL, .plusR₂ d =>
      let ⟨d', h⟩ := iFocusR_substLinL hMin hlin N M spL d; ⟨.plusR₂ d', h⟩
  | _, _, _, spL, .tensR spL₁ d₁ d₂ => by
      cases spL₁ with
      | unr _ hu _ => exact absurd hu hlin
      | left _ _ spL₁' =>
          rcases ctxSplit_assoc_left spL spL₁'.comm with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
          rcases iFocusR_substLinL hMin hlin N M sL₂ d₁ with ⟨d₁', h₁⟩
          refine ⟨.tensR (.left (.neg M) hlin sL₁.comm) d₁' d₂, fun S' hS' ↦ ?_⟩
          rcases List.mem_append.mp hS' with hS' | hS'
          · exact iSubstLinLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
          · exact Or.inl (List.mem_append_right _ hS')
      | right _ _ spL₁' =>
          rcases ctxSplit_assoc_left spL spL₁' with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
          rcases iFocusR_substLinL hMin hlin N M sL₂ d₂ with ⟨d₂', h₂⟩
          refine ⟨.tensR (.right (.neg M) hlin sL₁) d₁ d₂', fun S' hS' ↦ ?_⟩
          rcases List.mem_append.mp hS' with hS' | hS'
          · exact Or.inl (List.mem_append_left _ hS')
          · exact iSubstLinLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
  | Γ, Γ₁, .bang w A, spL, .bangR hΓ₁ =>
      have hw : ∀ z, sig.preorder.le w z := fun z ↦
        sig.preorder.le_trans w sig.lin z (hΓ₁ _ List.mem_cons_self) (hMin z)
      ⟨.bangR (fun x _ ↦ hw x.1), fun S' hS' ↦ by
        change S' ∈ iActivePremisesR sig ((sig.lin, .neg M) :: Γ) [] A at hS'
        rw [iActivePremisesR_nil] at hS'
        rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
        let spp := CtxSplit.allLeft (U := sig.unr) p.1
        refine Or.inr ⟨Γ₁ ++ p.1, spp.1, Γ ++ p.1, CtxSplit.allLeft_allUnr p.1,
          rfl, ⟨spL.append spp.2⟩, ?_⟩
        change ⟨((sig.lin, .neg N) :: Γ₁) ++ p.1, p.2⟩ ∈
          iActivePremisesR sig ((sig.lin, .neg N) :: Γ₁) [] A
        rw [iActivePremisesR_nil]
        exact List.mem_map_of_mem hp⟩

private theorem iFocusL_substLinL (hMin : sig.IsLinMinimal) (hlin : sig.lin ∉ sig.unr)
    (N M : INeg sig.Z PA NA) {Γ₂} :
    ∀ {Γ Γ₁} {K : INeg sig.Z PA NA} {r : sig.Z × IPMinus sig.Z PA NA},
      CtxSplit sig.unr Γ Γ₁ Γ₂ →
      (d : IFocusL sig ((sig.lin, .neg N) :: Γ₁) K r) →
      ∃ d' : IFocusL sig ((sig.lin, .neg M) :: Γ) K r,
        ∀ S' ∈ d'.premises, ISubstLinLPrem sig N M Γ₂ d.premises S'
  | _, _, _, _, _, .nl hΓ => absurd (hΓ _ List.mem_cons_self) hlin
  | _, _, _, _, spL, .withL₁ d =>
      let ⟨d', h⟩ := iFocusL_substLinL hMin hlin N M spL d; ⟨.withL₁ d', h⟩
  | _, _, _, _, spL, .withL₂ d =>
      let ⟨d', h⟩ := iFocusL_substLinL hMin hlin N M spL d; ⟨.withL₂ d', h⟩
  | _, _, _, _, spL, .impL spL₁ d₁ d₂ => by
      cases spL₁ with
      | unr _ hu _ => exact absurd hu hlin
      | left _ _ spL₁' =>
          rcases ctxSplit_assoc_left spL spL₁'.comm with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
          rcases iFocusR_substLinL hMin hlin N M sL₂ d₁ with ⟨d₁', h₁⟩
          refine ⟨.impL (.left (.neg M) hlin sL₁.comm) d₁' d₂, fun S' hS' ↦ ?_⟩
          rcases List.mem_append.mp hS' with hS' | hS'
          · exact iSubstLinLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
          · exact Or.inl (List.mem_append_right _ hS')
      | right _ _ spL₁' =>
          rcases ctxSplit_assoc_left spL spL₁' with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
          rcases iFocusL_substLinL hMin hlin N M sL₂ d₂ with ⟨d₂', h₂⟩
          refine ⟨.impL (.right (.neg M) hlin sL₁) d₁ d₂', fun S' hS' ↦ ?_⟩
          rcases List.mem_append.mp hS' with hS' | hS'
          · exact Or.inl (List.mem_append_left _ hS')
          · exact iSubstLinLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
  | Γ, Γ₁, .qmark w A, r, spL, .qmarkL hΓ₁ hy =>
      have hw : ∀ z, sig.preorder.le w z := fun z ↦
        sig.preorder.le_trans w sig.lin z (hΓ₁ _ List.mem_cons_self) (hMin z)
      ⟨.qmarkL (fun x _ ↦ hw x.1) hy, fun S' hS' ↦ by
        change S' ∈ iActivePremisesL sig ((sig.lin, .neg M) :: Γ) [A] r at hS'
        rw [iActivePremisesL_single] at hS'
        rcases List.mem_map.mp hS' with ⟨g, hg, rfl⟩
        let spg := CtxSplit.allLeft (U := sig.unr) g
        refine Or.inr ⟨Γ₁ ++ g, spg.1, Γ ++ g, CtxSplit.allLeft_allUnr g,
          rfl, ⟨spL.append spg.2⟩, ?_⟩
        change ⟨((sig.lin, .neg N) :: Γ₁) ++ g, r⟩ ∈
          iActivePremisesL sig ((sig.lin, .neg N) :: Γ₁) [A] r
        rw [iActivePremisesL_single]
        exact List.mem_map_of_mem hg⟩

private theorem iProv_impL_allUnr (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    (hAll : ∀ w : sig.Z, w ∈ sig.unr) (P : IPos sig.Z PA NA) (M : INeg sig.Z PA NA) :
    ∀ k n₁ n₂, n₁ + n₂ = k →
      ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {r : sig.Z × IPMinus sig.Z PA NA},
        IProvN sig n₁ ⟨Γ, (sig.lin, .pos P)⟩ →
        IProvN sig n₂ ⟨(sig.lin, .neg M) :: Γ, r⟩ →
        IProv sig ⟨(sig.lin, .neg (.imp P M)) :: Γ, r⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro n₁ n₂ hk Γ r d₁ d₂
      have solve₁ : ∀ {n₁₀ : ℕ} (hlt : n₁₀ < n₁) {ps : List (INeutral sig PA NA)},
          (∀ S ∈ ps, IProvN sig n₁₀ S) →
          ∀ {S'}, IReplacePosRToNegLPrem sig P (.imp P M) Γ r ps S' → IProv sig S' := by
        intro n₁₀ hlt ps hps S' hS'
        rcases hS' with ⟨S₀, hm, hEq⟩ | ⟨Γe, hEq, hm⟩
        · subst hEq
          exact iProv_weakL hTop (.neg (.imp P M)) (hAll sig.lin) (iProv_of_iProvN (hps S₀ hm))
        · subst hEq
          have d₂w : IProvN sig n₂ ⟨(sig.lin, .neg M) :: (Γ ++ Γe), r⟩ :=
            iProvN_perm_l (List.Perm.cons _ List.perm_append_comm)
              (iProvN_perm_l List.perm_middle
                (iProvN_weakL_list hTop (fun x _ ↦ hAll x.1) d₂))
          exact ih (n₁₀ + n₂) (by omega) n₁₀ n₂ rfl (hps _ hm) d₂w
      have solve₂ : ∀ {n₂₀ : ℕ} (hlt : n₂₀ < n₂) {ps : List (INeutral sig PA NA)},
          (∀ S ∈ ps, IProvN sig n₂₀ S) →
          ∀ {S'}, (∃ Γe, S' = ⟨(sig.lin, .neg (.imp P M)) :: (Γ ++ Γe), S'.right⟩ ∧
            ⟨(sig.lin, .neg M) :: (Γ ++ Γe), S'.right⟩ ∈ ps) → IProv sig S' := by
        intro n₂₀ hlt ps hps S' ⟨Γe, hEq, hm⟩
        rcases S' with ⟨L, R⟩; dsimp only at hEq hm; cases hEq
        have d₁w : IProvN sig n₁ ⟨Γ ++ Γe, (sig.lin, .pos P)⟩ :=
          iProvN_perm_l List.perm_append_comm
            (iProvN_weakL_list hTop (fun x _ ↦ hAll x.1) d₁)
        exact ih (n₁ + n₂₀) (by omega) n₁ n₂₀ rfl d₁w (hps _ hm)
      cases d₁ with
      | mono h₁ => exact ih _ (by omega) _ _ rfl h₁ d₂
      | @step n₁₀ _ r₁ hp₁ =>
          cases r₁ with
          | rdl _ hr _ => exact absurd (hAll _) hr
          | udl mem hu f₁ =>
              rcases iFocusL_replacePosRToNegL_allUnr hMin hTop hAll P (.imp P M) r f₁
                with ⟨f₁', hf₁'⟩
              exact iProv_step (.udl (.there (sig.lin, INPlus.neg (.imp P M)) mem) hu f₁')
                (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
          | dr f₁ =>
              cases d₂ with
              | mono h₂ => exact ih _ (by omega) _ _ rfl (.step (.dr f₁) hp₁) h₂
              | @step n₂₀ _ r₂ hp₂ =>
                  cases r₂ with
                  | rdl _ hr _ => exact absurd (hAll _) hr
                  | dr f₂ =>
                      rcases iFocusR_replaceNegL_allUnr hAll M (.imp P M) f₂ with ⟨f₂', hf₂'⟩
                      exact iProv_step (.dr f₂')
                        (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                  | udl mem₂ hu₂ f₂ =>
                      cases mem₂ with
                      | there _ mem₂' =>
                          rcases iFocusL_replaceNegL_allUnr hAll M (.imp P M) f₂ with ⟨f₂', hf₂'⟩
                          exact iProv_step
                            (.udl (.there (sig.lin, INPlus.neg (.imp P M)) mem₂') hu₂ f₂')
                            (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                      | here _ =>
                          rcases iFocusL_replaceNegL_allUnr hAll M (.imp P M) f₂ with ⟨f₂', hf₂'⟩
                          refine iProv_step (.udl (.here Γ) hu₂
                            (.impL (CtxSplit.ofAllUnr (fun x _ ↦ hAll x.1))
                              (iFocusR_weakL hTop (.neg (.imp P M)) hu₂ f₁) f₂'))
                            (fun S' hS' ↦ ?_)
                          rcases List.mem_append.mp hS' with hS' | hS'
                          · rw [iFocusR_weakL_premises] at hS'
                            rcases List.mem_map.mp hS' with ⟨S₀, hS₀, rfl⟩
                            exact iProv_weakL hTop (.neg (.imp P M)) hu₂
                              (iProv_of_iProvN (hp₁ S₀ hS₀))
                          · exact solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS')

private theorem iProv_impL_lin (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    (hlin : sig.lin ∉ sig.unr) (P : IPos sig.Z PA NA) (M : INeg sig.Z PA NA) :
    ∀ k n₁ n₂, n₁ + n₂ = k →
      ∀ {Γ Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)} {r : sig.Z × IPMinus sig.Z PA NA},
        CtxSplit sig.unr Γ Γ₁ Γ₂ →
        IProvN sig n₁ ⟨Γ₁, (sig.lin, .pos P)⟩ →
        IProvN sig n₂ ⟨(sig.lin, .neg M) :: Γ₂, r⟩ →
        IProv sig ⟨(sig.lin, .neg (.imp P M)) :: Γ, r⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro n₁ n₂ hk Γ Γ₁ Γ₂ r spL d₁ d₂
      have solve₁ : ∀ {n₁₀ : ℕ} (hlt : n₁₀ < n₁) {ps : List (INeutral sig PA NA)},
          (∀ S ∈ ps, IProvN sig n₁₀ S) →
          ∀ {S'}, ISubstPosRToNegLPrem sig P (.imp P M) Γ₂ r ps S' → IProv sig S' := by
        intro n₁₀ hlt ps hps S' hS'
        rcases hS' with hm | ⟨Γ₁', Γw, Γ₀, hUw, hEqL, ⟨spL'⟩, hEqR, hm⟩
        · exact iProv_of_iProvN (hps S' hm)
        · rcases S' with ⟨L, R⟩; dsimp only at hEqL hEqR; subst hEqL; subst hEqR
          have d₂w : IProvN sig n₂ ⟨(sig.lin, .neg M) :: (Γ₂ ++ Γw), R⟩ :=
            iProvN_perm_l (List.Perm.cons _ List.perm_append_comm)
              (iProvN_perm_l List.perm_middle (iProvN_weakL_list hTop hUw d₂))
          exact ih (n₁₀ + n₂) (by omega) n₁₀ n₂ rfl spL' (hps _ hm) d₂w
      have solve₂ : ∀ {n₂₀ : ℕ} (hlt : n₂₀ < n₂) {ps : List (INeutral sig PA NA)},
          (∀ S ∈ ps, IProvN sig n₂₀ S) →
          ∀ {S'}, ISubstLinLPrem sig M (.imp P M) Γ₁ ps S' → IProv sig S' := by
        intro n₂₀ hlt ps hps S' hS'
        rcases hS' with hm | ⟨Γ₂', Γw, Γ₀, hUw, hEqL, ⟨spL'⟩, hm⟩
        · exact iProv_of_iProvN (hps S' hm)
        · rcases S' with ⟨L, R⟩; dsimp only at hEqL; subst hEqL
          have d₁w : IProvN sig n₁ ⟨Γ₁ ++ Γw, (sig.lin, .pos P)⟩ :=
            iProvN_perm_l List.perm_append_comm (iProvN_weakL_list hTop hUw d₁)
          exact ih (n₁ + n₂₀) (by omega) n₁ n₂₀ rfl spL'.comm d₁w (hps _ hm)
      cases d₁ with
      | mono h₁ => exact ih _ (by omega) _ _ rfl spL h₁ d₂
      | @step n₁₀ _ r₁ hp₁ =>
          cases r₁ with
          | rdl sel hr f₁ =>
              rcases ctxSplit_select_left spL sel hr with ⟨Γ', ⟨sel'⟩, ⟨spL'⟩⟩
              rcases iFocusL_substPosRToNegL_lin hMin hlin P (.imp P M) r spL' f₁ with ⟨f₁', hf₁'⟩
              exact iProv_step (.rdl (.there (sig.lin, INPlus.neg (.imp P M)) sel') hr f₁')
                (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
          | udl mem hu f₁ =>
              rcases iFocusL_substPosRToNegL_lin hMin hlin P (.imp P M) r spL f₁ with ⟨f₁', hf₁'⟩
              exact iProv_step
                (.udl (.there (sig.lin, INPlus.neg (.imp P M)) (spL.memLeft mem)) hu f₁')
                (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
          | dr f₁ =>
              cases d₂ with
              | mono h₂ => exact ih _ (by omega) _ _ rfl spL (.step (.dr f₁) hp₁) h₂
              | @step n₂₀ _ r₂ hp₂ =>
                  cases r₂ with
                  | dr f₂ =>
                      rcases iFocusR_substLinL hMin hlin M (.imp P M) spL.comm f₂ with ⟨f₂', hf₂'⟩
                      exact iProv_step (.dr f₂')
                        (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                  | udl mem₂ hu₂ f₂ =>
                      cases mem₂ with
                      | here _ => exact absurd hu₂ hlin
                      | there _ mem₂' =>
                          rcases iFocusL_substLinL hMin hlin M (.imp P M) spL.comm f₂
                            with ⟨f₂', hf₂'⟩
                          exact iProv_step
                            (.udl (.there (sig.lin, INPlus.neg (.imp P M)) (spL.memRight mem₂'))
                              hu₂ f₂')
                            (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                  | rdl sel₂ hr₂ f₂ =>
                      cases sel₂ with
                      | there _ sel₂' =>
                          rcases ctxSplit_select_right spL sel₂' hr₂ with ⟨Γ', ⟨sel''⟩, ⟨spL'⟩⟩
                          rcases iFocusL_substLinL hMin hlin M (.imp P M) spL'.comm f₂
                            with ⟨f₂', hf₂'⟩
                          exact iProv_step
                            (.rdl (.there (sig.lin, INPlus.neg (.imp P M)) sel'') hr₂ f₂')
                            (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                      | here _ =>
                          refine iProv_step (.rdl (.here Γ) hlin (.impL spL f₁ f₂))
                            (fun S' hS' ↦ ?_)
                          rcases List.mem_append.mp hS' with hS' | hS'
                          · exact iProv_of_iProvN (hp₁ S' hS')
                          · exact iProv_of_iProvN (hp₂ S' hS')

/-- Focused admissibility of `impL` on `IProv`. -/
public theorem iProv_impL (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    {Γ Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)}
    {P : IPos sig.Z PA NA} {M : INeg sig.Z PA NA} {r : sig.Z × IPMinus sig.Z PA NA}
    (spL : CtxSplit sig.unr Γ Γ₁ Γ₂)
    (h₁ : IProv sig ⟨Γ₁, (sig.lin, .pos P)⟩)
    (h₂ : IProv sig ⟨(sig.lin, .neg M) :: Γ₂, r⟩) :
    IProv sig ⟨(sig.lin, .neg (.imp P M)) :: Γ, r⟩ := by
  rcases (iProvN_iff_iProv _).mpr h₁ with ⟨n₁, d₁⟩
  rcases (iProvN_iff_iProv _).mpr h₂ with ⟨n₂, d₂⟩
  by_cases hlin : sig.lin ∈ sig.unr
  · have hAll : ∀ w : sig.Z, w ∈ sig.unr := fun w ↦ sig.unr_upward (hMin w) hlin
    have hEq₁ := ctxSplit_eq_left_of_allUnrRight spL (fun x _ ↦ hAll x.1)
    have hEq₂ := ctxSplit_eq_right_of_allUnrLeft spL (fun x _ ↦ hAll x.1)
    subst hEq₁; subst hEq₂
    exact iProv_impL_allUnr hMin hTop hAll P M (n₁ + n₂) n₁ n₂ rfl d₁ d₂
  · exact iProv_impL_lin hMin hTop hlin P M (n₁ + n₂) n₁ n₂ rfl spL d₁ d₂

/-- Context-concatenation form of `impL` admissibility on `IProv`. -/
public theorem iProv_impL_append (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    {Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)}
    {P : IPos sig.Z PA NA} {M : INeg sig.Z PA NA} {r : sig.Z × IPMinus sig.Z PA NA}
    (h₁ : IProv sig ⟨Γ₁, (sig.lin, .pos P)⟩)
    (h₂ : IProv sig ⟨(sig.lin, .neg M) :: Γ₂, r⟩) :
    IProv sig ⟨(sig.lin, .neg (.imp P M)) :: (Γ₁ ++ Γ₂), r⟩ := by
  let spL₁ := CtxSplit.allLeft (U := sig.unr) Γ₁
  let spL₂ := CtxSplit.allRight (U := sig.unr) Γ₂
  have h₁' : IProv sig ⟨Γ₁ ++ spL₂.1, (sig.lin, .pos P)⟩ :=
    iProv_perm_l List.perm_append_comm (iProv_weakL_list hTop (CtxSplit.allRight_allUnr Γ₂) h₁)
  have h₂' : IProv sig ⟨(sig.lin, .neg M) :: (spL₁.1 ++ Γ₂), r⟩ :=
    iProv_perm_l List.perm_middle (iProv_weakL_list hTop (CtxSplit.allLeft_allUnr Γ₁) h₂)
  exact iProv_impL hMin hTop (spL₁.2.append spL₂.2) h₁' h₂'

end IImpL

end Papers.arxiv_1006_3134

end
