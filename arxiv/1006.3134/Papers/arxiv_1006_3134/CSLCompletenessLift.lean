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

public import Papers.arxiv_1006_3134.CSLCompletenessBase

/-!
# Zone Monotonicity and Focused Identity for Classical Subexponential Logic

This module establishes height-preserving zone monotonicity (`cProvN_liftL`, `cProvN_liftR`)
and focused `η`-identity (`cFocusR_id`, `cFocusL_id`) for classical subexponential logic under
`SubexpSig.IsUnrTop`.

## Main results

- `cProvN_liftL`, `cProvN_liftR`, `cProv_liftL`, `cProv_liftR`: zone monotonicity (`z₁ ≤ z₂`).
- `cFocusR_id`, `cFocusL_id`: focused `η`-identity for all positive and negative CSL formulas.
-/

public section

namespace Papers.arxiv_1006_3134

universe u v w

/-! ### Height-preserving zone monotonicity (`z₁ ≤ z₂`) -/

section ZoneLifting

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

private def LiftLPrem (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (z₁ z₂ : sig.Z) (A : CNPlus sig.Z PA NA)
    (prems : List (CNeutral sig PA NA)) (S' : CNeutral sig PA NA) : Prop :=
  S' ∈ prems ∨
  (∃ Γ₀, S'.left = (z₂, A) :: Γ₀ ∧ ⟨(z₁, A) :: Γ₀, S'.right⟩ ∈ prems) ∨
  (z₂ ∈ sig.unr ∧ ∃ Γ₀, S'.left = (z₂, A) :: Γ₀ ∧ ⟨Γ₀, S'.right⟩ ∈ prems)

private theorem liftLPrem_mono {z₁ z₂ : sig.Z} {A : CNPlus sig.Z PA NA}
    {ps₁ ps₂ : List (CNeutral sig PA NA)} (hsub : ∀ S ∈ ps₁, S ∈ ps₂) {S' : CNeutral sig PA NA}
    (h : LiftLPrem sig z₁ z₂ A ps₁ S') : LiftLPrem sig z₁ z₂ A ps₂ S' := by
  rcases h with h | ⟨Γ₀, hEq, hM⟩ | ⟨hu, Γ₀, hEq, hM⟩
  · exact Or.inl (hsub _ h)
  · exact Or.inr (Or.inl ⟨Γ₀, hEq, hsub _ hM⟩)
  · exact Or.inr (Or.inr ⟨hu, Γ₀, hEq, hsub _ hM⟩)

mutual
  private theorem cFocusR_liftL (hTop : sig.IsUnrTop) {z₁ z₂ : sig.Z}
      (hle : sig.preorder.le z₁ z₂) (A : CNPlus sig.Z PA NA) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {P : CPos sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (d : CFocusR sig ((z₁, A) :: Γ) P Δ),
        ∃ d' : CFocusR sig ((z₂, A) :: Γ) P Δ,
          ∀ S' ∈ d'.premises, LiftLPrem sig z₁ z₂ A d.premises S'
    | _, _, _, .pr sel hΓ hΔ => by
        cases sel with
        | here _ => exact ⟨.pr (.here _) hΓ hΔ, fun _ h ↦ nomatch h⟩
        | there _ sel' =>
            have hz₂ : z₂ ∈ sig.unr := sig.unr_upward hle (hΓ _ List.mem_cons_self)
            exact ⟨.pr (.there (z₂, A) sel')
              (AllUnr.cons hz₂ (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx))) hΔ,
              fun _ h ↦ nomatch h⟩
    | _, _, _, .tensR spL spR d₁ d₂ => by
        cases spL with
        | unr _ hu spL' =>
            have hz₂ : z₂ ∈ sig.unr := sig.unr_upward hle hu
            rcases cFocusR_liftL hTop hle A d₁ with ⟨d₁', h₁⟩
            rcases cFocusR_liftL hTop hle A d₂ with ⟨d₂', h₂⟩
            refine ⟨.tensR (.unr A hz₂ spL') spR d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact liftLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact liftLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
        | left _ _ spL' =>
            rcases cFocusR_liftL hTop hle A d₁ with ⟨d₁', h₁⟩
            by_cases hz₂ : z₂ ∈ sig.unr
            · refine ⟨.tensR (.unr A hz₂ spL') spR d₁' (cFocusR_weakL hTop A hz₂ d₂),
                fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · exact liftLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
              · rw [cFocusR_weakL_premises] at hS'
                rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
                exact Or.inr (Or.inr ⟨hz₂, S.left, rfl, List.mem_append_right _ hS⟩)
            · refine ⟨.tensR (.left A hz₂ spL') spR d₁' d₂, fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · exact liftLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
              · exact Or.inl (List.mem_append_right _ hS')
        | right _ _ spL' =>
            rcases cFocusR_liftL hTop hle A d₂ with ⟨d₂', h₂⟩
            by_cases hz₂ : z₂ ∈ sig.unr
            · refine ⟨.tensR (.unr A hz₂ spL') spR (cFocusR_weakL hTop A hz₂ d₁) d₂',
                fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · rw [cFocusR_weakL_premises] at hS'
                rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
                exact Or.inr (Or.inr ⟨hz₂, S.left, rfl, List.mem_append_left _ hS⟩)
              · exact liftLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
            · refine ⟨.tensR (.right A hz₂ spL') spR d₁ d₂', fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · exact Or.inl (List.mem_append_left _ hS')
              · exact liftLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | _, _, _, .oneR hΓ hΔ =>
        have hz₂ : z₂ ∈ sig.unr := sig.unr_upward hle (hΓ _ List.mem_cons_self)
        ⟨.oneR (AllUnr.cons hz₂ (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx))) hΔ,
          fun _ h ↦ nomatch h⟩
    | _, _, _, .plusR₁ d =>
        let ⟨d', h⟩ := cFocusR_liftL hTop hle A d
        ⟨.plusR₁ d', h⟩
    | _, _, _, .plusR₂ d =>
        let ⟨d', h⟩ := cFocusR_liftL hTop hle A d
        ⟨.plusR₂ d', h⟩
    | Γ, .bang _ B, Δ, .bangR hΓ hΔ =>
        have hΓ' : ∀ x ∈ (z₂, A) :: Γ, sig.preorder.le _ x.1 := fun x hx ↦
          (List.mem_cons.mp hx).elim
            (fun h ↦ h ▸ sig.preorder.le_trans _ _ _ (hΓ _ List.mem_cons_self) hle)
            (fun h ↦ hΓ x (List.mem_cons_of_mem _ h))
        ⟨.bangR hΓ' hΔ, fun S' hS' ↦ by
          change S' ∈ cActivePremises sig ((z₂, A) :: Γ) [] [B] Δ at hS'
          rw [cActivePremises_singleR] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          refine Or.inr (Or.inl ⟨Γ ++ p.1, rfl, ?_⟩)
          change ⟨((z₁, A) :: Γ) ++ p.1, Δ ++ p.2⟩ ∈ cActivePremises sig ((z₁, A) :: Γ) [] [B] Δ
          rw [cActivePremises_singleR]
          exact List.mem_map_of_mem hp⟩

  private theorem cFocusL_liftL (hTop : sig.IsUnrTop) {z₁ z₂ : sig.Z}
      (hle : sig.preorder.le z₁ z₂) (A : CNPlus sig.Z PA NA) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {N : CNeg sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (d : CFocusL sig ((z₁, A) :: Γ) N Δ),
        ∃ d' : CFocusL sig ((z₂, A) :: Γ) N Δ,
          ∀ S' ∈ d'.premises, LiftLPrem sig z₁ z₂ A d.premises S'
    | _, _, _, .nl sel hΓ hΔ =>
        have hz₂ : z₂ ∈ sig.unr := sig.unr_upward hle (hΓ _ List.mem_cons_self)
        ⟨.nl sel (AllUnr.cons hz₂ (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx))) hΔ,
          fun _ h ↦ nomatch h⟩
    | _, _, _, .withL₁ d =>
        let ⟨d', h⟩ := cFocusL_liftL hTop hle A d
        ⟨.withL₁ d', h⟩
    | _, _, _, .withL₂ d =>
        let ⟨d', h⟩ := cFocusL_liftL hTop hle A d
        ⟨.withL₂ d', h⟩
    | _, _, _, .parL spL spR d₁ d₂ => by
        cases spL with
        | unr _ hu spL' =>
            have hz₂ : z₂ ∈ sig.unr := sig.unr_upward hle hu
            rcases cFocusL_liftL hTop hle A d₁ with ⟨d₁', h₁⟩
            rcases cFocusL_liftL hTop hle A d₂ with ⟨d₂', h₂⟩
            refine ⟨.parL (.unr A hz₂ spL') spR d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact liftLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact liftLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
        | left _ _ spL' =>
            rcases cFocusL_liftL hTop hle A d₁ with ⟨d₁', h₁⟩
            by_cases hz₂ : z₂ ∈ sig.unr
            · refine ⟨.parL (.unr A hz₂ spL') spR d₁' (cFocusL_weakL hTop A hz₂ d₂),
                fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · exact liftLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
              · rw [cFocusL_weakL_premises] at hS'
                rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
                exact Or.inr (Or.inr ⟨hz₂, S.left, rfl, List.mem_append_right _ hS⟩)
            · refine ⟨.parL (.left A hz₂ spL') spR d₁' d₂, fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · exact liftLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
              · exact Or.inl (List.mem_append_right _ hS')
        | right _ _ spL' =>
            rcases cFocusL_liftL hTop hle A d₂ with ⟨d₂', h₂⟩
            by_cases hz₂ : z₂ ∈ sig.unr
            · refine ⟨.parL (.unr A hz₂ spL') spR (cFocusL_weakL hTop A hz₂ d₁) d₂',
                fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · rw [cFocusL_weakL_premises] at hS'
                rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
                exact Or.inr (Or.inr ⟨hz₂, S.left, rfl, List.mem_append_left _ hS⟩)
              · exact liftLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
            · refine ⟨.parL (.right A hz₂ spL') spR d₁ d₂', fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · exact Or.inl (List.mem_append_left _ hS')
              · exact liftLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | _, _, _, .botL hΓ hΔ =>
        have hz₂ : z₂ ∈ sig.unr := sig.unr_upward hle (hΓ _ List.mem_cons_self)
        ⟨.botL (AllUnr.cons hz₂ (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx))) hΔ,
          fun _ h ↦ nomatch h⟩
    | _, _, _, .impL spL spR d₁ d₂ => by
        cases spL with
        | unr _ hu spL' =>
            have hz₂ : z₂ ∈ sig.unr := sig.unr_upward hle hu
            rcases cFocusR_liftL hTop hle A d₁ with ⟨d₁', h₁⟩
            rcases cFocusL_liftL hTop hle A d₂ with ⟨d₂', h₂⟩
            refine ⟨.impL (.unr A hz₂ spL') spR d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact liftLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact liftLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
        | left _ _ spL' =>
            rcases cFocusR_liftL hTop hle A d₁ with ⟨d₁', h₁⟩
            by_cases hz₂ : z₂ ∈ sig.unr
            · refine ⟨.impL (.unr A hz₂ spL') spR d₁' (cFocusL_weakL hTop A hz₂ d₂),
                fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · exact liftLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
              · rw [cFocusL_weakL_premises] at hS'
                rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
                exact Or.inr (Or.inr ⟨hz₂, S.left, rfl, List.mem_append_right _ hS⟩)
            · refine ⟨.impL (.left A hz₂ spL') spR d₁' d₂, fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · exact liftLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
              · exact Or.inl (List.mem_append_right _ hS')
        | right _ _ spL' =>
            rcases cFocusL_liftL hTop hle A d₂ with ⟨d₂', h₂⟩
            by_cases hz₂ : z₂ ∈ sig.unr
            · refine ⟨.impL (.unr A hz₂ spL') spR (cFocusR_weakL hTop A hz₂ d₁) d₂',
                fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · rw [cFocusR_weakL_premises] at hS'
                rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
                exact Or.inr (Or.inr ⟨hz₂, S.left, rfl, List.mem_append_left _ hS⟩)
              · exact liftLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
            · refine ⟨.impL (.right A hz₂ spL') spR d₁ d₂', fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · exact Or.inl (List.mem_append_left _ hS')
              · exact liftLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | Γ, .qmark _ B, Δ, .qmarkL hΓ hΔ =>
        have hΓ' : ∀ x ∈ (z₂, A) :: Γ, sig.preorder.le _ x.1 := fun x hx ↦
          (List.mem_cons.mp hx).elim
            (fun h ↦ h ▸ sig.preorder.le_trans _ _ _ (hΓ _ List.mem_cons_self) hle)
            (fun h ↦ hΓ x (List.mem_cons_of_mem _ h))
        ⟨.qmarkL hΓ' hΔ, fun S' hS' ↦ by
          change S' ∈ cActivePremises sig ((z₂, A) :: Γ) [B] [] Δ at hS'
          rw [cActivePremises_singleL] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          refine Or.inr (Or.inl ⟨Γ ++ p.1, rfl, ?_⟩)
          change ⟨((z₁, A) :: Γ) ++ p.1, Δ ++ p.2⟩ ∈ cActivePremises sig ((z₁, A) :: Γ) [B] [] Δ
          rw [cActivePremises_singleL]
          exact List.mem_map_of_mem hp⟩
end

private def LiftRPrem (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (z₁ z₂ : sig.Z) (B : CPMinus sig.Z PA NA)
    (prems : List (CNeutral sig PA NA)) (S' : CNeutral sig PA NA) : Prop :=
  S' ∈ prems ∨
  (∃ Δ₀, S'.right = (z₂, B) :: Δ₀ ∧ ⟨S'.left, (z₁, B) :: Δ₀⟩ ∈ prems) ∨
  (z₂ ∈ sig.unr ∧ ∃ Δ₀, S'.right = (z₂, B) :: Δ₀ ∧ ⟨S'.left, Δ₀⟩ ∈ prems)

private theorem liftRPrem_mono {z₁ z₂ : sig.Z} {B : CPMinus sig.Z PA NA}
    {ps₁ ps₂ : List (CNeutral sig PA NA)} (hsub : ∀ S ∈ ps₁, S ∈ ps₂) {S' : CNeutral sig PA NA}
    (h : LiftRPrem sig z₁ z₂ B ps₁ S') : LiftRPrem sig z₁ z₂ B ps₂ S' := by
  rcases h with h | ⟨Δ₀, hEq, hM⟩ | ⟨hu, Δ₀, hEq, hM⟩
  · exact Or.inl (hsub _ h)
  · exact Or.inr (Or.inl ⟨Δ₀, hEq, hsub _ hM⟩)
  · exact Or.inr (Or.inr ⟨hu, Δ₀, hEq, hsub _ hM⟩)

mutual
  private theorem cFocusR_liftR (hTop : sig.IsUnrTop) {z₁ z₂ : sig.Z}
      (hle : sig.preorder.le z₁ z₂) (B : CPMinus sig.Z PA NA) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {P : CPos sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (d : CFocusR sig Γ P ((z₁, B) :: Δ)),
        ∃ d' : CFocusR sig Γ P ((z₂, B) :: Δ),
          ∀ S' ∈ d'.premises, LiftRPrem sig z₁ z₂ B d.premises S'
    | _, _, _, .pr sel hΓ hΔ =>
        have hz₂ : z₂ ∈ sig.unr := sig.unr_upward hle (hΔ _ List.mem_cons_self)
        ⟨.pr sel hΓ (AllUnr.cons hz₂ (fun x hx ↦ hΔ x (List.mem_cons_of_mem _ hx))),
          fun _ h ↦ nomatch h⟩
    | _, _, _, .tensR spL spR d₁ d₂ => by
        cases spR with
        | unr _ hu spR' =>
            have hz₂ : z₂ ∈ sig.unr := sig.unr_upward hle hu
            rcases cFocusR_liftR hTop hle B d₁ with ⟨d₁', h₁⟩
            rcases cFocusR_liftR hTop hle B d₂ with ⟨d₂', h₂⟩
            refine ⟨.tensR spL (.unr B hz₂ spR') d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact liftRPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact liftRPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
        | left _ _ spR' =>
            rcases cFocusR_liftR hTop hle B d₁ with ⟨d₁', h₁⟩
            by_cases hz₂ : z₂ ∈ sig.unr
            · refine ⟨.tensR spL (.unr B hz₂ spR') d₁' (cFocusR_weakR hTop B hz₂ d₂),
                fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · exact liftRPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
              · rw [cFocusR_weakR_premises] at hS'
                rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
                exact Or.inr (Or.inr ⟨hz₂, S.right, rfl, List.mem_append_right _ hS⟩)
            · refine ⟨.tensR spL (.left B hz₂ spR') d₁' d₂, fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · exact liftRPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
              · exact Or.inl (List.mem_append_right _ hS')
        | right _ _ spR' =>
            rcases cFocusR_liftR hTop hle B d₂ with ⟨d₂', h₂⟩
            by_cases hz₂ : z₂ ∈ sig.unr
            · refine ⟨.tensR spL (.unr B hz₂ spR') (cFocusR_weakR hTop B hz₂ d₁) d₂',
                fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · rw [cFocusR_weakR_premises] at hS'
                rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
                exact Or.inr (Or.inr ⟨hz₂, S.right, rfl, List.mem_append_left _ hS⟩)
              · exact liftRPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
            · refine ⟨.tensR spL (.right B hz₂ spR') d₁ d₂', fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · exact Or.inl (List.mem_append_left _ hS')
              · exact liftRPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | _, _, _, .oneR hΓ hΔ =>
        have hz₂ : z₂ ∈ sig.unr := sig.unr_upward hle (hΔ _ List.mem_cons_self)
        ⟨.oneR hΓ (AllUnr.cons hz₂ (fun x hx ↦ hΔ x (List.mem_cons_of_mem _ hx))),
          fun _ h ↦ nomatch h⟩
    | _, _, _, .plusR₁ d =>
        let ⟨d', h⟩ := cFocusR_liftR hTop hle B d
        ⟨.plusR₁ d', h⟩
    | _, _, _, .plusR₂ d =>
        let ⟨d', h⟩ := cFocusR_liftR hTop hle B d
        ⟨.plusR₂ d', h⟩
    | Γ, .bang _ A, Δ, .bangR hΓ hΔ =>
        have hΔ' : ∀ y ∈ (z₂, B) :: Δ, sig.preorder.le _ y.1 := fun y hy ↦
          (List.mem_cons.mp hy).elim
            (fun h ↦ h ▸ sig.preorder.le_trans _ _ _ (hΔ _ List.mem_cons_self) hle)
            (fun h ↦ hΔ y (List.mem_cons_of_mem _ h))
        ⟨.bangR hΓ hΔ', fun S' hS' ↦ by
          change S' ∈ cActivePremises sig Γ [] [A] ((z₂, B) :: Δ) at hS'
          rw [cActivePremises_singleR] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          refine Or.inr (Or.inl ⟨Δ ++ p.2, rfl, ?_⟩)
          change ⟨Γ ++ p.1, ((z₁, B) :: Δ) ++ p.2⟩ ∈ cActivePremises sig Γ [] [A] ((z₁, B) :: Δ)
          rw [cActivePremises_singleR]
          exact List.mem_map_of_mem hp⟩

  private theorem cFocusL_liftR (hTop : sig.IsUnrTop) {z₁ z₂ : sig.Z}
      (hle : sig.preorder.le z₁ z₂) (B : CPMinus sig.Z PA NA) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {N : CNeg sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (d : CFocusL sig Γ N ((z₁, B) :: Δ)),
        ∃ d' : CFocusL sig Γ N ((z₂, B) :: Δ),
          ∀ S' ∈ d'.premises, LiftRPrem sig z₁ z₂ B d.premises S'
    | _, _, _, .nl sel hΓ hΔ => by
        cases sel with
        | here _ => exact ⟨.nl (.here _) hΓ hΔ, fun _ h ↦ nomatch h⟩
        | there _ sel' =>
            have hz₂ : z₂ ∈ sig.unr := sig.unr_upward hle (hΔ _ List.mem_cons_self)
            exact ⟨.nl (.there (z₂, B) sel') hΓ
              (AllUnr.cons hz₂ (fun x hx ↦ hΔ x (List.mem_cons_of_mem _ hx))),
              fun _ h ↦ nomatch h⟩
    | _, _, _, .withL₁ d =>
        let ⟨d', h⟩ := cFocusL_liftR hTop hle B d
        ⟨.withL₁ d', h⟩
    | _, _, _, .withL₂ d =>
        let ⟨d', h⟩ := cFocusL_liftR hTop hle B d
        ⟨.withL₂ d', h⟩
    | _, _, _, .parL spL spR d₁ d₂ => by
        cases spR with
        | unr _ hu spR' =>
            have hz₂ : z₂ ∈ sig.unr := sig.unr_upward hle hu
            rcases cFocusL_liftR hTop hle B d₁ with ⟨d₁', h₁⟩
            rcases cFocusL_liftR hTop hle B d₂ with ⟨d₂', h₂⟩
            refine ⟨.parL spL (.unr B hz₂ spR') d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact liftRPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact liftRPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
        | left _ _ spR' =>
            rcases cFocusL_liftR hTop hle B d₁ with ⟨d₁', h₁⟩
            by_cases hz₂ : z₂ ∈ sig.unr
            · refine ⟨.parL spL (.unr B hz₂ spR') d₁' (cFocusL_weakR hTop B hz₂ d₂),
                fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · exact liftRPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
              · rw [cFocusL_weakR_premises] at hS'
                rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
                exact Or.inr (Or.inr ⟨hz₂, S.right, rfl, List.mem_append_right _ hS⟩)
            · refine ⟨.parL spL (.left B hz₂ spR') d₁' d₂, fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · exact liftRPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
              · exact Or.inl (List.mem_append_right _ hS')
        | right _ _ spR' =>
            rcases cFocusL_liftR hTop hle B d₂ with ⟨d₂', h₂⟩
            by_cases hz₂ : z₂ ∈ sig.unr
            · refine ⟨.parL spL (.unr B hz₂ spR') (cFocusL_weakR hTop B hz₂ d₁) d₂',
                fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · rw [cFocusL_weakR_premises] at hS'
                rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
                exact Or.inr (Or.inr ⟨hz₂, S.right, rfl, List.mem_append_left _ hS⟩)
              · exact liftRPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
            · refine ⟨.parL spL (.right B hz₂ spR') d₁ d₂', fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · exact Or.inl (List.mem_append_left _ hS')
              · exact liftRPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | _, _, _, .botL hΓ hΔ =>
        have hz₂ : z₂ ∈ sig.unr := sig.unr_upward hle (hΔ _ List.mem_cons_self)
        ⟨.botL hΓ (AllUnr.cons hz₂ (fun x hx ↦ hΔ x (List.mem_cons_of_mem _ hx))),
          fun _ h ↦ nomatch h⟩
    | _, _, _, .impL spL spR d₁ d₂ => by
        cases spR with
        | unr _ hu spR' =>
            have hz₂ : z₂ ∈ sig.unr := sig.unr_upward hle hu
            rcases cFocusR_liftR hTop hle B d₁ with ⟨d₁', h₁⟩
            rcases cFocusL_liftR hTop hle B d₂ with ⟨d₂', h₂⟩
            refine ⟨.impL spL (.unr B hz₂ spR') d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact liftRPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact liftRPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
        | left _ _ spR' =>
            rcases cFocusR_liftR hTop hle B d₁ with ⟨d₁', h₁⟩
            by_cases hz₂ : z₂ ∈ sig.unr
            · refine ⟨.impL spL (.unr B hz₂ spR') d₁' (cFocusL_weakR hTop B hz₂ d₂),
                fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · exact liftRPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
              · rw [cFocusL_weakR_premises] at hS'
                rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
                exact Or.inr (Or.inr ⟨hz₂, S.right, rfl, List.mem_append_right _ hS⟩)
            · refine ⟨.impL spL (.left B hz₂ spR') d₁' d₂, fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · exact liftRPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
              · exact Or.inl (List.mem_append_right _ hS')
        | right _ _ spR' =>
            rcases cFocusL_liftR hTop hle B d₂ with ⟨d₂', h₂⟩
            by_cases hz₂ : z₂ ∈ sig.unr
            · refine ⟨.impL spL (.unr B hz₂ spR') (cFocusR_weakR hTop B hz₂ d₁) d₂',
                fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · rw [cFocusR_weakR_premises] at hS'
                rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
                exact Or.inr (Or.inr ⟨hz₂, S.right, rfl, List.mem_append_left _ hS⟩)
              · exact liftRPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
            · refine ⟨.impL spL (.right B hz₂ spR') d₁ d₂', fun S' hS' ↦ ?_⟩
              rcases List.mem_append.mp hS' with hS' | hS'
              · exact Or.inl (List.mem_append_left _ hS')
              · exact liftRPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | Γ, .qmark _ A, Δ, .qmarkL hΓ hΔ =>
        have hΔ' : ∀ y ∈ (z₂, B) :: Δ, sig.preorder.le _ y.1 := fun y hy ↦
          (List.mem_cons.mp hy).elim
            (fun h ↦ h ▸ sig.preorder.le_trans _ _ _ (hΔ _ List.mem_cons_self) hle)
            (fun h ↦ hΔ y (List.mem_cons_of_mem _ h))
        ⟨.qmarkL hΓ hΔ', fun S' hS' ↦ by
          change S' ∈ cActivePremises sig Γ [A] [] ((z₂, B) :: Δ) at hS'
          rw [cActivePremises_singleL] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          refine Or.inr (Or.inl ⟨Δ ++ p.2, rfl, ?_⟩)
          change ⟨Γ ++ p.1, ((z₁, B) :: Δ) ++ p.2⟩ ∈ cActivePremises sig Γ [A] [] ((z₁, B) :: Δ)
          rw [cActivePremises_singleL]
          exact List.mem_map_of_mem hp⟩
end

/-- Height-preserving left zone monotonicity (`z₁ ≤ z₂`) on `CProvN`. -/
public theorem cProvN_liftL (hTop : sig.IsUnrTop) {z₁ z₂ : sig.Z}
    (hle : sig.preorder.le z₁ z₂) (A : CNPlus sig.Z PA NA) :
    ∀ {n : ℕ} {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)},
      CProvN sig n ⟨(z₁, A) :: Γ, Δ⟩ → CProvN sig n ⟨(z₂, A) :: Γ, Δ⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro Γ Δ hd
      cases hd with
      | mono h => exact .mono (ih _ (Nat.lt_succ_self _) h)
      | @step n₀ _ r hp =>
          have solve : ∀ {ps : List (CNeutral sig PA NA)},
              (∀ S ∈ ps, CProvN sig n₀ S) →
              ∀ {S'}, LiftLPrem sig z₁ z₂ A ps S' → CProvN sig n₀ S' := by
            intro ps hps S' hL
            rcases hL with hM | ⟨Γ₀, hEq, hM⟩ | ⟨hz₂, Γ₀, hEq, hM⟩
            · exact hps S' hM
            · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
              exact ih n₀ (Nat.lt_succ_self _) (hps _ hM)
            · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
              exact cProvN_weakL hTop A hz₂ (hps _ hM)
          cases r with
          | rdr sel hr f =>
              rcases cFocusR_liftL hTop hle A f with ⟨f', hf'⟩
              exact .step (.rdr sel hr f') (fun S' hS' ↦ solve hp (hf' S' hS'))
          | udr mem hu f =>
              rcases cFocusR_liftL hTop hle A f with ⟨f', hf'⟩
              exact .step (.udr mem hu f') (fun S' hS' ↦ solve hp (hf' S' hS'))
          | rdl sel hr f =>
              cases sel with
              | here _ =>
                  by_cases hz₂ : z₂ ∈ sig.unr
                  · refine .step (.udl (.here Γ) hz₂ (cFocusL_weakL hTop (.neg _) hz₂ f))
                      (fun S' hS' ↦ ?_)
                    change S' ∈ (cFocusL_weakL hTop (.neg _) hz₂ f).premises at hS'
                    rw [cFocusL_weakL_premises] at hS'
                    rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
                    exact cProvN_weakL hTop (.neg _) hz₂ (hp S hS)
                  · exact .step (.rdl (.here Γ) hz₂ f) hp
              | there _ sel' =>
                  rcases cFocusL_liftL hTop hle A f with ⟨f', hf'⟩
                  exact .step (.rdl (.there (z₂, A) sel') hr f')
                    (fun S' hS' ↦ solve hp (hf' S' hS'))
          | udl mem hu f =>
              rcases cFocusL_liftL hTop hle A f with ⟨f', hf'⟩
              cases mem with
              | here _ =>
                  exact .step (.udl (.here Γ) (sig.unr_upward hle hu) f')
                    (fun S' hS' ↦ solve hp (hf' S' hS'))
              | there _ mem' =>
                  exact .step (.udl (.there (z₂, A) mem') hu f')
                    (fun S' hS' ↦ solve hp (hf' S' hS'))

/-- Height-preserving right zone monotonicity (`z₁ ≤ z₂`) on `CProvN`. -/
public theorem cProvN_liftR (hTop : sig.IsUnrTop) {z₁ z₂ : sig.Z}
    (hle : sig.preorder.le z₁ z₂) (B : CPMinus sig.Z PA NA) :
    ∀ {n : ℕ} {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)},
      CProvN sig n ⟨Γ, (z₁, B) :: Δ⟩ → CProvN sig n ⟨Γ, (z₂, B) :: Δ⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro Γ Δ hd
      cases hd with
      | mono h => exact .mono (ih _ (Nat.lt_succ_self _) h)
      | @step n₀ _ r hp =>
          have solve : ∀ {ps : List (CNeutral sig PA NA)},
              (∀ S ∈ ps, CProvN sig n₀ S) →
              ∀ {S'}, LiftRPrem sig z₁ z₂ B ps S' → CProvN sig n₀ S' := by
            intro ps hps S' hR
            rcases hR with hM | ⟨Δ₀, hEq, hM⟩ | ⟨hz₂, Δ₀, hEq, hM⟩
            · exact hps S' hM
            · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
              exact ih n₀ (Nat.lt_succ_self _) (hps _ hM)
            · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
              exact cProvN_weakR hTop B hz₂ (hps _ hM)
          cases r with
          | rdr sel hr f =>
              cases sel with
              | here _ =>
                  by_cases hz₂ : z₂ ∈ sig.unr
                  · refine .step (.udr (.here Δ) hz₂ (cFocusR_weakR hTop (.pos _) hz₂ f))
                      (fun S' hS' ↦ ?_)
                    change S' ∈ (cFocusR_weakR hTop (.pos _) hz₂ f).premises at hS'
                    rw [cFocusR_weakR_premises] at hS'
                    rcases List.mem_map.mp hS' with ⟨S, hS, rfl⟩
                    exact cProvN_weakR hTop (.pos _) hz₂ (hp S hS)
                  · exact .step (.rdr (.here Δ) hz₂ f) hp
              | there _ sel' =>
                  rcases cFocusR_liftR hTop hle B f with ⟨f', hf'⟩
                  exact .step (.rdr (.there (z₂, B) sel') hr f')
                    (fun S' hS' ↦ solve hp (hf' S' hS'))
          | udr mem hu f =>
              rcases cFocusR_liftR hTop hle B f with ⟨f', hf'⟩
              cases mem with
              | here _ =>
                  exact .step (.udr (.here Δ) (sig.unr_upward hle hu) f')
                    (fun S' hS' ↦ solve hp (hf' S' hS'))
              | there _ mem' =>
                  exact .step (.udr (.there (z₂, B) mem') hu f')
                    (fun S' hS' ↦ solve hp (hf' S' hS'))
          | rdl sel hr f =>
              rcases cFocusL_liftR hTop hle B f with ⟨f', hf'⟩
              exact .step (.rdl sel hr f') (fun S' hS' ↦ solve hp (hf' S' hS'))
          | udl mem hu f =>
              rcases cFocusL_liftR hTop hle B f with ⟨f', hf'⟩
              exact .step (.udl mem hu f') (fun S' hS' ↦ solve hp (hf' S' hS'))

/-- Left zone monotonicity on `CProv`. -/
public theorem cProv_liftL (hTop : sig.IsUnrTop) {z₁ z₂ : sig.Z}
    (hle : sig.preorder.le z₁ z₂) (A : CNPlus sig.Z PA NA) {Γ Δ}
    (h : CProv sig ⟨(z₁, A) :: Γ, Δ⟩) : CProv sig ⟨(z₂, A) :: Γ, Δ⟩ :=
  (cProvN_iff_cProv _).mp <|
    ((cProvN_iff_cProv _).mpr h).elim fun n hn ↦ ⟨n, cProvN_liftL hTop hle A hn⟩

/-- Right zone monotonicity on `CProv`. -/
public theorem cProv_liftR (hTop : sig.IsUnrTop) {z₁ z₂ : sig.Z}
    (hle : sig.preorder.le z₁ z₂) (B : CPMinus sig.Z PA NA) {Γ Δ}
    (h : CProv sig ⟨Γ, (z₁, B) :: Δ⟩) : CProv sig ⟨Γ, (z₂, B) :: Δ⟩ :=
  (cProvN_iff_cProv _).mp <|
    ((cProvN_iff_cProv _).mpr h).elim fun n hn ↦ ⟨n, cProvN_liftR hTop hle B hn⟩

end ZoneLifting

/-! ### Focused `η`-identity for arbitrary formulas -/

section FocusedIdentity

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

mutual
  private theorem cFocusR_id_step (hTop : sig.IsUnrTop) :
      ∀ (P : CPos sig.Z PA NA),
        ∀ p ∈ cDecompPos sig P,
          ∃ f : CFocusR sig p.1 P p.2, ∀ S ∈ f.premises, CProv sig S
    | .atom p, x, hx => by
        rcases List.mem_singleton.mp hx with rfl
        exact ⟨.pr (.here []) AllUnr.nil AllUnr.nil, fun _ h ↦ nomatch h⟩
    | .tens P Q, x, hx => by
        rcases mem_prodInc.mp hx with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
        rcases cFocusR_id_step hTop P p₁ hp₁ with ⟨f₁, hf₁⟩
        rcases cFocusR_id_step hTop Q p₂ hp₂ with ⟨f₂, hf₂⟩
        let spL₁ := CtxSplit.allLeft (U := sig.unr) p₁.1
        let spL₂ := CtxSplit.allRight (U := sig.unr) p₂.1
        let spR₁ := CtxSplit.allLeft (U := sig.unr) p₁.2
        let spR₂ := CtxSplit.allRight (U := sig.unr) p₂.2
        rcases cFocusR_weakL_list hTop (CtxSplit.allRight_allUnr p₂.1) f₁ hf₁ with ⟨f₁a, hf₁a⟩
        rcases cFocusR_weakR_list hTop (CtxSplit.allRight_allUnr p₂.2) f₁a hf₁a with ⟨f₁b, hf₁b⟩
        rcases cFocusR_weakL_list hTop (CtxSplit.allLeft_allUnr p₁.1) f₂ hf₂ with ⟨f₂a, hf₂a⟩
        rcases cFocusR_weakR_list hTop (CtxSplit.allLeft_allUnr p₁.2) f₂a hf₂a with ⟨f₂b, hf₂b⟩
        have hPermL₁ : (spL₂.1 ++ p₁.1).Perm (p₁.1 ++ spL₂.1) := List.perm_append_comm
        have hPermR₁ : (spR₂.1 ++ p₁.2).Perm (p₁.2 ++ spR₂.1) := List.perm_append_comm
        exact (exists_permT_of_perm hPermL₁).elim fun pL₁ ↦
          (exists_permT_of_perm hPermR₁).elim fun pR₁ ↦ by
            refine ⟨.tensR (spL₁.2.append spL₂.2) (spR₁.2.append spR₂.2)
              (f₁b.permFwd pL₁ pR₁) f₂b, fun S hS ↦ ?_⟩
            rcases List.mem_append.mp hS with hS | hS
            · have hRel := f₁b.permFwd_premRel pL₁ pR₁
              rcases forall₂T_mem_right hRel S hS with ⟨S₀, hS₀, ⟨π⟩⟩
              exact cProv_perm π.1.toPerm π.2.toPerm (hf₁b S₀ hS₀)
            · exact hf₂b S hS
    | .one, x, hx => by
        rcases List.mem_singleton.mp hx with rfl
        exact ⟨.oneR AllUnr.nil AllUnr.nil, fun _ h ↦ nomatch h⟩
    | .plus P Q, x, hx => by
        rcases List.mem_append.mp hx with hx | hx
        · rcases cFocusR_id_step hTop P x hx with ⟨f, hf⟩
          exact ⟨.plusR₁ f, hf⟩
        · rcases cFocusR_id_step hTop Q x hx with ⟨f, hf⟩
          exact ⟨.plusR₂ f, hf⟩
    | .zero, _, hx => nomatch hx
    | .bang z A, x, hx => by
        rcases List.mem_singleton.mp hx with rfl
        refine ⟨.bangR (fun y hy ↦ (List.mem_singleton.mp hy) ▸ sig.preorder.le_refl z)
          (fun _ h ↦ nomatch h), fun S hS ↦ ?_⟩
        change S ∈ cActivePremises sig [(z, A)] [] [A] [] at hS
        rw [cActivePremises_singleR] at hS
        rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
        cases A with
        | patom q =>
            rcases List.mem_singleton.mp hp with rfl
            by_cases hlin : sig.lin ∈ sig.unr
            · exact cProv_step (.udr (.here []) hlin
                (.pr (.here []) AllUnr.nil (AllUnr.cons hlin AllUnr.nil))) (fun _ h ↦ nomatch h)
            · exact cProv_step (.rdr (.here []) hlin (.pr (.here []) AllUnr.nil AllUnr.nil))
                (fun _ h ↦ nomatch h)
        | neg N =>
            rcases cFocusL_id_step hTop N p hp with ⟨f, hf⟩
            by_cases hz : z ∈ sig.unr
            · refine cProv_step (.udl (.here p.1) hz (cFocusL_weakL hTop (.neg N) hz f))
                (fun S' hS' ↦ ?_)
              change S' ∈ (cFocusL_weakL hTop (.neg N) hz f).premises at hS'
              rw [cFocusL_weakL_premises] at hS'
              rcases List.mem_map.mp hS' with ⟨S₀, hS₀, rfl⟩
              exact cProv_weakL hTop (.neg N) hz (hf S₀ hS₀)
            · exact cProv_step (.rdl (.here p.1) hz f) hf

  private theorem cFocusL_id_step (hTop : sig.IsUnrTop) :
      ∀ (N : CNeg sig.Z PA NA),
        ∀ p ∈ cDecompNeg sig N,
          ∃ f : CFocusL sig p.1 N p.2, ∀ S ∈ f.premises, CProv sig S
    | .atom n, x, hx => by
        rcases List.mem_singleton.mp hx with rfl
        exact ⟨.nl (.here []) AllUnr.nil AllUnr.nil, fun _ h ↦ nomatch h⟩
    | .with_ N M, x, hx => by
        rcases List.mem_append.mp hx with hx | hx
        · rcases cFocusL_id_step hTop N x hx with ⟨f, hf⟩
          exact ⟨.withL₁ f, hf⟩
        · rcases cFocusL_id_step hTop M x hx with ⟨f, hf⟩
          exact ⟨.withL₂ f, hf⟩
    | .top, _, hx => nomatch hx
    | .par N M, x, hx => by
        rcases mem_prodInc.mp hx with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
        rcases cFocusL_id_step hTop N p₁ hp₁ with ⟨f₁, hf₁⟩
        rcases cFocusL_id_step hTop M p₂ hp₂ with ⟨f₂, hf₂⟩
        let spL₁ := CtxSplit.allLeft (U := sig.unr) p₁.1
        let spL₂ := CtxSplit.allRight (U := sig.unr) p₂.1
        let spR₁ := CtxSplit.allLeft (U := sig.unr) p₁.2
        let spR₂ := CtxSplit.allRight (U := sig.unr) p₂.2
        rcases cFocusL_weakL_list hTop (CtxSplit.allRight_allUnr p₂.1) f₁ hf₁ with ⟨f₁a, hf₁a⟩
        rcases cFocusL_weakR_list hTop (CtxSplit.allRight_allUnr p₂.2) f₁a hf₁a with ⟨f₁b, hf₁b⟩
        rcases cFocusL_weakL_list hTop (CtxSplit.allLeft_allUnr p₁.1) f₂ hf₂ with ⟨f₂a, hf₂a⟩
        rcases cFocusL_weakR_list hTop (CtxSplit.allLeft_allUnr p₁.2) f₂a hf₂a with ⟨f₂b, hf₂b⟩
        have hPermL₁ : (spL₂.1 ++ p₁.1).Perm (p₁.1 ++ spL₂.1) := List.perm_append_comm
        have hPermR₁ : (spR₂.1 ++ p₁.2).Perm (p₁.2 ++ spR₂.1) := List.perm_append_comm
        exact (exists_permT_of_perm hPermL₁).elim fun pL₁ ↦
          (exists_permT_of_perm hPermR₁).elim fun pR₁ ↦ by
            refine ⟨.parL (spL₁.2.append spL₂.2) (spR₁.2.append spR₂.2)
              (f₁b.permFwd pL₁ pR₁) f₂b, fun S hS ↦ ?_⟩
            rcases List.mem_append.mp hS with hS | hS
            · have hRel := f₁b.permFwd_premRel pL₁ pR₁
              rcases forall₂T_mem_right hRel S hS with ⟨S₀, hS₀, ⟨π⟩⟩
              exact cProv_perm π.1.toPerm π.2.toPerm (hf₁b S₀ hS₀)
            · exact hf₂b S hS
    | .bot, x, hx => by
        rcases List.mem_singleton.mp hx with rfl
        exact ⟨.botL AllUnr.nil AllUnr.nil, fun _ h ↦ nomatch h⟩
    | .imp P M, x, hx => by
        rcases mem_prodInc.mp hx with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
        rcases cFocusR_id_step hTop P p₁ hp₁ with ⟨f₁, hf₁⟩
        rcases cFocusL_id_step hTop M p₂ hp₂ with ⟨f₂, hf₂⟩
        let spL₁ := CtxSplit.allLeft (U := sig.unr) p₁.1
        let spL₂ := CtxSplit.allRight (U := sig.unr) p₂.1
        let spR₁ := CtxSplit.allLeft (U := sig.unr) p₁.2
        let spR₂ := CtxSplit.allRight (U := sig.unr) p₂.2
        rcases cFocusR_weakL_list hTop (CtxSplit.allRight_allUnr p₂.1) f₁ hf₁ with ⟨f₁a, hf₁a⟩
        rcases cFocusR_weakR_list hTop (CtxSplit.allRight_allUnr p₂.2) f₁a hf₁a with ⟨f₁b, hf₁b⟩
        rcases cFocusL_weakL_list hTop (CtxSplit.allLeft_allUnr p₁.1) f₂ hf₂ with ⟨f₂a, hf₂a⟩
        rcases cFocusL_weakR_list hTop (CtxSplit.allLeft_allUnr p₁.2) f₂a hf₂a with ⟨f₂b, hf₂b⟩
        have hPermL₁ : (spL₂.1 ++ p₁.1).Perm (p₁.1 ++ spL₂.1) := List.perm_append_comm
        have hPermR₁ : (spR₂.1 ++ p₁.2).Perm (p₁.2 ++ spR₂.1) := List.perm_append_comm
        exact (exists_permT_of_perm hPermL₁).elim fun pL₁ ↦
          (exists_permT_of_perm hPermR₁).elim fun pR₁ ↦ by
            refine ⟨.impL (spL₁.2.append spL₂.2) (spR₁.2.append spR₂.2)
              (f₁b.permFwd pL₁ pR₁) f₂b, fun S hS ↦ ?_⟩
            rcases List.mem_append.mp hS with hS | hS
            · have hRel := f₁b.permFwd_premRel pL₁ pR₁
              rcases forall₂T_mem_right hRel S hS with ⟨S₀, hS₀, ⟨π⟩⟩
              exact cProv_perm π.1.toPerm π.2.toPerm (hf₁b S₀ hS₀)
            · exact hf₂b S hS
    | .qmark z A, x, hx => by
        rcases List.mem_singleton.mp hx with rfl
        refine ⟨.qmarkL (fun _ h ↦ nomatch h)
          (fun y hy ↦ (List.mem_singleton.mp hy) ▸ sig.preorder.le_refl z), fun S hS ↦ ?_⟩
        change S ∈ cActivePremises sig [] [A] [] [(z, A)] at hS
        rw [cActivePremises_singleL] at hS
        rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
        cases A with
        | natom q =>
            rcases List.mem_singleton.mp hp with rfl
            by_cases hlin : sig.lin ∈ sig.unr
            · exact cProv_step (.udl (.here []) hlin
                (.nl (.here []) (AllUnr.cons hlin AllUnr.nil) AllUnr.nil)) (fun _ h ↦ nomatch h)
            · exact cProv_step (.rdl (.here []) hlin (.nl (.here []) AllUnr.nil AllUnr.nil))
                (fun _ h ↦ nomatch h)
        | pos P =>
            rcases cFocusR_id_step hTop P p hp with ⟨f, hf⟩
            by_cases hz : z ∈ sig.unr
            · refine cProv_step (.udr (.here p.2) hz (cFocusR_weakR hTop (.pos P) hz f))
                (fun S' hS' ↦ ?_)
              change S' ∈ (cFocusR_weakR hTop (.pos P) hz f).premises at hS'
              rw [cFocusR_weakR_premises] at hS'
              rcases List.mem_map.mp hS' with ⟨S₀, hS₀, rfl⟩
              exact cProv_weakR hTop (.pos P) hz (hf S₀ hS₀)
            · exact cProv_step (.rdr (.here p.2) hz f) hf
end

/-- Focused `η`-identity for any positive formula `P`: every active-decomposition branch of `P`
proves `P` under right focus. -/
public theorem cFocusR_id (hTop : sig.IsUnrTop) (P : CPos sig.Z PA NA) :
    ∀ p ∈ cDecompPos sig P,
      ∃ f : CFocusR sig p.1 P p.2, ∀ S ∈ f.premises, CProv sig S :=
  cFocusR_id_step hTop P

/-- Focused `η`-identity for any negative formula `N`: every active-decomposition branch of `N`
proves `N` under left focus. -/
public theorem cFocusL_id (hTop : sig.IsUnrTop) (N : CNeg sig.Z PA NA) :
    ∀ p ∈ cDecompNeg sig N,
      ∃ f : CFocusL sig p.1 N p.2, ∀ S ∈ f.premises, CProv sig S :=
  cFocusL_id_step hTop N

end FocusedIdentity

end Papers.arxiv_1006_3134

end
