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

public import Papers.arxiv_1006_3134.CSLCompletenessSyncBase

/-!
# Binary Synchronous Rule Admissibility for Classical Subexponential Logic

This module proves height-based admissibility of the binary synchronous rules (`tensR`, `parL`,
`impL`) for classical synthetic provability `CProv`, under `SubexpSig.IsLinMinimal` and
`SubexpSig.IsUnrTop`.

## Main results

- `cProv_tensR`, `cProv_parL`, `cProv_impL`: binary focused rule admissibility.
-/

public section

namespace Papers.arxiv_1006_3134

universe u v w

/-! ### Linear focused substitution helpers (`sig.lin ∉ sig.unr`) -/

section LinearSubstHelpers

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

private def SubstLinRPrem (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (P R : CPos sig.Z PA NA)
    (Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)) (Δ₂ : List (sig.Z × CPMinus sig.Z PA NA))
    (prems : List (CNeutral sig PA NA)) (S' : CNeutral sig PA NA) : Prop :=
  S' ∈ prems ∨
  ∃ Γ₁' Δ₁' Γw Δw Δ₀,
    AllUnr sig.unr Γw ∧ AllUnr sig.unr Δw ∧
    Nonempty (CtxSplit sig.unr S'.left Γ₁' (Γ₂ ++ Γw)) ∧
    S'.right = (sig.lin, .pos R) :: Δ₀ ∧
    Nonempty (CtxSplit sig.unr Δ₀ Δ₁' (Δ₂ ++ Δw)) ∧
    ⟨Γ₁', (sig.lin, .pos P) :: Δ₁'⟩ ∈ prems

private theorem substLinRPrem_mono {P R : CPos sig.Z PA NA} {Γ₂ Δ₂ ps₁ ps₂}
    (hsub : ∀ S ∈ ps₁, S ∈ ps₂) {S'} (h : SubstLinRPrem sig P R Γ₂ Δ₂ ps₁ S') :
    SubstLinRPrem sig P R Γ₂ Δ₂ ps₂ S' :=
  h.elim (fun hm ↦ Or.inl (hsub _ hm))
    (fun ⟨Γ₁', Δ₁', Γw, Δw, Δ₀, h1, h2, h3, h4, h5, hm⟩ ↦
      Or.inr ⟨Γ₁', Δ₁', Γw, Δw, Δ₀, h1, h2, h3, h4, h5, hsub _ hm⟩)

mutual
  private theorem cFocusR_substLinR (hMin : sig.IsLinMinimal) (hlin : sig.lin ∉ sig.unr)
      (P R : CPos sig.Z PA NA) {Γ₂ Δ₂} :
      ∀ {Γ Γ₁ Δ Δ₁} {X : CPos sig.Z PA NA},
        CtxSplit sig.unr Γ Γ₁ Γ₂ → CtxSplit sig.unr Δ Δ₁ Δ₂ →
        (d : CFocusR sig Γ₁ X ((sig.lin, .pos P) :: Δ₁)) →
        ∃ d' : CFocusR sig Γ X ((sig.lin, .pos R) :: Δ),
          ∀ S' ∈ d'.premises, SubstLinRPrem sig P R Γ₂ Δ₂ d.premises S'
    | _, _, _, _, _, _, _, .pr _ _ hΔ => absurd (hΔ _ List.mem_cons_self) hlin
    | _, _, _, _, _, _, _, .oneR _ hΔ => absurd (hΔ _ List.mem_cons_self) hlin
    | _, _, _, _, _, spL, spR, .plusR₁ d =>
        let ⟨d', h⟩ := cFocusR_substLinR hMin hlin P R spL spR d; ⟨.plusR₁ d', h⟩
    | _, _, _, _, _, spL, spR, .plusR₂ d =>
        let ⟨d', h⟩ := cFocusR_substLinR hMin hlin P R spL spR d; ⟨.plusR₂ d', h⟩
    | _, _, _, _, _, spL, spR, .tensR spL₁ spR₁ d₁ d₂ => by
        cases spR₁ with
        | unr _ hu _ => exact absurd hu hlin
        | left _ _ spR₁' =>
            rcases ctxSplit_assoc_left spL spL₁.comm with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
            rcases ctxSplit_assoc_left spR spR₁'.comm with ⟨mR, ⟨sR₁⟩, ⟨sR₂⟩⟩
            rcases cFocusR_substLinR hMin hlin P R sL₂ sR₂ d₁ with ⟨d₁', h₁⟩
            refine ⟨.tensR sL₁.comm (.left (.pos R) hlin sR₁.comm) d₁' d₂, fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact substLinRPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact Or.inl (List.mem_append_right _ hS')
        | right _ _ spR₁' =>
            rcases ctxSplit_assoc_left spL spL₁ with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
            rcases ctxSplit_assoc_left spR spR₁' with ⟨mR, ⟨sR₁⟩, ⟨sR₂⟩⟩
            rcases cFocusR_substLinR hMin hlin P R sL₂ sR₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.tensR sL₁ (.right (.pos R) hlin sR₁) d₁ d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact Or.inl (List.mem_append_left _ hS')
            · exact substLinRPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | Γ, Γ₁, Δ, Δ₁, .bang w A, spL, spR, .bangR _ hΔ₁ =>
        have hw : ∀ z, sig.preorder.le w z := fun z ↦
          sig.preorder.le_trans w sig.lin z (hΔ₁ _ List.mem_cons_self) (hMin z)
        ⟨.bangR (fun x _ ↦ hw x.1) (fun y _ ↦ hw y.1), fun S' hS' ↦ by
          change S' ∈ cActivePremises sig Γ [] [A] ((sig.lin, .pos R) :: Δ) at hS'
          rw [cActivePremises_singleR] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          let spLp := CtxSplit.allLeft (U := sig.unr) p.1
          let spRp := CtxSplit.allLeft (U := sig.unr) p.2
          refine Or.inr ⟨Γ₁ ++ p.1, Δ₁ ++ p.2, spLp.1, spRp.1, Δ ++ p.2,
            CtxSplit.allLeft_allUnr p.1, CtxSplit.allLeft_allUnr p.2,
            ⟨spL.append spLp.2⟩, rfl, ⟨spR.append spRp.2⟩, ?_⟩
          change ⟨Γ₁ ++ p.1, ((sig.lin, .pos P) :: Δ₁) ++ p.2⟩ ∈
            cActivePremises sig Γ₁ [] [A] ((sig.lin, .pos P) :: Δ₁)
          rw [cActivePremises_singleR]
          exact List.mem_map_of_mem hp⟩

  private theorem cFocusL_substLinR (hMin : sig.IsLinMinimal) (hlin : sig.lin ∉ sig.unr)
      (P R : CPos sig.Z PA NA) {Γ₂ Δ₂} :
      ∀ {Γ Γ₁ Δ Δ₁} {N : CNeg sig.Z PA NA},
        CtxSplit sig.unr Γ Γ₁ Γ₂ → CtxSplit sig.unr Δ Δ₁ Δ₂ →
        (d : CFocusL sig Γ₁ N ((sig.lin, .pos P) :: Δ₁)) →
        ∃ d' : CFocusL sig Γ N ((sig.lin, .pos R) :: Δ),
          ∀ S' ∈ d'.premises, SubstLinRPrem sig P R Γ₂ Δ₂ d.premises S'
    | _, _, _, _, _, _, _, .nl sel _ hΔ => by
        cases sel with
        | there _ _ => exact absurd (hΔ _ List.mem_cons_self) hlin
    | _, _, _, _, _, _, _, .botL _ hΔ => absurd (hΔ _ List.mem_cons_self) hlin
    | _, _, _, _, _, spL, spR, .withL₁ d =>
        let ⟨d', h⟩ := cFocusL_substLinR hMin hlin P R spL spR d; ⟨.withL₁ d', h⟩
    | _, _, _, _, _, spL, spR, .withL₂ d =>
        let ⟨d', h⟩ := cFocusL_substLinR hMin hlin P R spL spR d; ⟨.withL₂ d', h⟩
    | _, _, _, _, _, spL, spR, .parL spL₁ spR₁ d₁ d₂ => by
        cases spR₁ with
        | unr _ hu _ => exact absurd hu hlin
        | left _ _ spR₁' =>
            rcases ctxSplit_assoc_left spL spL₁.comm with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
            rcases ctxSplit_assoc_left spR spR₁'.comm with ⟨mR, ⟨sR₁⟩, ⟨sR₂⟩⟩
            rcases cFocusL_substLinR hMin hlin P R sL₂ sR₂ d₁ with ⟨d₁', h₁⟩
            refine ⟨.parL sL₁.comm (.left (.pos R) hlin sR₁.comm) d₁' d₂, fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact substLinRPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact Or.inl (List.mem_append_right _ hS')
        | right _ _ spR₁' =>
            rcases ctxSplit_assoc_left spL spL₁ with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
            rcases ctxSplit_assoc_left spR spR₁' with ⟨mR, ⟨sR₁⟩, ⟨sR₂⟩⟩
            rcases cFocusL_substLinR hMin hlin P R sL₂ sR₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.parL sL₁ (.right (.pos R) hlin sR₁) d₁ d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact Or.inl (List.mem_append_left _ hS')
            · exact substLinRPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | _, _, _, _, _, spL, spR, .impL spL₁ spR₁ d₁ d₂ => by
        cases spR₁ with
        | unr _ hu _ => exact absurd hu hlin
        | left _ _ spR₁' =>
            rcases ctxSplit_assoc_left spL spL₁.comm with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
            rcases ctxSplit_assoc_left spR spR₁'.comm with ⟨mR, ⟨sR₁⟩, ⟨sR₂⟩⟩
            rcases cFocusR_substLinR hMin hlin P R sL₂ sR₂ d₁ with ⟨d₁', h₁⟩
            refine ⟨.impL sL₁.comm (.left (.pos R) hlin sR₁.comm) d₁' d₂, fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact substLinRPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact Or.inl (List.mem_append_right _ hS')
        | right _ _ spR₁' =>
            rcases ctxSplit_assoc_left spL spL₁ with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
            rcases ctxSplit_assoc_left spR spR₁' with ⟨mR, ⟨sR₁⟩, ⟨sR₂⟩⟩
            rcases cFocusL_substLinR hMin hlin P R sL₂ sR₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.impL sL₁ (.right (.pos R) hlin sR₁) d₁ d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact Or.inl (List.mem_append_left _ hS')
            · exact substLinRPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | Γ, Γ₁, Δ, Δ₁, .qmark w A, spL, spR, .qmarkL _ hΔ₁ =>
        have hw : ∀ z, sig.preorder.le w z := fun z ↦
          sig.preorder.le_trans w sig.lin z (hΔ₁ _ List.mem_cons_self) (hMin z)
        ⟨.qmarkL (fun x _ ↦ hw x.1) (fun y _ ↦ hw y.1), fun S' hS' ↦ by
          change S' ∈ cActivePremises sig Γ [A] [] ((sig.lin, .pos R) :: Δ) at hS'
          rw [cActivePremises_singleL] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          let spLp := CtxSplit.allLeft (U := sig.unr) p.1
          let spRp := CtxSplit.allLeft (U := sig.unr) p.2
          refine Or.inr ⟨Γ₁ ++ p.1, Δ₁ ++ p.2, spLp.1, spRp.1, Δ ++ p.2,
            CtxSplit.allLeft_allUnr p.1, CtxSplit.allLeft_allUnr p.2,
            ⟨spL.append spLp.2⟩, rfl, ⟨spR.append spRp.2⟩, ?_⟩
          change ⟨Γ₁ ++ p.1, ((sig.lin, .pos P) :: Δ₁) ++ p.2⟩ ∈
            cActivePremises sig Γ₁ [A] [] ((sig.lin, .pos P) :: Δ₁)
          rw [cActivePremises_singleL]
          exact List.mem_map_of_mem hp⟩
end

private def SubstLinLPrem (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (N M : CNeg sig.Z PA NA)
    (Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)) (Δ₂ : List (sig.Z × CPMinus sig.Z PA NA))
    (prems : List (CNeutral sig PA NA)) (S' : CNeutral sig PA NA) : Prop :=
  S' ∈ prems ∨
  ∃ Γ₁' Δ₁' Γw Δw Γ₀,
    AllUnr sig.unr Γw ∧ AllUnr sig.unr Δw ∧
    S'.left = (sig.lin, .neg M) :: Γ₀ ∧
    Nonempty (CtxSplit sig.unr Γ₀ Γ₁' (Γ₂ ++ Γw)) ∧
    Nonempty (CtxSplit sig.unr S'.right Δ₁' (Δ₂ ++ Δw)) ∧
    ⟨(sig.lin, .neg N) :: Γ₁', Δ₁'⟩ ∈ prems

private theorem substLinLPrem_mono {N M : CNeg sig.Z PA NA} {Γ₂ Δ₂ ps₁ ps₂}
    (hsub : ∀ S ∈ ps₁, S ∈ ps₂) {S'} (h : SubstLinLPrem sig N M Γ₂ Δ₂ ps₁ S') :
    SubstLinLPrem sig N M Γ₂ Δ₂ ps₂ S' :=
  h.elim (fun hm ↦ Or.inl (hsub _ hm))
    (fun ⟨Γ₁', Δ₁', Γw, Δw, Γ₀, h1, h2, h3, h4, h5, hm⟩ ↦
      Or.inr ⟨Γ₁', Δ₁', Γw, Δw, Γ₀, h1, h2, h3, h4, h5, hsub _ hm⟩)

mutual
  private theorem cFocusR_substLinL (hMin : sig.IsLinMinimal) (hlin : sig.lin ∉ sig.unr)
      (N M : CNeg sig.Z PA NA) {Γ₂ Δ₂} :
      ∀ {Γ Γ₁ Δ Δ₁} {P : CPos sig.Z PA NA},
        CtxSplit sig.unr Γ Γ₁ Γ₂ → CtxSplit sig.unr Δ Δ₁ Δ₂ →
        (d : CFocusR sig ((sig.lin, .neg N) :: Γ₁) P Δ₁) →
        ∃ d' : CFocusR sig ((sig.lin, .neg M) :: Γ) P Δ,
          ∀ S' ∈ d'.premises, SubstLinLPrem sig N M Γ₂ Δ₂ d.premises S'
    | _, _, _, _, _, _, _, .pr sel hΓ _ => by
        cases sel with
        | there _ _ => exact absurd (hΓ _ List.mem_cons_self) hlin
    | _, _, _, _, _, _, _, .oneR hΓ _ => absurd (hΓ _ List.mem_cons_self) hlin
    | _, _, _, _, _, spL, spR, .plusR₁ d =>
        let ⟨d', h⟩ := cFocusR_substLinL hMin hlin N M spL spR d; ⟨.plusR₁ d', h⟩
    | _, _, _, _, _, spL, spR, .plusR₂ d =>
        let ⟨d', h⟩ := cFocusR_substLinL hMin hlin N M spL spR d; ⟨.plusR₂ d', h⟩
    | _, _, _, _, _, spL, spR, .tensR spL₁ spR₁ d₁ d₂ => by
        cases spL₁ with
        | unr _ hu _ => exact absurd hu hlin
        | left _ _ spL₁' =>
            rcases ctxSplit_assoc_left spL spL₁'.comm with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
            rcases ctxSplit_assoc_left spR spR₁.comm with ⟨mR, ⟨sR₁⟩, ⟨sR₂⟩⟩
            rcases cFocusR_substLinL hMin hlin N M sL₂ sR₂ d₁ with ⟨d₁', h₁⟩
            refine ⟨.tensR (.left (.neg M) hlin sL₁.comm) sR₁.comm d₁' d₂, fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact substLinLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact Or.inl (List.mem_append_right _ hS')
        | right _ _ spL₁' =>
            rcases ctxSplit_assoc_left spL spL₁' with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
            rcases ctxSplit_assoc_left spR spR₁ with ⟨mR, ⟨sR₁⟩, ⟨sR₂⟩⟩
            rcases cFocusR_substLinL hMin hlin N M sL₂ sR₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.tensR (.right (.neg M) hlin sL₁) sR₁ d₁ d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact Or.inl (List.mem_append_left _ hS')
            · exact substLinLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | Γ, Γ₁, Δ, Δ₁, .bang w A, spL, spR, .bangR hΓ₁ _ =>
        have hw : ∀ z, sig.preorder.le w z := fun z ↦
          sig.preorder.le_trans w sig.lin z (hΓ₁ _ List.mem_cons_self) (hMin z)
        ⟨.bangR (fun x _ ↦ hw x.1) (fun y _ ↦ hw y.1), fun S' hS' ↦ by
          change S' ∈ cActivePremises sig ((sig.lin, .neg M) :: Γ) [] [A] Δ at hS'
          rw [cActivePremises_singleR] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          let spLp := CtxSplit.allLeft (U := sig.unr) p.1
          let spRp := CtxSplit.allLeft (U := sig.unr) p.2
          refine Or.inr ⟨Γ₁ ++ p.1, Δ₁ ++ p.2, spLp.1, spRp.1, Γ ++ p.1,
            CtxSplit.allLeft_allUnr p.1, CtxSplit.allLeft_allUnr p.2,
            rfl, ⟨spL.append spLp.2⟩, ⟨spR.append spRp.2⟩, ?_⟩
          change ⟨((sig.lin, .neg N) :: Γ₁) ++ p.1, Δ₁ ++ p.2⟩ ∈
            cActivePremises sig ((sig.lin, .neg N) :: Γ₁) [] [A] Δ₁
          rw [cActivePremises_singleR]
          exact List.mem_map_of_mem hp⟩

  private theorem cFocusL_substLinL (hMin : sig.IsLinMinimal) (hlin : sig.lin ∉ sig.unr)
      (N M : CNeg sig.Z PA NA) {Γ₂ Δ₂} :
      ∀ {Γ Γ₁ Δ Δ₁} {K : CNeg sig.Z PA NA},
        CtxSplit sig.unr Γ Γ₁ Γ₂ → CtxSplit sig.unr Δ Δ₁ Δ₂ →
        (d : CFocusL sig ((sig.lin, .neg N) :: Γ₁) K Δ₁) →
        ∃ d' : CFocusL sig ((sig.lin, .neg M) :: Γ) K Δ,
          ∀ S' ∈ d'.premises, SubstLinLPrem sig N M Γ₂ Δ₂ d.premises S'
    | _, _, _, _, _, _, _, .nl _ hΓ _ => absurd (hΓ _ List.mem_cons_self) hlin
    | _, _, _, _, _, _, _, .botL hΓ _ => absurd (hΓ _ List.mem_cons_self) hlin
    | _, _, _, _, _, spL, spR, .withL₁ d =>
        let ⟨d', h⟩ := cFocusL_substLinL hMin hlin N M spL spR d; ⟨.withL₁ d', h⟩
    | _, _, _, _, _, spL, spR, .withL₂ d =>
        let ⟨d', h⟩ := cFocusL_substLinL hMin hlin N M spL spR d; ⟨.withL₂ d', h⟩
    | _, _, _, _, _, spL, spR, .parL spL₁ spR₁ d₁ d₂ => by
        cases spL₁ with
        | unr _ hu _ => exact absurd hu hlin
        | left _ _ spL₁' =>
            rcases ctxSplit_assoc_left spL spL₁'.comm with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
            rcases ctxSplit_assoc_left spR spR₁.comm with ⟨mR, ⟨sR₁⟩, ⟨sR₂⟩⟩
            rcases cFocusL_substLinL hMin hlin N M sL₂ sR₂ d₁ with ⟨d₁', h₁⟩
            refine ⟨.parL (.left (.neg M) hlin sL₁.comm) sR₁.comm d₁' d₂, fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact substLinLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact Or.inl (List.mem_append_right _ hS')
        | right _ _ spL₁' =>
            rcases ctxSplit_assoc_left spL spL₁' with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
            rcases ctxSplit_assoc_left spR spR₁ with ⟨mR, ⟨sR₁⟩, ⟨sR₂⟩⟩
            rcases cFocusL_substLinL hMin hlin N M sL₂ sR₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.parL (.right (.neg M) hlin sL₁) sR₁ d₁ d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact Or.inl (List.mem_append_left _ hS')
            · exact substLinLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | _, _, _, _, _, spL, spR, .impL spL₁ spR₁ d₁ d₂ => by
        cases spL₁ with
        | unr _ hu _ => exact absurd hu hlin
        | left _ _ spL₁' =>
            rcases ctxSplit_assoc_left spL spL₁'.comm with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
            rcases ctxSplit_assoc_left spR spR₁.comm with ⟨mR, ⟨sR₁⟩, ⟨sR₂⟩⟩
            rcases cFocusR_substLinL hMin hlin N M sL₂ sR₂ d₁ with ⟨d₁', h₁⟩
            refine ⟨.impL (.left (.neg M) hlin sL₁.comm) sR₁.comm d₁' d₂, fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact substLinLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact Or.inl (List.mem_append_right _ hS')
        | right _ _ spL₁' =>
            rcases ctxSplit_assoc_left spL spL₁' with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
            rcases ctxSplit_assoc_left spR spR₁ with ⟨mR, ⟨sR₁⟩, ⟨sR₂⟩⟩
            rcases cFocusL_substLinL hMin hlin N M sL₂ sR₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.impL (.right (.neg M) hlin sL₁) sR₁ d₁ d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact Or.inl (List.mem_append_left _ hS')
            · exact substLinLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | Γ, Γ₁, Δ, Δ₁, .qmark w A, spL, spR, .qmarkL hΓ₁ _ =>
        have hw : ∀ z, sig.preorder.le w z := fun z ↦
          sig.preorder.le_trans w sig.lin z (hΓ₁ _ List.mem_cons_self) (hMin z)
        ⟨.qmarkL (fun x _ ↦ hw x.1) (fun y _ ↦ hw y.1), fun S' hS' ↦ by
          change S' ∈ cActivePremises sig ((sig.lin, .neg M) :: Γ) [A] [] Δ at hS'
          rw [cActivePremises_singleL] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          let spLp := CtxSplit.allLeft (U := sig.unr) p.1
          let spRp := CtxSplit.allLeft (U := sig.unr) p.2
          refine Or.inr ⟨Γ₁ ++ p.1, Δ₁ ++ p.2, spLp.1, spRp.1, Γ ++ p.1,
            CtxSplit.allLeft_allUnr p.1, CtxSplit.allLeft_allUnr p.2,
            rfl, ⟨spL.append spLp.2⟩, ⟨spR.append spRp.2⟩, ?_⟩
          change ⟨((sig.lin, .neg N) :: Γ₁) ++ p.1, Δ₁ ++ p.2⟩ ∈
            cActivePremises sig ((sig.lin, .neg N) :: Γ₁) [A] [] Δ₁
          rw [cActivePremises_singleL]
          exact List.mem_map_of_mem hp⟩
end

private def SubstLinRToLPrem (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (P : CPos sig.Z PA NA) (M : CNeg sig.Z PA NA)
    (Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)) (Δ₂ : List (sig.Z × CPMinus sig.Z PA NA))
    (prems : List (CNeutral sig PA NA)) (S' : CNeutral sig PA NA) : Prop :=
  S' ∈ prems ∨
  ∃ Γ₁' Δ₁' Γw Δw Γ₀,
    AllUnr sig.unr Γw ∧ AllUnr sig.unr Δw ∧
    S'.left = (sig.lin, .neg M) :: Γ₀ ∧
    Nonempty (CtxSplit sig.unr Γ₀ Γ₁' (Γ₂ ++ Γw)) ∧
    Nonempty (CtxSplit sig.unr S'.right Δ₁' (Δ₂ ++ Δw)) ∧
    ⟨Γ₁', (sig.lin, .pos P) :: Δ₁'⟩ ∈ prems

private theorem substLinRToLPrem_mono {P : CPos sig.Z PA NA} {M : CNeg sig.Z PA NA} {Γ₂ Δ₂ ps₁ ps₂}
    (hsub : ∀ S ∈ ps₁, S ∈ ps₂) {S'} (h : SubstLinRToLPrem sig P M Γ₂ Δ₂ ps₁ S') :
    SubstLinRToLPrem sig P M Γ₂ Δ₂ ps₂ S' :=
  h.elim (fun hm ↦ Or.inl (hsub _ hm))
    (fun ⟨Γ₁', Δ₁', Γw, Δw, Γ₀, h1, h2, h3, h4, h5, hm⟩ ↦
      Or.inr ⟨Γ₁', Δ₁', Γw, Δw, Γ₀, h1, h2, h3, h4, h5, hsub _ hm⟩)

mutual
  private theorem cFocusR_substLinRToL (hMin : sig.IsLinMinimal) (hlin : sig.lin ∉ sig.unr)
      (P : CPos sig.Z PA NA) (M : CNeg sig.Z PA NA) {Γ₂ Δ₂} :
      ∀ {Γ Γ₁ Δ Δ₁} {X : CPos sig.Z PA NA},
        CtxSplit sig.unr Γ Γ₁ Γ₂ → CtxSplit sig.unr Δ Δ₁ Δ₂ →
        (d : CFocusR sig Γ₁ X ((sig.lin, .pos P) :: Δ₁)) →
        ∃ d' : CFocusR sig ((sig.lin, .neg M) :: Γ) X Δ,
          ∀ S' ∈ d'.premises, SubstLinRToLPrem sig P M Γ₂ Δ₂ d.premises S'
    | _, _, _, _, _, _, _, .pr _ _ hΔ => absurd (hΔ _ List.mem_cons_self) hlin
    | _, _, _, _, _, _, _, .oneR _ hΔ => absurd (hΔ _ List.mem_cons_self) hlin
    | _, _, _, _, _, spL, spR, .plusR₁ d =>
        let ⟨d', h⟩ := cFocusR_substLinRToL hMin hlin P M spL spR d; ⟨.plusR₁ d', h⟩
    | _, _, _, _, _, spL, spR, .plusR₂ d =>
        let ⟨d', h⟩ := cFocusR_substLinRToL hMin hlin P M spL spR d; ⟨.plusR₂ d', h⟩
    | _, _, _, _, _, spL, spR, .tensR spL₁ spR₁ d₁ d₂ => by
        cases spR₁ with
        | unr _ hu _ => exact absurd hu hlin
        | left _ _ spR₁' =>
            rcases ctxSplit_assoc_left spL spL₁.comm with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
            rcases ctxSplit_assoc_left spR spR₁'.comm with ⟨mR, ⟨sR₁⟩, ⟨sR₂⟩⟩
            rcases cFocusR_substLinRToL hMin hlin P M sL₂ sR₂ d₁ with ⟨d₁', h₁⟩
            refine ⟨.tensR (.left (.neg M) hlin sL₁.comm) sR₁.comm d₁' d₂, fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact substLinRToLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact Or.inl (List.mem_append_right _ hS')
        | right _ _ spR₁' =>
            rcases ctxSplit_assoc_left spL spL₁ with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
            rcases ctxSplit_assoc_left spR spR₁' with ⟨mR, ⟨sR₁⟩, ⟨sR₂⟩⟩
            rcases cFocusR_substLinRToL hMin hlin P M sL₂ sR₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.tensR (.right (.neg M) hlin sL₁) sR₁ d₁ d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact Or.inl (List.mem_append_left _ hS')
            · exact substLinRToLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | Γ, Γ₁, Δ, Δ₁, .bang w A, spL, spR, .bangR _ hΔ₁ =>
        have hw : ∀ z, sig.preorder.le w z := fun z ↦
          sig.preorder.le_trans w sig.lin z (hΔ₁ _ List.mem_cons_self) (hMin z)
        ⟨.bangR (fun x _ ↦ hw x.1) (fun y _ ↦ hw y.1), fun S' hS' ↦ by
          change S' ∈ cActivePremises sig ((sig.lin, .neg M) :: Γ) [] [A] Δ at hS'
          rw [cActivePremises_singleR] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          let spLp := CtxSplit.allLeft (U := sig.unr) p.1
          let spRp := CtxSplit.allLeft (U := sig.unr) p.2
          refine Or.inr ⟨Γ₁ ++ p.1, Δ₁ ++ p.2, spLp.1, spRp.1, Γ ++ p.1,
            CtxSplit.allLeft_allUnr p.1, CtxSplit.allLeft_allUnr p.2,
            rfl, ⟨spL.append spLp.2⟩, ⟨spR.append spRp.2⟩, ?_⟩
          change ⟨Γ₁ ++ p.1, ((sig.lin, .pos P) :: Δ₁) ++ p.2⟩ ∈
            cActivePremises sig Γ₁ [] [A] ((sig.lin, .pos P) :: Δ₁)
          rw [cActivePremises_singleR]
          exact List.mem_map_of_mem hp⟩

  private theorem cFocusL_substLinRToL (hMin : sig.IsLinMinimal) (hlin : sig.lin ∉ sig.unr)
      (P : CPos sig.Z PA NA) (M : CNeg sig.Z PA NA) {Γ₂ Δ₂} :
      ∀ {Γ Γ₁ Δ Δ₁} {K : CNeg sig.Z PA NA},
        CtxSplit sig.unr Γ Γ₁ Γ₂ → CtxSplit sig.unr Δ Δ₁ Δ₂ →
        (d : CFocusL sig Γ₁ K ((sig.lin, .pos P) :: Δ₁)) →
        ∃ d' : CFocusL sig ((sig.lin, .neg M) :: Γ) K Δ,
          ∀ S' ∈ d'.premises, SubstLinRToLPrem sig P M Γ₂ Δ₂ d.premises S'
    | _, _, _, _, _, _, _, .nl sel _ hΔ => by
        cases sel with
        | there _ _ => exact absurd (hΔ _ List.mem_cons_self) hlin
    | _, _, _, _, _, _, _, .botL _ hΔ => absurd (hΔ _ List.mem_cons_self) hlin
    | _, _, _, _, _, spL, spR, .withL₁ d =>
        let ⟨d', h⟩ := cFocusL_substLinRToL hMin hlin P M spL spR d; ⟨.withL₁ d', h⟩
    | _, _, _, _, _, spL, spR, .withL₂ d =>
        let ⟨d', h⟩ := cFocusL_substLinRToL hMin hlin P M spL spR d; ⟨.withL₂ d', h⟩
    | _, _, _, _, _, spL, spR, .parL spL₁ spR₁ d₁ d₂ => by
        cases spR₁ with
        | unr _ hu _ => exact absurd hu hlin
        | left _ _ spR₁' =>
            rcases ctxSplit_assoc_left spL spL₁.comm with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
            rcases ctxSplit_assoc_left spR spR₁'.comm with ⟨mR, ⟨sR₁⟩, ⟨sR₂⟩⟩
            rcases cFocusL_substLinRToL hMin hlin P M sL₂ sR₂ d₁ with ⟨d₁', h₁⟩
            refine ⟨.parL (.left (.neg M) hlin sL₁.comm) sR₁.comm d₁' d₂, fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact substLinRToLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact Or.inl (List.mem_append_right _ hS')
        | right _ _ spR₁' =>
            rcases ctxSplit_assoc_left spL spL₁ with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
            rcases ctxSplit_assoc_left spR spR₁' with ⟨mR, ⟨sR₁⟩, ⟨sR₂⟩⟩
            rcases cFocusL_substLinRToL hMin hlin P M sL₂ sR₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.parL (.right (.neg M) hlin sL₁) sR₁ d₁ d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact Or.inl (List.mem_append_left _ hS')
            · exact substLinRToLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | _, _, _, _, _, spL, spR, .impL spL₁ spR₁ d₁ d₂ => by
        cases spR₁ with
        | unr _ hu _ => exact absurd hu hlin
        | left _ _ spR₁' =>
            rcases ctxSplit_assoc_left spL spL₁.comm with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
            rcases ctxSplit_assoc_left spR spR₁'.comm with ⟨mR, ⟨sR₁⟩, ⟨sR₂⟩⟩
            rcases cFocusR_substLinRToL hMin hlin P M sL₂ sR₂ d₁ with ⟨d₁', h₁⟩
            refine ⟨.impL (.left (.neg M) hlin sL₁.comm) sR₁.comm d₁' d₂, fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact substLinRToLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact Or.inl (List.mem_append_right _ hS')
        | right _ _ spR₁' =>
            rcases ctxSplit_assoc_left spL spL₁ with ⟨mL, ⟨sL₁⟩, ⟨sL₂⟩⟩
            rcases ctxSplit_assoc_left spR spR₁' with ⟨mR, ⟨sR₁⟩, ⟨sR₂⟩⟩
            rcases cFocusL_substLinRToL hMin hlin P M sL₂ sR₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.impL (.right (.neg M) hlin sL₁) sR₁ d₁ d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact Or.inl (List.mem_append_left _ hS')
            · exact substLinRToLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | Γ, Γ₁, Δ, Δ₁, .qmark w A, spL, spR, .qmarkL _ hΔ₁ =>
        have hw : ∀ z, sig.preorder.le w z := fun z ↦
          sig.preorder.le_trans w sig.lin z (hΔ₁ _ List.mem_cons_self) (hMin z)
        ⟨.qmarkL (fun x _ ↦ hw x.1) (fun y _ ↦ hw y.1), fun S' hS' ↦ by
          change S' ∈ cActivePremises sig ((sig.lin, .neg M) :: Γ) [A] [] Δ at hS'
          rw [cActivePremises_singleL] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          let spLp := CtxSplit.allLeft (U := sig.unr) p.1
          let spRp := CtxSplit.allLeft (U := sig.unr) p.2
          refine Or.inr ⟨Γ₁ ++ p.1, Δ₁ ++ p.2, spLp.1, spRp.1, Γ ++ p.1,
            CtxSplit.allLeft_allUnr p.1, CtxSplit.allLeft_allUnr p.2,
            rfl, ⟨spL.append spLp.2⟩, ⟨spR.append spRp.2⟩, ?_⟩
          change ⟨Γ₁ ++ p.1, ((sig.lin, .pos P) :: Δ₁) ++ p.2⟩ ∈
            cActivePremises sig Γ₁ [A] [] ((sig.lin, .pos P) :: Δ₁)
          rw [cActivePremises_singleL]
          exact List.mem_map_of_mem hp⟩
end

end LinearSubstHelpers

/-! ### Binary synchronous rule admissibility (`tensR`, `parL`, `impL`) -/

section BinarySyncRules

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

private theorem cProv_tensR_allUnr (hTop : sig.IsUnrTop)
    (hAll : ∀ w : sig.Z, w ∈ sig.unr) (P Q : CPos sig.Z PA NA) :
    ∀ k n₁ n₂, n₁ + n₂ = k →
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)},
        CProvN sig n₁ ⟨Γ, (sig.lin, .pos P) :: Δ⟩ →
        CProvN sig n₂ ⟨Γ, (sig.lin, .pos Q) :: Δ⟩ →
        CProv sig ⟨Γ, (sig.lin, .pos (.tens P Q)) :: Δ⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro n₁ n₂ hk Γ Δ d₁ d₂
      have solve₁ : ∀ {n₁₀ : ℕ} (hlt : n₁₀ < n₁) {ps : List (CNeutral sig PA NA)},
          (∀ S ∈ ps, CProvN sig n₁₀ S) →
          ∀ {S'}, (∃ Γe Δe, S' = ⟨Γ ++ Γe, (sig.lin, .pos (.tens P Q)) :: (Δ ++ Δe)⟩ ∧
            ⟨Γ ++ Γe, (sig.lin, .pos P) :: (Δ ++ Δe)⟩ ∈ ps) → CProv sig S' := by
        intro n₁₀ hlt ps hps S' ⟨Γe, Δe, hEq, hm⟩
        subst hEq
        have d₂w : CProvN sig n₂ ⟨Γ ++ Γe, (sig.lin, .pos Q) :: (Δ ++ Δe)⟩ :=
          cProvN_perm_lr List.perm_append_comm
            (List.Perm.cons _ List.perm_append_comm)
            (cProvN_weakL_list hTop (fun x _ ↦ hAll x.1)
              (cProvN_perm_lr (List.Perm.refl _) List.perm_middle
                (cProvN_weakR_list hTop (fun y _ ↦ hAll y.1) d₂)))
        exact ih (n₁₀ + n₂) (by omega) n₁₀ n₂ rfl (hps _ hm) d₂w
      have solve₂ : ∀ {n₂₀ : ℕ} (hlt : n₂₀ < n₂) {ps : List (CNeutral sig PA NA)},
          (∀ S ∈ ps, CProvN sig n₂₀ S) →
          ∀ {S'}, (∃ Γe Δe, S' = ⟨Γ ++ Γe, (sig.lin, .pos (.tens P Q)) :: (Δ ++ Δe)⟩ ∧
            ⟨Γ ++ Γe, (sig.lin, .pos Q) :: (Δ ++ Δe)⟩ ∈ ps) → CProv sig S' := by
        intro n₂₀ hlt ps hps S' ⟨Γe, Δe, hEq, hm⟩
        subst hEq
        have d₁w : CProvN sig n₁ ⟨Γ ++ Γe, (sig.lin, .pos P) :: (Δ ++ Δe)⟩ :=
          cProvN_perm_lr List.perm_append_comm
            (List.Perm.cons _ List.perm_append_comm)
            (cProvN_weakL_list hTop (fun x _ ↦ hAll x.1)
              (cProvN_perm_lr (List.Perm.refl _) List.perm_middle
                (cProvN_weakR_list hTop (fun y _ ↦ hAll y.1) d₁)))
        exact ih (n₁ + n₂₀) (by omega) n₁ n₂₀ rfl d₁w (hps _ hm)
      cases d₁ with
      | mono h₁ => exact ih _ (by omega) _ _ rfl h₁ d₂
      | @step n₁₀ _ r₁ hp₁ =>
          cases r₁ with
          | rdr _ hr _ => exact absurd (hAll _) hr
          | rdl _ hr _ => exact absurd (hAll _) hr
          | udl mem hu f₁ =>
              rcases cFocusL_replacePosR_allUnr hAll P (.tens P Q) f₁ with ⟨f₁', hf₁'⟩
              exact cProv_step (.udl mem hu f₁')
                (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
          | udr mem hu f₁ =>
              cases mem with
              | there _ mem' =>
                  rcases cFocusR_replacePosR_allUnr hAll P (.tens P Q) f₁ with ⟨f₁', hf₁'⟩
                  exact cProv_step (.udr (.there (sig.lin, CPMinus.pos (.tens P Q)) mem') hu f₁')
                    (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
              | here _ =>
                  cases d₂ with
                  | mono h₂ => exact ih _ (by omega) _ _ rfl (.step (.udr (.here Δ) hu f₁) hp₁) h₂
                  | @step n₂₀ _ r₂ hp₂ =>
                      cases r₂ with
                      | rdr _ hr _ => exact absurd (hAll _) hr
                      | rdl _ hr _ => exact absurd (hAll _) hr
                      | udl mem₂ hu₂ f₂ =>
                          rcases cFocusL_replacePosR_allUnr hAll Q (.tens P Q) f₂ with ⟨f₂', hf₂'⟩
                          exact cProv_step (.udl mem₂ hu₂ f₂')
                            (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                      | udr mem₂ hu₂ f₂ =>
                          cases mem₂ with
                          | there _ mem₂' =>
                              rcases cFocusR_replacePosR_allUnr hAll Q (.tens P Q) f₂ with
                                ⟨f₂', hf₂'⟩
                              exact cProv_step
                                (.udr (.there (sig.lin, CPMinus.pos (.tens P Q)) mem₂') hu₂ f₂')
                                (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                          | here _ =>
                              rcases cFocusR_replacePosR_allUnr hAll P (.tens P Q) f₁ with
                                ⟨f₁', hf₁'⟩
                              rcases cFocusR_replacePosR_allUnr hAll Q (.tens P Q) f₂ with
                                ⟨f₂', hf₂'⟩
                              refine cProv_step (.udr (.here Δ) hu
                                (.tensR (CtxSplit.ofAllUnr (fun x _ ↦ hAll x.1))
                                  (CtxSplit.ofAllUnr (fun y _ ↦ hAll y.1)) f₁' f₂'))
                                (fun S' hS' ↦ ?_)
                              rcases List.mem_append.mp hS' with hS' | hS'
                              · exact solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS')
                              · exact solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS')

private theorem cProv_tensR_lin (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    (hlin : sig.lin ∉ sig.unr) (P Q : CPos sig.Z PA NA) :
    ∀ k n₁ n₂, n₁ + n₂ = k →
      ∀ {Γ Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)}
        {Δ Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)},
        CtxSplit sig.unr Γ Γ₁ Γ₂ → CtxSplit sig.unr Δ Δ₁ Δ₂ →
        CProvN sig n₁ ⟨Γ₁, (sig.lin, .pos P) :: Δ₁⟩ →
        CProvN sig n₂ ⟨Γ₂, (sig.lin, .pos Q) :: Δ₂⟩ →
        CProv sig ⟨Γ, (sig.lin, .pos (.tens P Q)) :: Δ⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro n₁ n₂ hk Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ spL spR d₁ d₂
      have solve₁ : ∀ {n₁₀ : ℕ} (hlt : n₁₀ < n₁) {ps : List (CNeutral sig PA NA)},
          (∀ S ∈ ps, CProvN sig n₁₀ S) →
          ∀ {S'}, SubstLinRPrem sig P (.tens P Q) Γ₂ Δ₂ ps S' → CProv sig S' := by
        intro n₁₀ hlt ps hps S' hS'
        rcases hS' with hm | ⟨Γ₁', Δ₁', Γw, Δw, Δ₀, hUwL, hUwR, ⟨spL'⟩, hEq, ⟨spR'⟩, hm⟩
        · exact cProv_of_cProvN (hps S' hm)
        · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
          have d₂w : CProvN sig n₂ ⟨Γ₂ ++ Γw, (sig.lin, .pos Q) :: (Δ₂ ++ Δw)⟩ :=
            cProvN_perm_lr List.perm_append_comm (List.Perm.cons _ List.perm_append_comm)
              (cProvN_weakL_list hTop hUwL
                (cProvN_perm_lr (List.Perm.refl _) List.perm_middle
                  (cProvN_weakR_list hTop hUwR d₂)))
          exact ih (n₁₀ + n₂) (by omega) n₁₀ n₂ rfl spL' spR' (hps _ hm) d₂w
      have solve₂ : ∀ {n₂₀ : ℕ} (hlt : n₂₀ < n₂) {ps : List (CNeutral sig PA NA)},
          (∀ S ∈ ps, CProvN sig n₂₀ S) →
          ∀ {S'}, SubstLinRPrem sig Q (.tens P Q) Γ₁ Δ₁ ps S' → CProv sig S' := by
        intro n₂₀ hlt ps hps S' hS'
        rcases hS' with hm | ⟨Γ₂', Δ₂', Γw, Δw, Δ₀, hUwL, hUwR, ⟨spL'⟩, hEq, ⟨spR'⟩, hm⟩
        · exact cProv_of_cProvN (hps S' hm)
        · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
          have d₁w : CProvN sig n₁ ⟨Γ₁ ++ Γw, (sig.lin, .pos P) :: (Δ₁ ++ Δw)⟩ :=
            cProvN_perm_lr List.perm_append_comm (List.Perm.cons _ List.perm_append_comm)
              (cProvN_weakL_list hTop hUwL
                (cProvN_perm_lr (List.Perm.refl _) List.perm_middle
                  (cProvN_weakR_list hTop hUwR d₁)))
          exact ih (n₁ + n₂₀) (by omega) n₁ n₂₀ rfl spL'.comm spR'.comm d₁w (hps _ hm)
      cases d₁ with
      | mono h₁ => exact ih _ (by omega) _ _ rfl spL spR h₁ d₂
      | @step n₁₀ _ r₁ hp₁ =>
          cases r₁ with
          | rdl sel hr f₁ =>
              rcases ctxSplit_select_left spL sel hr with ⟨Γ', ⟨sel'⟩, ⟨spL'⟩⟩
              rcases cFocusL_substLinR hMin hlin P (.tens P Q) spL' spR f₁ with ⟨f₁', hf₁'⟩
              exact cProv_step (.rdl sel' hr f₁')
                (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
          | udl mem hu f₁ =>
              rcases cFocusL_substLinR hMin hlin P (.tens P Q) spL spR f₁ with ⟨f₁', hf₁'⟩
              exact cProv_step (.udl (spL.memLeft mem) hu f₁')
                (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
          | udr mem hu f₁ =>
              cases mem with
              | here _ => exact absurd hu hlin
              | there _ mem' =>
                  rcases cFocusR_substLinR hMin hlin P (.tens P Q) spL spR f₁ with ⟨f₁', hf₁'⟩
                  exact cProv_step
                    (.udr (.there (sig.lin, CPMinus.pos (.tens P Q)) (spR.memLeft mem')) hu f₁')
                    (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
          | rdr sel hr f₁ =>
              cases sel with
              | there _ sel' =>
                  rcases ctxSplit_select_left spR sel' hr with ⟨Δ', ⟨sel''⟩, ⟨spR'⟩⟩
                  rcases cFocusR_substLinR hMin hlin P (.tens P Q) spL spR' f₁ with ⟨f₁', hf₁'⟩
                  exact cProv_step (.rdr (.there (sig.lin, CPMinus.pos (.tens P Q)) sel'') hr f₁')
                    (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
              | here _ =>
                  cases d₂ with
                  | mono h₂ =>
                      exact ih _ (by omega) _ _ rfl spL spR (.step (.rdr (.here Δ₁) hr f₁) hp₁) h₂
                  | @step n₂₀ _ r₂ hp₂ =>
                      cases r₂ with
                      | rdl sel₂ hr₂ f₂ =>
                          rcases ctxSplit_select_right spL sel₂ hr₂ with ⟨Γ', ⟨sel'⟩, ⟨spL'⟩⟩
                          rcases cFocusL_substLinR hMin hlin Q (.tens P Q) spL'.comm spR.comm f₂
                            with ⟨f₂', hf₂'⟩
                          exact cProv_step (.rdl sel' hr₂ f₂')
                            (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                      | udl mem₂ hu₂ f₂ =>
                          rcases cFocusL_substLinR hMin hlin Q (.tens P Q) spL.comm spR.comm f₂
                            with ⟨f₂', hf₂'⟩
                          exact cProv_step (.udl (spL.memRight mem₂) hu₂ f₂')
                            (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                      | udr mem₂ hu₂ f₂ =>
                          cases mem₂ with
                          | here _ => exact absurd hu₂ hlin
                          | there _ mem₂' =>
                              rcases cFocusR_substLinR hMin hlin Q (.tens P Q) spL.comm spR.comm f₂
                                with ⟨f₂', hf₂'⟩
                              exact cProv_step
                                (.udr (.there (sig.lin, CPMinus.pos (.tens P Q))
                                  (spR.memRight mem₂')) hu₂ f₂')
                                (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                      | rdr sel₂ hr₂ f₂ =>
                          cases sel₂ with
                          | there _ sel₂' =>
                              rcases ctxSplit_select_right spR sel₂' hr₂ with ⟨Δ', ⟨sel''⟩, ⟨spR'⟩⟩
                              rcases cFocusR_substLinR hMin hlin Q (.tens P Q) spL.comm spR'.comm f₂
                                with ⟨f₂', hf₂'⟩
                              exact cProv_step
                                (.rdr (.there (sig.lin, CPMinus.pos (.tens P Q)) sel'') hr₂ f₂')
                                (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                          | here _ =>
                              refine cProv_step (.rdr (.here Δ) hlin (.tensR spL spR f₁ f₂))
                                (fun S' hS' ↦ ?_)
                              rcases List.mem_append.mp hS' with hS' | hS'
                              · exact cProv_of_cProvN (hp₁ S' hS')
                              · exact cProv_of_cProvN (hp₂ S' hS')

private theorem cProv_binary_dispatch (hMin : sig.IsLinMinimal)
    {Γ Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    {S₁ S₂ S : CNeutral sig PA NA}
    (spL : CtxSplit sig.unr Γ Γ₁ Γ₂) (spR : CtxSplit sig.unr Δ Δ₁ Δ₂)
    (h₁ : CProv sig S₁) (h₂ : CProv sig S₂)
    (hUnr : (∀ w : sig.Z, w ∈ sig.unr) → Γ = Γ₁ → Γ = Γ₂ → Δ = Δ₁ → Δ = Δ₂ →
      ∀ n₁ n₂, CProvN sig n₁ S₁ → CProvN sig n₂ S₂ → CProv sig S)
    (hLin : sig.lin ∉ sig.unr →
      ∀ n₁ n₂, CProvN sig n₁ S₁ → CProvN sig n₂ S₂ → CProv sig S) :
    CProv sig S := by
  rcases (cProvN_iff_cProv _).mpr h₁ with ⟨n₁, d₁⟩
  rcases (cProvN_iff_cProv _).mpr h₂ with ⟨n₂, d₂⟩
  by_cases hlin : sig.lin ∈ sig.unr
  · have hAll : ∀ w : sig.Z, w ∈ sig.unr := fun w ↦ sig.unr_upward (hMin w) hlin
    rcases ctxSplit_eqs_of_allUnr hAll spL with ⟨hL₁, hL₂⟩
    rcases ctxSplit_eqs_of_allUnr hAll spR with ⟨hR₁, hR₂⟩
    exact hUnr hAll hL₁ hL₂ hR₁ hR₂ n₁ n₂ d₁ d₂
  · exact hLin hlin n₁ n₂ d₁ d₂

/-- Focused admissibility of `tensR` on `CProv`. -/
public theorem cProv_tensR (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    {Γ Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)} {P Q : CPos sig.Z PA NA}
    (spL : CtxSplit sig.unr Γ Γ₁ Γ₂) (spR : CtxSplit sig.unr Δ Δ₁ Δ₂)
    (h₁ : CProv sig ⟨Γ₁, (sig.lin, .pos P) :: Δ₁⟩)
    (h₂ : CProv sig ⟨Γ₂, (sig.lin, .pos Q) :: Δ₂⟩) :
    CProv sig ⟨Γ, (sig.lin, .pos (.tens P Q)) :: Δ⟩ :=
  cProv_binary_dispatch hMin spL spR h₁ h₂
    (fun hAll hL₁ hL₂ hR₁ hR₂ n₁ n₂ d₁ d₂ ↦ by
      subst hL₁; subst hL₂; subst hR₁; subst hR₂
      exact cProv_tensR_allUnr hTop hAll P Q (n₁ + n₂) n₁ n₂ rfl d₁ d₂)
    (fun hlin n₁ n₂ d₁ d₂ ↦ cProv_tensR_lin hMin hTop hlin P Q (n₁ + n₂) n₁ n₂ rfl spL spR d₁ d₂)

private theorem cProv_parL_allUnr (hTop : sig.IsUnrTop)
    (hAll : ∀ w : sig.Z, w ∈ sig.unr) (N M : CNeg sig.Z PA NA) :
    ∀ k n₁ n₂, n₁ + n₂ = k →
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)},
        CProvN sig n₁ ⟨(sig.lin, .neg N) :: Γ, Δ⟩ →
        CProvN sig n₂ ⟨(sig.lin, .neg M) :: Γ, Δ⟩ →
        CProv sig ⟨(sig.lin, .neg (.par N M)) :: Γ, Δ⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro n₁ n₂ hk Γ Δ d₁ d₂
      have solve₁ : ∀ {n₁₀ : ℕ} (hlt : n₁₀ < n₁) {ps : List (CNeutral sig PA NA)},
          (∀ S ∈ ps, CProvN sig n₁₀ S) →
          ∀ {S'}, (∃ Γe Δe, S' = ⟨(sig.lin, .neg (.par N M)) :: (Γ ++ Γe), Δ ++ Δe⟩ ∧
            ⟨(sig.lin, .neg N) :: (Γ ++ Γe), Δ ++ Δe⟩ ∈ ps) → CProv sig S' := by
        intro n₁₀ hlt ps hps S' ⟨Γe, Δe, hEq, hm⟩
        subst hEq
        have d₂w : CProvN sig n₂ ⟨(sig.lin, .neg M) :: (Γ ++ Γe), Δ ++ Δe⟩ :=
          cProvN_perm_lr (List.Perm.cons _ List.perm_append_comm) List.perm_append_comm
            (cProvN_weakR_list hTop (fun y _ ↦ hAll y.1)
              (cProvN_perm_lr List.perm_middle (List.Perm.refl _)
                (cProvN_weakL_list hTop (fun x _ ↦ hAll x.1) d₂)))
        exact ih (n₁₀ + n₂) (by omega) n₁₀ n₂ rfl (hps _ hm) d₂w
      have solve₂ : ∀ {n₂₀ : ℕ} (hlt : n₂₀ < n₂) {ps : List (CNeutral sig PA NA)},
          (∀ S ∈ ps, CProvN sig n₂₀ S) →
          ∀ {S'}, (∃ Γe Δe, S' = ⟨(sig.lin, .neg (.par N M)) :: (Γ ++ Γe), Δ ++ Δe⟩ ∧
            ⟨(sig.lin, .neg M) :: (Γ ++ Γe), Δ ++ Δe⟩ ∈ ps) → CProv sig S' := by
        intro n₂₀ hlt ps hps S' ⟨Γe, Δe, hEq, hm⟩
        subst hEq
        have d₁w : CProvN sig n₁ ⟨(sig.lin, .neg N) :: (Γ ++ Γe), Δ ++ Δe⟩ :=
          cProvN_perm_lr (List.Perm.cons _ List.perm_append_comm) List.perm_append_comm
            (cProvN_weakR_list hTop (fun y _ ↦ hAll y.1)
              (cProvN_perm_lr List.perm_middle (List.Perm.refl _)
                (cProvN_weakL_list hTop (fun x _ ↦ hAll x.1) d₁)))
        exact ih (n₁ + n₂₀) (by omega) n₁ n₂₀ rfl d₁w (hps _ hm)
      cases d₁ with
      | mono h₁ => exact ih _ (by omega) _ _ rfl h₁ d₂
      | @step n₁₀ _ r₁ hp₁ =>
          cases r₁ with
          | rdr _ hr _ => exact absurd (hAll _) hr
          | rdl _ hr _ => exact absurd (hAll _) hr
          | udr mem hu f₁ =>
              rcases cFocusR_replaceNegL_allUnr hAll N (.par N M) f₁ with ⟨f₁', hf₁'⟩
              exact cProv_step (.udr mem hu f₁')
                (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
          | udl mem hu f₁ =>
              cases mem with
              | there _ mem' =>
                  rcases cFocusL_replaceNegL_allUnr hAll N (.par N M) f₁ with ⟨f₁', hf₁'⟩
                  exact cProv_step (.udl (.there (sig.lin, CNPlus.neg (.par N M)) mem') hu f₁')
                    (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
              | here _ =>
                  cases d₂ with
                  | mono h₂ => exact ih _ (by omega) _ _ rfl (.step (.udl (.here Γ) hu f₁) hp₁) h₂
                  | @step n₂₀ _ r₂ hp₂ =>
                      cases r₂ with
                      | rdr _ hr _ => exact absurd (hAll _) hr
                      | rdl _ hr _ => exact absurd (hAll _) hr
                      | udr mem₂ hu₂ f₂ =>
                          rcases cFocusR_replaceNegL_allUnr hAll M (.par N M) f₂ with ⟨f₂', hf₂'⟩
                          exact cProv_step (.udr mem₂ hu₂ f₂')
                            (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                      | udl mem₂ hu₂ f₂ =>
                          cases mem₂ with
                          | there _ mem₂' =>
                              rcases cFocusL_replaceNegL_allUnr hAll M (.par N M) f₂ with
                                ⟨f₂', hf₂'⟩
                              exact cProv_step
                                (.udl (.there (sig.lin, CNPlus.neg (.par N M)) mem₂') hu₂ f₂')
                                (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                          | here _ =>
                              rcases cFocusL_replaceNegL_allUnr hAll N (.par N M) f₁ with
                                ⟨f₁', hf₁'⟩
                              rcases cFocusL_replaceNegL_allUnr hAll M (.par N M) f₂ with
                                ⟨f₂', hf₂'⟩
                              refine cProv_step (.udl (.here Γ) hu
                                (.parL (CtxSplit.ofAllUnr (fun x _ ↦ hAll x.1))
                                  (CtxSplit.ofAllUnr (fun y _ ↦ hAll y.1)) f₁' f₂'))
                                (fun S' hS' ↦ ?_)
                              rcases List.mem_append.mp hS' with hS' | hS'
                              · exact solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS')
                              · exact solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS')

private theorem cProv_parL_lin (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    (hlin : sig.lin ∉ sig.unr) (N M : CNeg sig.Z PA NA) :
    ∀ k n₁ n₂, n₁ + n₂ = k →
      ∀ {Γ Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)}
        {Δ Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)},
        CtxSplit sig.unr Γ Γ₁ Γ₂ → CtxSplit sig.unr Δ Δ₁ Δ₂ →
        CProvN sig n₁ ⟨(sig.lin, .neg N) :: Γ₁, Δ₁⟩ →
        CProvN sig n₂ ⟨(sig.lin, .neg M) :: Γ₂, Δ₂⟩ →
        CProv sig ⟨(sig.lin, .neg (.par N M)) :: Γ, Δ⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro n₁ n₂ hk Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ spL spR d₁ d₂
      have solve₁ : ∀ {n₁₀ : ℕ} (hlt : n₁₀ < n₁) {ps : List (CNeutral sig PA NA)},
          (∀ S ∈ ps, CProvN sig n₁₀ S) →
          ∀ {S'}, SubstLinLPrem sig N (.par N M) Γ₂ Δ₂ ps S' → CProv sig S' := by
        intro n₁₀ hlt ps hps S' hS'
        rcases hS' with hm | ⟨Γ₁', Δ₁', Γw, Δw, Γ₀, hUwL, hUwR, hEq, ⟨spL'⟩, ⟨spR'⟩, hm⟩
        · exact cProv_of_cProvN (hps S' hm)
        · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
          have d₂w : CProvN sig n₂ ⟨(sig.lin, .neg M) :: (Γ₂ ++ Γw), Δ₂ ++ Δw⟩ :=
            cProvN_perm_lr (List.Perm.cons _ List.perm_append_comm) List.perm_append_comm
              (cProvN_weakR_list hTop hUwR
                (cProvN_perm_lr List.perm_middle (List.Perm.refl _)
                  (cProvN_weakL_list hTop hUwL d₂)))
          exact ih (n₁₀ + n₂) (by omega) n₁₀ n₂ rfl spL' spR' (hps _ hm) d₂w
      have solve₂ : ∀ {n₂₀ : ℕ} (hlt : n₂₀ < n₂) {ps : List (CNeutral sig PA NA)},
          (∀ S ∈ ps, CProvN sig n₂₀ S) →
          ∀ {S'}, SubstLinLPrem sig M (.par N M) Γ₁ Δ₁ ps S' → CProv sig S' := by
        intro n₂₀ hlt ps hps S' hS'
        rcases hS' with hm | ⟨Γ₂', Δ₂', Γw, Δw, Γ₀, hUwL, hUwR, hEq, ⟨spL'⟩, ⟨spR'⟩, hm⟩
        · exact cProv_of_cProvN (hps S' hm)
        · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
          have d₁w : CProvN sig n₁ ⟨(sig.lin, .neg N) :: (Γ₁ ++ Γw), Δ₁ ++ Δw⟩ :=
            cProvN_perm_lr (List.Perm.cons _ List.perm_append_comm) List.perm_append_comm
              (cProvN_weakR_list hTop hUwR
                (cProvN_perm_lr List.perm_middle (List.Perm.refl _)
                  (cProvN_weakL_list hTop hUwL d₁)))
          exact ih (n₁ + n₂₀) (by omega) n₁ n₂₀ rfl spL'.comm spR'.comm d₁w (hps _ hm)
      cases d₁ with
      | mono h₁ => exact ih _ (by omega) _ _ rfl spL spR h₁ d₂
      | @step n₁₀ _ r₁ hp₁ =>
          cases r₁ with
          | rdr sel hr f₁ =>
              rcases ctxSplit_select_left spR sel hr with ⟨Δ', ⟨sel'⟩, ⟨spR'⟩⟩
              rcases cFocusR_substLinL hMin hlin N (.par N M) spL spR' f₁ with ⟨f₁', hf₁'⟩
              exact cProv_step (.rdr sel' hr f₁')
                (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
          | udr mem hu f₁ =>
              rcases cFocusR_substLinL hMin hlin N (.par N M) spL spR f₁ with ⟨f₁', hf₁'⟩
              exact cProv_step (.udr (spR.memLeft mem) hu f₁')
                (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
          | udl mem hu f₁ =>
              cases mem with
              | here _ => exact absurd hu hlin
              | there _ mem' =>
                  rcases cFocusL_substLinL hMin hlin N (.par N M) spL spR f₁ with ⟨f₁', hf₁'⟩
                  exact cProv_step
                    (.udl (.there (sig.lin, CNPlus.neg (.par N M)) (spL.memLeft mem')) hu f₁')
                    (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
          | rdl sel hr f₁ =>
              cases sel with
              | there _ sel' =>
                  rcases ctxSplit_select_left spL sel' hr with ⟨Γ', ⟨sel''⟩, ⟨spL'⟩⟩
                  rcases cFocusL_substLinL hMin hlin N (.par N M) spL' spR f₁ with ⟨f₁', hf₁'⟩
                  exact cProv_step (.rdl (.there (sig.lin, CNPlus.neg (.par N M)) sel'') hr f₁')
                    (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
              | here _ =>
                  cases d₂ with
                  | mono h₂ =>
                      exact ih _ (by omega) _ _ rfl spL spR (.step (.rdl (.here Γ₁) hr f₁) hp₁) h₂
                  | @step n₂₀ _ r₂ hp₂ =>
                      cases r₂ with
                      | rdr sel₂ hr₂ f₂ =>
                          rcases ctxSplit_select_right spR sel₂ hr₂ with ⟨Δ', ⟨sel'⟩, ⟨spR'⟩⟩
                          rcases cFocusR_substLinL hMin hlin M (.par N M) spL.comm spR'.comm f₂
                            with ⟨f₂', hf₂'⟩
                          exact cProv_step (.rdr sel' hr₂ f₂')
                            (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                      | udr mem₂ hu₂ f₂ =>
                          rcases cFocusR_substLinL hMin hlin M (.par N M) spL.comm spR.comm f₂
                            with ⟨f₂', hf₂'⟩
                          exact cProv_step (.udr (spR.memRight mem₂) hu₂ f₂')
                            (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                      | udl mem₂ hu₂ f₂ =>
                          cases mem₂ with
                          | here _ => exact absurd hu₂ hlin
                          | there _ mem₂' =>
                              rcases cFocusL_substLinL hMin hlin M (.par N M) spL.comm spR.comm f₂
                                with ⟨f₂', hf₂'⟩
                              exact cProv_step
                                (.udl (.there (sig.lin, CNPlus.neg (.par N M)) (spL.memRight mem₂'))
                                  hu₂ f₂')
                                (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                      | rdl sel₂ hr₂ f₂ =>
                          cases sel₂ with
                          | there _ sel₂' =>
                              rcases ctxSplit_select_right spL sel₂' hr₂ with ⟨Γ', ⟨sel''⟩, ⟨spL'⟩⟩
                              rcases cFocusL_substLinL hMin hlin M (.par N M) spL'.comm spR.comm f₂
                                with ⟨f₂', hf₂'⟩
                              exact cProv_step
                                (.rdl (.there (sig.lin, CNPlus.neg (.par N M)) sel'') hr₂ f₂')
                                (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                          | here _ =>
                              refine cProv_step (.rdl (.here Γ) hlin (.parL spL spR f₁ f₂))
                                (fun S' hS' ↦ ?_)
                              rcases List.mem_append.mp hS' with hS' | hS'
                              · exact cProv_of_cProvN (hp₁ S' hS')
                              · exact cProv_of_cProvN (hp₂ S' hS')

/-- Focused admissibility of `parL` on `CProv`. -/
public theorem cProv_parL (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    {Γ Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)} {N M : CNeg sig.Z PA NA}
    (spL : CtxSplit sig.unr Γ Γ₁ Γ₂) (spR : CtxSplit sig.unr Δ Δ₁ Δ₂)
    (h₁ : CProv sig ⟨(sig.lin, .neg N) :: Γ₁, Δ₁⟩)
    (h₂ : CProv sig ⟨(sig.lin, .neg M) :: Γ₂, Δ₂⟩) :
    CProv sig ⟨(sig.lin, .neg (.par N M)) :: Γ, Δ⟩ :=
  cProv_binary_dispatch hMin spL spR h₁ h₂
    (fun hAll hL₁ hL₂ hR₁ hR₂ n₁ n₂ d₁ d₂ ↦ by
      subst hL₁; subst hL₂; subst hR₁; subst hR₂
      exact cProv_parL_allUnr hTop hAll N M (n₁ + n₂) n₁ n₂ rfl d₁ d₂)
    (fun hlin n₁ n₂ d₁ d₂ ↦ cProv_parL_lin hMin hTop hlin N M (n₁ + n₂) n₁ n₂ rfl spL spR d₁ d₂)

private theorem cProv_impL_allUnr (hTop : sig.IsUnrTop)
    (hAll : ∀ w : sig.Z, w ∈ sig.unr) (P : CPos sig.Z PA NA) (M : CNeg sig.Z PA NA) :
    ∀ k n₁ n₂, n₁ + n₂ = k →
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)},
        CProvN sig n₁ ⟨Γ, (sig.lin, .pos P) :: Δ⟩ →
        CProvN sig n₂ ⟨(sig.lin, .neg M) :: Γ, Δ⟩ →
        CProv sig ⟨(sig.lin, .neg (.imp P M)) :: Γ, Δ⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro n₁ n₂ hk Γ Δ d₁ d₂
      have solve₁ : ∀ {n₁₀ : ℕ} (hlt : n₁₀ < n₁) {ps : List (CNeutral sig PA NA)},
          (∀ S ∈ ps, CProvN sig n₁₀ S) →
          ∀ {S'}, (∃ Γe Δe, S' = ⟨(sig.lin, .neg (.imp P M)) :: (Γ ++ Γe), Δ ++ Δe⟩ ∧
            ⟨Γ ++ Γe, (sig.lin, .pos P) :: (Δ ++ Δe)⟩ ∈ ps) → CProv sig S' := by
        intro n₁₀ hlt ps hps S' ⟨Γe, Δe, hEq, hm⟩
        subst hEq
        have d₂w : CProvN sig n₂ ⟨(sig.lin, .neg M) :: (Γ ++ Γe), Δ ++ Δe⟩ :=
          cProvN_perm_lr (List.Perm.cons _ List.perm_append_comm) List.perm_append_comm
            (cProvN_weakR_list hTop (fun y _ ↦ hAll y.1)
              (cProvN_perm_lr List.perm_middle (List.Perm.refl _)
                (cProvN_weakL_list hTop (fun x _ ↦ hAll x.1) d₂)))
        exact ih (n₁₀ + n₂) (by omega) n₁₀ n₂ rfl (hps _ hm) d₂w
      have solve₂ : ∀ {n₂₀ : ℕ} (hlt : n₂₀ < n₂) {ps : List (CNeutral sig PA NA)},
          (∀ S ∈ ps, CProvN sig n₂₀ S) →
          ∀ {S'}, (∃ Γe Δe, S' = ⟨(sig.lin, .neg (.imp P M)) :: (Γ ++ Γe), Δ ++ Δe⟩ ∧
            ⟨(sig.lin, .neg M) :: (Γ ++ Γe), Δ ++ Δe⟩ ∈ ps) → CProv sig S' := by
        intro n₂₀ hlt ps hps S' ⟨Γe, Δe, hEq, hm⟩
        subst hEq
        have d₁w : CProvN sig n₁ ⟨Γ ++ Γe, (sig.lin, .pos P) :: (Δ ++ Δe)⟩ :=
          cProvN_perm_lr List.perm_append_comm (List.Perm.cons _ List.perm_append_comm)
            (cProvN_weakL_list hTop (fun x _ ↦ hAll x.1)
              (cProvN_perm_lr (List.Perm.refl _) List.perm_middle
                (cProvN_weakR_list hTop (fun y _ ↦ hAll y.1) d₁)))
        exact ih (n₁ + n₂₀) (by omega) n₁ n₂₀ rfl d₁w (hps _ hm)
      cases d₁ with
      | mono h₁ => exact ih _ (by omega) _ _ rfl h₁ d₂
      | @step n₁₀ _ r₁ hp₁ =>
          cases r₁ with
          | rdr _ hr _ => exact absurd (hAll _) hr
          | rdl _ hr _ => exact absurd (hAll _) hr
          | udl mem hu f₁ =>
              rcases cFocusL_replacePosRToNegL_allUnr hAll P (.imp P M) f₁ with ⟨f₁', hf₁'⟩
              exact cProv_step (.udl (.there (sig.lin, CNPlus.neg (.imp P M)) mem) hu f₁')
                (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
          | udr mem hu f₁ =>
              cases mem with
              | there _ mem' =>
                  rcases cFocusR_replacePosRToNegL_allUnr hAll P (.imp P M) f₁ with ⟨f₁', hf₁'⟩
                  exact cProv_step (.udr mem' hu f₁')
                    (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
              | here _ =>
                  cases d₂ with
                  | mono h₂ => exact ih _ (by omega) _ _ rfl (.step (.udr (.here Δ) hu f₁) hp₁) h₂
                  | @step n₂₀ _ r₂ hp₂ =>
                      cases r₂ with
                      | rdr _ hr _ => exact absurd (hAll _) hr
                      | rdl _ hr _ => exact absurd (hAll _) hr
                      | udr mem₂ hu₂ f₂ =>
                          rcases cFocusR_replaceNegL_allUnr hAll M (.imp P M) f₂ with ⟨f₂', hf₂'⟩
                          exact cProv_step (.udr mem₂ hu₂ f₂')
                            (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                      | udl mem₂ hu₂ f₂ =>
                          cases mem₂ with
                          | there _ mem₂' =>
                              rcases cFocusL_replaceNegL_allUnr hAll M (.imp P M) f₂ with
                                ⟨f₂', hf₂'⟩
                              exact cProv_step
                                (.udl (.there (sig.lin, CNPlus.neg (.imp P M)) mem₂') hu₂ f₂')
                                (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                          | here _ =>
                              rcases cFocusR_replacePosRToNegL_allUnr hAll P (.imp P M) f₁ with
                                ⟨f₁', hf₁'⟩
                              rcases cFocusL_replaceNegL_allUnr hAll M (.imp P M) f₂ with
                                ⟨f₂', hf₂'⟩
                              refine cProv_step (.udl (.here Γ) hu
                                (.impL (CtxSplit.ofAllUnr (fun x _ ↦ hAll x.1))
                                  (CtxSplit.ofAllUnr (fun y _ ↦ hAll y.1)) f₁' f₂'))
                                (fun S' hS' ↦ ?_)
                              rcases List.mem_append.mp hS' with hS' | hS'
                              · exact solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS')
                              · exact solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS')

private theorem cProv_impL_lin (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    (hlin : sig.lin ∉ sig.unr) (P : CPos sig.Z PA NA) (M : CNeg sig.Z PA NA) :
    ∀ k n₁ n₂, n₁ + n₂ = k →
      ∀ {Γ Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)}
        {Δ Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)},
        CtxSplit sig.unr Γ Γ₁ Γ₂ → CtxSplit sig.unr Δ Δ₁ Δ₂ →
        CProvN sig n₁ ⟨Γ₁, (sig.lin, .pos P) :: Δ₁⟩ →
        CProvN sig n₂ ⟨(sig.lin, .neg M) :: Γ₂, Δ₂⟩ →
        CProv sig ⟨(sig.lin, .neg (.imp P M)) :: Γ, Δ⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro n₁ n₂ hk Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ spL spR d₁ d₂
      have solve₁ : ∀ {n₁₀ : ℕ} (hlt : n₁₀ < n₁) {ps : List (CNeutral sig PA NA)},
          (∀ S ∈ ps, CProvN sig n₁₀ S) →
          ∀ {S'}, SubstLinRToLPrem sig P (.imp P M) Γ₂ Δ₂ ps S' → CProv sig S' := by
        intro n₁₀ hlt ps hps S' hS'
        rcases hS' with hm | ⟨Γ₁', Δ₁', Γw, Δw, Γ₀, hUwL, hUwR, hEq, ⟨spL'⟩, ⟨spR'⟩, hm⟩
        · exact cProv_of_cProvN (hps S' hm)
        · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
          have d₂w : CProvN sig n₂ ⟨(sig.lin, .neg M) :: (Γ₂ ++ Γw), Δ₂ ++ Δw⟩ :=
            cProvN_perm_lr (List.Perm.cons _ List.perm_append_comm) List.perm_append_comm
              (cProvN_weakR_list hTop hUwR
                (cProvN_perm_lr List.perm_middle (List.Perm.refl _)
                  (cProvN_weakL_list hTop hUwL d₂)))
          exact ih (n₁₀ + n₂) (by omega) n₁₀ n₂ rfl spL' spR' (hps _ hm) d₂w
      have solve₂ : ∀ {n₂₀ : ℕ} (hlt : n₂₀ < n₂) {ps : List (CNeutral sig PA NA)},
          (∀ S ∈ ps, CProvN sig n₂₀ S) →
          ∀ {S'}, SubstLinLPrem sig M (.imp P M) Γ₁ Δ₁ ps S' → CProv sig S' := by
        intro n₂₀ hlt ps hps S' hS'
        rcases hS' with hm | ⟨Γ₂', Δ₂', Γw, Δw, Γ₀, hUwL, hUwR, hEq, ⟨spL'⟩, ⟨spR'⟩, hm⟩
        · exact cProv_of_cProvN (hps S' hm)
        · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
          have d₁w : CProvN sig n₁ ⟨Γ₁ ++ Γw, (sig.lin, .pos P) :: (Δ₁ ++ Δw)⟩ :=
            cProvN_perm_lr List.perm_append_comm (List.Perm.cons _ List.perm_append_comm)
              (cProvN_weakL_list hTop hUwL
                (cProvN_perm_lr (List.Perm.refl _) List.perm_middle
                  (cProvN_weakR_list hTop hUwR d₁)))
          exact ih (n₁ + n₂₀) (by omega) n₁ n₂₀ rfl spL'.comm spR'.comm d₁w (hps _ hm)
      cases d₁ with
      | mono h₁ => exact ih _ (by omega) _ _ rfl spL spR h₁ d₂
      | @step n₁₀ _ r₁ hp₁ =>
          cases r₁ with
          | rdl sel hr f₁ =>
              rcases ctxSplit_select_left spL sel hr with ⟨Γ', ⟨sel'⟩, ⟨spL'⟩⟩
              rcases cFocusL_substLinRToL hMin hlin P (.imp P M) spL' spR f₁ with ⟨f₁', hf₁'⟩
              exact cProv_step (.rdl (.there (sig.lin, CNPlus.neg (.imp P M)) sel') hr f₁')
                (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
          | udl mem hu f₁ =>
              rcases cFocusL_substLinRToL hMin hlin P (.imp P M) spL spR f₁ with ⟨f₁', hf₁'⟩
              exact cProv_step
                (.udl (.there (sig.lin, CNPlus.neg (.imp P M)) (spL.memLeft mem)) hu f₁')
                (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
          | udr mem hu f₁ =>
              cases mem with
              | here _ => exact absurd hu hlin
              | there _ mem' =>
                  rcases cFocusR_substLinRToL hMin hlin P (.imp P M) spL spR f₁ with ⟨f₁', hf₁'⟩
                  exact cProv_step (.udr (spR.memLeft mem') hu f₁')
                    (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
          | rdr sel hr f₁ =>
              cases sel with
              | there _ sel' =>
                  rcases ctxSplit_select_left spR sel' hr with ⟨Δ', ⟨sel''⟩, ⟨spR'⟩⟩
                  rcases cFocusR_substLinRToL hMin hlin P (.imp P M) spL spR' f₁ with ⟨f₁', hf₁'⟩
                  exact cProv_step (.rdr sel'' hr f₁')
                    (fun S' hS' ↦ solve₁ (Nat.lt_succ_self _) hp₁ (hf₁' S' hS'))
              | here _ =>
                  cases d₂ with
                  | mono h₂ =>
                      exact ih _ (by omega) _ _ rfl spL spR (.step (.rdr (.here Δ₁) hr f₁) hp₁) h₂
                  | @step n₂₀ _ r₂ hp₂ =>
                      cases r₂ with
                      | rdr sel₂ hr₂ f₂ =>
                          rcases ctxSplit_select_right spR sel₂ hr₂ with ⟨Δ', ⟨sel'⟩, ⟨spR'⟩⟩
                          rcases cFocusR_substLinL hMin hlin M (.imp P M) spL.comm spR'.comm f₂
                            with ⟨f₂', hf₂'⟩
                          exact cProv_step (.rdr sel' hr₂ f₂')
                            (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                      | udr mem₂ hu₂ f₂ =>
                          rcases cFocusR_substLinL hMin hlin M (.imp P M) spL.comm spR.comm f₂
                            with ⟨f₂', hf₂'⟩
                          exact cProv_step (.udr (spR.memRight mem₂) hu₂ f₂')
                            (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                      | udl mem₂ hu₂ f₂ =>
                          cases mem₂ with
                          | here _ => exact absurd hu₂ hlin
                          | there _ mem₂' =>
                              rcases cFocusL_substLinL hMin hlin M (.imp P M) spL.comm spR.comm f₂
                                with ⟨f₂', hf₂'⟩
                              exact cProv_step
                                (.udl (.there (sig.lin, CNPlus.neg (.imp P M)) (spL.memRight mem₂'))
                                  hu₂ f₂')
                                (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                      | rdl sel₂ hr₂ f₂ =>
                          cases sel₂ with
                          | there _ sel₂' =>
                              rcases ctxSplit_select_right spL sel₂' hr₂ with ⟨Γ', ⟨sel''⟩, ⟨spL'⟩⟩
                              rcases cFocusL_substLinL hMin hlin M (.imp P M) spL'.comm spR.comm f₂
                                with ⟨f₂', hf₂'⟩
                              exact cProv_step
                                (.rdl (.there (sig.lin, CNPlus.neg (.imp P M)) sel'') hr₂ f₂')
                                (fun S' hS' ↦ solve₂ (Nat.lt_succ_self _) hp₂ (hf₂' S' hS'))
                          | here _ =>
                              refine cProv_step (.rdl (.here Γ) hlin (.impL spL spR f₁ f₂))
                                (fun S' hS' ↦ ?_)
                              rcases List.mem_append.mp hS' with hS' | hS'
                              · exact cProv_of_cProvN (hp₁ S' hS')
                              · exact cProv_of_cProvN (hp₂ S' hS')

/-- Focused admissibility of `impL` on `CProv`. -/
public theorem cProv_impL (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    {Γ Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    {P : CPos sig.Z PA NA} {M : CNeg sig.Z PA NA}
    (spL : CtxSplit sig.unr Γ Γ₁ Γ₂) (spR : CtxSplit sig.unr Δ Δ₁ Δ₂)
    (h₁ : CProv sig ⟨Γ₁, (sig.lin, .pos P) :: Δ₁⟩)
    (h₂ : CProv sig ⟨(sig.lin, .neg M) :: Γ₂, Δ₂⟩) :
    CProv sig ⟨(sig.lin, .neg (.imp P M)) :: Γ, Δ⟩ :=
  cProv_binary_dispatch hMin spL spR h₁ h₂
    (fun hAll hL₁ hL₂ hR₁ hR₂ n₁ n₂ d₁ d₂ ↦ by
      subst hL₁; subst hL₂; subst hR₁; subst hR₂
      exact cProv_impL_allUnr hTop hAll P M (n₁ + n₂) n₁ n₂ rfl d₁ d₂)
    (fun hlin n₁ n₂ d₁ d₂ ↦ cProv_impL_lin hMin hTop hlin P M (n₁ + n₂) n₁ n₂ rfl spL spR d₁ d₂)

end BinarySyncRules

end Papers.arxiv_1006_3134

end
