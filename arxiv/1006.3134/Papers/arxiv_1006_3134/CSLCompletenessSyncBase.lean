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

public import Papers.arxiv_1006_3134.CSLCompletenessLift

/-!
# Same-Zone Replacement and Unary Synchronous Rules for CSL

This module provides height-preserving list weakening on `CProvN`, same-zone passive formula
replacement on focused derivations, unary synchronous rule admissibility (`plusR₁`, `plusR₂`,
`withL₁`, `withL₂`), and all-unrestricted focused replacement helpers for CSL.

## Main results

- `cProvN_weakL_list`, `cProvN_weakR_list`, `cProvN_perm_lr`: list structural helpers.
- `cProv_plusR₁`, `cProv_plusR₂`, `cProv_withL₁`, `cProv_withL₂`: unary focused rule
  admissibility.
-/

public section

namespace Papers.arxiv_1006_3134

universe u v w

section ListWeakN

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

/-- Height-preserving list left passive unrestricted weakening on `CProvN`. -/
public theorem cProvN_weakL_list (hTop : sig.IsUnrTop)
    {n : ℕ} {Γ₀ Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
    (hU : AllUnr sig.unr Γ₀) (h : CProvN sig n ⟨Γ, Δ⟩) : CProvN sig n ⟨Γ₀ ++ Γ, Δ⟩ := by
  induction Γ₀ with
  | nil => exact h
  | cons x _ ih =>
      exact cProvN_weakL hTop x.2 (hU x List.mem_cons_self)
        (ih (fun y hy ↦ hU y (List.mem_cons_of_mem _ hy)))

/-- Height-preserving list right passive unrestricted weakening on `CProvN`. -/
public theorem cProvN_weakR_list (hTop : sig.IsUnrTop)
    {n : ℕ} {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ₀ Δ : List (sig.Z × CPMinus sig.Z PA NA)}
    (hU : AllUnr sig.unr Δ₀) (h : CProvN sig n ⟨Γ, Δ⟩) : CProvN sig n ⟨Γ, Δ₀ ++ Δ⟩ := by
  induction Δ₀ with
  | nil => exact h
  | cons x _ ih =>
      exact cProvN_weakR hTop x.2 (hU x List.mem_cons_self)
        (ih (fun y hy ↦ hU y (List.mem_cons_of_mem _ hy)))

/-- Componentwise permutation invariance on `CProvN`. -/
public theorem cProvN_perm_lr {n : ℕ} {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    (hL : Γ₁.Perm Γ₂) (hR : Δ₁.Perm Δ₂)
    (h : CProvN sig n ⟨Γ₁, Δ₁⟩) : CProvN sig n ⟨Γ₂, Δ₂⟩ :=
  cProvN_perm hL hR h

end ListWeakN

/-! ### Same-zone passive replacement and unary synchronous rules -/

section SameZoneReplace

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

private def ReplaceRPrem (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (z : sig.Z) (P₁ P₂ : CPos sig.Z PA NA)
    (prems : List (CNeutral sig PA NA)) (S' : CNeutral sig PA NA) : Prop :=
  S' ∈ prems ∨
  ∃ Δ₀, S'.right = (z, .pos P₂) :: Δ₀ ∧ ⟨S'.left, (z, .pos P₁) :: Δ₀⟩ ∈ prems

private theorem replaceRPrem_mono {z : sig.Z} {P₁ P₂ : CPos sig.Z PA NA}
    {ps₁ ps₂ : List (CNeutral sig PA NA)} (hsub : ∀ S ∈ ps₁, S ∈ ps₂) {S' : CNeutral sig PA NA}
    (h : ReplaceRPrem sig z P₁ P₂ ps₁ S') : ReplaceRPrem sig z P₁ P₂ ps₂ S' :=
  h.elim (fun hm ↦ Or.inl (hsub _ hm)) (fun ⟨Δ₀, hEq, hm⟩ ↦ Or.inr ⟨Δ₀, hEq, hsub _ hm⟩)

mutual
  private theorem cFocusR_replacePosR {z : sig.Z} (P₁ P₂ : CPos sig.Z PA NA) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {R : CPos sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (d : CFocusR sig Γ R ((z, .pos P₁) :: Δ)),
        ∃ d' : CFocusR sig Γ R ((z, .pos P₂) :: Δ),
          ∀ S' ∈ d'.premises, ReplaceRPrem sig z P₁ P₂ d.premises S'
    | _, _, _, .pr sel hΓ hΔ =>
        ⟨.pr sel hΓ (AllUnr.cons (hΔ _ List.mem_cons_self)
          (fun x hx ↦ hΔ x (List.mem_cons_of_mem _ hx))), fun _ h ↦ nomatch h⟩
    | _, _, _, .tensR spL spR d₁ d₂ => by
        cases spR with
        | unr _ hu spR' =>
            rcases cFocusR_replacePosR P₁ P₂ d₁ with ⟨d₁', h₁⟩
            rcases cFocusR_replacePosR P₁ P₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.tensR spL (.unr (.pos P₂) hu spR') d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact replaceRPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact replaceRPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
        | left _ hr spR' =>
            rcases cFocusR_replacePosR P₁ P₂ d₁ with ⟨d₁', h₁⟩
            refine ⟨.tensR spL (.left (.pos P₂) hr spR') d₁' d₂, fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact replaceRPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact Or.inl (List.mem_append_right _ hS')
        | right _ hr spR' =>
            rcases cFocusR_replacePosR P₁ P₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.tensR spL (.right (.pos P₂) hr spR') d₁ d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact Or.inl (List.mem_append_left _ hS')
            · exact replaceRPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | _, _, _, .oneR hΓ hΔ =>
        ⟨.oneR hΓ (AllUnr.cons (hΔ _ List.mem_cons_self)
          (fun x hx ↦ hΔ x (List.mem_cons_of_mem _ hx))), fun _ h ↦ nomatch h⟩
    | _, _, _, .plusR₁ d =>
        let ⟨d', h⟩ := cFocusR_replacePosR P₁ P₂ d
        ⟨.plusR₁ d', h⟩
    | _, _, _, .plusR₂ d =>
        let ⟨d', h⟩ := cFocusR_replacePosR P₁ P₂ d
        ⟨.plusR₂ d', h⟩
    | Γ, .bang _ A, Δ, .bangR hΓ hΔ =>
        have hΔ' : ∀ y ∈ (z, CPMinus.pos P₂) :: Δ, sig.preorder.le _ y.1 := fun y hy ↦
          (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hΔ (z, CPMinus.pos P₁) List.mem_cons_self)
            (fun h ↦ hΔ y (List.mem_cons_of_mem _ h))
        ⟨.bangR hΓ hΔ', fun S' hS' ↦ by
          change S' ∈ cActivePremises sig Γ [] [A] ((z, .pos P₂) :: Δ) at hS'
          rw [cActivePremises_singleR] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          refine Or.inr ⟨Δ ++ p.2, rfl, ?_⟩
          change ⟨Γ ++ p.1, ((z, .pos P₁) :: Δ) ++ p.2⟩ ∈
            cActivePremises sig Γ [] [A] ((z, .pos P₁) :: Δ)
          rw [cActivePremises_singleR]
          exact List.mem_map_of_mem hp⟩

  private theorem cFocusL_replacePosR {z : sig.Z} (P₁ P₂ : CPos sig.Z PA NA) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {N : CNeg sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (d : CFocusL sig Γ N ((z, .pos P₁) :: Δ)),
        ∃ d' : CFocusL sig Γ N ((z, .pos P₂) :: Δ),
          ∀ S' ∈ d'.premises, ReplaceRPrem sig z P₁ P₂ d.premises S'
    | _, _, _, .nl sel hΓ hΔ => by
        cases sel with
        | there _ sel' =>
            exact ⟨.nl (.there (z, CPMinus.pos P₂) sel') hΓ
              (AllUnr.cons (hΔ _ List.mem_cons_self)
                (fun x hx ↦ hΔ x (List.mem_cons_of_mem _ hx))), fun _ h ↦ nomatch h⟩
    | _, _, _, .withL₁ d =>
        let ⟨d', h⟩ := cFocusL_replacePosR P₁ P₂ d
        ⟨.withL₁ d', h⟩
    | _, _, _, .withL₂ d =>
        let ⟨d', h⟩ := cFocusL_replacePosR P₁ P₂ d
        ⟨.withL₂ d', h⟩
    | _, _, _, .parL spL spR d₁ d₂ => by
        cases spR with
        | unr _ hu spR' =>
            rcases cFocusL_replacePosR P₁ P₂ d₁ with ⟨d₁', h₁⟩
            rcases cFocusL_replacePosR P₁ P₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.parL spL (.unr (.pos P₂) hu spR') d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact replaceRPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact replaceRPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
        | left _ hr spR' =>
            rcases cFocusL_replacePosR P₁ P₂ d₁ with ⟨d₁', h₁⟩
            refine ⟨.parL spL (.left (.pos P₂) hr spR') d₁' d₂, fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact replaceRPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact Or.inl (List.mem_append_right _ hS')
        | right _ hr spR' =>
            rcases cFocusL_replacePosR P₁ P₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.parL spL (.right (.pos P₂) hr spR') d₁ d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact Or.inl (List.mem_append_left _ hS')
            · exact replaceRPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | _, _, _, .botL hΓ hΔ =>
        ⟨.botL hΓ (AllUnr.cons (hΔ _ List.mem_cons_self)
          (fun x hx ↦ hΔ x (List.mem_cons_of_mem _ hx))), fun _ h ↦ nomatch h⟩
    | _, _, _, .impL spL spR d₁ d₂ => by
        cases spR with
        | unr _ hu spR' =>
            rcases cFocusR_replacePosR P₁ P₂ d₁ with ⟨d₁', h₁⟩
            rcases cFocusL_replacePosR P₁ P₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.impL spL (.unr (.pos P₂) hu spR') d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact replaceRPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact replaceRPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
        | left _ hr spR' =>
            rcases cFocusR_replacePosR P₁ P₂ d₁ with ⟨d₁', h₁⟩
            refine ⟨.impL spL (.left (.pos P₂) hr spR') d₁' d₂, fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact replaceRPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact Or.inl (List.mem_append_right _ hS')
        | right _ hr spR' =>
            rcases cFocusL_replacePosR P₁ P₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.impL spL (.right (.pos P₂) hr spR') d₁ d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact Or.inl (List.mem_append_left _ hS')
            · exact replaceRPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | Γ, .qmark _ A, Δ, .qmarkL hΓ hΔ =>
        have hΔ' : ∀ y ∈ (z, CPMinus.pos P₂) :: Δ, sig.preorder.le _ y.1 := fun y hy ↦
          (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hΔ (z, CPMinus.pos P₁) List.mem_cons_self)
            (fun h ↦ hΔ y (List.mem_cons_of_mem _ h))
        ⟨.qmarkL hΓ hΔ', fun S' hS' ↦ by
          change S' ∈ cActivePremises sig Γ [A] [] ((z, .pos P₂) :: Δ) at hS'
          rw [cActivePremises_singleL] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          refine Or.inr ⟨Δ ++ p.2, rfl, ?_⟩
          change ⟨Γ ++ p.1, ((z, .pos P₁) :: Δ) ++ p.2⟩ ∈
            cActivePremises sig Γ [A] [] ((z, .pos P₁) :: Δ)
          rw [cActivePremises_singleL]
          exact List.mem_map_of_mem hp⟩
end

private def ReplaceLPrem (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (z : sig.Z) (N₁ N₂ : CNeg sig.Z PA NA)
    (prems : List (CNeutral sig PA NA)) (S' : CNeutral sig PA NA) : Prop :=
  S' ∈ prems ∨
  ∃ Γ₀, S'.left = (z, .neg N₂) :: Γ₀ ∧ ⟨(z, .neg N₁) :: Γ₀, S'.right⟩ ∈ prems

private theorem replaceLPrem_mono {z : sig.Z} {N₁ N₂ : CNeg sig.Z PA NA}
    {ps₁ ps₂ : List (CNeutral sig PA NA)} (hsub : ∀ S ∈ ps₁, S ∈ ps₂) {S' : CNeutral sig PA NA}
    (h : ReplaceLPrem sig z N₁ N₂ ps₁ S') : ReplaceLPrem sig z N₁ N₂ ps₂ S' :=
  h.elim (fun hm ↦ Or.inl (hsub _ hm)) (fun ⟨Γ₀, hEq, hm⟩ ↦ Or.inr ⟨Γ₀, hEq, hsub _ hm⟩)

mutual
  private theorem cFocusR_replaceNegL {z : sig.Z} (N₁ N₂ : CNeg sig.Z PA NA) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {P : CPos sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (d : CFocusR sig ((z, .neg N₁) :: Γ) P Δ),
        ∃ d' : CFocusR sig ((z, .neg N₂) :: Γ) P Δ,
          ∀ S' ∈ d'.premises, ReplaceLPrem sig z N₁ N₂ d.premises S'
    | _, _, _, .pr sel hΓ hΔ => by
        cases sel with
        | there _ sel' =>
            exact ⟨.pr (.there (z, CNPlus.neg N₂) sel')
              (AllUnr.cons (hΓ _ List.mem_cons_self)
                (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx))) hΔ, fun _ h ↦ nomatch h⟩
    | _, _, _, .tensR spL spR d₁ d₂ => by
        cases spL with
        | unr _ hu spL' =>
            rcases cFocusR_replaceNegL N₁ N₂ d₁ with ⟨d₁', h₁⟩
            rcases cFocusR_replaceNegL N₁ N₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.tensR (.unr (.neg N₂) hu spL') spR d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact replaceLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact replaceLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
        | left _ hr spL' =>
            rcases cFocusR_replaceNegL N₁ N₂ d₁ with ⟨d₁', h₁⟩
            refine ⟨.tensR (.left (.neg N₂) hr spL') spR d₁' d₂, fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact replaceLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact Or.inl (List.mem_append_right _ hS')
        | right _ hr spL' =>
            rcases cFocusR_replaceNegL N₁ N₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.tensR (.right (.neg N₂) hr spL') spR d₁ d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact Or.inl (List.mem_append_left _ hS')
            · exact replaceLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | _, _, _, .oneR hΓ hΔ =>
        ⟨.oneR (AllUnr.cons (hΓ _ List.mem_cons_self)
          (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx))) hΔ, fun _ h ↦ nomatch h⟩
    | _, _, _, .plusR₁ d =>
        let ⟨d', h⟩ := cFocusR_replaceNegL N₁ N₂ d
        ⟨.plusR₁ d', h⟩
    | _, _, _, .plusR₂ d =>
        let ⟨d', h⟩ := cFocusR_replaceNegL N₁ N₂ d
        ⟨.plusR₂ d', h⟩
    | Γ, .bang _ A, Δ, .bangR hΓ hΔ =>
        have hΓ' : ∀ x ∈ (z, CNPlus.neg N₂) :: Γ, sig.preorder.le _ x.1 := fun x hx ↦
          (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hΓ (z, CNPlus.neg N₁) List.mem_cons_self)
            (fun h ↦ hΓ x (List.mem_cons_of_mem _ h))
        ⟨.bangR hΓ' hΔ, fun S' hS' ↦ by
          change S' ∈ cActivePremises sig ((z, .neg N₂) :: Γ) [] [A] Δ at hS'
          rw [cActivePremises_singleR] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          refine Or.inr ⟨Γ ++ p.1, rfl, ?_⟩
          change ⟨((z, .neg N₁) :: Γ) ++ p.1, Δ ++ p.2⟩ ∈
            cActivePremises sig ((z, .neg N₁) :: Γ) [] [A] Δ
          rw [cActivePremises_singleR]
          exact List.mem_map_of_mem hp⟩

  private theorem cFocusL_replaceNegL {z : sig.Z} (N₁ N₂ : CNeg sig.Z PA NA) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {M : CNeg sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (d : CFocusL sig ((z, .neg N₁) :: Γ) M Δ),
        ∃ d' : CFocusL sig ((z, .neg N₂) :: Γ) M Δ,
          ∀ S' ∈ d'.premises, ReplaceLPrem sig z N₁ N₂ d.premises S'
    | _, _, _, .nl sel hΓ hΔ =>
        ⟨.nl sel (AllUnr.cons (hΓ _ List.mem_cons_self)
          (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx))) hΔ, fun _ h ↦ nomatch h⟩
    | _, _, _, .withL₁ d =>
        let ⟨d', h⟩ := cFocusL_replaceNegL N₁ N₂ d
        ⟨.withL₁ d', h⟩
    | _, _, _, .withL₂ d =>
        let ⟨d', h⟩ := cFocusL_replaceNegL N₁ N₂ d
        ⟨.withL₂ d', h⟩
    | _, _, _, .parL spL spR d₁ d₂ => by
        cases spL with
        | unr _ hu spL' =>
            rcases cFocusL_replaceNegL N₁ N₂ d₁ with ⟨d₁', h₁⟩
            rcases cFocusL_replaceNegL N₁ N₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.parL (.unr (.neg N₂) hu spL') spR d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact replaceLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact replaceLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
        | left _ hr spL' =>
            rcases cFocusL_replaceNegL N₁ N₂ d₁ with ⟨d₁', h₁⟩
            refine ⟨.parL (.left (.neg N₂) hr spL') spR d₁' d₂, fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact replaceLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact Or.inl (List.mem_append_right _ hS')
        | right _ hr spL' =>
            rcases cFocusL_replaceNegL N₁ N₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.parL (.right (.neg N₂) hr spL') spR d₁ d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact Or.inl (List.mem_append_left _ hS')
            · exact replaceLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | _, _, _, .botL hΓ hΔ =>
        ⟨.botL (AllUnr.cons (hΓ _ List.mem_cons_self)
          (fun x hx ↦ hΓ x (List.mem_cons_of_mem _ hx))) hΔ, fun _ h ↦ nomatch h⟩
    | _, _, _, .impL spL spR d₁ d₂ => by
        cases spL with
        | unr _ hu spL' =>
            rcases cFocusR_replaceNegL N₁ N₂ d₁ with ⟨d₁', h₁⟩
            rcases cFocusL_replaceNegL N₁ N₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.impL (.unr (.neg N₂) hu spL') spR d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact replaceLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact replaceLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
        | left _ hr spL' =>
            rcases cFocusR_replaceNegL N₁ N₂ d₁ with ⟨d₁', h₁⟩
            refine ⟨.impL (.left (.neg N₂) hr spL') spR d₁' d₂, fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact replaceLPrem_mono (fun _ ↦ List.mem_append_left _) (h₁ S' hS')
            · exact Or.inl (List.mem_append_right _ hS')
        | right _ hr spL' =>
            rcases cFocusL_replaceNegL N₁ N₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.impL (.right (.neg N₂) hr spL') spR d₁ d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · exact Or.inl (List.mem_append_left _ hS')
            · exact replaceLPrem_mono (fun _ ↦ List.mem_append_right _) (h₂ S' hS')
    | Γ, .qmark _ A, Δ, .qmarkL hΓ hΔ =>
        have hΓ' : ∀ x ∈ (z, CNPlus.neg N₂) :: Γ, sig.preorder.le _ x.1 := fun x hx ↦
          (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hΓ (z, CNPlus.neg N₁) List.mem_cons_self)
            (fun h ↦ hΓ x (List.mem_cons_of_mem _ h))
        ⟨.qmarkL hΓ' hΔ, fun S' hS' ↦ by
          change S' ∈ cActivePremises sig ((z, .neg N₂) :: Γ) [A] [] Δ at hS'
          rw [cActivePremises_singleL] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          refine Or.inr ⟨Γ ++ p.1, rfl, ?_⟩
          change ⟨((z, .neg N₁) :: Γ) ++ p.1, Δ ++ p.2⟩ ∈
            cActivePremises sig ((z, .neg N₁) :: Γ) [A] [] Δ
          rw [cActivePremises_singleL]
          exact List.mem_map_of_mem hp⟩
end

private theorem cProvN_mapPosR {z : sig.Z} {P₁ P₂ : CPos sig.Z PA NA}
    (wrap : ∀ {Γ Δ}, CFocusR sig Γ P₁ Δ → CFocusR sig Γ P₂ Δ)
    (hprem : ∀ {Γ Δ} (f : CFocusR sig Γ P₁ Δ), (wrap f).premises = f.premises) :
    ∀ {n : ℕ} {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)},
      CProvN sig n ⟨Γ, (z, .pos P₁) :: Δ⟩ → CProvN sig n ⟨Γ, (z, .pos P₂) :: Δ⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro Γ Δ hd
      cases hd with
      | mono h => exact .mono (ih _ (Nat.lt_succ_self _) h)
      | @step n₀ _ r hp =>
          have solve : ∀ {ps : List (CNeutral sig PA NA)},
              (∀ S ∈ ps, CProvN sig n₀ S) →
              ∀ {S'}, ReplaceRPrem sig z P₁ P₂ ps S' → CProvN sig n₀ S' := by
            intro ps hps S' hR
            rcases hR with hM | ⟨Δ₀, hEq, hM⟩
            · exact hps S' hM
            · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
              exact ih n₀ (Nat.lt_succ_self _) (hps _ hM)
          cases r with
          | rdr sel hr f =>
              cases sel with
              | here _ =>
                  refine .step (.rdr (.here Δ) hr (wrap f)) (fun S' hS' ↦ ?_)
                  change S' ∈ (wrap f).premises at hS'
                  rw [hprem] at hS'
                  exact hp S' hS'
              | there _ sel' =>
                  rcases cFocusR_replacePosR P₁ P₂ f with ⟨f', hf'⟩
                  exact .step (.rdr (.there (z, CPMinus.pos P₂) sel') hr f')
                    (fun S' hS' ↦ solve hp (hf' S' hS'))
          | udr mem hu f =>
              rcases cFocusR_replacePosR P₁ P₂ f with ⟨f', hf'⟩
              cases mem with
              | here _ =>
                  refine .step (.udr (.here Δ) hu (wrap f')) (fun S' hS' ↦ ?_)
                  change S' ∈ (wrap f').premises at hS'
                  rw [hprem] at hS'
                  exact solve hp (hf' S' hS')
              | there _ mem' =>
                  exact .step (.udr (.there (z, CPMinus.pos P₂) mem') hu f')
                    (fun S' hS' ↦ solve hp (hf' S' hS'))
          | rdl sel hr f =>
              rcases cFocusL_replacePosR P₁ P₂ f with ⟨f', hf'⟩
              exact .step (.rdl sel hr f') (fun S' hS' ↦ solve hp (hf' S' hS'))
          | udl mem hu f =>
              rcases cFocusL_replacePosR P₁ P₂ f with ⟨f', hf'⟩
              exact .step (.udl mem hu f') (fun S' hS' ↦ solve hp (hf' S' hS'))

private theorem cProvN_mapNegL {z : sig.Z} {N₁ N₂ : CNeg sig.Z PA NA}
    (wrap : ∀ {Γ Δ}, CFocusL sig Γ N₁ Δ → CFocusL sig Γ N₂ Δ)
    (hprem : ∀ {Γ Δ} (f : CFocusL sig Γ N₁ Δ), (wrap f).premises = f.premises) :
    ∀ {n : ℕ} {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)},
      CProvN sig n ⟨(z, .neg N₁) :: Γ, Δ⟩ → CProvN sig n ⟨(z, .neg N₂) :: Γ, Δ⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro Γ Δ hd
      cases hd with
      | mono h => exact .mono (ih _ (Nat.lt_succ_self _) h)
      | @step n₀ _ r hp =>
          have solve : ∀ {ps : List (CNeutral sig PA NA)},
              (∀ S ∈ ps, CProvN sig n₀ S) →
              ∀ {S'}, ReplaceLPrem sig z N₁ N₂ ps S' → CProvN sig n₀ S' := by
            intro ps hps S' hL
            rcases hL with hM | ⟨Γ₀, hEq, hM⟩
            · exact hps S' hM
            · rcases S' with ⟨L, R⟩; dsimp only at hEq; subst hEq
              exact ih n₀ (Nat.lt_succ_self _) (hps _ hM)
          cases r with
          | rdr sel hr f =>
              rcases cFocusR_replaceNegL N₁ N₂ f with ⟨f', hf'⟩
              exact .step (.rdr sel hr f') (fun S' hS' ↦ solve hp (hf' S' hS'))
          | udr mem hu f =>
              rcases cFocusR_replaceNegL N₁ N₂ f with ⟨f', hf'⟩
              exact .step (.udr mem hu f') (fun S' hS' ↦ solve hp (hf' S' hS'))
          | rdl sel hr f =>
              cases sel with
              | here _ =>
                  refine .step (.rdl (.here Γ) hr (wrap f)) (fun S' hS' ↦ ?_)
                  change S' ∈ (wrap f).premises at hS'
                  rw [hprem] at hS'
                  exact hp S' hS'
              | there _ sel' =>
                  rcases cFocusL_replaceNegL N₁ N₂ f with ⟨f', hf'⟩
                  exact .step (.rdl (.there (z, CNPlus.neg N₂) sel') hr f')
                    (fun S' hS' ↦ solve hp (hf' S' hS'))
          | udl mem hu f =>
              rcases cFocusL_replaceNegL N₁ N₂ f with ⟨f', hf'⟩
              cases mem with
              | here _ =>
                  refine .step (.udl (.here Γ) hu (wrap f')) (fun S' hS' ↦ ?_)
                  change S' ∈ (wrap f').premises at hS'
                  rw [hprem] at hS'
                  exact solve hp (hf' S' hS')
              | there _ mem' =>
                  exact .step (.udl (.there (z, CNPlus.neg N₂) mem') hu f')
                    (fun S' hS' ↦ solve hp (hf' S' hS'))

/-- Focused admissibility of `plusR₁` on `CProv`. -/
public theorem cProv_plusR₁ {z : sig.Z} {P Q : CPos sig.Z PA NA} {Γ Δ}
    (h : CProv sig ⟨Γ, (z, .pos P) :: Δ⟩) : CProv sig ⟨Γ, (z, .pos (.plus P Q)) :: Δ⟩ :=
  (cProvN_iff_cProv _).mp <|
    ((cProvN_iff_cProv _).mpr h).elim fun n hn ↦
      ⟨n, cProvN_mapPosR (fun f ↦ .plusR₁ f) (fun _ ↦ rfl) hn⟩

/-- Focused admissibility of `plusR₂` on `CProv`. -/
public theorem cProv_plusR₂ {z : sig.Z} {P Q : CPos sig.Z PA NA} {Γ Δ}
    (h : CProv sig ⟨Γ, (z, .pos Q) :: Δ⟩) : CProv sig ⟨Γ, (z, .pos (.plus P Q)) :: Δ⟩ :=
  (cProvN_iff_cProv _).mp <|
    ((cProvN_iff_cProv _).mpr h).elim fun n hn ↦
      ⟨n, cProvN_mapPosR (fun f ↦ .plusR₂ f) (fun _ ↦ rfl) hn⟩

/-- Focused admissibility of `withL₁` on `CProv`. -/
public theorem cProv_withL₁ {z : sig.Z} {N M : CNeg sig.Z PA NA} {Γ Δ}
    (h : CProv sig ⟨(z, .neg N) :: Γ, Δ⟩) : CProv sig ⟨(z, .neg (.with_ N M)) :: Γ, Δ⟩ :=
  (cProvN_iff_cProv _).mp <|
    ((cProvN_iff_cProv _).mpr h).elim fun n hn ↦
      ⟨n, cProvN_mapNegL (fun f ↦ .withL₁ f) (fun _ ↦ rfl) hn⟩

/-- Focused admissibility of `withL₂` on `CProv`. -/
public theorem cProv_withL₂ {z : sig.Z} {N M : CNeg sig.Z PA NA} {Γ Δ}
    (h : CProv sig ⟨(z, .neg M) :: Γ, Δ⟩) : CProv sig ⟨(z, .neg (.with_ N M)) :: Γ, Δ⟩ :=
  (cProvN_iff_cProv _).mp <|
    ((cProvN_iff_cProv _).mpr h).elim fun n hn ↦
      ⟨n, cProvN_mapNegL (fun f ↦ .withL₂ f) (fun _ ↦ rfl) hn⟩

end SameZoneReplace

/-! ### All-unrestricted focused replacement helpers (`∀ w, w ∈ sig.unr`) -/

section AllUnrHelpers

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

public theorem ctxSplit_eqs_of_allUnr {α : Type*} (hAll : ∀ z : sig.Z, z ∈ sig.unr)
    {l l₁ l₂ : List (sig.Z × α)} (sp : CtxSplit sig.unr l l₁ l₂) : l = l₁ ∧ l = l₂ :=
  ⟨ctxSplit_eq_left_of_allUnrRight sp (fun x _ ↦ hAll x.1),
   ctxSplit_eq_right_of_allUnrLeft sp (fun x _ ↦ hAll x.1)⟩

mutual
  public theorem cFocusR_replacePosR_allUnr (hAll : ∀ w : sig.Z, w ∈ sig.unr)
      {z : sig.Z} (P₁ P₂ : CPos sig.Z PA NA) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {R : CPos sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (d : CFocusR sig Γ R ((z, .pos P₁) :: Δ)),
        ∃ d' : CFocusR sig Γ R ((z, .pos P₂) :: Δ),
          ∀ S' ∈ d'.premises, ∃ Γe Δe,
            S' = ⟨Γ ++ Γe, (z, .pos P₂) :: (Δ ++ Δe)⟩ ∧
            ⟨Γ ++ Γe, (z, .pos P₁) :: (Δ ++ Δe)⟩ ∈ d.premises
    | _, _, _, .pr sel hΓ hΔ =>
        ⟨.pr sel hΓ (fun x _ ↦ hAll x.1), fun _ h ↦ nomatch h⟩
    | _, _, _, .tensR spL spR d₁ d₂ => by
        rcases ctxSplit_eqs_of_allUnr hAll spL with ⟨rfl, rfl⟩
        cases spR with
        | left _ hr _ => exact absurd (hAll z) hr
        | right _ hr _ => exact absurd (hAll z) hr
        | unr _ hu spR' =>
            rcases ctxSplit_eqs_of_allUnr hAll spR' with ⟨rfl, rfl⟩
            rcases cFocusR_replacePosR_allUnr hAll P₁ P₂ d₁ with ⟨d₁', h₁⟩
            rcases cFocusR_replacePosR_allUnr hAll P₁ P₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.tensR spL (.unr (.pos P₂) hu spR') d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · rcases h₁ S' hS' with ⟨Γe, Δe, hEq, hm⟩
              exact ⟨Γe, Δe, hEq, List.mem_append_left _ hm⟩
            · rcases h₂ S' hS' with ⟨Γe, Δe, hEq, hm⟩
              exact ⟨Γe, Δe, hEq, List.mem_append_right _ hm⟩
    | _, _, _, .oneR hΓ _ => ⟨.oneR hΓ (fun x _ ↦ hAll x.1), fun _ h ↦ nomatch h⟩
    | _, _, _, .plusR₁ d =>
        let ⟨d', h⟩ := cFocusR_replacePosR_allUnr hAll P₁ P₂ d; ⟨.plusR₁ d', h⟩
    | _, _, _, .plusR₂ d =>
        let ⟨d', h⟩ := cFocusR_replacePosR_allUnr hAll P₁ P₂ d; ⟨.plusR₂ d', h⟩
    | Γ, .bang _ A, Δ, .bangR hΓ hΔ =>
        have hΔ' : ∀ y ∈ (z, CPMinus.pos P₂) :: Δ, sig.preorder.le _ y.1 := fun y hy ↦
          (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hΔ (z, CPMinus.pos P₁) List.mem_cons_self)
            (fun h ↦ hΔ y (List.mem_cons_of_mem _ h))
        ⟨.bangR hΓ hΔ', fun S' hS' ↦ by
          change S' ∈ cActivePremises sig Γ [] [A] ((z, .pos P₂) :: Δ) at hS'
          rw [cActivePremises_singleR] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          refine ⟨p.1, p.2, rfl, ?_⟩
          change ⟨Γ ++ p.1, ((z, .pos P₁) :: Δ) ++ p.2⟩ ∈
            cActivePremises sig Γ [] [A] ((z, .pos P₁) :: Δ)
          rw [cActivePremises_singleR]
          exact List.mem_map_of_mem hp⟩

  public theorem cFocusL_replacePosR_allUnr (hAll : ∀ w : sig.Z, w ∈ sig.unr)
      {z : sig.Z} (P₁ P₂ : CPos sig.Z PA NA) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {N : CNeg sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (d : CFocusL sig Γ N ((z, .pos P₁) :: Δ)),
        ∃ d' : CFocusL sig Γ N ((z, .pos P₂) :: Δ),
          ∀ S' ∈ d'.premises, ∃ Γe Δe,
            S' = ⟨Γ ++ Γe, (z, .pos P₂) :: (Δ ++ Δe)⟩ ∧
            ⟨Γ ++ Γe, (z, .pos P₁) :: (Δ ++ Δe)⟩ ∈ d.premises
    | _, _, _, .nl sel hΓ _ => by
        cases sel with
        | there _ sel' =>
            exact ⟨.nl (.there (z, CPMinus.pos P₂) sel') hΓ (fun x _ ↦ hAll x.1),
              fun _ h ↦ nomatch h⟩
    | _, _, _, .withL₁ d =>
        let ⟨d', h⟩ := cFocusL_replacePosR_allUnr hAll P₁ P₂ d; ⟨.withL₁ d', h⟩
    | _, _, _, .withL₂ d =>
        let ⟨d', h⟩ := cFocusL_replacePosR_allUnr hAll P₁ P₂ d; ⟨.withL₂ d', h⟩
    | _, _, _, .parL spL spR d₁ d₂ => by
        rcases ctxSplit_eqs_of_allUnr hAll spL with ⟨rfl, rfl⟩
        cases spR with
        | left _ hr _ => exact absurd (hAll z) hr
        | right _ hr _ => exact absurd (hAll z) hr
        | unr _ hu spR' =>
            rcases ctxSplit_eqs_of_allUnr hAll spR' with ⟨rfl, rfl⟩
            rcases cFocusL_replacePosR_allUnr hAll P₁ P₂ d₁ with ⟨d₁', h₁⟩
            rcases cFocusL_replacePosR_allUnr hAll P₁ P₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.parL spL (.unr (.pos P₂) hu spR') d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · rcases h₁ S' hS' with ⟨Γe, Δe, hEq, hm⟩
              exact ⟨Γe, Δe, hEq, List.mem_append_left _ hm⟩
            · rcases h₂ S' hS' with ⟨Γe, Δe, hEq, hm⟩
              exact ⟨Γe, Δe, hEq, List.mem_append_right _ hm⟩
    | _, _, _, .botL hΓ _ => ⟨.botL hΓ (fun x _ ↦ hAll x.1), fun _ h ↦ nomatch h⟩
    | _, _, _, .impL spL spR d₁ d₂ => by
        rcases ctxSplit_eqs_of_allUnr hAll spL with ⟨rfl, rfl⟩
        cases spR with
        | left _ hr _ => exact absurd (hAll z) hr
        | right _ hr _ => exact absurd (hAll z) hr
        | unr _ hu spR' =>
            rcases ctxSplit_eqs_of_allUnr hAll spR' with ⟨rfl, rfl⟩
            rcases cFocusR_replacePosR_allUnr hAll P₁ P₂ d₁ with ⟨d₁', h₁⟩
            rcases cFocusL_replacePosR_allUnr hAll P₁ P₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.impL spL (.unr (.pos P₂) hu spR') d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · rcases h₁ S' hS' with ⟨Γe, Δe, hEq, hm⟩
              exact ⟨Γe, Δe, hEq, List.mem_append_left _ hm⟩
            · rcases h₂ S' hS' with ⟨Γe, Δe, hEq, hm⟩
              exact ⟨Γe, Δe, hEq, List.mem_append_right _ hm⟩
    | Γ, .qmark _ A, Δ, .qmarkL hΓ hΔ =>
        have hΔ' : ∀ y ∈ (z, CPMinus.pos P₂) :: Δ, sig.preorder.le _ y.1 := fun y hy ↦
          (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hΔ (z, CPMinus.pos P₁) List.mem_cons_self)
            (fun h ↦ hΔ y (List.mem_cons_of_mem _ h))
        ⟨.qmarkL hΓ hΔ', fun S' hS' ↦ by
          change S' ∈ cActivePremises sig Γ [A] [] ((z, .pos P₂) :: Δ) at hS'
          rw [cActivePremises_singleL] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          refine ⟨p.1, p.2, rfl, ?_⟩
          change ⟨Γ ++ p.1, ((z, .pos P₁) :: Δ) ++ p.2⟩ ∈
            cActivePremises sig Γ [A] [] ((z, .pos P₁) :: Δ)
          rw [cActivePremises_singleL]
          exact List.mem_map_of_mem hp⟩
end

mutual
  public theorem cFocusR_replaceNegL_allUnr (hAll : ∀ w : sig.Z, w ∈ sig.unr)
      {z : sig.Z} (N₁ N₂ : CNeg sig.Z PA NA) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {P : CPos sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (d : CFocusR sig ((z, .neg N₁) :: Γ) P Δ),
        ∃ d' : CFocusR sig ((z, .neg N₂) :: Γ) P Δ,
          ∀ S' ∈ d'.premises, ∃ Γe Δe,
            S' = ⟨(z, .neg N₂) :: (Γ ++ Γe), Δ ++ Δe⟩ ∧
            ⟨(z, .neg N₁) :: (Γ ++ Γe), Δ ++ Δe⟩ ∈ d.premises
    | _, _, _, .pr sel _ hΔ => by
        cases sel with
        | there _ sel' =>
            exact ⟨.pr (.there (z, CNPlus.neg N₂) sel') (fun x _ ↦ hAll x.1) hΔ,
              fun _ h ↦ nomatch h⟩
    | _, _, _, .tensR spL spR d₁ d₂ => by
        rcases ctxSplit_eqs_of_allUnr hAll spR with ⟨rfl, rfl⟩
        cases spL with
        | left _ hr _ => exact absurd (hAll z) hr
        | right _ hr _ => exact absurd (hAll z) hr
        | unr _ hu spL' =>
            rcases ctxSplit_eqs_of_allUnr hAll spL' with ⟨rfl, rfl⟩
            rcases cFocusR_replaceNegL_allUnr hAll N₁ N₂ d₁ with ⟨d₁', h₁⟩
            rcases cFocusR_replaceNegL_allUnr hAll N₁ N₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.tensR (.unr (.neg N₂) hu spL') spR d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · rcases h₁ S' hS' with ⟨Γe, Δe, hEq, hm⟩
              exact ⟨Γe, Δe, hEq, List.mem_append_left _ hm⟩
            · rcases h₂ S' hS' with ⟨Γe, Δe, hEq, hm⟩
              exact ⟨Γe, Δe, hEq, List.mem_append_right _ hm⟩
    | _, _, _, .oneR _ hΔ => ⟨.oneR (fun x _ ↦ hAll x.1) hΔ, fun _ h ↦ nomatch h⟩
    | _, _, _, .plusR₁ d =>
        let ⟨d', h⟩ := cFocusR_replaceNegL_allUnr hAll N₁ N₂ d; ⟨.plusR₁ d', h⟩
    | _, _, _, .plusR₂ d =>
        let ⟨d', h⟩ := cFocusR_replaceNegL_allUnr hAll N₁ N₂ d; ⟨.plusR₂ d', h⟩
    | Γ, .bang _ A, Δ, .bangR hΓ hΔ =>
        have hΓ' : ∀ x ∈ (z, CNPlus.neg N₂) :: Γ, sig.preorder.le _ x.1 := fun x hx ↦
          (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hΓ (z, CNPlus.neg N₁) List.mem_cons_self)
            (fun h ↦ hΓ x (List.mem_cons_of_mem _ h))
        ⟨.bangR hΓ' hΔ, fun S' hS' ↦ by
          change S' ∈ cActivePremises sig ((z, .neg N₂) :: Γ) [] [A] Δ at hS'
          rw [cActivePremises_singleR] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          refine ⟨p.1, p.2, rfl, ?_⟩
          change ⟨((z, .neg N₁) :: Γ) ++ p.1, Δ ++ p.2⟩ ∈
            cActivePremises sig ((z, .neg N₁) :: Γ) [] [A] Δ
          rw [cActivePremises_singleR]
          exact List.mem_map_of_mem hp⟩

  public theorem cFocusL_replaceNegL_allUnr (hAll : ∀ w : sig.Z, w ∈ sig.unr)
      {z : sig.Z} (N₁ N₂ : CNeg sig.Z PA NA) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {M : CNeg sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (d : CFocusL sig ((z, .neg N₁) :: Γ) M Δ),
        ∃ d' : CFocusL sig ((z, .neg N₂) :: Γ) M Δ,
          ∀ S' ∈ d'.premises, ∃ Γe Δe,
            S' = ⟨(z, .neg N₂) :: (Γ ++ Γe), Δ ++ Δe⟩ ∧
            ⟨(z, .neg N₁) :: (Γ ++ Γe), Δ ++ Δe⟩ ∈ d.premises
    | _, _, _, .nl sel _ hΔ => ⟨.nl sel (fun x _ ↦ hAll x.1) hΔ, fun _ h ↦ nomatch h⟩
    | _, _, _, .withL₁ d =>
        let ⟨d', h⟩ := cFocusL_replaceNegL_allUnr hAll N₁ N₂ d; ⟨.withL₁ d', h⟩
    | _, _, _, .withL₂ d =>
        let ⟨d', h⟩ := cFocusL_replaceNegL_allUnr hAll N₁ N₂ d; ⟨.withL₂ d', h⟩
    | _, _, _, .parL spL spR d₁ d₂ => by
        rcases ctxSplit_eqs_of_allUnr hAll spR with ⟨rfl, rfl⟩
        cases spL with
        | left _ hr _ => exact absurd (hAll z) hr
        | right _ hr _ => exact absurd (hAll z) hr
        | unr _ hu spL' =>
            rcases ctxSplit_eqs_of_allUnr hAll spL' with ⟨rfl, rfl⟩
            rcases cFocusL_replaceNegL_allUnr hAll N₁ N₂ d₁ with ⟨d₁', h₁⟩
            rcases cFocusL_replaceNegL_allUnr hAll N₁ N₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.parL (.unr (.neg N₂) hu spL') spR d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · rcases h₁ S' hS' with ⟨Γe, Δe, hEq, hm⟩
              exact ⟨Γe, Δe, hEq, List.mem_append_left _ hm⟩
            · rcases h₂ S' hS' with ⟨Γe, Δe, hEq, hm⟩
              exact ⟨Γe, Δe, hEq, List.mem_append_right _ hm⟩
    | _, _, _, .botL _ hΔ => ⟨.botL (fun x _ ↦ hAll x.1) hΔ, fun _ h ↦ nomatch h⟩
    | _, _, _, .impL spL spR d₁ d₂ => by
        rcases ctxSplit_eqs_of_allUnr hAll spR with ⟨rfl, rfl⟩
        cases spL with
        | left _ hr _ => exact absurd (hAll z) hr
        | right _ hr _ => exact absurd (hAll z) hr
        | unr _ hu spL' =>
            rcases ctxSplit_eqs_of_allUnr hAll spL' with ⟨rfl, rfl⟩
            rcases cFocusR_replaceNegL_allUnr hAll N₁ N₂ d₁ with ⟨d₁', h₁⟩
            rcases cFocusL_replaceNegL_allUnr hAll N₁ N₂ d₂ with ⟨d₂', h₂⟩
            refine ⟨.impL (.unr (.neg N₂) hu spL') spR d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · rcases h₁ S' hS' with ⟨Γe, Δe, hEq, hm⟩
              exact ⟨Γe, Δe, hEq, List.mem_append_left _ hm⟩
            · rcases h₂ S' hS' with ⟨Γe, Δe, hEq, hm⟩
              exact ⟨Γe, Δe, hEq, List.mem_append_right _ hm⟩
    | Γ, .qmark _ A, Δ, .qmarkL hΓ hΔ =>
        have hΓ' : ∀ x ∈ (z, CNPlus.neg N₂) :: Γ, sig.preorder.le _ x.1 := fun x hx ↦
          (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hΓ (z, CNPlus.neg N₁) List.mem_cons_self)
            (fun h ↦ hΓ x (List.mem_cons_of_mem _ h))
        ⟨.qmarkL hΓ' hΔ, fun S' hS' ↦ by
          change S' ∈ cActivePremises sig ((z, .neg N₂) :: Γ) [A] [] Δ at hS'
          rw [cActivePremises_singleL] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          refine ⟨p.1, p.2, rfl, ?_⟩
          change ⟨((z, .neg N₁) :: Γ) ++ p.1, Δ ++ p.2⟩ ∈
            cActivePremises sig ((z, .neg N₁) :: Γ) [A] [] Δ
          rw [cActivePremises_singleL]
          exact List.mem_map_of_mem hp⟩
end

mutual
  public theorem cFocusR_replacePosRToNegL_allUnr (hAll : ∀ w : sig.Z, w ∈ sig.unr)
      {z : sig.Z} (P : CPos sig.Z PA NA) (N : CNeg sig.Z PA NA) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {R : CPos sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (d : CFocusR sig Γ R ((z, .pos P) :: Δ)),
        ∃ d' : CFocusR sig ((z, .neg N) :: Γ) R Δ,
          ∀ S' ∈ d'.premises, ∃ Γe Δe,
            S' = ⟨(z, .neg N) :: (Γ ++ Γe), Δ ++ Δe⟩ ∧
            ⟨Γ ++ Γe, (z, .pos P) :: (Δ ++ Δe)⟩ ∈ d.premises
    | _, _, _, .pr sel _ _ =>
        ⟨.pr (.there (z, .neg N) sel) (fun x _ ↦ hAll x.1) (fun x _ ↦ hAll x.1),
          fun _ h ↦ nomatch h⟩
    | _, _, _, .tensR spL spR d₁ d₂ => by
        rcases ctxSplit_eqs_of_allUnr hAll spL with ⟨rfl, rfl⟩
        cases spR with
        | left _ hr _ => exact absurd (hAll z) hr
        | right _ hr _ => exact absurd (hAll z) hr
        | unr _ hu spR' =>
            rcases ctxSplit_eqs_of_allUnr hAll spR' with ⟨rfl, rfl⟩
            rcases cFocusR_replacePosRToNegL_allUnr hAll P N d₁ with ⟨d₁', h₁⟩
            rcases cFocusR_replacePosRToNegL_allUnr hAll P N d₂ with ⟨d₂', h₂⟩
            refine ⟨.tensR (.unr (.neg N) hu spL) spR' d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · rcases h₁ S' hS' with ⟨Γe, Δe, hEq, hm⟩
              exact ⟨Γe, Δe, hEq, List.mem_append_left _ hm⟩
            · rcases h₂ S' hS' with ⟨Γe, Δe, hEq, hm⟩
              exact ⟨Γe, Δe, hEq, List.mem_append_right _ hm⟩
    | _, _, _, .oneR _ _ =>
        ⟨.oneR (fun x _ ↦ hAll x.1) (fun x _ ↦ hAll x.1), fun _ h ↦ nomatch h⟩
    | _, _, _, .plusR₁ d =>
        let ⟨d', h⟩ := cFocusR_replacePosRToNegL_allUnr hAll P N d; ⟨.plusR₁ d', h⟩
    | _, _, _, .plusR₂ d =>
        let ⟨d', h⟩ := cFocusR_replacePosRToNegL_allUnr hAll P N d; ⟨.plusR₂ d', h⟩
    | Γ, .bang _ A, Δ, .bangR hΓ hΔ =>
        have hΓ' : ∀ x ∈ (z, CNPlus.neg N) :: Γ, sig.preorder.le _ x.1 := fun x hx ↦
          (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hΔ (z, CPMinus.pos P) List.mem_cons_self) (hΓ x)
        have hΔ' : ∀ y ∈ Δ, sig.preorder.le _ y.1 := fun y hy ↦ hΔ y (List.mem_cons_of_mem _ hy)
        ⟨.bangR hΓ' hΔ', fun S' hS' ↦ by
          change S' ∈ cActivePremises sig ((z, .neg N) :: Γ) [] [A] Δ at hS'
          rw [cActivePremises_singleR] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          refine ⟨p.1, p.2, rfl, ?_⟩
          change ⟨Γ ++ p.1, ((z, .pos P) :: Δ) ++ p.2⟩ ∈
            cActivePremises sig Γ [] [A] ((z, .pos P) :: Δ)
          rw [cActivePremises_singleR]
          exact List.mem_map_of_mem hp⟩

  public theorem cFocusL_replacePosRToNegL_allUnr (hAll : ∀ w : sig.Z, w ∈ sig.unr)
      {z : sig.Z} (P : CPos sig.Z PA NA) (N : CNeg sig.Z PA NA) :
      ∀ {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {M : CNeg sig.Z PA NA}
        {Δ : List (sig.Z × CPMinus sig.Z PA NA)} (d : CFocusL sig Γ M ((z, .pos P) :: Δ)),
        ∃ d' : CFocusL sig ((z, .neg N) :: Γ) M Δ,
          ∀ S' ∈ d'.premises, ∃ Γe Δe,
            S' = ⟨(z, .neg N) :: (Γ ++ Γe), Δ ++ Δe⟩ ∧
            ⟨Γ ++ Γe, (z, .pos P) :: (Δ ++ Δe)⟩ ∈ d.premises
    | _, _, _, .nl sel _ _ => by
        cases sel with
        | there _ sel' =>
            exact ⟨.nl sel' (fun x _ ↦ hAll x.1) (fun x _ ↦ hAll x.1), fun _ h ↦ nomatch h⟩
    | _, _, _, .withL₁ d =>
        let ⟨d', h⟩ := cFocusL_replacePosRToNegL_allUnr hAll P N d; ⟨.withL₁ d', h⟩
    | _, _, _, .withL₂ d =>
        let ⟨d', h⟩ := cFocusL_replacePosRToNegL_allUnr hAll P N d; ⟨.withL₂ d', h⟩
    | _, _, _, .parL spL spR d₁ d₂ => by
        rcases ctxSplit_eqs_of_allUnr hAll spL with ⟨rfl, rfl⟩
        cases spR with
        | left _ hr _ => exact absurd (hAll z) hr
        | right _ hr _ => exact absurd (hAll z) hr
        | unr _ hu spR' =>
            rcases ctxSplit_eqs_of_allUnr hAll spR' with ⟨rfl, rfl⟩
            rcases cFocusL_replacePosRToNegL_allUnr hAll P N d₁ with ⟨d₁', h₁⟩
            rcases cFocusL_replacePosRToNegL_allUnr hAll P N d₂ with ⟨d₂', h₂⟩
            refine ⟨.parL (.unr (.neg N) hu spL) spR' d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · rcases h₁ S' hS' with ⟨Γe, Δe, hEq, hm⟩
              exact ⟨Γe, Δe, hEq, List.mem_append_left _ hm⟩
            · rcases h₂ S' hS' with ⟨Γe, Δe, hEq, hm⟩
              exact ⟨Γe, Δe, hEq, List.mem_append_right _ hm⟩
    | _, _, _, .botL _ _ =>
        ⟨.botL (fun x _ ↦ hAll x.1) (fun x _ ↦ hAll x.1), fun _ h ↦ nomatch h⟩
    | _, _, _, .impL spL spR d₁ d₂ => by
        rcases ctxSplit_eqs_of_allUnr hAll spL with ⟨rfl, rfl⟩
        cases spR with
        | left _ hr _ => exact absurd (hAll z) hr
        | right _ hr _ => exact absurd (hAll z) hr
        | unr _ hu spR' =>
            rcases ctxSplit_eqs_of_allUnr hAll spR' with ⟨rfl, rfl⟩
            rcases cFocusR_replacePosRToNegL_allUnr hAll P N d₁ with ⟨d₁', h₁⟩
            rcases cFocusL_replacePosRToNegL_allUnr hAll P N d₂ with ⟨d₂', h₂⟩
            refine ⟨.impL (.unr (.neg N) hu spL) spR' d₁' d₂', fun S' hS' ↦ ?_⟩
            rcases List.mem_append.mp hS' with hS' | hS'
            · rcases h₁ S' hS' with ⟨Γe, Δe, hEq, hm⟩
              exact ⟨Γe, Δe, hEq, List.mem_append_left _ hm⟩
            · rcases h₂ S' hS' with ⟨Γe, Δe, hEq, hm⟩
              exact ⟨Γe, Δe, hEq, List.mem_append_right _ hm⟩
    | Γ, .qmark _ A, Δ, .qmarkL hΓ hΔ =>
        have hΓ' : ∀ x ∈ (z, CNPlus.neg N) :: Γ, sig.preorder.le _ x.1 := fun x hx ↦
          (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hΔ (z, CPMinus.pos P) List.mem_cons_self) (hΓ x)
        have hΔ' : ∀ y ∈ Δ, sig.preorder.le _ y.1 := fun y hy ↦ hΔ y (List.mem_cons_of_mem _ hy)
        ⟨.qmarkL hΓ' hΔ', fun S' hS' ↦ by
          change S' ∈ cActivePremises sig ((z, .neg N) :: Γ) [A] [] Δ at hS'
          rw [cActivePremises_singleL] at hS'
          rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
          refine ⟨p.1, p.2, rfl, ?_⟩
          change ⟨Γ ++ p.1, ((z, .pos P) :: Δ) ++ p.2⟩ ∈
            cActivePremises sig Γ [A] [] ((z, .pos P) :: Δ)
          rw [cActivePremises_singleL]
          exact List.mem_map_of_mem hp⟩
end

end AllUnrHelpers

end Papers.arxiv_1006_3134

end
