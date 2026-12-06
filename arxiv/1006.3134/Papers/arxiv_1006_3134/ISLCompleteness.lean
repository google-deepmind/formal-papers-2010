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

public import Papers.arxiv_1006_3134.ISLCompletenessSync

/-!
# Synthetic Completeness for Intuitionistic Subexponential Logic

This module proves **Fact (synthetic completeness for ISL)** (`main.tex:961-971`, parts 2 and 3)
under `SubexpSig.IsLinMinimal` and `SubexpSig.IsUnrTop`, together with the combined soundness and
completeness equivalence (`isl_sound_and_complete_iff`) and instantiations on `mallSig`, `llSig`,
and `clSig`.

## Main results

- `iProof_active_of_iActiveProv`: compiles active-phase synthetic provability `IActiveProv` into a
  raw Figure 2 `IProof` of an active sequent.
- `isl_synthetic_completeness_passive`: Fact part 2 (`main.tex:967-968`),
  `Γ, lin:Ω ⊩ z:Q⁻ → Nonempty (IProof sig (.active Γ Ω (.inr (z, Q))))`.
- `isl_synthetic_completeness_activeR`: Fact part 3 (`main.tex:969`),
  `Γ, lin:Ω ⊩ lin:N → Nonempty (IProof sig (.active Γ Ω (.inl (.neg N))))`.
- `isl_synthetic_completeness_neutral`: neutral-sequent completeness
  `Γ ⊩ z:Q⁻ → Nonempty (IProof sig (.neutral ⟨Γ, (z, Q)⟩))`.
- `isl_sound_and_complete_iff`: exact equivalence among `IUnfocused`, `Nonempty (IProof)`, and
  `Nonempty (ISynthProof)`.
-/

public section

namespace Papers.arxiv_1006_3134

universe u v w

/-! ### Active-phase compilation and `IActiveProv` combinators -/

section IActivePhase

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

private theorem iProof_active_decompPos :
    ∀ (P : IPos sig.Z PA NA) {Γ Ω γ},
      (∀ g ∈ iDecompPos sig P, Nonempty (IProof sig (.active (Γ ++ g) Ω γ))) →
      Nonempty (IProof sig (.active Γ (.pos P :: Ω) γ))
  | .atom p, Γ, Ω, _, h =>
      (h [(sig.lin, .patom p)] List.mem_cons_self).elim fun d ↦ ⟨.alPos (.here Ω) d⟩
  | .tens P Q, Γ, Ω, _, h =>
      (iProof_active_decompPos P fun g₁ hg₁ ↦
        iProof_active_decompPos Q fun g₂ hg₂ ↦ by
          simpa only [List.append_assoc] using
            h (g₁ ++ g₂) (mem_prodIncL.mpr ⟨g₁, hg₁, g₂, hg₂, rfl⟩)).elim
        fun d ↦ ⟨.tensL (.here Ω) d⟩
  | .one, Γ, Ω, _, h =>
      (h [] List.mem_cons_self).elim fun d ↦
        ⟨.oneL (.here Ω) (by simpa only [List.append_nil] using d)⟩
  | .plus P Q, Γ, Ω, _, h =>
      (iProof_active_decompPos P fun g hg ↦ h g (List.mem_append_left _ hg)).elim fun d₁ ↦
        (iProof_active_decompPos Q fun g hg ↦ h g (List.mem_append_right _ hg)).elim fun d₂ ↦
          ⟨.plusL (.here Ω) d₁ d₂⟩
  | .zero, _, Ω, _, _ => ⟨.zeroL (.here Ω)⟩
  | .bang z A, Γ, Ω, _, h =>
      (h [(z, A)] List.mem_cons_self).elim fun d ↦ ⟨.bangL (.here Ω) d⟩

private theorem iProof_active_decompNeg :
    ∀ (N : INeg sig.Z PA NA) {Γ},
      (∀ p ∈ iDecompNeg sig N, Nonempty (IProof sig (.neutral ⟨Γ ++ p.1, p.2⟩))) →
      Nonempty (IProof sig (.active Γ [] (.inl (.neg N))))
  | .atom n, Γ, h =>
      (h ([], (sig.lin, .natom n)) List.mem_cons_self).elim fun d ↦
        ⟨.arNeg (.activeDone (by simpa only [List.append_nil] using d))⟩
  | .with_ N M, Γ, h =>
      (iProof_active_decompNeg N fun p hp ↦ h p (List.mem_append_left _ hp)).elim fun d₁ ↦
        (iProof_active_decompNeg M fun p hp ↦ h p (List.mem_append_right _ hp)).elim fun d₂ ↦
          ⟨.withR d₁ d₂⟩
  | .top, _, _ => ⟨.topR⟩
  | .imp P N, Γ, h =>
      (iProof_active_decompPos P fun g hg ↦
        iProof_active_decompNeg N fun p hp ↦ by
          simpa only [List.append_assoc] using
            h (g ++ p.1, p.2) (List.mem_flatMap.mpr ⟨g, hg, List.mem_map_of_mem hp⟩)).elim
        fun d ↦ ⟨.impR d⟩
  | .qmark z A, Γ, h =>
      (h ([], (z, A)) List.mem_cons_self).elim fun d ↦
        ⟨.qmarkR (.activeDone (by simpa only [List.append_nil] using d))⟩

private theorem iProof_active_of_iActiveProv_nilL :
    ∀ {Γ : List (sig.Z × INPlus sig.Z PA NA)} {γ : IActiveRight sig PA NA},
      IActiveProv sig Γ [] γ → Nonempty (IProof sig (.active Γ [] γ))
  | Γ, .inr r, h =>
      have h0 : IProv sig ⟨Γ, r⟩ := h ⟨Γ, r⟩ (by
        simp only [iActivePremises_inr, iActivePremisesL_nil, List.mem_singleton])
      (iProof_nonempty_iff_iSynthProof ⟨Γ, r⟩).mpr h0 |>.elim fun d ↦ ⟨.activeDone d⟩
  | Γ, .inl (.patom p), h =>
      have h0 : IProv sig ⟨Γ, (sig.lin, .pos (.atom p))⟩ := h ⟨Γ, (sig.lin, .pos (.atom p))⟩ (by
        simp only [iActivePremises_inl, iActivePremisesR_nil, iDecompR_patom, List.map_cons,
          List.map_nil, List.append_nil, List.mem_singleton])
      (iProof_nonempty_iff_iSynthProof _).mpr h0 |>.elim fun d ↦ ⟨.arPos (.activeDone d)⟩
  | Γ, .inl (.neg N), h =>
      iProof_active_decompNeg N fun p hp ↦
        (iProof_nonempty_iff_iSynthProof ⟨Γ ++ p.1, p.2⟩).mpr
          (h _ (by rw [iActivePremises_inl, iActivePremisesR_nil]; exact List.mem_map_of_mem hp))

/-- Every `IActiveProv` derivation compiles to a raw Figure 2 `IProof` of the active sequent. -/
public theorem iProof_active_of_iActiveProv :
    ∀ {Ω : List (IPMinus sig.Z PA NA)} {Γ γ},
      IActiveProv sig Γ Ω γ → Nonempty (IProof sig (.active Γ Ω γ))
  | [], _, _, h => iProof_active_of_iActiveProv_nilL h
  | A :: Ω, Γ, γ, h => by
      have hStep : ∀ g ∈ iDecompL sig A, IActiveProv sig (Γ ++ g) Ω γ := by
        intro g hg S hS
        cases γ with
        | inl B =>
            rcases List.mem_flatMap.mp hS with ⟨g₂, hg₂, hp⟩
            rcases List.mem_map.mp hp with ⟨p, hp', rfl⟩
            have hMem : (⟨Γ ++ ((g ++ g₂) ++ p.1), p.2⟩ : INeutral sig PA NA) ∈
                iActivePremises sig Γ (A :: Ω) (.inl B) :=
              List.mem_flatMap.mpr ⟨g ++ g₂, mem_prodIncL.mpr ⟨g, hg, g₂, hg₂, rfl⟩,
                List.mem_map_of_mem hp'⟩
            simpa only [List.append_assoc] using h _ hMem
        | inr r =>
            rcases List.mem_map.mp hS with ⟨g₂, hg₂, rfl⟩
            have hMem : (⟨Γ ++ (g ++ g₂), r⟩ : INeutral sig PA NA) ∈
                iActivePremises sig Γ (A :: Ω) (.inr r) :=
              List.mem_map_of_mem (mem_prodIncL.mpr ⟨g, hg, g₂, hg₂, rfl⟩)
            simpa only [List.append_assoc] using h _ hMem
      cases A with
      | pos P => exact iProof_active_decompPos P fun g hg ↦
          iProof_active_of_iActiveProv (hStep g hg)
      | natom n =>
          exact (iProof_active_of_iActiveProv (hStep [(sig.lin, .neg (.atom n))]
            List.mem_cons_self)).elim fun d ↦ ⟨.alNeg (.here Ω) d⟩

private theorem mem_prodIncLList_append {α : Type*} :
    ∀ {xs ys : List (List (List α))} {g : List α},
      g ∈ prodIncLList (xs ++ ys) ↔
        ∃ g₁ ∈ prodIncLList xs, ∃ g₂ ∈ prodIncLList ys, g = g₁ ++ g₂
  | [], ys, g => by
      simp only [List.nil_append, prodIncLList, List.mem_singleton]
      constructor
      · intro hg; exact ⟨[], rfl, g, hg, rfl⟩
      · rintro ⟨_, rfl, g₂, hg₂, rfl⟩; exact hg₂
  | x :: xs, ys, g => by
      simp only [List.cons_append, prodIncLList, mem_prodIncL]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rcases mem_prodIncLList_append.mp hb with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
        exact ⟨a ++ g₁, ⟨a, ha, g₁, hg₁, rfl⟩, g₂, hg₂, (List.append_assoc _ _ _).symm⟩
      · rintro ⟨_, ⟨a, ha, g₁, hg₁, rfl⟩, g₂, hg₂, rfl⟩
        exact ⟨a, ha, g₁ ++ g₂, mem_prodIncLList_append.mpr ⟨g₁, hg₁, g₂, hg₂, rfl⟩,
          by simp only [List.append_assoc]⟩

private theorem iActiveProv_perm
    {Γ₁ Γ₂ : List (sig.Z × INPlus sig.Z PA NA)}
    {Ω₁ Ω₂ : List (IPMinus sig.Z PA NA)} {γ : IActiveRight sig PA NA}
    (hΓ : Γ₁.Perm Γ₂) (hΩ : Ω₁.Perm Ω₂)
    (h : IActiveProv sig Γ₁ Ω₁ γ) : IActiveProv sig Γ₂ Ω₂ γ := by
  cases γ with
  | inl A =>
      intro S hS
      rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
      rcases List.mem_map.mp hp with ⟨p, hp', rfl⟩
      rcases mem_prodIncLList_perm (hΩ.map _) hg with ⟨g', hg', hperm⟩
      exact iProv_perm_l (hΓ.append (hperm.append_right p.1))
        (h ⟨Γ₁ ++ (g' ++ p.1), p.2⟩ (List.mem_flatMap.mpr ⟨g', hg', List.mem_map_of_mem hp'⟩))
  | inr r =>
      intro S hS
      rcases List.mem_map.mp hS with ⟨g, hg, rfl⟩
      rcases mem_prodIncLList_perm (hΩ.map _) hg with ⟨g', hg', hperm⟩
      exact iProv_perm_l (hΓ.append hperm)
        (h ⟨Γ₁ ++ g', r⟩ (List.mem_map_of_mem hg'))

private theorem iActiveProv_of_headL {Γ Ω γ} (A : IPMinus sig.Z PA NA)
    (h : ∀ g ∈ iDecompL sig A, IActiveProv sig (Γ ++ g) Ω γ) :
    IActiveProv sig Γ (A :: Ω) γ := by
  cases γ with
  | inl B =>
      intro S hS
      rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
      rcases mem_prodIncL.mp hg with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
      rcases List.mem_map.mp hp with ⟨p, hp', rfl⟩
      simpa only [List.append_assoc] using
        h g₁ hg₁ ⟨(Γ ++ g₁) ++ (g₂ ++ p.1), p.2⟩
          (List.mem_flatMap.mpr ⟨g₂, hg₂, List.mem_map_of_mem hp'⟩)
  | inr r =>
      intro S hS
      rcases List.mem_map.mp hS with ⟨g, hg, rfl⟩
      rcases mem_prodIncL.mp hg with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
      simpa only [List.append_assoc] using
        h g₁ hg₁ ⟨(Γ ++ g₁) ++ g₂, r⟩ (List.mem_map_of_mem hg₂)

private theorem iActiveProv_headL_elim {Γ Ω γ} {A : IPMinus sig.Z PA NA}
    (h : IActiveProv sig Γ (A :: Ω) γ) :
    ∀ g ∈ iDecompL sig A, IActiveProv sig (Γ ++ g) Ω γ := by
  intro g₁ hg₁ S hS
  cases γ with
  | inl B =>
      rcases List.mem_flatMap.mp hS with ⟨g₂, hg₂, hp⟩
      rcases List.mem_map.mp hp with ⟨p, hp', rfl⟩
      have hm : (⟨Γ ++ ((g₁ ++ g₂) ++ p.1), p.2⟩ : INeutral sig PA NA) ∈
          iActivePremises sig Γ (A :: Ω) (.inl B) :=
        List.mem_flatMap.mpr ⟨g₁ ++ g₂, mem_prodIncL.mpr ⟨g₁, hg₁, g₂, hg₂, rfl⟩,
          List.mem_map_of_mem hp'⟩
      simpa only [List.append_assoc] using h _ hm
  | inr r =>
      rcases List.mem_map.mp hS with ⟨g₂, hg₂, rfl⟩
      have hm : (⟨Γ ++ (g₁ ++ g₂), r⟩ : INeutral sig PA NA) ∈
          iActivePremises sig Γ (A :: Ω) (.inr r) :=
        List.mem_map_of_mem (mem_prodIncL.mpr ⟨g₁, hg₁, g₂, hg₂, rfl⟩)
      simpa only [List.append_assoc] using h _ hm

private theorem iActiveProv_mapL_cons
    {Γ : List (sig.Z × INPlus sig.Z PA NA)} {Ω : List (IPMinus sig.Z PA NA)}
    {γ : IActiveRight sig PA NA} {x : sig.Z × INPlus sig.Z PA NA}
    (f : ∀ {Γ' r}, IProv sig ⟨Γ', r⟩ → IProv sig ⟨x :: Γ', r⟩)
    (h : IActiveProv sig Γ Ω γ) : IActiveProv sig (x :: Γ) Ω γ := by
  cases γ with
  | inl A =>
      intro S hS
      rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
      rcases List.mem_map.mp hp with ⟨p, hp', rfl⟩
      exact f (h ⟨Γ ++ (g ++ p.1), p.2⟩ (List.mem_flatMap.mpr ⟨g, hg, List.mem_map_of_mem hp'⟩))
  | inr r =>
      intro S hS
      rcases List.mem_map.mp hS with ⟨g, hg, rfl⟩
      exact f (h ⟨Γ ++ g, r⟩ (List.mem_map_of_mem hg))

private theorem iActiveProv_mapL_head
    {Γ : List (sig.Z × INPlus sig.Z PA NA)} {Ω : List (IPMinus sig.Z PA NA)}
    {γ : IActiveRight sig PA NA} {x y : sig.Z × INPlus sig.Z PA NA}
    (f : ∀ {Γ' r}, IProv sig ⟨x :: Γ', r⟩ → IProv sig ⟨y :: Γ', r⟩)
    (h : IActiveProv sig (x :: Γ) Ω γ) : IActiveProv sig (y :: Γ) Ω γ := by
  cases γ with
  | inl A =>
      intro S hS
      rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
      rcases List.mem_map.mp hp with ⟨p, hp', rfl⟩
      exact f (h ⟨(x :: Γ) ++ (g ++ p.1), p.2⟩
        (List.mem_flatMap.mpr ⟨g, hg, List.mem_map_of_mem hp'⟩))
  | inr r =>
      intro S hS
      rcases List.mem_map.mp hS with ⟨g, hg, rfl⟩
      exact f (h ⟨(x :: Γ) ++ g, r⟩ (List.mem_map_of_mem hg))

private theorem iActiveProv_mapL_dup
    {Γ : List (sig.Z × INPlus sig.Z PA NA)} {Ω : List (IPMinus sig.Z PA NA)}
    {γ : IActiveRight sig PA NA} {x : sig.Z × INPlus sig.Z PA NA}
    (f : ∀ {Γ' r}, IProv sig ⟨x :: x :: Γ', r⟩ → IProv sig ⟨x :: Γ', r⟩)
    (h : IActiveProv sig (x :: x :: Γ) Ω γ) : IActiveProv sig (x :: Γ) Ω γ := by
  cases γ with
  | inl A =>
      intro S hS
      rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
      rcases List.mem_map.mp hp with ⟨p, hp', rfl⟩
      exact f (h ⟨(x :: x :: Γ) ++ (g ++ p.1), p.2⟩
        (List.mem_flatMap.mpr ⟨g, hg, List.mem_map_of_mem hp'⟩))
  | inr r =>
      intro S hS
      rcases List.mem_map.mp hS with ⟨g, hg, rfl⟩
      exact f (h ⟨(x :: x :: Γ) ++ g, r⟩ (List.mem_map_of_mem hg))

end IActivePhase

/-! ### Partitioning unfocused ISL sequents into passive and active zones -/

section IUnfocusedSplit

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

private def IsValidILeft (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (Γ : List (sig.Z × IFormula sig.Z PA NA)) : Prop :=
  ∀ x ∈ Γ, (∃ N, x.2 = .inr N) ∨ (∃ p, x.2 = .inl (.atom p)) ∨ x.1 = sig.lin

private def IsValidIRight (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (r : sig.Z × IFormula sig.Z PA NA) : Prop :=
  (∃ P, r.2 = .inl P) ∨ (∃ n, r.2 = .inr (.atom n)) ∨ r.1 = sig.lin

private def splitILeft : List (sig.Z × IFormula sig.Z PA NA) →
    List (sig.Z × INPlus sig.Z PA NA) × List (IPMinus sig.Z PA NA)
  | [] => ([], [])
  | (z, .inr N) :: rest =>
      let r := splitILeft rest
      ((z, .neg N) :: r.1, r.2)
  | (z, .inl (.atom p)) :: rest =>
      let r := splitILeft rest
      ((z, .patom p) :: r.1, r.2)
  | (_, .inl P) :: rest =>
      let r := splitILeft rest
      (r.1, .pos P :: r.2)

private def splitIRight : sig.Z × IFormula sig.Z PA NA → IActiveRight sig PA NA
  | (z, .inl P) => .inr (z, .pos P)
  | (z, .inr (.atom n)) => .inr (z, .natom n)
  | (_, .inr N) => .inl (.neg N)

private theorem splitILeft_append (L₁ L₂ : List (sig.Z × IFormula sig.Z PA NA)) :
    splitILeft (L₁ ++ L₂) =
      ((splitILeft L₁).1 ++ (splitILeft L₂).1, (splitILeft L₁).2 ++ (splitILeft L₂).2) := by
  induction L₁ with
  | nil => rfl
  | cons x xs ih =>
      rcases x with ⟨z, F⟩
      cases F with
      | inr N => simp only [List.cons_append, splitILeft, ih]
      | inl P => cases P <;> simp only [List.cons_append, splitILeft, ih]

private theorem splitILeft_perm {L₁ L₂ : List (sig.Z × IFormula sig.Z PA NA)} (h : L₁.Perm L₂) :
    (splitILeft L₁).1.Perm (splitILeft L₂).1 ∧ (splitILeft L₁).2.Perm (splitILeft L₂).2 := by
  induction h with
  | nil => exact ⟨List.Perm.refl _, List.Perm.refl _⟩
  | cons x _ ih =>
      rcases x with ⟨z, F⟩
      cases F with
      | inr N => exact ⟨ih.1.cons _, ih.2⟩
      | inl P =>
          cases P with
          | atom p => exact ⟨ih.1.cons _, ih.2⟩
          | tens _ _ | one | plus _ _ | zero | bang _ _ => exact ⟨ih.1, ih.2.cons _⟩
  | swap x y l =>
      rcases x with ⟨z₁, F₁⟩
      rcases y with ⟨z₂, F₂⟩
      cases F₁ with
      | inr N₁ =>
          cases F₂ with
          | inr N₂ => exact ⟨List.Perm.swap _ _ _, List.Perm.refl _⟩
          | inl P₂ =>
              cases P₂ with
              | atom p₂ => exact ⟨List.Perm.swap _ _ _, List.Perm.refl _⟩
              | tens _ _ | one | plus _ _ | zero | bang _ _ =>
                  exact ⟨List.Perm.refl _, List.Perm.refl _⟩
      | inl P₁ =>
          cases P₁ with
          | atom p₁ =>
              cases F₂ with
              | inr N₂ => exact ⟨List.Perm.swap _ _ _, List.Perm.refl _⟩
              | inl P₂ =>
                  cases P₂ with
                  | atom p₂ => exact ⟨List.Perm.swap _ _ _, List.Perm.refl _⟩
                  | tens _ _ | one | plus _ _ | zero | bang _ _ =>
                      exact ⟨List.Perm.refl _, List.Perm.refl _⟩
          | tens _ _ | one | plus _ _ | zero | bang _ _ =>
              cases F₂ with
              | inr N₂ => exact ⟨List.Perm.refl _, List.Perm.refl _⟩
              | inl P₂ =>
                  cases P₂ with
                  | atom p₂ => exact ⟨List.Perm.refl _, List.Perm.refl _⟩
                  | tens _ _ | one | plus _ _ | zero | bang _ _ =>
                      exact ⟨List.Perm.refl _, List.Perm.swap _ _ _⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩

private theorem splitILeft_mem_left {L : List (sig.Z × IFormula sig.Z PA NA)} :
    ∀ {x}, x ∈ (splitILeft L).1 → (x.1, x.2.toFormula) ∈ L := by
  induction L with
  | nil => intro _ h; exact nomatch h
  | cons y ys ih =>
      rcases y with ⟨z, F⟩
      cases F with
      | inr N =>
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih hx)
      | inl P =>
          cases P with
          | atom p =>
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ih hx)
          | tens _ _ | one | plus _ _ | zero | bang _ _ =>
              intro x hx; exact List.mem_cons_of_mem _ (ih hx)

private theorem splitILeft_active_mem_lin {L : List (sig.Z × IFormula sig.Z PA NA)}
    (hV : IsValidILeft sig L) (hNe : (splitILeft L).2 ≠ []) :
    ∃ F, (sig.lin, F) ∈ L := by
  induction L with
  | nil => exact absurd rfl hNe
  | cons x xs ih =>
      have hVxs : IsValidILeft sig xs := fun y hy ↦ hV y (List.mem_cons_of_mem _ hy)
      rcases x with ⟨z, F⟩
      cases F with
      | inr N =>
          rcases ih hVxs hNe with ⟨G, hG⟩; exact ⟨G, List.mem_cons_of_mem _ hG⟩
      | inl P =>
          cases P with
          | atom p =>
              rcases ih hVxs hNe with ⟨G, hG⟩; exact ⟨G, List.mem_cons_of_mem _ hG⟩
          | tens _ _ | one | plus _ _ | zero | bang _ _ =>
              have hEq : z = sig.lin := by
                rcases hV _ List.mem_cons_self with ⟨_, h⟩ | ⟨_, h⟩ | h
                · exact nomatch h
                · exact nomatch h
                · exact h
              subst hEq; exact ⟨_, List.mem_cons_self⟩

private theorem splitILeft_map_passive (Γ : List (sig.Z × INPlus sig.Z PA NA)) :
    splitILeft (Γ.map (Prod.map id INPlus.toFormula)) = (Γ, []) := by
  induction Γ with
  | nil => rfl
  | cons x xs ih =>
      rcases x with ⟨z, A⟩
      cases A <;>
        simp only [List.map_cons, Prod.map_apply, id_eq, INPlus.toFormula_neg,
          INPlus.toFormula_patom, splitILeft, ih]

private theorem iActiveProv_of_splitILeft_cons_inl (P : IPos sig.Z PA NA) {L γ} :
    IActiveProv sig (splitILeft ((sig.lin, .inl P) :: L)).1
      (splitILeft ((sig.lin, .inl P) :: L)).2 γ →
    IActiveProv sig (splitILeft L).1 (.pos P :: (splitILeft L).2) γ := by
  cases P with
  | atom p =>
      intro h
      refine iActiveProv_of_headL (.pos (.atom p)) fun g hg ↦ ?_
      rcases List.mem_singleton.mp hg with rfl
      exact iActiveProv_perm (List.perm_append_singleton _ _).symm (List.Perm.refl _) h
  | tens _ _ | one | plus _ _ | zero | bang _ _ => exact id

private theorem iActiveProv_of_splitILeft_cons_ipminus (A : IPMinus sig.Z PA NA) {L γ} :
    IActiveProv sig (splitILeft ((sig.lin, A.toFormula) :: L)).1
      (splitILeft ((sig.lin, A.toFormula) :: L)).2 γ →
    IActiveProv sig (splitILeft L).1 (A :: (splitILeft L).2) γ := by
  cases A with
  | pos P => exact iActiveProv_of_splitILeft_cons_inl P
  | natom n =>
      intro h
      refine iActiveProv_of_headL (.natom n) fun g hg ↦ ?_
      rcases List.mem_singleton.mp hg with rfl
      exact iActiveProv_perm (List.perm_append_singleton _ _).symm (List.Perm.refl _) h

private theorem iActiveProv_of_splitIRight_neg (N : INeg sig.Z PA NA) {Γ Ω} :
    IActiveProv sig Γ Ω (splitIRight (sig.lin, .inr N)) →
    IActiveProv sig Γ Ω (.inl (.neg N)) := by
  cases N with
  | atom n =>
      intro h S hS
      rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
      simp only [iDecompR_neg, iDecompNeg_atom, List.map_cons, List.map_nil,
        List.mem_singleton] at hp
      subst hp
      simpa only [List.append_nil] using h _ (List.mem_map_of_mem hg)
  | with_ _ _ | top | imp _ _ | qmark _ _ => exact id

private theorem iActiveProv_of_splitIRight_inplus (A : INPlus sig.Z PA NA) {Γ Ω} :
    IActiveProv sig Γ Ω (splitIRight (sig.lin, A.toFormula)) →
    IActiveProv sig Γ Ω (.inl A) := by
  cases A with
  | neg N => exact iActiveProv_of_splitIRight_neg N
  | patom p =>
      intro h S hS
      rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
      simp only [iDecompR_patom, List.map_cons, List.map_nil, List.mem_singleton] at hp
      subst hp
      simpa only [List.append_nil] using h _ (List.mem_map_of_mem hg)

private theorem iActiveProv_splitILeft_append_active :
    ∀ (Ω : List (IPMinus sig.Z PA NA)) {L γ},
      IActiveProv sig (splitILeft (L ++ Ω.map (fun A ↦ (sig.lin, A.toFormula)))).1
        (splitILeft (L ++ Ω.map (fun A ↦ (sig.lin, A.toFormula)))).2 γ →
      IActiveProv sig (splitILeft L).1 (Ω ++ (splitILeft L).2) γ
  | [], _, _, h => by simpa only [List.map_nil, List.append_nil, List.nil_append] using h
  | A :: Ω, L, γ, h => by
      have hPerm : (L ++ (A :: Ω).map (fun B ↦ (sig.lin, B.toFormula))).Perm
          ((sig.lin, A.toFormula) :: (L ++ Ω.map (fun B ↦ (sig.lin, B.toFormula)))) :=
        List.perm_middle
      have h1 := iActiveProv_perm (splitILeft_perm hPerm).1 (splitILeft_perm hPerm).2 h
      have h2 := iActiveProv_of_splitILeft_cons_ipminus A h1
      refine iActiveProv_of_headL A fun g hg ↦ ?_
      have h3 := iActiveProv_headL_elim h2 g hg
      have h4 : IActiveProv sig (splitILeft (g.map (Prod.map id INPlus.toFormula) ++ L ++
          Ω.map (fun B ↦ (sig.lin, B.toFormula)))).1
          (splitILeft (g.map (Prod.map id INPlus.toFormula) ++ L ++
          Ω.map (fun B ↦ (sig.lin, B.toFormula)))).2 γ := by
        simp only [List.append_assoc, splitILeft_append, splitILeft_map_passive,
          List.nil_append] at h3 ⊢
        exact iActiveProv_perm
          ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans List.perm_append_comm)
          (List.Perm.refl _) h3
      have h5 := iActiveProv_splitILeft_append_active Ω h4
      simp only [splitILeft_append, splitILeft_map_passive, List.nil_append] at h5
      exact iActiveProv_perm List.perm_append_comm (List.Perm.refl _) h5

end IUnfocusedSplit

/-! ### Main completeness translation from `IUnfocused` to `IActiveProv` -/

section ISLCompletenessMain

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

private theorem iActiveProv_of_iUnfocused (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop) :
    ∀ {Γ_u : List (sig.Z × IFormula sig.Z PA NA)} {r_u : sig.Z × IFormula sig.Z PA NA},
      IUnfocused sig Γ_u r_u →
      IsValidILeft sig Γ_u → IsValidIRight sig r_u →
      IActiveProv sig (splitILeft Γ_u).1 (splitILeft Γ_u).2 (splitIRight r_u) := by
  intro Γ_u r_u hd
  induction hd with
  | perm hL _ ih =>
      intro hVL hVR
      have hVL' : IsValidILeft sig _ := fun x hx ↦ hVL x (hL.mem_iff.mp hx)
      exact iActiveProv_perm (splitILeft_perm hL).1 (splitILeft_perm hL).2 (ih hVL' hVR)
  | @weakL Γ r u A hu _ ih =>
      intro hVL hVR
      have hVL' : IsValidILeft sig Γ := fun x hx ↦ hVL x (List.mem_cons_of_mem _ hx)
      have hBase := ih hVL' hVR
      cases A with
      | inr N => exact iActiveProv_mapL_cons (iProv_weakL hTop (.neg N) hu) hBase
      | inl P =>
          cases P with
          | atom p => exact iActiveProv_mapL_cons (iProv_weakL hTop (.patom p) hu) hBase
          | tens _ _ | one | plus _ _ | zero | bang _ _ =>
              have huLin : u = sig.lin := by
                rcases hVL _ List.mem_cons_self with ⟨_, h⟩ | ⟨_, h⟩ | h
                · exact nomatch h
                · exact nomatch h
                · exact h
              have hAll : ∀ w : sig.Z, w ∈ sig.unr := fun w ↦
                sig.unr_upward (hMin w) (huLin ▸ hu)
              refine iActiveProv_of_headL (.pos _) fun g _ ↦ ?_
              cases hγ : splitIRight r with
              | inl B =>
                  intro S hS
                  rcases List.mem_flatMap.mp hS with ⟨g₂, hg₂, hp⟩
                  rcases List.mem_map.mp hp with ⟨p, hp', rfl⟩
                  rw [hγ] at hBase
                  exact iProv_perm_l
                    ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
                      (List.perm_append_comm.append_right (g₂ ++ p.1)))
                    (iProv_weakL_list hTop (fun x _ ↦ hAll x.1)
                      (hBase _ (List.mem_flatMap.mpr ⟨g₂, hg₂, List.mem_map_of_mem hp'⟩)))
              | inr q =>
                  intro S hS
                  rcases List.mem_map.mp hS with ⟨g₂, hg₂, rfl⟩
                  rw [hγ] at hBase
                  exact iProv_perm_l
                    ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
                      (List.perm_append_comm.append_right g₂))
                    (iProv_weakL_list hTop (fun x _ ↦ hAll x.1)
                      (hBase _ (List.mem_map_of_mem hg₂)))
  | @contrL Γ r u A hu _ ih =>
      intro hVL hVR
      have hVL' : IsValidILeft sig ((u, A) :: (u, A) :: Γ) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hVL _ List.mem_cons_self) (hVL x)
      have hBase := ih hVL' hVR
      cases A with
      | inr N => exact iActiveProv_mapL_dup (iProv_contrL (.neg N) hu) hBase
      | inl P =>
          cases P with
          | atom p => exact iActiveProv_mapL_dup (iProv_contrL (.patom p) hu) hBase
          | tens _ _ | one | plus _ _ | zero | bang _ _ =>
              have huLin : u = sig.lin := by
                rcases hVL _ List.mem_cons_self with ⟨_, h⟩ | ⟨_, h⟩ | h
                · exact nomatch h
                · exact nomatch h
                · exact h
              have hAll : ∀ w : sig.Z, w ∈ sig.unr := fun w ↦
                sig.unr_upward (hMin w) (huLin ▸ hu)
              refine iActiveProv_of_headL (.pos _) fun g hg ↦ ?_
              have h2 := iActiveProv_headL_elim (iActiveProv_headL_elim hBase g hg) g hg
              cases hγ : splitIRight r with
              | inl B =>
                  intro S hS
                  rcases List.mem_flatMap.mp hS with ⟨g₂, hg₂, hp⟩
                  rcases List.mem_map.mp hp with ⟨p, hp', rfl⟩
                  rw [hγ] at h2
                  have hSub := h2 _ (List.mem_flatMap.mpr ⟨g₂, hg₂, List.mem_map_of_mem hp'⟩)
                  have hC := iProv_contrL_list (fun x _ ↦ hAll x.1)
                    (iProv_perm_l (by
                      have hP : (((splitILeft Γ).1 ++ g) ++ g ++ (g₂ ++ p.1)).Perm
                          ((g ++ g) ++ ((splitILeft Γ).1 ++ (g₂ ++ p.1))) := by
                        rw [List.append_assoc ((splitILeft Γ).1)]
                        exact (List.perm_append_comm.append_right (g₂ ++ p.1)).trans
                          (List.Perm.of_eq (List.append_assoc _ _ _))
                      exact hP) hSub)
                  exact iProv_perm_l
                    ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
                      (List.perm_append_comm.append_right (g₂ ++ p.1))) hC
              | inr q =>
                  intro S hS
                  rcases List.mem_map.mp hS with ⟨g₂, hg₂, rfl⟩
                  rw [hγ] at h2
                  have hSub := h2 _ (List.mem_map_of_mem hg₂)
                  have hC := iProv_contrL_list (fun x _ ↦ hAll x.1)
                    (iProv_perm_l (by
                      have hP : (((splitILeft Γ).1 ++ g) ++ g ++ g₂).Perm
                          ((g ++ g) ++ ((splitILeft Γ).1 ++ g₂)) := by
                        rw [List.append_assoc ((splitILeft Γ).1)]
                        exact (List.perm_append_comm.append_right g₂).trans
                          (List.Perm.of_eq (List.append_assoc _ _ _))
                      exact hP) hSub)
                  exact iProv_perm_l
                    ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
                      (List.perm_append_comm.append_right g₂)) hC
  | @derL Γ r z N _ ih =>
      intro hVL hVR
      have hVL' : IsValidILeft sig ((sig.lin, .inr N) :: Γ) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inl ⟨N, h ▸ rfl⟩)
          (fun h ↦ hVL x (List.mem_cons_of_mem _ h))
      exact iActiveProv_mapL_head (iProv_liftL hTop (hMin z) (.neg N)) (ih hVL' hVR)
  | @derR Γ z P _ ih =>
      intro hVL _
      have hVR' : IsValidIRight sig (sig.lin, .inl P) := Or.inl ⟨P, rfl⟩
      intro S hS
      rcases List.mem_map.mp hS with ⟨g, hg, rfl⟩
      exact iProv_liftR (hMin z) (.pos P) (ih hVL hVR' _ (List.mem_map_of_mem hg))
  | @idPos z p =>
      intro _ _ S hS
      simp only [splitILeft, splitIRight, iActivePremises_inr, iActivePremisesL_nil,
        List.mem_singleton] at hS
      subst hS
      exact iProv_step (.dr (.pr (.here []) AllUnr.nil)) (fun _ h ↦ nomatch h)
  | @idNeg z n =>
      intro _ _ S hS
      simp only [splitILeft, splitIRight, iActivePremises_inr, iActivePremisesL_nil,
        List.mem_singleton] at hS
      subst hS
      by_cases hlin : sig.lin ∈ sig.unr
      · exact iProv_step (.udl (.here []) hlin (.nl (AllUnr.cons hlin AllUnr.nil)))
          (fun _ h ↦ nomatch h)
      · exact iProv_step (.rdl (.here []) hlin (.nl AllUnr.nil)) (fun _ h ↦ nomatch h)
  | @tensR Γ₁ Γ₂ P Q _ _ ih₁ ih₂ =>
      intro hVL _
      have hVL₁ : IsValidILeft sig Γ₁ := fun x hx ↦ hVL x (List.mem_append_left _ hx)
      have hVL₂ : IsValidILeft sig Γ₂ := fun x hx ↦ hVL x (List.mem_append_right _ hx)
      have h₁ := ih₁ hVL₁ (Or.inl ⟨P, rfl⟩)
      have h₂ := ih₂ hVL₂ (Or.inl ⟨Q, rfl⟩)
      simp only [splitILeft_append, splitIRight]
      intro S hS
      rcases List.mem_map.mp hS with ⟨g, hg, rfl⟩
      rw [List.map_append] at hg
      rcases mem_prodIncLList_append.mp hg with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
      have hT := iProv_tensR_append hMin hTop
        (h₁ _ (List.mem_map_of_mem hg₁)) (h₂ _ (List.mem_map_of_mem hg₂))
      refine iProv_perm_l ?_ hT
      simp only [List.append_assoc]
      exact List.Perm.append_left _
        ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
          ((List.perm_append_comm.append_right _).trans
            (List.Perm.of_eq (List.append_assoc _ _ _))))
  | @tensL Γ r P Q _ ih =>
      intro hVL hVR
      have hVL' : IsValidILeft sig ((sig.lin, .inl P) :: (sig.lin, .inl Q) :: Γ) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inr (Or.inr (h ▸ rfl)))
          (fun hx' ↦ (List.mem_cons.mp hx').elim (fun h ↦ Or.inr (Or.inr (h ▸ rfl)))
            (fun h ↦ hVL x (List.mem_cons_of_mem _ h)))
      have h1 := iActiveProv_of_splitILeft_cons_inl P (ih hVL' hVR)
      dsimp only [splitILeft]
      refine iActiveProv_of_headL (.pos (.tens P Q)) fun g hg ↦ ?_
      rcases mem_prodIncL.mp hg with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
      have h2 := iActiveProv_headL_elim h1 g₁ hg₁
      have h3 : IActiveProv sig (splitILeft ((sig.lin, .inl Q) ::
          (g₁.map (Prod.map id INPlus.toFormula) ++ Γ))).1
          (splitILeft ((sig.lin, .inl Q) ::
          (g₁.map (Prod.map id INPlus.toFormula) ++ Γ))).2 (splitIRight r) := by
        cases Q with
        | atom q =>
            simp only [splitILeft, splitILeft_append, splitILeft_map_passive, List.nil_append]
            exact iActiveProv_perm (List.Perm.cons _ List.perm_append_comm) (List.Perm.refl _) h2
        | tens _ _ | one | plus _ _ | zero | bang _ _ =>
            simp only [splitILeft, splitILeft_append, splitILeft_map_passive, List.nil_append]
            exact iActiveProv_perm List.perm_append_comm (List.Perm.refl _) h2
      have h4 := iActiveProv_headL_elim (iActiveProv_of_splitILeft_cons_inl Q h3) g₂ hg₂
      simp only [splitILeft_append, splitILeft_map_passive, List.nil_append] at h4
      refine iActiveProv_perm ?_ (List.Perm.refl _) h4
      rw [← List.append_assoc]
      exact List.perm_append_comm.append_right g₂
  | oneR =>
      intro _ _ S hS
      simp only [splitILeft, splitIRight, iActivePremises_inr, iActivePremisesL_nil,
        List.mem_singleton] at hS
      subst hS
      exact iProv_step (.dr (.oneR AllUnr.nil)) (fun _ h ↦ nomatch h)
  | @oneL Γ r _ ih =>
      intro hVL hVR
      have hVL' : IsValidILeft sig Γ := fun x hx ↦ hVL x (List.mem_cons_of_mem _ hx)
      dsimp only [splitILeft]
      refine iActiveProv_of_headL (.pos .one) fun g hg ↦ ?_
      rcases List.mem_singleton.mp hg with rfl
      simpa only [List.append_nil] using ih hVL' hVR
  | @plusR₁ Γ P Q _ ih =>
      intro hVL _ S hS
      rcases List.mem_map.mp hS with ⟨g, hg, rfl⟩
      exact iProv_plusR₁ (ih hVL (Or.inl ⟨P, rfl⟩) _ (List.mem_map_of_mem hg))
  | @plusR₂ Γ P Q _ ih =>
      intro hVL _ S hS
      rcases List.mem_map.mp hS with ⟨g, hg, rfl⟩
      exact iProv_plusR₂ (ih hVL (Or.inl ⟨Q, rfl⟩) _ (List.mem_map_of_mem hg))
  | @plusL Γ r P Q _ _ ih₁ ih₂ =>
      intro hVL hVR
      have hVL₁ : IsValidILeft sig ((sig.lin, .inl P) :: Γ) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inr (Or.inr (h ▸ rfl)))
          (fun h ↦ hVL x (List.mem_cons_of_mem _ h))
      have hVL₂ : IsValidILeft sig ((sig.lin, .inl Q) :: Γ) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inr (Or.inr (h ▸ rfl)))
          (fun h ↦ hVL x (List.mem_cons_of_mem _ h))
      have h₁ := iActiveProv_of_splitILeft_cons_inl P (ih₁ hVL₁ hVR)
      have h₂ := iActiveProv_of_splitILeft_cons_inl Q (ih₂ hVL₂ hVR)
      dsimp only [splitILeft]
      refine iActiveProv_of_headL (.pos (.plus P Q)) fun g hg ↦ ?_
      rcases List.mem_append.mp hg with hg | hg
      · exact iActiveProv_headL_elim h₁ g hg
      · exact iActiveProv_headL_elim h₂ g hg
  | zeroL =>
      intro _ _
      dsimp only [splitILeft]
      exact iActiveProv_of_headL (.pos .zero) (fun _ hg ↦ nomatch hg)
  | @bangR Γ z A hΓ _ ih =>
      intro hVL _
      have hBase := iActiveProv_of_splitIRight_inplus A (ih hVL (Or.inr (Or.inr rfl)))
      dsimp only [splitIRight]
      intro S hS
      rcases List.mem_map.mp hS with ⟨g, hg, rfl⟩
      have hZone : ∀ x ∈ (splitILeft Γ).1 ++ g, sig.preorder.le z x.1 := by
        by_cases hΩ : (splitILeft Γ).2 = []
        · rw [hΩ] at hg
          simp only [List.map_nil, prodIncLList_nil, List.mem_singleton] at hg
          subst hg
          intro x hx
          rw [List.append_nil] at hx
          exact hΓ (x.1, x.2.toFormula) (splitILeft_mem_left hx)
        · rcases splitILeft_active_mem_lin hVL hΩ with ⟨F, hF⟩
          have hzLin : sig.preorder.le z sig.lin := hΓ (sig.lin, F) hF
          exact fun x _ ↦ sig.preorder.le_trans z sig.lin x.1 hzLin (hMin x.1)
      refine iProv_step (.dr (.bangR hZone)) (fun S' hS' ↦ ?_)
      change S' ∈ iActivePremisesR sig ((splitILeft Γ).1 ++ g) [] A at hS'
      rw [iActivePremisesR_nil] at hS'
      rcases List.mem_map.mp hS' with ⟨p, hp, rfl⟩
      have hSub := hBase ⟨(splitILeft Γ).1 ++ (g ++ p.1), p.2⟩
        (List.mem_flatMap.mpr ⟨g, hg, List.mem_map_of_mem hp⟩)
      simpa only [List.append_assoc] using hSub
  | @bangL Γ r z A _ ih =>
      intro hVL hVR
      have hVL' : IsValidILeft sig ((z, A.toFormula) :: Γ) := fun x hx ↦
        (List.mem_cons.mp hx).elim
          (fun h ↦ by cases A with
            | neg N => exact Or.inl ⟨N, h ▸ rfl⟩
            | patom p => exact Or.inr (Or.inl ⟨p, h ▸ rfl⟩))
          (fun h ↦ hVL x (List.mem_cons_of_mem _ h))
      have hBase := ih hVL' hVR
      dsimp only [splitILeft]
      refine iActiveProv_of_headL (.pos (.bang z A)) fun g hg ↦ ?_
      rcases List.mem_singleton.mp hg with rfl
      cases A with
      | neg N =>
          exact iActiveProv_perm (List.perm_append_singleton _ _).symm (List.Perm.refl _) hBase
      | patom p =>
          exact iActiveProv_perm (List.perm_append_singleton _ _).symm (List.Perm.refl _) hBase
  | @withR Γ N M _ _ ih₁ ih₂ =>
      intro hVL _
      have h₁ := iActiveProv_of_splitIRight_neg N (ih₁ hVL (Or.inr (Or.inr rfl)))
      have h₂ := iActiveProv_of_splitIRight_neg M (ih₂ hVL (Or.inr (Or.inr rfl)))
      dsimp only [splitIRight]
      intro S hS
      rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
      rcases List.mem_map.mp hp with ⟨p, hp', rfl⟩
      rcases List.mem_append.mp hp' with hp' | hp'
      · exact h₁ _ (List.mem_flatMap.mpr ⟨g, hg, List.mem_map_of_mem hp'⟩)
      · exact h₂ _ (List.mem_flatMap.mpr ⟨g, hg, List.mem_map_of_mem hp'⟩)
  | @withL₁ Γ r N M _ ih =>
      intro hVL hVR
      have hVL' : IsValidILeft sig ((sig.lin, .inr N) :: Γ) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inl ⟨N, h ▸ rfl⟩)
          (fun h ↦ hVL x (List.mem_cons_of_mem _ h))
      exact iActiveProv_mapL_head iProv_withL₁ (ih hVL' hVR)
  | @withL₂ Γ r N M _ ih =>
      intro hVL hVR
      have hVL' : IsValidILeft sig ((sig.lin, .inr M) :: Γ) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inl ⟨M, h ▸ rfl⟩)
          (fun h ↦ hVL x (List.mem_cons_of_mem _ h))
      exact iActiveProv_mapL_head iProv_withL₂ (ih hVL' hVR)
  | topR =>
      intro _ _ S hS
      rcases List.mem_flatMap.mp hS with ⟨_, _, hp⟩
      exact nomatch hp
  | @impR Γ P N _ ih =>
      intro hVL _
      have hVL' : IsValidILeft sig ((sig.lin, .inl P) :: Γ) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inr (Or.inr (h ▸ rfl))) (hVL x)
      have h1 := iActiveProv_of_splitILeft_cons_inl P
        (iActiveProv_of_splitIRight_neg N (ih hVL' (Or.inr (Or.inr rfl))))
      dsimp only [splitIRight]
      intro S hS
      rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
      rcases List.mem_map.mp hp with ⟨p, hp', rfl⟩
      rcases List.mem_flatMap.mp hp' with ⟨g₁, hg₁, hp₂⟩
      rcases List.mem_map.mp hp₂ with ⟨q, hq, rfl⟩
      have hSub := iActiveProv_headL_elim h1 g₁ hg₁
        ⟨((splitILeft Γ).1 ++ g₁) ++ (g ++ q.1), q.2⟩
        (List.mem_flatMap.mpr ⟨g, hg, List.mem_map_of_mem hq⟩)
      refine iProv_perm_l ?_ hSub
      simp only [List.append_assoc]
      exact List.Perm.append_left _
        ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
          ((List.perm_append_comm.append_right q.1).trans
            (List.Perm.of_eq (List.append_assoc _ _ _))))
  | @impL Γ₁ Γ₂ r P M _ _ ih₁ ih₂ =>
      intro hVL hVR
      have hVL₁ : IsValidILeft sig Γ₁ := fun x hx ↦ hVL x (List.mem_cons_of_mem _
        (List.mem_append_left _ hx))
      have hVL₂ : IsValidILeft sig ((sig.lin, .inr M) :: Γ₂) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inl ⟨M, h ▸ rfl⟩)
          (fun h ↦ hVL x (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
      have h₁ := ih₁ hVL₁ (Or.inl ⟨P, rfl⟩)
      have h₂ := ih₂ hVL₂ hVR
      simp only [splitILeft, splitILeft_append]
      cases hγ : splitIRight r with
      | inl B =>
          rw [hγ] at h₂
          intro S hS
          rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
          rcases List.mem_map.mp hp with ⟨p, hp', rfl⟩
          rw [List.map_append] at hg
          rcases mem_prodIncLList_append.mp hg with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
          have hI := iProv_impL_append hMin hTop
            (h₁ _ (List.mem_map_of_mem hg₁))
            (h₂ _ (List.mem_flatMap.mpr ⟨g₂, hg₂, List.mem_map_of_mem hp'⟩))
          refine iProv_perm_l (List.Perm.cons _ ?_) hI
          simp only [List.append_eq, List.append_assoc]
          exact List.Perm.append_left _
            ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
              ((List.perm_append_comm.append_right _).trans
                (List.Perm.of_eq (List.append_assoc _ _ _))))
      | inr q =>
          rw [hγ] at h₂
          intro S hS
          rcases List.mem_map.mp hS with ⟨g, hg, rfl⟩
          rw [List.map_append] at hg
          rcases mem_prodIncLList_append.mp hg with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
          have hI := iProv_impL_append hMin hTop
            (h₁ _ (List.mem_map_of_mem hg₁))
            (h₂ _ (List.mem_map_of_mem hg₂))
          refine iProv_perm_l (List.Perm.cons _ ?_) hI
          simp only [List.append_eq, List.append_assoc]
          exact List.Perm.append_left _
            ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
              ((List.perm_append_comm.append_right _).trans
                (List.Perm.of_eq (List.append_assoc _ _ _))))
  | @qmarkR Γ z A _ ih =>
      intro hVL _
      have hVR' : IsValidIRight sig (z, A.toFormula) := by
        cases A with
        | pos P => exact Or.inl ⟨P, rfl⟩
        | natom n => exact Or.inr (Or.inl ⟨n, rfl⟩)
      have hBase := ih hVL hVR'
      dsimp only [splitIRight]
      intro S hS
      rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
      simp only [iDecompR_neg, iDecompNeg_qmark, List.map_cons, List.map_nil,
        List.mem_singleton] at hp
      subst hp
      cases A with
      | pos P => simpa only [List.append_nil] using hBase _ (List.mem_map_of_mem hg)
      | natom n => simpa only [List.append_nil] using hBase _ (List.mem_map_of_mem hg)
  | @qmarkL Γ z y A B hΓ hy _ ih =>
      intro hVL hVR
      have hVL' : IsValidILeft sig ((sig.lin, A.toFormula) :: Γ) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inr (Or.inr (h ▸ rfl)))
          (fun h ↦ hVL x (List.mem_cons_of_mem _ h))
      have hBase := iActiveProv_of_splitILeft_cons_ipminus A (ih hVL' hVR)
      dsimp only [splitILeft]
      cases hγ : splitIRight (y, B) with
      | inl C =>
          have hyLin : y = sig.lin := by
            rcases hVR with ⟨P, hB⟩ | ⟨n, hB⟩ | hEq
            · dsimp only at hB; rw [hB] at hγ; exact nomatch hγ
            · dsimp only at hB; rw [hB] at hγ; exact nomatch hγ
            · exact hEq
          have hzAll : ∀ w : sig.Z, sig.preorder.le z w := fun w ↦
            sig.preorder.le_trans z sig.lin w (hyLin ▸ hy) (hMin w)
          rw [hγ] at hBase
          intro S hS
          rcases List.mem_flatMap.mp hS with ⟨g, hg, hp⟩
          rcases List.mem_map.mp hp with ⟨p, hp', rfl⟩
          by_cases hlin : sig.lin ∈ sig.unr
          · refine iProv_step (.udl (.here ((splitILeft Γ).1 ++ (g ++ p.1))) hlin
              (.qmarkL (fun x _ ↦ hzAll x.1) (hzAll p.2.1))) (fun S' hS' ↦ ?_)
            change S' ∈ iActivePremisesL sig
              ((sig.lin, .neg (.qmark z A)) :: ((splitILeft Γ).1 ++ (g ++ p.1))) [A] p.2 at hS'
            rw [iActivePremisesL_single] at hS'
            rcases List.mem_map.mp hS' with ⟨g', hg', rfl⟩
            have hSub := iActiveProv_headL_elim hBase g' hg'
              ⟨((splitILeft Γ).1 ++ g') ++ (g ++ p.1), p.2⟩
              (List.mem_flatMap.mpr ⟨g, hg, List.mem_map_of_mem hp'⟩)
            refine iProv_weakL hTop (.neg (.qmark z A)) hlin ?_
            refine iProv_perm_l ?_ hSub
            simp only [List.append_eq, List.append_assoc]
            exact List.Perm.append_left _
              ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
                ((List.perm_append_comm.append_right p.1).trans
                  ((List.Perm.of_eq (List.append_assoc _ _ _)).trans
                    (List.Perm.append_left g List.perm_append_comm))))
          · refine iProv_step (.rdl (.here ((splitILeft Γ).1 ++ (g ++ p.1))) hlin
              (.qmarkL (fun x _ ↦ hzAll x.1) (hzAll p.2.1))) (fun S' hS' ↦ ?_)
            change S' ∈ iActivePremisesL sig ((splitILeft Γ).1 ++ (g ++ p.1)) [A] p.2 at hS'
            rw [iActivePremisesL_single] at hS'
            rcases List.mem_map.mp hS' with ⟨g', hg', rfl⟩
            have hSub := iActiveProv_headL_elim hBase g' hg'
              ⟨((splitILeft Γ).1 ++ g') ++ (g ++ p.1), p.2⟩
              (List.mem_flatMap.mpr ⟨g, hg, List.mem_map_of_mem hp'⟩)
            refine iProv_perm_l ?_ hSub
            simp only [List.append_assoc]
            exact List.Perm.append_left _
              ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
                ((List.perm_append_comm.append_right p.1).trans
                  ((List.Perm.of_eq (List.append_assoc _ _ _)).trans
                    (List.Perm.append_left g List.perm_append_comm))))
      | inr q =>
          have hq1 : q.1 = y := by
            cases B with
            | inl P => cases hγ; rfl
            | inr N => cases N <;> cases hγ; rfl
          rw [hγ] at hBase
          intro S hS
          rcases List.mem_map.mp hS with ⟨g, hg, rfl⟩
          have hZone : ∀ x ∈ (splitILeft Γ).1 ++ g, sig.preorder.le z x.1 := by
            by_cases hΩ : (splitILeft Γ).2 = []
            · rw [hΩ] at hg
              simp only [List.map_nil, prodIncLList_nil, List.mem_singleton] at hg
              subst hg
              intro x hx
              rw [List.append_nil] at hx
              exact hΓ (x.1, x.2.toFormula) (splitILeft_mem_left hx)
            · rcases splitILeft_active_mem_lin
                (fun x hx ↦ hVL x (List.mem_cons_of_mem _ hx)) hΩ with ⟨F, hF⟩
              have hzLin : sig.preorder.le z sig.lin := hΓ (sig.lin, F) hF
              exact fun x _ ↦ sig.preorder.le_trans z sig.lin x.1 hzLin (hMin x.1)
          have hqLe : sig.preorder.le z q.1 := hq1 ▸ hy
          by_cases hlin : sig.lin ∈ sig.unr
          · refine iProv_step (.udl (.here ((splitILeft Γ).1 ++ g)) hlin
              (.qmarkL (fun x hx ↦ (List.mem_cons.mp hx).elim
                (fun h ↦ h ▸ hTop z sig.lin hlin) (hZone x)) hqLe)) (fun S' hS' ↦ ?_)
            change S' ∈ iActivePremisesL sig
              ((sig.lin, .neg (.qmark z A)) :: ((splitILeft Γ).1 ++ g)) [A] q at hS'
            rw [iActivePremisesL_single] at hS'
            rcases List.mem_map.mp hS' with ⟨g', hg', rfl⟩
            have hSub := iActiveProv_headL_elim hBase g' hg' _ (List.mem_map_of_mem hg)
            refine iProv_weakL hTop (.neg (.qmark z A)) hlin ?_
            refine iProv_perm_l ?_ hSub
            simp only [List.append_eq, List.append_assoc]
            exact List.Perm.append_left _ List.perm_append_comm
          · refine iProv_step (.rdl (.here ((splitILeft Γ).1 ++ g)) hlin
              (.qmarkL hZone hqLe)) (fun S' hS' ↦ ?_)
            change S' ∈ iActivePremisesL sig ((splitILeft Γ).1 ++ g) [A] q at hS'
            rw [iActivePremisesL_single] at hS'
            rcases List.mem_map.mp hS' with ⟨g', hg', rfl⟩
            have hSub := iActiveProv_headL_elim hBase g' hg' _ (List.mem_map_of_mem hg)
            refine iProv_perm_l ?_ hSub
            simp only [List.append_assoc]
            exact List.Perm.append_left _ List.perm_append_comm

private theorem isValidILeft_map_active (Γ : List (sig.Z × INPlus sig.Z PA NA))
    (Ω : List (IPMinus sig.Z PA NA)) :
    IsValidILeft sig
      (Γ.map (Prod.map id INPlus.toFormula) ++ Ω.map (fun A ↦ (sig.lin, A.toFormula))) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_map.mp hx with ⟨⟨z, A⟩, _, rfl⟩
    cases A with
    | neg N => exact Or.inl ⟨N, rfl⟩
    | patom p => exact Or.inr (Or.inl ⟨p, rfl⟩)
  · rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    exact Or.inr (Or.inr rfl)

/-- **Fact 9** (synthetic completeness for ISL, passive right, `main.tex:961-971`, part 2): under
`SubexpSig.IsLinMinimal` and `SubexpSig.IsUnrTop`, every unfocused derivation
`Γ, lin:Ω ⊩ z:Q⁻` translates to a Figure 2 focused derivation `Γ ; Ω ⊢ · ; z:Q⁻`. -/
public theorem isl_synthetic_completeness_passive (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    {Γ : List (sig.Z × INPlus sig.Z PA NA)} {Ω : List (IPMinus sig.Z PA NA)}
    {z : sig.Z} {Q : IPMinus sig.Z PA NA}
    (h : IUnfocused sig
      (Γ.map (Prod.map id INPlus.toFormula) ++ Ω.map (fun A ↦ (sig.lin, A.toFormula)))
      (z, Q.toFormula)) :
    Nonempty (IProof sig (.active Γ Ω (.inr (z, Q)))) := by
  have hVR : IsValidIRight sig (z, Q.toFormula) := by
    cases Q with
    | pos P => exact Or.inl ⟨P, rfl⟩
    | natom n => exact Or.inr (Or.inl ⟨n, rfl⟩)
  have h1 := iActiveProv_of_iUnfocused hMin hTop h (isValidILeft_map_active Γ Ω) hVR
  have h2 := iActiveProv_splitILeft_append_active Ω h1
  simp only [splitILeft_map_passive, List.append_nil] at h2
  have hR : splitIRight (z, Q.toFormula) = .inr (z, Q) := by cases Q <;> rfl
  rw [hR] at h2
  exact iProof_active_of_iActiveProv h2

/-- **Fact 9** (synthetic completeness for ISL, active right, `main.tex:961-971`, part 3): under
`SubexpSig.IsLinMinimal` and `SubexpSig.IsUnrTop`, every unfocused derivation
`Γ, lin:Ω ⊩ lin:N` translates to a Figure 2 focused derivation `Γ ; Ω ⊢ N ; ·`. -/
public theorem isl_synthetic_completeness_activeR (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    {Γ : List (sig.Z × INPlus sig.Z PA NA)} {Ω : List (IPMinus sig.Z PA NA)}
    {N : INeg sig.Z PA NA}
    (h : IUnfocused sig
      (Γ.map (Prod.map id INPlus.toFormula) ++ Ω.map (fun A ↦ (sig.lin, A.toFormula)))
      (sig.lin, .inr N)) :
    Nonempty (IProof sig (.active Γ Ω (.inl (.neg N)))) := by
  have h1 := iActiveProv_of_iUnfocused hMin hTop h (isValidILeft_map_active Γ Ω)
    (Or.inr (Or.inr rfl))
  have h2 := iActiveProv_splitILeft_append_active Ω h1
  simp only [splitILeft_map_passive, List.append_nil] at h2
  exact iProof_active_of_iActiveProv (iActiveProv_of_splitIRight_neg N h2)

/-- **Fact 9** (neutral-sequent synthetic completeness for ISL, `main.tex:961-971`). -/
public theorem isl_synthetic_completeness_neutral (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    {Γ : List (sig.Z × INPlus sig.Z PA NA)} {z : sig.Z} {Q : IPMinus sig.Z PA NA}
    (h : IUnfocused sig (Γ.map (Prod.map id INPlus.toFormula)) (z, Q.toFormula)) :
    Nonempty (IProof sig (.neutral ⟨Γ, (z, Q)⟩)) := by
  have hVL : IsValidILeft sig (Γ.map (Prod.map id INPlus.toFormula)) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨⟨w, A⟩, _, rfl⟩
    cases A with
    | neg N => exact Or.inl ⟨N, rfl⟩
    | patom p => exact Or.inr (Or.inl ⟨p, rfl⟩)
  have hVR : IsValidIRight sig (z, Q.toFormula) := by
    cases Q with
    | pos P => exact Or.inl ⟨P, rfl⟩
    | natom n => exact Or.inr (Or.inl ⟨n, rfl⟩)
  have h1 := iActiveProv_of_iUnfocused hMin hTop h hVL hVR
  have hR : splitIRight (z, Q.toFormula) = .inr (z, Q) := by cases Q <;> rfl
  simp only [splitILeft_map_passive, hR] at h1
  have h0 : IProv sig ⟨Γ, (z, Q)⟩ := h1 ⟨Γ, (z, Q)⟩ (by
    simp only [iActivePremises_inr, iActivePremisesL_nil, List.mem_singleton])
  exact (iProof_nonempty_iff_iSynthProof ⟨Γ, (z, Q)⟩).mpr h0

/-- **Fact 9** (synthetic soundness and completeness for ISL, `main.tex:961-971`): under
`SubexpSig.IsLinMinimal` and `SubexpSig.IsUnrTop`, unfocused provability, focused Figure 2
provability, and synthetic provability coincide on every neutral sequent. -/
public theorem isl_sound_and_complete_iff (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    (Γ : List (sig.Z × INPlus sig.Z PA NA)) (z : sig.Z) (Q : IPMinus sig.Z PA NA) :
    (IUnfocused sig (Γ.map (Prod.map id INPlus.toFormula)) (z, Q.toFormula) ↔
      Nonempty (IProof sig (.neutral ⟨Γ, (z, Q)⟩))) ∧
    (Nonempty (IProof sig (.neutral ⟨Γ, (z, Q)⟩)) ↔
      Nonempty (ISynthProof sig ⟨Γ, (z, Q)⟩)) :=
  ⟨⟨isl_synthetic_completeness_neutral hMin hTop,
    fun h ↦ h.elim isl_synthetic_soundness⟩,
   iProof_nonempty_iff_iSynthProof ⟨Γ, (z, Q)⟩⟩

/-- Synthetic soundness and completeness instantiated on polarised intuitionistic MALL
(`mallSig`). -/
public theorem mall_isl_sound_and_complete_iff
    (Γ : List (SubexpSig.mallSig.Z × INPlus SubexpSig.mallSig.Z PA NA))
    (z : SubexpSig.mallSig.Z) (Q : IPMinus SubexpSig.mallSig.Z PA NA) :
    IUnfocused SubexpSig.mallSig (Γ.map (Prod.map id INPlus.toFormula)) (z, Q.toFormula) ↔
      Nonempty (IProof SubexpSig.mallSig (.neutral ⟨Γ, (z, Q)⟩)) :=
  (isl_sound_and_complete_iff SubexpSig.mallSig_isLinMinimal SubexpSig.mallSig_isUnrTop Γ z Q).1

/-- Synthetic soundness and completeness instantiated on polarised ILL (`llSig`). -/
public theorem ill_isl_sound_and_complete_iff
    (Γ : List (SubexpSig.llSig.Z × INPlus SubexpSig.llSig.Z PA NA))
    (z : SubexpSig.llSig.Z) (Q : IPMinus SubexpSig.llSig.Z PA NA) :
    IUnfocused SubexpSig.llSig (Γ.map (Prod.map id INPlus.toFormula)) (z, Q.toFormula) ↔
      Nonempty (IProof SubexpSig.llSig (.neutral ⟨Γ, (z, Q)⟩)) :=
  (isl_sound_and_complete_iff SubexpSig.llSig_isLinMinimal SubexpSig.llSig_isUnrTop Γ z Q).1

/-- Synthetic soundness and completeness instantiated on polarised IL (`clSig`). -/
public theorem il_isl_sound_and_complete_iff
    (Γ : List (SubexpSig.clSig.Z × INPlus SubexpSig.clSig.Z PA NA))
    (z : SubexpSig.clSig.Z) (Q : IPMinus SubexpSig.clSig.Z PA NA) :
    IUnfocused SubexpSig.clSig (Γ.map (Prod.map id INPlus.toFormula)) (z, Q.toFormula) ↔
      Nonempty (IProof SubexpSig.clSig (.neutral ⟨Γ, (z, Q)⟩)) :=
  (isl_sound_and_complete_iff SubexpSig.clSig_isLinMinimal SubexpSig.clSig_isUnrTop Γ z Q).1

end ISLCompletenessMain

end Papers.arxiv_1006_3134

end
