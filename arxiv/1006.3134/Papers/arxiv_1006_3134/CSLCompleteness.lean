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

public import Papers.arxiv_1006_3134.CSLCompletenessSync

/-!
# Synthetic Completeness for Classical Subexponential Logic

This module proves **Fact (synthetic completeness for CSL)** (`main.tex:730-731`) under the
structural hypotheses `SubexpSig.IsLinMinimal` and `SubexpSig.IsUnrTop` (both shown necessary by
the compiling counterexamples in `CSLSoundness.lean`), together with the combined soundness and
completeness equivalence (`csl_sound_and_complete_iff`) and instantiations on `mallSig`, `llSig`,
and `clSig`.

## Main results

- `cProof_active_of_cActiveProv`: compiles active-phase synthetic provability `CActiveProv` into a
  raw Figure 1 `CProof` of an active sequent.
- `csl_synthetic_completeness`: Fact part 2 (`main.tex:730-731`) for arbitrary active sequents
  `Γ, lin:Ω ⊩ lin:Ξ, Δ → Nonempty (CProof sig (.active Γ Ω Ξ Δ))`.
- `csl_synthetic_completeness_neutral`: neutral-sequent completeness
  `Γ ⊩ Δ → Nonempty (CProof sig (.neutral ⟨Γ, Δ⟩))`.
- `csl_sound_and_complete_iff`: exact equivalence among `CUnfocused`, `Nonempty (CProof)`, and
  `Nonempty (CSynthProof)`.
-/

public section

namespace Papers.arxiv_1006_3134

universe u v w

/-! ### Active-phase compilation and `CActiveProv` combinators -/

section ActivePhase

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

private theorem cProof_active_decompPos :
    ∀ (P : CPos sig.Z PA NA) {Γ Ω Ξ Δ},
      (∀ p ∈ cDecompPos sig P,
        Nonempty (CProof sig (.active (Γ ++ p.1) Ω Ξ (Δ ++ p.2)))) →
      Nonempty (CProof sig (.active Γ (.pos P :: Ω) Ξ Δ))
  | .atom p, Γ, Ω, Ξ, Δ, h =>
      (h ([(sig.lin, .patom p)], []) List.mem_cons_self).elim fun d ↦
        ⟨.alPos (.here Ω) (by simpa only [List.append_nil] using d)⟩
  | .tens P Q, Γ, Ω, Ξ, Δ, h =>
      (cProof_active_decompPos P fun p₁ hp₁ ↦
        cProof_active_decompPos Q fun p₂ hp₂ ↦ by
          simpa only [List.append_assoc] using
            h (p₁.1 ++ p₂.1, p₁.2 ++ p₂.2) (mem_prodInc.mpr ⟨p₁, hp₁, p₂, hp₂, rfl⟩)).elim
        fun d ↦ ⟨.tensL (.here Ω) d⟩
  | .one, Γ, Ω, Ξ, Δ, h =>
      (h ([], []) List.mem_cons_self).elim fun d ↦
        ⟨.oneL (.here Ω) (by simpa only [List.append_nil] using d)⟩
  | .plus P Q, Γ, Ω, Ξ, Δ, h =>
      (cProof_active_decompPos P fun p hp ↦ h p (List.mem_append_left _ hp)).elim fun d₁ ↦
        (cProof_active_decompPos Q fun p hp ↦ h p (List.mem_append_right _ hp)).elim fun d₂ ↦
          ⟨.plusL (.here Ω) d₁ d₂⟩
  | .zero, _, Ω, _, _, _ => ⟨.zeroL (.here Ω)⟩
  | .bang z A, Γ, Ω, Ξ, Δ, h =>
      (h ([(z, A)], []) List.mem_cons_self).elim fun d ↦
        ⟨.bangL (.here Ω) (by simpa only [List.append_nil] using d)⟩

private theorem cProof_active_decompNeg :
    ∀ (N : CNeg sig.Z PA NA) {Γ Ω Ξ Δ},
      (∀ p ∈ cDecompNeg sig N,
        Nonempty (CProof sig (.active (Γ ++ p.1) Ω Ξ (Δ ++ p.2)))) →
      Nonempty (CProof sig (.active Γ Ω (.neg N :: Ξ) Δ))
  | .atom n, Γ, Ω, Ξ, Δ, h =>
      (h ([], [(sig.lin, .natom n)]) List.mem_cons_self).elim fun d ↦
        ⟨.arNeg (.here Ξ) (by simpa only [List.append_nil] using d)⟩
  | .with_ N M, Γ, Ω, Ξ, Δ, h =>
      (cProof_active_decompNeg N fun p hp ↦ h p (List.mem_append_left _ hp)).elim fun d₁ ↦
        (cProof_active_decompNeg M fun p hp ↦ h p (List.mem_append_right _ hp)).elim fun d₂ ↦
          ⟨.withR (.here Ξ) d₁ d₂⟩
  | .top, _, _, Ξ, _, _ => ⟨.topR (.here Ξ)⟩
  | .par N M, Γ, Ω, Ξ, Δ, h =>
      (cProof_active_decompNeg N fun p₁ hp₁ ↦
        cProof_active_decompNeg M fun p₂ hp₂ ↦ by
          simpa only [List.append_assoc] using
            h (p₁.1 ++ p₂.1, p₁.2 ++ p₂.2) (mem_prodInc.mpr ⟨p₁, hp₁, p₂, hp₂, rfl⟩)).elim
        fun d ↦ ⟨.parR (.here Ξ) d⟩
  | .bot, Γ, Ω, Ξ, Δ, h =>
      (h ([], []) List.mem_cons_self).elim fun d ↦
        ⟨.botR (.here Ξ) (by simpa only [List.append_nil] using d)⟩
  | .imp P N, Γ, Ω, Ξ, Δ, h =>
      (cProof_active_decompPos P fun p₁ hp₁ ↦
        cProof_active_decompNeg N fun p₂ hp₂ ↦ by
          simpa only [List.append_assoc] using
            h (p₁.1 ++ p₂.1, p₁.2 ++ p₂.2) (mem_prodInc.mpr ⟨p₁, hp₁, p₂, hp₂, rfl⟩)).elim
        fun d ↦ ⟨.impR (.here Ξ) d⟩
  | .qmark z A, Γ, Ω, Ξ, Δ, h =>
      (h ([], [(z, A)]) List.mem_cons_self).elim fun d ↦
        ⟨.qmarkR (.here Ξ) (by simpa only [List.append_nil] using d)⟩

private theorem cProof_active_of_cActiveProv_nilL :
    ∀ {Ξ : List (CNPlus sig.Z PA NA)} {Γ Δ},
      CActiveProv sig Γ [] Ξ Δ → Nonempty (CProof sig (.active Γ [] Ξ Δ))
  | [], Γ, Δ, h =>
      have h0 : CProv sig ⟨Γ, Δ⟩ := by
        have hm : (⟨Γ, Δ⟩ : CNeutral sig PA NA) ∈ cActivePremises sig Γ [] [] Δ := by
          simp only [cActivePremises_nil, List.mem_singleton]
        exact h _ hm
      (cProof_nonempty_iff_cSynthProof ⟨Γ, Δ⟩).mpr h0 |>.elim fun d ↦ ⟨.activeDone d⟩
  | A :: Ξ, Γ, Δ, h => by
      have hStep : ∀ p ∈ cDecompR sig A, CActiveProv sig (Γ ++ p.1) [] Ξ (Δ ++ p.2) := by
        intro p hp S hS
        rcases List.mem_map.mp hS with ⟨q, hq, rfl⟩
        have hMem : (p.1 ++ q.1, p.2 ++ q.2) ∈
            prodIncList (([] : List (CPMinus sig.Z PA NA)).map (cDecompL sig) ++
              (A :: Ξ).map (cDecompR sig)) :=
          mem_prodInc.mpr ⟨p, hp, q, hq, rfl⟩
        simpa only [List.append_assoc] using h _ (List.mem_map_of_mem hMem)
      cases A with
      | neg N => exact cProof_active_decompNeg N fun p hp ↦
          cProof_active_of_cActiveProv_nilL (hStep p hp)
      | patom p =>
          refine (cProof_active_of_cActiveProv_nilL (hStep ([], [(sig.lin, .pos (.atom p))])
            List.mem_cons_self)).elim fun d ↦ ⟨.arPos (.here Ξ) ?_⟩
          simpa only [List.append_nil] using d

/-- Every `CActiveProv` derivation compiles to a raw Figure 1 `CProof` of the active sequent. -/
public theorem cProof_active_of_cActiveProv :
    ∀ {Ω : List (CPMinus sig.Z PA NA)} {Γ Ξ Δ},
      CActiveProv sig Γ Ω Ξ Δ → Nonempty (CProof sig (.active Γ Ω Ξ Δ))
  | [], _, _, _, h => cProof_active_of_cActiveProv_nilL h
  | A :: Ω, Γ, Ξ, Δ, h => by
      have hStep : ∀ p ∈ cDecompL sig A, CActiveProv sig (Γ ++ p.1) Ω Ξ (Δ ++ p.2) := by
        intro p hp S hS
        rcases List.mem_map.mp hS with ⟨q, hq, rfl⟩
        have hMem : (p.1 ++ q.1, p.2 ++ q.2) ∈
            prodIncList ((A :: Ω).map (cDecompL sig) ++ Ξ.map (cDecompR sig)) :=
          mem_prodInc.mpr ⟨p, hp, q, hq, rfl⟩
        simpa only [List.append_assoc] using h _ (List.mem_map_of_mem hMem)
      cases A with
      | pos P => exact cProof_active_decompPos P fun p hp ↦
          cProof_active_of_cActiveProv (hStep p hp)
      | natom n =>
          refine (cProof_active_of_cActiveProv (hStep ([(sig.lin, .neg (.atom n))], [])
            List.mem_cons_self)).elim fun d ↦ ⟨.alNeg (.here Ω) ?_⟩
          simpa only [List.append_nil] using d

private theorem mem_prodIncList_append {α β : Type*} :
    ∀ {xs ys : List (List (List α × List β))} {p : List α × List β},
      p ∈ prodIncList (xs ++ ys) ↔
        ∃ p₁ ∈ prodIncList xs, ∃ p₂ ∈ prodIncList ys, p = (p₁.1 ++ p₂.1, p₁.2 ++ p₂.2)
  | [], ys, p => by
      simp only [List.nil_append, prodIncList, List.mem_singleton]
      constructor
      · intro hp; exact ⟨([], []), rfl, p, hp, by rcases p with ⟨a, b⟩; rfl⟩
      · rintro ⟨_, rfl, p₂, hp₂, rfl⟩; exact hp₂
  | x :: xs, ys, p => by
      simp only [List.cons_append, prodIncList, mem_prodInc]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rcases mem_prodIncList_append.mp hb with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
        exact ⟨(a.1 ++ p₁.1, a.2 ++ p₁.2), ⟨a, ha, p₁, hp₁, rfl⟩, p₂, hp₂,
          by simp only [List.append_assoc]⟩
      · rintro ⟨_, ⟨a, ha, p₁, hp₁, rfl⟩, p₂, hp₂, rfl⟩
        exact ⟨a, ha, (p₁.1 ++ p₂.1, p₁.2 ++ p₂.2),
          mem_prodIncList_append.mpr ⟨p₁, hp₁, p₂, hp₂, rfl⟩, by simp only [List.append_assoc]⟩

private theorem cActiveProv_perm
    {Γ₁ Γ₂ : List (sig.Z × CNPlus sig.Z PA NA)}
    {Ω₁ Ω₂ : List (CPMinus sig.Z PA NA)}
    {Ξ₁ Ξ₂ : List (CNPlus sig.Z PA NA)}
    {Δ₁ Δ₂ : List (sig.Z × CPMinus sig.Z PA NA)}
    (hΓ : Γ₁.Perm Γ₂) (hΩ : Ω₁.Perm Ω₂) (hΞ : Ξ₁.Perm Ξ₂) (hΔ : Δ₁.Perm Δ₂)
    (h : CActiveProv sig Γ₁ Ω₁ Ξ₁ Δ₁) : CActiveProv sig Γ₂ Ω₂ Ξ₂ Δ₂ := by
  intro S hS
  rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
  have hPerm : (Ω₁.map (cDecompL sig) ++ Ξ₁.map (cDecompR sig)).Perm
      (Ω₂.map (cDecompL sig) ++ Ξ₂.map (cDecompR sig)) := (hΩ.map _).append (hΞ.map _)
  rcases mem_prodIncList_perm hPerm hp with ⟨q, hq, hq1, hq2⟩
  exact cProv_perm_lr (hΓ.append hq1) (hΔ.append hq2)
    (h ⟨Γ₁ ++ q.1, Δ₁ ++ q.2⟩ (List.mem_map_of_mem hq))

private theorem cActiveProv_of_headL {Γ Ω Ξ Δ} (A : CPMinus sig.Z PA NA)
    (h : ∀ p ∈ cDecompL sig A, CActiveProv sig (Γ ++ p.1) Ω Ξ (Δ ++ p.2)) :
    CActiveProv sig Γ (A :: Ω) Ξ Δ := by
  intro S hS
  rcases List.mem_map.mp hS with ⟨pq, hpq, rfl⟩
  rcases mem_prodInc.mp hpq with ⟨p, hp, q, hq, rfl⟩
  simpa only [List.append_assoc] using
    h p hp ⟨(Γ ++ p.1) ++ q.1, (Δ ++ p.2) ++ q.2⟩ (List.mem_map_of_mem hq)

private theorem cActiveProv_headL_elim {Γ Ω Ξ Δ} {A : CPMinus sig.Z PA NA}
    (h : CActiveProv sig Γ (A :: Ω) Ξ Δ) :
    ∀ p ∈ cDecompL sig A, CActiveProv sig (Γ ++ p.1) Ω Ξ (Δ ++ p.2) := by
  intro p hp S hS
  rcases List.mem_map.mp hS with ⟨q, hq, rfl⟩
  have hm : (p.1 ++ q.1, p.2 ++ q.2) ∈
      prodIncList ((A :: Ω).map (cDecompL sig) ++ Ξ.map (cDecompR sig)) :=
    mem_prodInc.mpr ⟨p, hp, q, hq, rfl⟩
  simpa only [List.append_assoc] using h _ (List.mem_map_of_mem hm)

private theorem cActiveProv_of_headR {Γ Ω Ξ Δ} (A : CNPlus sig.Z PA NA)
    (h : ∀ p ∈ cDecompR sig A, CActiveProv sig (Γ ++ p.1) Ω Ξ (Δ ++ p.2)) :
    CActiveProv sig Γ Ω (A :: Ξ) Δ := by
  intro S hS
  rcases List.mem_map.mp hS with ⟨pq, hpq, rfl⟩
  have hPerm : (cDecompR sig A :: (Ω.map (cDecompL sig) ++ Ξ.map (cDecompR sig))).Perm
      (Ω.map (cDecompL sig) ++ (A :: Ξ).map (cDecompR sig)) := List.perm_middle.symm
  rcases mem_prodIncList_perm hPerm hpq with ⟨r, hr, hr1, hr2⟩
  rcases mem_prodInc.mp hr with ⟨p, hp, q, hq, rfl⟩
  refine cProv_perm_lr (hr1.append_left Γ) (hr2.append_left Δ) ?_
  simpa only [List.append_assoc] using
    h p hp ⟨(Γ ++ p.1) ++ q.1, (Δ ++ p.2) ++ q.2⟩ (List.mem_map_of_mem hq)

private theorem cActiveProv_headR_elim {Γ Ω Ξ Δ} {A : CNPlus sig.Z PA NA}
    (h : CActiveProv sig Γ Ω (A :: Ξ) Δ) :
    ∀ p ∈ cDecompR sig A, CActiveProv sig (Γ ++ p.1) Ω Ξ (Δ ++ p.2) := by
  intro p hp S hS
  rcases List.mem_map.mp hS with ⟨q, hq, rfl⟩
  have hPerm : (Ω.map (cDecompL sig) ++ (A :: Ξ).map (cDecompR sig)).Perm
      (cDecompR sig A :: (Ω.map (cDecompL sig) ++ Ξ.map (cDecompR sig))) := List.perm_middle
  rcases mem_prodIncList_perm hPerm (mem_prodInc.mpr ⟨p, hp, q, hq, rfl⟩) with ⟨r, hr, hr1, hr2⟩
  refine cProv_perm_lr ?_ ?_ (h ⟨Γ ++ r.1, Δ ++ r.2⟩ (List.mem_map_of_mem hr))
  · simpa only [List.append_assoc] using hr1.append_left Γ
  · simpa only [List.append_assoc] using hr2.append_left Δ

private theorem cProv_tensR_append (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    {Γ₁ Γ₂ Δ₁ Δ₂} {P Q : CPos sig.Z PA NA}
    (h₁ : CProv sig ⟨Γ₁, (sig.lin, .pos P) :: Δ₁⟩)
    (h₂ : CProv sig ⟨Γ₂, (sig.lin, .pos Q) :: Δ₂⟩) :
    CProv sig ⟨Γ₁ ++ Γ₂, (sig.lin, .pos (.tens P Q)) :: (Δ₁ ++ Δ₂)⟩ := by
  let spL₁ := CtxSplit.allLeft (U := sig.unr) Γ₁
  let spL₂ := CtxSplit.allRight (U := sig.unr) Γ₂
  let spR₁ := CtxSplit.allLeft (U := sig.unr) Δ₁
  let spR₂ := CtxSplit.allRight (U := sig.unr) Δ₂
  have h₁' : CProv sig ⟨Γ₁ ++ spL₂.1, (sig.lin, .pos P) :: (Δ₁ ++ spR₂.1)⟩ :=
    cProv_perm_lr List.perm_append_comm (List.Perm.cons _ List.perm_append_comm)
      (cProv_weakL_list hTop (CtxSplit.allRight_allUnr Γ₂)
        (cProv_perm_lr (List.Perm.refl _) List.perm_middle
          (cProv_weakR_list hTop (CtxSplit.allRight_allUnr Δ₂) h₁)))
  have h₂' : CProv sig ⟨spL₁.1 ++ Γ₂, (sig.lin, .pos Q) :: (spR₁.1 ++ Δ₂)⟩ :=
    cProv_weakL_list hTop (CtxSplit.allLeft_allUnr Γ₁)
      (cProv_perm_lr (List.Perm.refl _) List.perm_middle
        (cProv_weakR_list hTop (CtxSplit.allLeft_allUnr Δ₁) h₂))
  exact cProv_tensR hMin hTop (spL₁.2.append spL₂.2) (spR₁.2.append spR₂.2) h₁' h₂'

private theorem cProv_parL_append (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    {Γ₁ Γ₂ Δ₁ Δ₂} {N M : CNeg sig.Z PA NA}
    (h₁ : CProv sig ⟨(sig.lin, .neg N) :: Γ₁, Δ₁⟩)
    (h₂ : CProv sig ⟨(sig.lin, .neg M) :: Γ₂, Δ₂⟩) :
    CProv sig ⟨(sig.lin, .neg (.par N M)) :: (Γ₁ ++ Γ₂), Δ₁ ++ Δ₂⟩ := by
  let spL₁ := CtxSplit.allLeft (U := sig.unr) Γ₁
  let spL₂ := CtxSplit.allRight (U := sig.unr) Γ₂
  let spR₁ := CtxSplit.allLeft (U := sig.unr) Δ₁
  let spR₂ := CtxSplit.allRight (U := sig.unr) Δ₂
  have h₁' : CProv sig ⟨(sig.lin, .neg N) :: (Γ₁ ++ spL₂.1), Δ₁ ++ spR₂.1⟩ :=
    cProv_perm_lr (List.Perm.cons _ List.perm_append_comm) List.perm_append_comm
      (cProv_weakR_list hTop (CtxSplit.allRight_allUnr Δ₂)
        (cProv_perm_lr List.perm_middle (List.Perm.refl _)
          (cProv_weakL_list hTop (CtxSplit.allRight_allUnr Γ₂) h₁)))
  have h₂' : CProv sig ⟨(sig.lin, .neg M) :: (spL₁.1 ++ Γ₂), spR₁.1 ++ Δ₂⟩ :=
    cProv_weakR_list hTop (CtxSplit.allLeft_allUnr Δ₁)
      (cProv_perm_lr List.perm_middle (List.Perm.refl _)
        (cProv_weakL_list hTop (CtxSplit.allLeft_allUnr Γ₁) h₂))
  exact cProv_parL hMin hTop (spL₁.2.append spL₂.2) (spR₁.2.append spR₂.2) h₁' h₂'

private theorem cProv_impL_append (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    {Γ₁ Γ₂ Δ₁ Δ₂} {P : CPos sig.Z PA NA} {M : CNeg sig.Z PA NA}
    (h₁ : CProv sig ⟨Γ₁, (sig.lin, .pos P) :: Δ₁⟩)
    (h₂ : CProv sig ⟨(sig.lin, .neg M) :: Γ₂, Δ₂⟩) :
    CProv sig ⟨(sig.lin, .neg (.imp P M)) :: (Γ₁ ++ Γ₂), Δ₁ ++ Δ₂⟩ := by
  let spL₁ := CtxSplit.allLeft (U := sig.unr) Γ₁
  let spL₂ := CtxSplit.allRight (U := sig.unr) Γ₂
  let spR₁ := CtxSplit.allLeft (U := sig.unr) Δ₁
  let spR₂ := CtxSplit.allRight (U := sig.unr) Δ₂
  have h₁' : CProv sig ⟨Γ₁ ++ spL₂.1, (sig.lin, .pos P) :: (Δ₁ ++ spR₂.1)⟩ :=
    cProv_perm_lr List.perm_append_comm (List.Perm.cons _ List.perm_append_comm)
      (cProv_weakL_list hTop (CtxSplit.allRight_allUnr Γ₂)
        (cProv_perm_lr (List.Perm.refl _) List.perm_middle
          (cProv_weakR_list hTop (CtxSplit.allRight_allUnr Δ₂) h₁)))
  have h₂' : CProv sig ⟨(sig.lin, .neg M) :: (spL₁.1 ++ Γ₂), spR₁.1 ++ Δ₂⟩ :=
    cProv_weakR_list hTop (CtxSplit.allLeft_allUnr Δ₁)
      (cProv_perm_lr List.perm_middle (List.Perm.refl _)
        (cProv_weakL_list hTop (CtxSplit.allLeft_allUnr Γ₁) h₂))
  exact cProv_impL hMin hTop (spL₁.2.append spL₂.2) (spR₁.2.append spR₂.2) h₁' h₂'

end ActivePhase

/-! ### Partitioning unfocused sequents into passive and active zones -/

section UnfocusedSplit

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

private def IsValidULeft (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (Γ : List (sig.Z × CFormula sig.Z PA NA)) : Prop :=
  ∀ x ∈ Γ, (∃ N, x.2 = .inr N) ∨ (∃ p, x.2 = .inl (.atom p)) ∨ x.1 = sig.lin

private def IsValidURight (sig : SubexpSig.{u}) {PA : Type v} {NA : Type w}
    (Δ : List (sig.Z × CFormula sig.Z PA NA)) : Prop :=
  ∀ y ∈ Δ, (∃ P, y.2 = .inl P) ∨ (∃ n, y.2 = .inr (.atom n)) ∨ y.1 = sig.lin

private def splitULeft : List (sig.Z × CFormula sig.Z PA NA) →
    List (sig.Z × CNPlus sig.Z PA NA) × List (CPMinus sig.Z PA NA)
  | [] => ([], [])
  | (z, .inr N) :: rest =>
      let r := splitULeft rest
      ((z, .neg N) :: r.1, r.2)
  | (z, .inl (.atom p)) :: rest =>
      let r := splitULeft rest
      ((z, .patom p) :: r.1, r.2)
  | (_, .inl P) :: rest =>
      let r := splitULeft rest
      (r.1, .pos P :: r.2)

private def splitURight : List (sig.Z × CFormula sig.Z PA NA) →
    List (sig.Z × CPMinus sig.Z PA NA) × List (CNPlus sig.Z PA NA)
  | [] => ([], [])
  | (z, .inl P) :: rest =>
      let r := splitURight rest
      ((z, .pos P) :: r.1, r.2)
  | (z, .inr (.atom n)) :: rest =>
      let r := splitURight rest
      ((z, .natom n) :: r.1, r.2)
  | (_, .inr N) :: rest =>
      let r := splitURight rest
      (r.1, .neg N :: r.2)

private theorem splitULeft_append (L₁ L₂ : List (sig.Z × CFormula sig.Z PA NA)) :
    splitULeft (L₁ ++ L₂) =
      ((splitULeft L₁).1 ++ (splitULeft L₂).1, (splitULeft L₁).2 ++ (splitULeft L₂).2) := by
  induction L₁ with
  | nil => rfl
  | cons x xs ih =>
      rcases x with ⟨z, F⟩
      cases F with
      | inr N => simp only [List.cons_append, splitULeft, ih]
      | inl P => cases P <;> simp only [List.cons_append, splitULeft, ih]

private theorem splitURight_append (R₁ R₂ : List (sig.Z × CFormula sig.Z PA NA)) :
    splitURight (R₁ ++ R₂) =
      ((splitURight R₁).1 ++ (splitURight R₂).1, (splitURight R₁).2 ++ (splitURight R₂).2) := by
  induction R₁ with
  | nil => rfl
  | cons x xs ih =>
      rcases x with ⟨z, F⟩
      cases F with
      | inl P => simp only [List.cons_append, splitURight, ih]
      | inr N => cases N <;> simp only [List.cons_append, splitURight, ih]

private theorem splitULeft_perm {L₁ L₂ : List (sig.Z × CFormula sig.Z PA NA)} (h : L₁.Perm L₂) :
    (splitULeft L₁).1.Perm (splitULeft L₂).1 ∧ (splitULeft L₁).2.Perm (splitULeft L₂).2 := by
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

private theorem splitURight_perm {R₁ R₂ : List (sig.Z × CFormula sig.Z PA NA)} (h : R₁.Perm R₂) :
    (splitURight R₁).1.Perm (splitURight R₂).1 ∧ (splitURight R₁).2.Perm (splitURight R₂).2 := by
  induction h with
  | nil => exact ⟨List.Perm.refl _, List.Perm.refl _⟩
  | cons x _ ih =>
      rcases x with ⟨z, F⟩
      cases F with
      | inl P => exact ⟨ih.1.cons _, ih.2⟩
      | inr N =>
          cases N with
          | atom n => exact ⟨ih.1.cons _, ih.2⟩
          | with_ _ _ | top | par _ _ | bot | imp _ _ | qmark _ _ => exact ⟨ih.1, ih.2.cons _⟩
  | swap x y l =>
      rcases x with ⟨z₁, F₁⟩
      rcases y with ⟨z₂, F₂⟩
      cases F₁ with
      | inl P₁ =>
          cases F₂ with
          | inl P₂ => exact ⟨List.Perm.swap _ _ _, List.Perm.refl _⟩
          | inr N₂ =>
              cases N₂ with
              | atom n₂ => exact ⟨List.Perm.swap _ _ _, List.Perm.refl _⟩
              | with_ _ _ | top | par _ _ | bot | imp _ _ | qmark _ _ =>
                  exact ⟨List.Perm.refl _, List.Perm.refl _⟩
      | inr N₁ =>
          cases N₁ with
          | atom n₁ =>
              cases F₂ with
              | inl P₂ => exact ⟨List.Perm.swap _ _ _, List.Perm.refl _⟩
              | inr N₂ =>
                  cases N₂ with
                  | atom n₂ => exact ⟨List.Perm.swap _ _ _, List.Perm.refl _⟩
                  | with_ _ _ | top | par _ _ | bot | imp _ _ | qmark _ _ =>
                      exact ⟨List.Perm.refl _, List.Perm.refl _⟩
          | with_ _ _ | top | par _ _ | bot | imp _ _ | qmark _ _ =>
              cases F₂ with
              | inl P₂ => exact ⟨List.Perm.refl _, List.Perm.refl _⟩
              | inr N₂ =>
                  cases N₂ with
                  | atom n₂ => exact ⟨List.Perm.refl _, List.Perm.refl _⟩
                  | with_ _ _ | top | par _ _ | bot | imp _ _ | qmark _ _ =>
                      exact ⟨List.Perm.refl _, List.Perm.swap _ _ _⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩

private theorem splitULeft_mem_left {L : List (sig.Z × CFormula sig.Z PA NA)} :
    ∀ {x}, x ∈ (splitULeft L).1 → (x.1, x.2.toFormula) ∈ L := by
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

private theorem splitURight_mem_right {R : List (sig.Z × CFormula sig.Z PA NA)} :
    ∀ {y}, y ∈ (splitURight R).1 → (y.1, y.2.toFormula) ∈ R := by
  induction R with
  | nil => intro _ h; exact nomatch h
  | cons x xs ih =>
      rcases x with ⟨z, F⟩
      cases F with
      | inl P =>
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih hy)
      | inr N =>
          cases N with
          | atom n =>
              intro y hy
              rcases List.mem_cons.mp hy with rfl | hy
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ih hy)
          | with_ _ _ | top | par _ _ | bot | imp _ _ | qmark _ _ =>
              intro y hy; exact List.mem_cons_of_mem _ (ih hy)

private theorem splitULeft_active_mem_lin {L : List (sig.Z × CFormula sig.Z PA NA)}
    (hV : IsValidULeft sig L) (hNe : (splitULeft L).2 ≠ []) :
    ∃ F, (sig.lin, F) ∈ L := by
  induction L with
  | nil => exact absurd rfl hNe
  | cons x xs ih =>
      have hVxs : IsValidULeft sig xs := fun y hy ↦ hV y (List.mem_cons_of_mem _ hy)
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

private theorem splitURight_active_mem_lin {R : List (sig.Z × CFormula sig.Z PA NA)}
    (hV : IsValidURight sig R) (hNe : (splitURight R).2 ≠ []) :
    ∃ F, (sig.lin, F) ∈ R := by
  induction R with
  | nil => exact absurd rfl hNe
  | cons x xs ih =>
      have hVxs : IsValidURight sig xs := fun y hy ↦ hV y (List.mem_cons_of_mem _ hy)
      rcases x with ⟨z, F⟩
      cases F with
      | inl P =>
          rcases ih hVxs hNe with ⟨G, hG⟩; exact ⟨G, List.mem_cons_of_mem _ hG⟩
      | inr N =>
          cases N with
          | atom n =>
              rcases ih hVxs hNe with ⟨G, hG⟩; exact ⟨G, List.mem_cons_of_mem _ hG⟩
          | with_ _ _ | top | par _ _ | bot | imp _ _ | qmark _ _ =>
              have hEq : z = sig.lin := by
                rcases hV _ List.mem_cons_self with ⟨_, h⟩ | ⟨_, h⟩ | h
                · exact nomatch h
                · exact nomatch h
                · exact h
              subst hEq; exact ⟨_, List.mem_cons_self⟩

private theorem splitULeft_map_passive (Γ : List (sig.Z × CNPlus sig.Z PA NA)) :
    splitULeft (Γ.map (Prod.map id CNPlus.toFormula)) = (Γ, []) := by
  induction Γ with
  | nil => rfl
  | cons x xs ih =>
      rcases x with ⟨z, A⟩
      cases A <;>
        simp only [List.map_cons, Prod.map_apply, id_eq, CNPlus.toFormula_neg,
          CNPlus.toFormula_patom, splitULeft, ih]

private theorem splitURight_map_passive (Δ : List (sig.Z × CPMinus sig.Z PA NA)) :
    splitURight (Δ.map (Prod.map id CPMinus.toFormula)) = (Δ, []) := by
  induction Δ with
  | nil => rfl
  | cons x xs ih =>
      rcases x with ⟨z, B⟩
      cases B <;>
        simp only [List.map_cons, Prod.map_apply, id_eq, CPMinus.toFormula_pos,
          CPMinus.toFormula_natom, splitURight, ih]

private theorem cActiveProv_of_splitULeft_cons_inl (P : CPos sig.Z PA NA) {L Ξ Δ} :
    CActiveProv sig (splitULeft ((sig.lin, .inl P) :: L)).1
      (splitULeft ((sig.lin, .inl P) :: L)).2 Ξ Δ →
    CActiveProv sig (splitULeft L).1 (.pos P :: (splitULeft L).2) Ξ Δ := by
  cases P with
  | atom p =>
      intro h
      refine cActiveProv_of_headL (.pos (.atom p)) fun x hx ↦ ?_
      rcases List.mem_singleton.mp hx with rfl
      refine cActiveProv_perm (List.perm_append_singleton _ _).symm (List.Perm.refl _)
        (List.Perm.refl _) (List.Perm.of_eq (List.append_nil _).symm) h
  | tens _ _ | one | plus _ _ | zero | bang _ _ => exact id

private theorem cActiveProv_of_splitURight_cons_inr (N : CNeg sig.Z PA NA) {Γ Ω R} :
    CActiveProv sig Γ Ω (splitURight ((sig.lin, .inr N) :: R)).2
      (splitURight ((sig.lin, .inr N) :: R)).1 →
    CActiveProv sig Γ Ω (.neg N :: (splitURight R).2) (splitURight R).1 := by
  cases N with
  | atom n =>
      intro h
      refine cActiveProv_of_headR (.neg (.atom n)) fun x hx ↦ ?_
      rcases List.mem_singleton.mp hx with rfl
      refine cActiveProv_perm (List.Perm.of_eq (List.append_nil _).symm) (List.Perm.refl _)
        (List.Perm.refl _) (List.perm_append_singleton _ _).symm h
  | with_ _ _ | top | par _ _ | bot | imp _ _ | qmark _ _ => exact id

private theorem cActiveProv_of_splitURight_cons_cnplus (A : CNPlus sig.Z PA NA) {Γ Ω R} :
    CActiveProv sig Γ Ω (splitURight ((sig.lin, A.toFormula) :: R)).2
      (splitURight ((sig.lin, A.toFormula) :: R)).1 →
    CActiveProv sig Γ Ω (A :: (splitURight R).2) (splitURight R).1 := by
  cases A with
  | neg N => exact cActiveProv_of_splitURight_cons_inr N
  | patom p =>
      intro h
      refine cActiveProv_of_headR (.patom p) fun x hx ↦ ?_
      rcases List.mem_singleton.mp hx with rfl
      refine cActiveProv_perm (List.Perm.of_eq (List.append_nil _).symm) (List.Perm.refl _)
        (List.Perm.refl _) (List.perm_append_singleton _ _).symm h

private theorem cActiveProv_of_splitULeft_cons_cpminus (A : CPMinus sig.Z PA NA) {L Ξ Δ} :
    CActiveProv sig (splitULeft ((sig.lin, A.toFormula) :: L)).1
      (splitULeft ((sig.lin, A.toFormula) :: L)).2 Ξ Δ →
    CActiveProv sig (splitULeft L).1 (A :: (splitULeft L).2) Ξ Δ := by
  cases A with
  | pos P => exact cActiveProv_of_splitULeft_cons_inl P
  | natom n =>
      intro h
      refine cActiveProv_of_headL (.natom n) fun x hx ↦ ?_
      rcases List.mem_singleton.mp hx with rfl
      refine cActiveProv_perm (List.perm_append_singleton _ _).symm (List.Perm.refl _)
        (List.Perm.refl _) (List.Perm.of_eq (List.append_nil _).symm) h

private theorem cActiveProv_splitULeft_append_active :
    ∀ (Ω : List (CPMinus sig.Z PA NA)) {L Ξ Δ},
      CActiveProv sig (splitULeft (L ++ Ω.map (fun A ↦ (sig.lin, A.toFormula)))).1
        (splitULeft (L ++ Ω.map (fun A ↦ (sig.lin, A.toFormula)))).2 Ξ Δ →
      CActiveProv sig (splitULeft L).1 (Ω ++ (splitULeft L).2) Ξ Δ
  | [], _, _, _, h => by simpa only [List.map_nil, List.append_nil, List.nil_append] using h
  | A :: Ω, L, Ξ, Δ, h => by
      have hPerm : (L ++ (A :: Ω).map (fun B ↦ (sig.lin, B.toFormula))).Perm
          ((sig.lin, A.toFormula) :: (L ++ Ω.map (fun B ↦ (sig.lin, B.toFormula)))) :=
        List.perm_middle
      have h1 := cActiveProv_perm (splitULeft_perm hPerm).1 (splitULeft_perm hPerm).2
        (List.Perm.refl _) (List.Perm.refl _) h
      have h2 := cActiveProv_of_splitULeft_cons_cpminus A h1
      refine cActiveProv_of_headL A fun p hp ↦ ?_
      have h3 := cActiveProv_headL_elim h2 p hp
      have h4 : CActiveProv sig (splitULeft (p.1.map (Prod.map id CNPlus.toFormula) ++ L ++
          Ω.map (fun B ↦ (sig.lin, B.toFormula)))).1
          (splitULeft (p.1.map (Prod.map id CNPlus.toFormula) ++ L ++
          Ω.map (fun B ↦ (sig.lin, B.toFormula)))).2 Ξ (Δ ++ p.2) := by
        simp only [List.append_assoc, splitULeft_append, splitULeft_map_passive,
          List.nil_append] at h3 ⊢
        exact cActiveProv_perm
          ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans List.perm_append_comm)
          (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _) h3
      have h5 := cActiveProv_splitULeft_append_active Ω h4
      simp only [splitULeft_append, splitULeft_map_passive, List.nil_append] at h5
      exact cActiveProv_perm List.perm_append_comm (List.Perm.refl _) (List.Perm.refl _)
        (List.Perm.refl _) h5

private theorem cActiveProv_splitURight_append_active :
    ∀ (Ξ : List (CNPlus sig.Z PA NA)) {Γ Ω R},
      CActiveProv sig Γ Ω (splitURight (Ξ.map (fun A ↦ (sig.lin, A.toFormula)) ++ R)).2
        (splitURight (Ξ.map (fun A ↦ (sig.lin, A.toFormula)) ++ R)).1 →
      CActiveProv sig Γ Ω (Ξ ++ (splitURight R).2) (splitURight R).1
  | [], _, _, _, h => by simpa only [List.map_nil, List.nil_append] using h
  | A :: Ξ, Γ, Ω, R, h => by
      have h1 := cActiveProv_of_splitURight_cons_cnplus A h
      refine cActiveProv_of_headR A fun p hp ↦ ?_
      have h2 := cActiveProv_headR_elim h1 p hp
      have h3 : CActiveProv sig (Γ ++ p.1) Ω
          (splitURight (Ξ.map (fun B ↦ (sig.lin, B.toFormula)) ++
            (p.2.map (Prod.map id CPMinus.toFormula) ++ R))).2
          (splitURight (Ξ.map (fun B ↦ (sig.lin, B.toFormula)) ++
            (p.2.map (Prod.map id CPMinus.toFormula) ++ R))).1 := by
        simp only [List.append_eq, splitURight_append, splitURight_map_passive,
          List.nil_append] at h2 ⊢
        exact cActiveProv_perm (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
          ((List.Perm.of_eq (List.append_assoc _ _ _)).trans
            (List.Perm.append_left _ List.perm_append_comm)) h2
      have h4 := cActiveProv_splitURight_append_active Ξ h3
      simp only [splitURight_append, splitURight_map_passive, List.nil_append] at h4
      exact cActiveProv_perm (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
        List.perm_append_comm h4

end UnfocusedSplit

/-! ### Main completeness translation from `CUnfocused` to `CActiveProv` -/

section CSLCompletenessMain

variable {sig : SubexpSig.{u}} {PA : Type v} {NA : Type w}

private theorem cActiveProv_of_cUnfocused (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop) :
    ∀ {Γ_u Δ_u : List (sig.Z × CFormula sig.Z PA NA)},
      CUnfocused sig Γ_u Δ_u →
      IsValidULeft sig Γ_u → IsValidURight sig Δ_u →
      CActiveProv sig (splitULeft Γ_u).1 (splitULeft Γ_u).2
        (splitURight Δ_u).2 (splitURight Δ_u).1 := by
  intro Γ_u Δ_u hd
  induction hd with
  | perm hL hR _ ih =>
      intro hVL hVR
      have hVL' : IsValidULeft sig _ := fun x hx ↦ hVL x (hL.mem_iff.mp hx)
      have hVR' : IsValidURight sig _ := fun y hy ↦ hVR y (hR.mem_iff.mp hy)
      exact cActiveProv_perm (splitULeft_perm hL).1 (splitULeft_perm hL).2
        (splitURight_perm hR).2 (splitURight_perm hR).1 (ih hVL' hVR')
  | @weakL Γ Δ u A hu _ ih =>
      intro hVL hVR
      have hVL' : IsValidULeft sig Γ := fun x hx ↦ hVL x (List.mem_cons_of_mem _ hx)
      have hBase := ih hVL' hVR
      cases A with
      | inr N =>
          intro S hS
          rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
          exact cProv_weakL hTop (.neg N) hu (hBase _ (List.mem_map_of_mem hp))
      | inl P =>
          cases P with
          | atom p =>
              intro S hS
              rcases List.mem_map.mp hS with ⟨q, hq, rfl⟩
              exact cProv_weakL hTop (.patom p) hu (hBase _ (List.mem_map_of_mem hq))
          | tens _ _ | one | plus _ _ | zero | bang _ _ =>
              have huLin : u = sig.lin := by
                rcases hVL _ List.mem_cons_self with ⟨_, h⟩ | ⟨_, h⟩ | h
                · exact nomatch h
                · exact nomatch h
                · exact h
              have hAll : ∀ w : sig.Z, w ∈ sig.unr := fun w ↦
                sig.unr_upward (hMin w) (huLin ▸ hu)
              refine cActiveProv_of_headL (.pos _) fun p _ S hS ↦ ?_
              rcases List.mem_map.mp hS with ⟨q, hq, rfl⟩
              exact cProv_perm_lr
                ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
                  (List.perm_append_comm.append_right q.1))
                ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
                  (List.perm_append_comm.append_right q.2))
                (cProv_weakL_list hTop (fun x _ ↦ hAll x.1)
                  (cProv_weakR_list hTop (fun y _ ↦ hAll y.1)
                    (hBase _ (List.mem_map_of_mem hq))))
  | @weakR Γ Δ u A hu _ ih =>
      intro hVL hVR
      have hVR' : IsValidURight sig Δ := fun y hy ↦ hVR y (List.mem_cons_of_mem _ hy)
      have hBase := ih hVL hVR'
      cases A with
      | inl P =>
          intro S hS
          rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
          exact cProv_weakR hTop (.pos P) hu (hBase _ (List.mem_map_of_mem hp))
      | inr N =>
          cases N with
          | atom n =>
              intro S hS
              rcases List.mem_map.mp hS with ⟨q, hq, rfl⟩
              exact cProv_weakR hTop (.natom n) hu (hBase _ (List.mem_map_of_mem hq))
          | with_ _ _ | top | par _ _ | bot | imp _ _ | qmark _ _ =>
              have huLin : u = sig.lin := by
                rcases hVR _ List.mem_cons_self with ⟨_, h⟩ | ⟨_, h⟩ | h
                · exact nomatch h
                · exact nomatch h
                · exact h
              have hAll : ∀ w : sig.Z, w ∈ sig.unr := fun w ↦
                sig.unr_upward (hMin w) (huLin ▸ hu)
              refine cActiveProv_of_headR (.neg _) fun p _ S hS ↦ ?_
              rcases List.mem_map.mp hS with ⟨q, hq, rfl⟩
              exact cProv_perm_lr
                ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
                  (List.perm_append_comm.append_right q.1))
                ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
                  (List.perm_append_comm.append_right q.2))
                (cProv_weakL_list hTop (fun x _ ↦ hAll x.1)
                  (cProv_weakR_list hTop (fun y _ ↦ hAll y.1)
                    (hBase _ (List.mem_map_of_mem hq))))
  | @contrL Γ Δ u A hu _ ih =>
      intro hVL hVR
      have hVL' : IsValidULeft sig ((u, A) :: (u, A) :: Γ) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hVL _ List.mem_cons_self) (hVL x)
      have hBase := ih hVL' hVR
      cases A with
      | inr N =>
          intro S hS
          rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
          exact cProv_contrL (.neg N) hu (hBase _ (List.mem_map_of_mem hp))
      | inl P =>
          cases P with
          | atom p =>
              intro S hS
              rcases List.mem_map.mp hS with ⟨q, hq, rfl⟩
              exact cProv_contrL (.patom p) hu (hBase _ (List.mem_map_of_mem hq))
          | tens _ _ | one | plus _ _ | zero | bang _ _ =>
              have huLin : u = sig.lin := by
                rcases hVL _ List.mem_cons_self with ⟨_, h⟩ | ⟨_, h⟩ | h
                · exact nomatch h
                · exact nomatch h
                · exact h
              have hAll : ∀ w : sig.Z, w ∈ sig.unr := fun w ↦
                sig.unr_upward (hMin w) (huLin ▸ hu)
              refine cActiveProv_of_headL (.pos _) fun p hp S hS ↦ ?_
              rcases List.mem_map.mp hS with ⟨q, hq, rfl⟩
              have h2 := cActiveProv_headL_elim (cActiveProv_headL_elim hBase p hp) p hp
                _ (List.mem_map_of_mem hq)
              have hC := cProv_contrL_list (fun x _ ↦ hAll x.1)
                (cProv_contrR_list (fun y _ ↦ hAll y.1)
                  (cProv_perm_lr
                    (by
                      have hP₁ : (((splitULeft Γ).1 ++ p.1) ++ p.1 ++ q.1).Perm
                          ((p.1 ++ p.1) ++ ((splitULeft Γ).1 ++ q.1)) := by
                        rw [List.append_assoc ((splitULeft Γ).1)]
                        exact (List.perm_append_comm.append_right q.1).trans
                          (List.Perm.of_eq (List.append_assoc _ _ _))
                      exact hP₁)
                    (by
                      have hP₂ : (((splitURight Δ).1 ++ p.2) ++ p.2 ++ q.2).Perm
                          ((p.2 ++ p.2) ++ ((splitURight Δ).1 ++ q.2)) := by
                        rw [List.append_assoc ((splitURight Δ).1)]
                        exact (List.perm_append_comm.append_right q.2).trans
                          (List.Perm.of_eq (List.append_assoc _ _ _))
                      exact hP₂) h2))
              exact cProv_perm_lr
                ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
                  (List.perm_append_comm.append_right q.1))
                ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
                  (List.perm_append_comm.append_right q.2)) hC
  | @contrR Γ Δ u A hu _ ih =>
      intro hVL hVR
      have hVR' : IsValidURight sig ((u, A) :: (u, A) :: Δ) := fun y hy ↦
        (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hVR _ List.mem_cons_self) (hVR y)
      have hBase := ih hVL hVR'
      cases A with
      | inl P =>
          intro S hS
          rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
          exact cProv_contrR (.pos P) hu (hBase _ (List.mem_map_of_mem hp))
      | inr N =>
          cases N with
          | atom n =>
              intro S hS
              rcases List.mem_map.mp hS with ⟨q, hq, rfl⟩
              exact cProv_contrR (.natom n) hu (hBase _ (List.mem_map_of_mem hq))
          | with_ _ _ | top | par _ _ | bot | imp _ _ | qmark _ _ =>
              have huLin : u = sig.lin := by
                rcases hVR _ List.mem_cons_self with ⟨_, h⟩ | ⟨_, h⟩ | h
                · exact nomatch h
                · exact nomatch h
                · exact h
              have hAll : ∀ w : sig.Z, w ∈ sig.unr := fun w ↦
                sig.unr_upward (hMin w) (huLin ▸ hu)
              refine cActiveProv_of_headR (.neg _) fun p hp S hS ↦ ?_
              rcases List.mem_map.mp hS with ⟨q, hq, rfl⟩
              have h2 := cActiveProv_headR_elim (cActiveProv_headR_elim hBase p hp) p hp
                _ (List.mem_map_of_mem hq)
              have hC := cProv_contrL_list (fun x _ ↦ hAll x.1)
                (cProv_contrR_list (fun y _ ↦ hAll y.1)
                  (cProv_perm_lr
                    (by
                      have hP₁ : (((splitULeft Γ).1 ++ p.1) ++ p.1 ++ q.1).Perm
                          ((p.1 ++ p.1) ++ ((splitULeft Γ).1 ++ q.1)) := by
                        rw [List.append_assoc ((splitULeft Γ).1)]
                        exact (List.perm_append_comm.append_right q.1).trans
                          (List.Perm.of_eq (List.append_assoc _ _ _))
                      exact hP₁)
                    (by
                      have hP₂ : (((splitURight Δ).1 ++ p.2) ++ p.2 ++ q.2).Perm
                          ((p.2 ++ p.2) ++ ((splitURight Δ).1 ++ q.2)) := by
                        rw [List.append_assoc ((splitURight Δ).1)]
                        exact (List.perm_append_comm.append_right q.2).trans
                          (List.Perm.of_eq (List.append_assoc _ _ _))
                      exact hP₂) h2))
              exact cProv_perm_lr
                ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
                  (List.perm_append_comm.append_right q.1))
                ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
                  (List.perm_append_comm.append_right q.2)) hC
  | @derL Γ Δ z N _ ih =>
      intro hVL hVR
      have hVL' : IsValidULeft sig ((sig.lin, .inr N) :: Γ) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inl ⟨N, h ▸ rfl⟩)
          (fun h ↦ hVL x (List.mem_cons_of_mem _ h))
      intro S hS
      rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
      exact cProv_liftL hTop (hMin z) (.neg N) (ih hVL' hVR _ (List.mem_map_of_mem hp))
  | @derR Γ Δ z P _ ih =>
      intro hVL hVR
      have hVR' : IsValidURight sig ((sig.lin, .inl P) :: Δ) := fun y hy ↦
        (List.mem_cons.mp hy).elim (fun h ↦ Or.inl ⟨P, h ▸ rfl⟩)
          (fun h ↦ hVR y (List.mem_cons_of_mem _ h))
      intro S hS
      rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
      exact cProv_liftR hTop (hMin z) (.pos P) (ih hVL hVR' _ (List.mem_map_of_mem hp))
  | @idPos z p =>
      intro _ _ S hS
      simp only [splitULeft, splitURight, cActivePremises_nil, List.mem_singleton] at hS
      subst hS
      by_cases hlin : sig.lin ∈ sig.unr
      · exact cProv_step (.udr (.here []) hlin
          (.pr (.here []) AllUnr.nil (AllUnr.cons hlin AllUnr.nil))) (fun _ h ↦ nomatch h)
      · exact cProv_step (.rdr (.here []) hlin (.pr (.here []) AllUnr.nil AllUnr.nil))
          (fun _ h ↦ nomatch h)
  | @idNeg z n =>
      intro _ _ S hS
      simp only [splitULeft, splitURight, cActivePremises_nil, List.mem_singleton] at hS
      subst hS
      by_cases hlin : sig.lin ∈ sig.unr
      · exact cProv_step (.udl (.here []) hlin
          (.nl (.here []) (AllUnr.cons hlin AllUnr.nil) AllUnr.nil)) (fun _ h ↦ nomatch h)
      · exact cProv_step (.rdl (.here []) hlin (.nl (.here []) AllUnr.nil AllUnr.nil))
          (fun _ h ↦ nomatch h)
  | @tensR Γ₁ Γ₂ Δ₁ Δ₂ P Q _ _ ih₁ ih₂ =>
      intro hVL hVR
      have hVL₁ : IsValidULeft sig Γ₁ := fun x hx ↦ hVL x (List.mem_append_left _ hx)
      have hVL₂ : IsValidULeft sig Γ₂ := fun x hx ↦ hVL x (List.mem_append_right _ hx)
      have hVR₁ : IsValidURight sig ((sig.lin, .inl P) :: Δ₁) := fun y hy ↦
        (List.mem_cons.mp hy).elim (fun h ↦ Or.inl ⟨P, h ▸ rfl⟩)
          (fun h ↦ hVR y (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
      have hVR₂ : IsValidURight sig ((sig.lin, .inl Q) :: Δ₂) := fun y hy ↦
        (List.mem_cons.mp hy).elim (fun h ↦ Or.inl ⟨Q, h ▸ rfl⟩)
          (fun h ↦ hVR y (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
      have h₁ := ih₁ hVL₁ hVR₁
      have h₂ := ih₂ hVL₂ hVR₂
      simp only [splitULeft_append, splitURight, splitURight_append]
      intro S hS
      rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
      have hPerm : (((splitULeft Γ₁).2.map (cDecompL sig) ++ (splitURight Δ₁).2.map (cDecompR sig))
          ++ ((splitULeft Γ₂).2.map (cDecompL sig) ++ (splitURight Δ₂).2.map (cDecompR sig))).Perm
          (((splitULeft Γ₁).2 ++ (splitULeft Γ₂).2).map (cDecompL sig) ++
            ((splitURight Δ₁).2 ++ (splitURight Δ₂).2).map (cDecompR sig)) := by
        simp only [List.map_append, List.append_assoc]
        exact List.Perm.append_left _
          ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
            ((List.perm_append_comm.append_right _).trans
              (List.Perm.of_eq (List.append_assoc _ _ _))))
      rcases mem_prodIncList_perm hPerm hp with ⟨q, hq, hq1, hq2⟩
      rcases mem_prodIncList_append.mp hq with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      have hT := cProv_tensR_append hMin hTop
        (h₁ _ (List.mem_map_of_mem hp₁)) (h₂ _ (List.mem_map_of_mem hp₂))
      refine cProv_perm_lr ?_ ?_ hT
      · have hMid : (((splitULeft Γ₁).1 ++ p₁.1) ++ ((splitULeft Γ₂).1 ++ p₂.1)).Perm
            (((splitULeft Γ₁).1 ++ (splitULeft Γ₂).1) ++ (p₁.1 ++ p₂.1)) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _
            ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
              ((List.perm_append_comm.append_right _).trans
                (List.Perm.of_eq (List.append_assoc _ _ _))))
        exact hMid.trans (List.Perm.append_left _ hq1)
      · refine List.Perm.cons _ ?_
        have hMid : (((splitURight Δ₁).1 ++ p₁.2) ++ ((splitURight Δ₂).1 ++ p₂.2)).Perm
            (((splitURight Δ₁).1 ++ (splitURight Δ₂).1) ++ (p₁.2 ++ p₂.2)) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _
            ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
              ((List.perm_append_comm.append_right _).trans
                (List.Perm.of_eq (List.append_assoc _ _ _))))
        exact hMid.trans (List.Perm.append_left _ hq2)
  | @tensL Γ Δ P Q _ ih =>
      intro hVL hVR
      have hVL' : IsValidULeft sig ((sig.lin, .inl P) :: (sig.lin, .inl Q) :: Γ) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inr (Or.inr (h ▸ rfl)))
          (fun hx' ↦ (List.mem_cons.mp hx').elim (fun h ↦ Or.inr (Or.inr (h ▸ rfl)))
            (fun h ↦ hVL x (List.mem_cons_of_mem _ h)))
      have h1 := cActiveProv_of_splitULeft_cons_inl P (ih hVL' hVR)
      refine cActiveProv_of_headL (.pos (.tens P Q)) fun pq hpq ↦ ?_
      rcases mem_prodInc.mp hpq with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      have h2 := cActiveProv_headL_elim h1 p₁ hp₁
      have h3 : CActiveProv sig (splitULeft ((sig.lin, .inl Q) ::
          (p₁.1.map (Prod.map id CNPlus.toFormula) ++ Γ))).1
          (splitULeft ((sig.lin, .inl Q) ::
          (p₁.1.map (Prod.map id CNPlus.toFormula) ++ Γ))).2
          (splitURight Δ).2 ((splitURight Δ).1 ++ p₁.2) := by
        cases Q with
        | atom q =>
            simp only [splitULeft, splitULeft_append, splitULeft_map_passive, List.nil_append]
            exact cActiveProv_perm (List.Perm.cons _ List.perm_append_comm) (List.Perm.refl _)
              (List.Perm.refl _) (List.Perm.refl _) h2
        | tens _ _ | one | plus _ _ | zero | bang _ _ =>
            simp only [splitULeft, splitULeft_append, splitULeft_map_passive, List.nil_append]
            exact cActiveProv_perm List.perm_append_comm (List.Perm.refl _)
              (List.Perm.refl _) (List.Perm.refl _) h2
      have h4 := cActiveProv_headL_elim (cActiveProv_of_splitULeft_cons_inl Q h3) p₂ hp₂
      simp only [splitULeft_append, splitULeft_map_passive, List.nil_append] at h4
      refine cActiveProv_perm ?_ (List.Perm.refl _) (List.Perm.refl _)
        (List.Perm.of_eq (List.append_assoc _ _ _)) h4
      rw [← List.append_assoc]
      exact List.perm_append_comm.append_right p₂.1
  | oneR =>
      intro _ _ S hS
      simp only [splitULeft, splitURight, cActivePremises_nil, List.mem_singleton] at hS
      subst hS
      by_cases hlin : sig.lin ∈ sig.unr
      · exact cProv_step (.udr (.here []) hlin
          (.oneR AllUnr.nil (AllUnr.cons hlin AllUnr.nil))) (fun _ h ↦ nomatch h)
      · exact cProv_step (.rdr (.here []) hlin (.oneR AllUnr.nil AllUnr.nil))
          (fun _ h ↦ nomatch h)
  | @oneL Γ Δ _ ih =>
      intro hVL hVR
      have hVL' : IsValidULeft sig Γ := fun x hx ↦ hVL x (List.mem_cons_of_mem _ hx)
      dsimp only [splitULeft]
      refine cActiveProv_of_headL (.pos .one) fun p hp ↦ ?_
      rcases List.mem_singleton.mp hp with rfl
      simpa only [List.append_nil] using ih hVL' hVR
  | @plusR₁ Γ Δ P Q _ ih =>
      intro hVL hVR
      have hVR' : IsValidURight sig ((sig.lin, .inl P) :: Δ) := fun y hy ↦
        (List.mem_cons.mp hy).elim (fun h ↦ Or.inl ⟨P, h ▸ rfl⟩)
          (fun h ↦ hVR y (List.mem_cons_of_mem _ h))
      intro S hS
      rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
      exact cProv_plusR₁ (ih hVL hVR' _ (List.mem_map_of_mem hp))
  | @plusR₂ Γ Δ P Q _ ih =>
      intro hVL hVR
      have hVR' : IsValidURight sig ((sig.lin, .inl Q) :: Δ) := fun y hy ↦
        (List.mem_cons.mp hy).elim (fun h ↦ Or.inl ⟨Q, h ▸ rfl⟩)
          (fun h ↦ hVR y (List.mem_cons_of_mem _ h))
      intro S hS
      rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
      exact cProv_plusR₂ (ih hVL hVR' _ (List.mem_map_of_mem hp))
  | @plusL Γ Δ P Q _ _ ih₁ ih₂ =>
      intro hVL hVR
      have hVL₁ : IsValidULeft sig ((sig.lin, .inl P) :: Γ) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inr (Or.inr (h ▸ rfl)))
          (fun h ↦ hVL x (List.mem_cons_of_mem _ h))
      have hVL₂ : IsValidULeft sig ((sig.lin, .inl Q) :: Γ) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inr (Or.inr (h ▸ rfl)))
          (fun h ↦ hVL x (List.mem_cons_of_mem _ h))
      have h₁ := cActiveProv_of_splitULeft_cons_inl P (ih₁ hVL₁ hVR)
      have h₂ := cActiveProv_of_splitULeft_cons_inl Q (ih₂ hVL₂ hVR)
      refine cActiveProv_of_headL (.pos (.plus P Q)) fun p hp ↦ ?_
      rcases List.mem_append.mp hp with hp | hp
      · exact cActiveProv_headL_elim h₁ p hp
      · exact cActiveProv_headL_elim h₂ p hp
  | zeroL =>
      intro _ _
      exact cActiveProv_of_headL (.pos .zero) (fun _ hp ↦ nomatch hp)
  | @bangR Γ Δ z A hΓ hΔ _ ih =>
      intro hVL hVR
      have hVR' : IsValidURight sig ((sig.lin, A.toFormula) :: Δ) := fun y hy ↦
        (List.mem_cons.mp hy).elim (fun h ↦ Or.inr (Or.inr (h ▸ rfl)))
          (fun h ↦ hVR y (List.mem_cons_of_mem _ h))
      have hBase := cActiveProv_of_splitURight_cons_cnplus A (ih hVL hVR')
      dsimp only [splitURight]
      intro S hS
      rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
      have hZone : (∀ x ∈ (splitULeft Γ).1 ++ p.1, sig.preorder.le z x.1) ∧
          (∀ y ∈ (splitURight Δ).1 ++ p.2, sig.preorder.le z y.1) := by
        by_cases hEmpty : (splitULeft Γ).2 = [] ∧ (splitURight Δ).2 = []
        · rcases hEmpty with ⟨hΩ, hΞ⟩
          rw [hΩ, hΞ] at hp
          simp only [List.map_nil, List.append_nil, prodIncList_nil, List.mem_singleton] at hp
          subst hp
          refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
          · rw [List.append_nil] at hx
            exact hΓ (x.1, x.2.toFormula) (splitULeft_mem_left hx)
          · rw [List.append_nil] at hy
            exact hΔ (y.1, y.2.toFormula) (splitURight_mem_right hy)
        · have hzLin : sig.preorder.le z sig.lin := by
            by_cases hΩ : (splitULeft Γ).2 = []
            · have hΞ : (splitURight Δ).2 ≠ [] := fun h ↦ hEmpty ⟨hΩ, h⟩
              rcases splitURight_active_mem_lin (fun y hy ↦ hVR y (List.mem_cons_of_mem _ hy)) hΞ
                with ⟨F, hF⟩
              exact hΔ (sig.lin, F) hF
            · rcases splitULeft_active_mem_lin hVL hΩ with ⟨F, hF⟩
              exact hΓ (sig.lin, F) hF
          exact ⟨fun x _ ↦ sig.preorder.le_trans z sig.lin x.1 hzLin (hMin x.1),
            fun y _ ↦ sig.preorder.le_trans z sig.lin y.1 hzLin (hMin y.1)⟩
      by_cases hlin : sig.lin ∈ sig.unr
      · refine cProv_step (.udr (.here ((splitURight Δ).1 ++ p.2)) hlin
          (.bangR hZone.1 (fun y hy ↦ (List.mem_cons.mp hy).elim
            (fun h ↦ h ▸ hTop z sig.lin hlin) (hZone.2 y)))) (fun S' hS' ↦ ?_)
        change S' ∈ cActivePremises sig ((splitULeft Γ).1 ++ p.1) [] [A]
          ((sig.lin, .pos (.bang z A)) :: ((splitURight Δ).1 ++ p.2)) at hS'
        rw [cActivePremises_singleR] at hS'
        rcases List.mem_map.mp hS' with ⟨q, hq, rfl⟩
        have hSub := cActiveProv_headR_elim hBase q hq _ (List.mem_map_of_mem hp)
        refine cProv_weakR hTop (.pos (.bang z A)) hlin ?_
        refine cProv_perm_lr ?_ ?_ hSub
        · simp only [List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm
        · simp only [List.append_eq, List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm
      · refine cProv_step (.rdr (.here ((splitURight Δ).1 ++ p.2)) hlin
          (.bangR hZone.1 hZone.2)) (fun S' hS' ↦ ?_)
        change S' ∈ cActivePremises sig ((splitULeft Γ).1 ++ p.1) [] [A]
          ((splitURight Δ).1 ++ p.2) at hS'
        rw [cActivePremises_singleR] at hS'
        rcases List.mem_map.mp hS' with ⟨q, hq, rfl⟩
        have hSub := cActiveProv_headR_elim hBase q hq _ (List.mem_map_of_mem hp)
        refine cProv_perm_lr ?_ ?_ hSub
        · rw [List.append_assoc, List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm
        · rw [List.append_assoc, List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm
  | @bangL Γ Δ z A _ ih =>
      intro hVL hVR
      have hVL' : IsValidULeft sig ((z, A.toFormula) :: Γ) := fun x hx ↦
        (List.mem_cons.mp hx).elim
          (fun h ↦ by cases A with
            | neg N => exact Or.inl ⟨N, h ▸ rfl⟩
            | patom p => exact Or.inr (Or.inl ⟨p, h ▸ rfl⟩))
          (fun h ↦ hVL x (List.mem_cons_of_mem _ h))
      have hBase := ih hVL' hVR
      refine cActiveProv_of_headL (.pos (.bang z A)) fun p hp ↦ ?_
      rcases List.mem_singleton.mp hp with rfl
      cases A with
      | neg N =>
          exact cActiveProv_perm (List.perm_append_singleton _ _).symm (List.Perm.refl _)
            (List.Perm.refl _) (List.Perm.of_eq (List.append_nil _).symm) hBase
      | patom p =>
          exact cActiveProv_perm (List.perm_append_singleton _ _).symm (List.Perm.refl _)
            (List.Perm.refl _) (List.Perm.of_eq (List.append_nil _).symm) hBase
  | @withR Γ Δ N M _ _ ih₁ ih₂ =>
      intro hVL hVR
      have hVR₁ : IsValidURight sig ((sig.lin, .inr N) :: Δ) := fun y hy ↦
        (List.mem_cons.mp hy).elim (fun h ↦ Or.inr (Or.inr (h ▸ rfl)))
          (fun h ↦ hVR y (List.mem_cons_of_mem _ h))
      have hVR₂ : IsValidURight sig ((sig.lin, .inr M) :: Δ) := fun y hy ↦
        (List.mem_cons.mp hy).elim (fun h ↦ Or.inr (Or.inr (h ▸ rfl)))
          (fun h ↦ hVR y (List.mem_cons_of_mem _ h))
      have h₁ := cActiveProv_of_splitURight_cons_inr N (ih₁ hVL hVR₁)
      have h₂ := cActiveProv_of_splitURight_cons_inr M (ih₂ hVL hVR₂)
      refine cActiveProv_of_headR (.neg (.with_ N M)) fun p hp ↦ ?_
      rcases List.mem_append.mp hp with hp | hp
      · exact cActiveProv_headR_elim h₁ p hp
      · exact cActiveProv_headR_elim h₂ p hp
  | @withL₁ Γ Δ N M _ ih =>
      intro hVL hVR
      have hVL' : IsValidULeft sig ((sig.lin, .inr N) :: Γ) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inl ⟨N, h ▸ rfl⟩)
          (fun h ↦ hVL x (List.mem_cons_of_mem _ h))
      intro S hS
      rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
      exact cProv_withL₁ (ih hVL' hVR _ (List.mem_map_of_mem hp))
  | @withL₂ Γ Δ N M _ ih =>
      intro hVL hVR
      have hVL' : IsValidULeft sig ((sig.lin, .inr M) :: Γ) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inl ⟨M, h ▸ rfl⟩)
          (fun h ↦ hVL x (List.mem_cons_of_mem _ h))
      intro S hS
      rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
      exact cProv_withL₂ (ih hVL' hVR _ (List.mem_map_of_mem hp))
  | topR =>
      intro _ _
      exact cActiveProv_of_headR (.neg .top) (fun _ hp ↦ nomatch hp)
  | @parR Γ Δ N M _ ih =>
      intro hVL hVR
      have hVR' : IsValidURight sig ((sig.lin, .inr N) :: (sig.lin, .inr M) :: Δ) := fun y hy ↦
        (List.mem_cons.mp hy).elim (fun h ↦ Or.inr (Or.inr (h ▸ rfl)))
          (fun hy' ↦ (List.mem_cons.mp hy').elim (fun h ↦ Or.inr (Or.inr (h ▸ rfl)))
            (fun h ↦ hVR y (List.mem_cons_of_mem _ h)))
      have h1 := cActiveProv_of_splitURight_cons_inr N (ih hVL hVR')
      refine cActiveProv_of_headR (.neg (.par N M)) fun pq hpq ↦ ?_
      rcases mem_prodInc.mp hpq with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      have h2 := cActiveProv_headR_elim h1 p₁ hp₁
      have h3 : CActiveProv sig ((splitULeft Γ).1 ++ p₁.1) (splitULeft Γ).2
          (splitURight ((sig.lin, .inr M) ::
            (p₁.2.map (Prod.map id CPMinus.toFormula) ++ Δ))).2
          (splitURight ((sig.lin, .inr M) ::
            (p₁.2.map (Prod.map id CPMinus.toFormula) ++ Δ))).1 := by
        cases M with
        | atom m =>
            simp only [splitURight, splitURight_append, splitURight_map_passive, List.nil_append]
            exact cActiveProv_perm (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
              (List.Perm.cons _ List.perm_append_comm) h2
        | with_ _ _ | top | par _ _ | bot | imp _ _ | qmark _ _ =>
            simp only [splitURight, splitURight_append, splitURight_map_passive, List.nil_append]
            exact cActiveProv_perm (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)
              List.perm_append_comm h2
      have h4 := cActiveProv_headR_elim (cActiveProv_of_splitURight_cons_inr M h3) p₂ hp₂
      simp only [splitURight_append, splitURight_map_passive, List.nil_append] at h4
      refine cActiveProv_perm (List.Perm.of_eq (List.append_assoc _ _ _)) (List.Perm.refl _)
        (List.Perm.refl _) ?_ h4
      rw [← List.append_assoc]
      exact List.perm_append_comm.append_right p₂.2
  | @parL Γ₁ Γ₂ Δ₁ Δ₂ N M _ _ ih₁ ih₂ =>
      intro hVL hVR
      have hVL₁ : IsValidULeft sig ((sig.lin, .inr N) :: Γ₁) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inl ⟨N, h ▸ rfl⟩)
          (fun h ↦ hVL x (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
      have hVL₂ : IsValidULeft sig ((sig.lin, .inr M) :: Γ₂) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inl ⟨M, h ▸ rfl⟩)
          (fun h ↦ hVL x (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
      have hVR₁ : IsValidURight sig Δ₁ := fun y hy ↦ hVR y (List.mem_append_left _ hy)
      have hVR₂ : IsValidURight sig Δ₂ := fun y hy ↦ hVR y (List.mem_append_right _ hy)
      have h₁ := ih₁ hVL₁ hVR₁
      have h₂ := ih₂ hVL₂ hVR₂
      simp only [splitULeft, splitULeft_append, splitURight_append]
      intro S hS
      rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
      have hPerm : (((splitULeft Γ₁).2.map (cDecompL sig) ++ (splitURight Δ₁).2.map (cDecompR sig))
          ++ ((splitULeft Γ₂).2.map (cDecompL sig) ++ (splitURight Δ₂).2.map (cDecompR sig))).Perm
          (((splitULeft Γ₁).2 ++ (splitULeft Γ₂).2).map (cDecompL sig) ++
            ((splitURight Δ₁).2 ++ (splitURight Δ₂).2).map (cDecompR sig)) := by
        simp only [List.map_append, List.append_assoc]
        exact List.Perm.append_left _
          ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
            ((List.perm_append_comm.append_right _).trans
              (List.Perm.of_eq (List.append_assoc _ _ _))))
      rcases mem_prodIncList_perm hPerm hp with ⟨q, hq, hq1, hq2⟩
      rcases mem_prodIncList_append.mp hq with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      have hP := cProv_parL_append hMin hTop
        (h₁ _ (List.mem_map_of_mem hp₁)) (h₂ _ (List.mem_map_of_mem hp₂))
      refine cProv_perm_lr ?_ ?_ hP
      · refine List.Perm.cons _ ?_
        have hMid : (((splitULeft Γ₁).1 ++ p₁.1) ++ ((splitULeft Γ₂).1 ++ p₂.1)).Perm
            (((splitULeft Γ₁).1 ++ (splitULeft Γ₂).1) ++ (p₁.1 ++ p₂.1)) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _
            ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
              ((List.perm_append_comm.append_right _).trans
                (List.Perm.of_eq (List.append_assoc _ _ _))))
        exact hMid.trans (List.Perm.append_left _ hq1)
      · have hMid : (((splitURight Δ₁).1 ++ p₁.2) ++ ((splitURight Δ₂).1 ++ p₂.2)).Perm
            (((splitURight Δ₁).1 ++ (splitURight Δ₂).1) ++ (p₁.2 ++ p₂.2)) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _
            ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
              ((List.perm_append_comm.append_right _).trans
                (List.Perm.of_eq (List.append_assoc _ _ _))))
        exact hMid.trans (List.Perm.append_left _ hq2)
  | @botR Γ Δ _ ih =>
      intro hVL hVR
      have hVR' : IsValidURight sig Δ := fun y hy ↦ hVR y (List.mem_cons_of_mem _ hy)
      dsimp only [splitURight]
      refine cActiveProv_of_headR (.neg .bot) fun p hp ↦ ?_
      rcases List.mem_singleton.mp hp with rfl
      simpa only [List.append_nil] using ih hVL hVR'
  | botL =>
      intro _ _ S hS
      simp only [splitULeft, splitURight, cActivePremises_nil, List.mem_singleton] at hS
      subst hS
      by_cases hlin : sig.lin ∈ sig.unr
      · exact cProv_step (.udl (.here []) hlin
          (.botL (AllUnr.cons hlin AllUnr.nil) AllUnr.nil)) (fun _ h ↦ nomatch h)
      · exact cProv_step (.rdl (.here []) hlin (.botL AllUnr.nil AllUnr.nil))
          (fun _ h ↦ nomatch h)
  | @impR Γ Δ P N _ ih =>
      intro hVL hVR
      have hVL' : IsValidULeft sig ((sig.lin, .inl P) :: Γ) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inr (Or.inr (h ▸ rfl))) (hVL x)
      have hVR' : IsValidURight sig ((sig.lin, .inr N) :: Δ) := fun y hy ↦
        (List.mem_cons.mp hy).elim (fun h ↦ Or.inr (Or.inr (h ▸ rfl)))
          (fun h ↦ hVR y (List.mem_cons_of_mem _ h))
      have h1 := cActiveProv_of_splitULeft_cons_inl P
        (cActiveProv_of_splitURight_cons_inr N (ih hVL' hVR'))
      dsimp only [splitURight]
      refine cActiveProv_of_headR (.neg (.imp P N)) fun pq hpq ↦ ?_
      rcases mem_prodInc.mp hpq with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      have h2 := cActiveProv_headR_elim (cActiveProv_headL_elim h1 p₁ hp₁) p₂ hp₂
      simpa only [List.append_assoc] using h2
  | @impL Γ₁ Γ₂ Δ₁ Δ₂ P M _ _ ih₁ ih₂ =>
      intro hVL hVR
      have hVL₁ : IsValidULeft sig Γ₁ := fun x hx ↦ hVL x (List.mem_cons_of_mem _
        (List.mem_append_left _ hx))
      have hVL₂ : IsValidULeft sig ((sig.lin, .inr M) :: Γ₂) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inl ⟨M, h ▸ rfl⟩)
          (fun h ↦ hVL x (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
      have hVR₁ : IsValidURight sig ((sig.lin, .inl P) :: Δ₁) := fun y hy ↦
        (List.mem_cons.mp hy).elim (fun h ↦ Or.inl ⟨P, h ▸ rfl⟩)
          (fun h ↦ hVR y (List.mem_append_left _ h))
      have hVR₂ : IsValidURight sig Δ₂ := fun y hy ↦ hVR y (List.mem_append_right _ hy)
      have h₁ := ih₁ hVL₁ hVR₁
      have h₂ := ih₂ hVL₂ hVR₂
      simp only [splitULeft, splitULeft_append, splitURight_append]
      intro S hS
      rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
      have hPerm : (((splitULeft Γ₁).2.map (cDecompL sig) ++ (splitURight Δ₁).2.map (cDecompR sig))
          ++ ((splitULeft Γ₂).2.map (cDecompL sig) ++ (splitURight Δ₂).2.map (cDecompR sig))).Perm
          (((splitULeft Γ₁).2 ++ (splitULeft Γ₂).2).map (cDecompL sig) ++
            ((splitURight Δ₁).2 ++ (splitURight Δ₂).2).map (cDecompR sig)) := by
        simp only [List.map_append, List.append_assoc]
        exact List.Perm.append_left _
          ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
            ((List.perm_append_comm.append_right _).trans
              (List.Perm.of_eq (List.append_assoc _ _ _))))
      rcases mem_prodIncList_perm hPerm hp with ⟨q, hq, hq1, hq2⟩
      rcases mem_prodIncList_append.mp hq with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      have hI := cProv_impL_append hMin hTop
        (h₁ _ (List.mem_map_of_mem hp₁)) (h₂ _ (List.mem_map_of_mem hp₂))
      refine cProv_perm_lr ?_ ?_ hI
      · refine List.Perm.cons _ ?_
        have hMid : (((splitULeft Γ₁).1 ++ p₁.1) ++ ((splitULeft Γ₂).1 ++ p₂.1)).Perm
            (((splitULeft Γ₁).1 ++ (splitULeft Γ₂).1) ++ (p₁.1 ++ p₂.1)) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _
            ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
              ((List.perm_append_comm.append_right _).trans
                (List.Perm.of_eq (List.append_assoc _ _ _))))
        exact hMid.trans (List.Perm.append_left _ hq1)
      · have hMid : (((splitURight Δ₁).1 ++ p₁.2) ++ ((splitURight Δ₂).1 ++ p₂.2)).Perm
            (((splitURight Δ₁).1 ++ (splitURight Δ₂).1) ++ (p₁.2 ++ p₂.2)) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _
            ((List.Perm.of_eq (List.append_assoc _ _ _).symm).trans
              ((List.perm_append_comm.append_right _).trans
                (List.Perm.of_eq (List.append_assoc _ _ _))))
        exact hMid.trans (List.Perm.append_left _ hq2)
  | @qmarkR Γ Δ z A _ ih =>
      intro hVL hVR
      have hVR' : IsValidURight sig ((z, A.toFormula) :: Δ) := fun y hy ↦
        (List.mem_cons.mp hy).elim
          (fun h ↦ by cases A with
            | pos P => exact Or.inl ⟨P, h ▸ rfl⟩
            | natom n => exact Or.inr (Or.inl ⟨n, h ▸ rfl⟩))
          (fun h ↦ hVR y (List.mem_cons_of_mem _ h))
      have hBase := ih hVL hVR'
      refine cActiveProv_of_headR (.neg (.qmark z A)) fun p hp ↦ ?_
      rcases List.mem_singleton.mp hp with rfl
      cases A with
      | pos P =>
          exact cActiveProv_perm (List.Perm.of_eq (List.append_nil _).symm) (List.Perm.refl _)
            (List.Perm.refl _) (List.perm_append_singleton _ _).symm hBase
      | natom n =>
          exact cActiveProv_perm (List.Perm.of_eq (List.append_nil _).symm) (List.Perm.refl _)
            (List.Perm.refl _) (List.perm_append_singleton _ _).symm hBase
  | @qmarkL Γ Δ z A hΓ hΔ _ ih =>
      intro hVL hVR
      have hVL' : IsValidULeft sig ((sig.lin, A.toFormula) :: Γ) := fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ Or.inr (Or.inr (h ▸ rfl)))
          (fun h ↦ hVL x (List.mem_cons_of_mem _ h))
      have hBase := cActiveProv_of_splitULeft_cons_cpminus A (ih hVL' hVR)
      dsimp only [splitULeft]
      intro S hS
      rcases List.mem_map.mp hS with ⟨p, hp, rfl⟩
      have hZone : (∀ x ∈ (splitULeft Γ).1 ++ p.1, sig.preorder.le z x.1) ∧
          (∀ y ∈ (splitURight Δ).1 ++ p.2, sig.preorder.le z y.1) := by
        by_cases hEmpty : (splitULeft Γ).2 = [] ∧ (splitURight Δ).2 = []
        · rcases hEmpty with ⟨hΩ, hΞ⟩
          rw [hΩ, hΞ] at hp
          simp only [List.map_nil, List.append_nil, prodIncList_nil, List.mem_singleton] at hp
          subst hp
          refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
          · rw [List.append_nil] at hx
            exact hΓ (x.1, x.2.toFormula) (splitULeft_mem_left hx)
          · rw [List.append_nil] at hy
            exact hΔ (y.1, y.2.toFormula) (splitURight_mem_right hy)
        · have hzLin : sig.preorder.le z sig.lin := by
            by_cases hΩ : (splitULeft Γ).2 = []
            · have hΞ : (splitURight Δ).2 ≠ [] := fun h ↦ hEmpty ⟨hΩ, h⟩
              rcases splitURight_active_mem_lin hVR hΞ with ⟨F, hF⟩
              exact hΔ (sig.lin, F) hF
            · rcases splitULeft_active_mem_lin (fun x hx ↦ hVL x (List.mem_cons_of_mem _ hx)) hΩ
                with ⟨F, hF⟩
              exact hΓ (sig.lin, F) hF
          exact ⟨fun x _ ↦ sig.preorder.le_trans z sig.lin x.1 hzLin (hMin x.1),
            fun y _ ↦ sig.preorder.le_trans z sig.lin y.1 hzLin (hMin y.1)⟩
      by_cases hlin : sig.lin ∈ sig.unr
      · refine cProv_step (.udl (.here ((splitULeft Γ).1 ++ p.1)) hlin
          (.qmarkL (fun x hx ↦ (List.mem_cons.mp hx).elim
            (fun h ↦ h ▸ hTop z sig.lin hlin) (hZone.1 x)) hZone.2)) (fun S' hS' ↦ ?_)
        change S' ∈ cActivePremises sig
          ((sig.lin, .neg (.qmark z A)) :: ((splitULeft Γ).1 ++ p.1)) [A] []
          ((splitURight Δ).1 ++ p.2) at hS'
        rw [cActivePremises_singleL] at hS'
        rcases List.mem_map.mp hS' with ⟨q, hq, rfl⟩
        have hSub := cActiveProv_headL_elim hBase q hq _ (List.mem_map_of_mem hp)
        refine cProv_weakL hTop (.neg (.qmark z A)) hlin ?_
        refine cProv_perm_lr ?_ ?_ hSub
        · simp only [List.append_eq, List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm
        · simp only [List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm
      · refine cProv_step (.rdl (.here ((splitULeft Γ).1 ++ p.1)) hlin
          (.qmarkL hZone.1 hZone.2)) (fun S' hS' ↦ ?_)
        change S' ∈ cActivePremises sig ((splitULeft Γ).1 ++ p.1) [A] []
          ((splitURight Δ).1 ++ p.2) at hS'
        rw [cActivePremises_singleL] at hS'
        rcases List.mem_map.mp hS' with ⟨q, hq, rfl⟩
        have hSub := cActiveProv_headL_elim hBase q hq _ (List.mem_map_of_mem hp)
        refine cProv_perm_lr ?_ ?_ hSub
        · rw [List.append_assoc, List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm
        · rw [List.append_assoc, List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm

/-- **Fact 6** (synthetic completeness for CSL, `main.tex:723-733`, part 2): under
`SubexpSig.IsLinMinimal` and `SubexpSig.IsUnrTop`, every unfocused derivation
`Γ, lin:Ω ⊩ lin:Ξ, Δ` translates to a Figure 1 focused derivation `Γ ; Ω ⊢ Ξ ; Δ`. -/
public theorem csl_synthetic_completeness (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Ω : List (CPMinus sig.Z PA NA)}
    {Ξ : List (CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
    (h : CUnfocused sig
      (Γ.map (Prod.map id CNPlus.toFormula) ++ Ω.map (fun A ↦ (sig.lin, A.toFormula)))
      (Ξ.map (fun A ↦ (sig.lin, A.toFormula)) ++ Δ.map (Prod.map id CPMinus.toFormula))) :
    Nonempty (CProof sig (.active Γ Ω Ξ Δ)) := by
  have hVL : IsValidULeft sig
      (Γ.map (Prod.map id CNPlus.toFormula) ++ Ω.map (fun A ↦ (sig.lin, A.toFormula))) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_map.mp hx with ⟨⟨z, A⟩, _, rfl⟩
      cases A with
      | neg N => exact Or.inl ⟨N, rfl⟩
      | patom p => exact Or.inr (Or.inl ⟨p, rfl⟩)
    · rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      exact Or.inr (Or.inr rfl)
  have hVR : IsValidURight sig
      (Ξ.map (fun A ↦ (sig.lin, A.toFormula)) ++ Δ.map (Prod.map id CPMinus.toFormula)) := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
      exact Or.inr (Or.inr rfl)
    · rcases List.mem_map.mp hy with ⟨⟨z, B⟩, _, rfl⟩
      cases B with
      | pos P => exact Or.inl ⟨P, rfl⟩
      | natom n => exact Or.inr (Or.inl ⟨n, rfl⟩)
  have h1 := cActiveProv_of_cUnfocused hMin hTop h hVL hVR
  have h2 := cActiveProv_splitULeft_append_active Ω h1
  have h3 := cActiveProv_splitURight_append_active Ξ h2
  simp only [splitULeft_map_passive, splitURight_map_passive, List.append_nil] at h3
  exact cProof_active_of_cActiveProv h3

/-- **Fact 6** (neutral-sequent synthetic completeness for CSL, `main.tex:723-733`, part 2). -/
public theorem csl_synthetic_completeness_neutral (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    {Γ : List (sig.Z × CNPlus sig.Z PA NA)} {Δ : List (sig.Z × CPMinus sig.Z PA NA)}
    (h : CUnfocused sig
      (Γ.map (Prod.map id CNPlus.toFormula)) (Δ.map (Prod.map id CPMinus.toFormula))) :
    Nonempty (CProof sig (.neutral ⟨Γ, Δ⟩)) := by
  have hVL : IsValidULeft sig (Γ.map (Prod.map id CNPlus.toFormula)) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨⟨z, A⟩, _, rfl⟩
    cases A with
    | neg N => exact Or.inl ⟨N, rfl⟩
    | patom p => exact Or.inr (Or.inl ⟨p, rfl⟩)
  have hVR : IsValidURight sig (Δ.map (Prod.map id CPMinus.toFormula)) := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨⟨z, B⟩, _, rfl⟩
    cases B with
    | pos P => exact Or.inl ⟨P, rfl⟩
    | natom n => exact Or.inr (Or.inl ⟨n, rfl⟩)
  have h1 := cActiveProv_of_cUnfocused hMin hTop h hVL hVR
  simp only [splitULeft_map_passive, splitURight_map_passive] at h1
  have h0 : CProv sig ⟨Γ, Δ⟩ := h1 ⟨Γ, Δ⟩ (by
    simp only [cActivePremises_nil, List.mem_singleton])
  exact (cProof_nonempty_iff_cSynthProof ⟨Γ, Δ⟩).mpr h0

/-- **Fact 6** (synthetic soundness and completeness for CSL, `main.tex:723-733`): under
`SubexpSig.IsLinMinimal` and `SubexpSig.IsUnrTop`, unfocused provability, focused Figure 1
provability, and synthetic provability coincide on every neutral sequent. -/
public theorem csl_sound_and_complete_iff (hMin : sig.IsLinMinimal) (hTop : sig.IsUnrTop)
    (Γ : List (sig.Z × CNPlus sig.Z PA NA)) (Δ : List (sig.Z × CPMinus sig.Z PA NA)) :
    (CUnfocused sig (Γ.map (Prod.map id CNPlus.toFormula))
      (Δ.map (Prod.map id CPMinus.toFormula)) ↔ Nonempty (CProof sig (.neutral ⟨Γ, Δ⟩))) ∧
    (Nonempty (CProof sig (.neutral ⟨Γ, Δ⟩)) ↔ Nonempty (CSynthProof sig ⟨Γ, Δ⟩)) :=
  ⟨⟨csl_synthetic_completeness_neutral hMin hTop,
    fun h ↦ h.elim csl_synthetic_soundness⟩,
   cProof_nonempty_iff_cSynthProof ⟨Γ, Δ⟩⟩

/-- Synthetic soundness and completeness instantiated on polarised MALL (`mallSig`). -/
public theorem mall_csl_sound_and_complete_iff
    (Γ : List (SubexpSig.mallSig.Z × CNPlus SubexpSig.mallSig.Z PA NA))
    (Δ : List (SubexpSig.mallSig.Z × CPMinus SubexpSig.mallSig.Z PA NA)) :
    CUnfocused SubexpSig.mallSig (Γ.map (Prod.map id CNPlus.toFormula))
      (Δ.map (Prod.map id CPMinus.toFormula)) ↔
      Nonempty (CProof SubexpSig.mallSig (.neutral ⟨Γ, Δ⟩)) :=
  (csl_sound_and_complete_iff SubexpSig.mallSig_isLinMinimal SubexpSig.mallSig_isUnrTop Γ Δ).1

/-- Synthetic soundness and completeness instantiated on polarised CLL (`llSig`). -/
public theorem cll_csl_sound_and_complete_iff
    (Γ : List (SubexpSig.llSig.Z × CNPlus SubexpSig.llSig.Z PA NA))
    (Δ : List (SubexpSig.llSig.Z × CPMinus SubexpSig.llSig.Z PA NA)) :
    CUnfocused SubexpSig.llSig (Γ.map (Prod.map id CNPlus.toFormula))
      (Δ.map (Prod.map id CPMinus.toFormula)) ↔
      Nonempty (CProof SubexpSig.llSig (.neutral ⟨Γ, Δ⟩)) :=
  (csl_sound_and_complete_iff SubexpSig.llSig_isLinMinimal SubexpSig.llSig_isUnrTop Γ Δ).1

/-- Synthetic soundness and completeness instantiated on polarised CL (`clSig`). -/
public theorem cl_csl_sound_and_complete_iff
    (Γ : List (SubexpSig.clSig.Z × CNPlus SubexpSig.clSig.Z PA NA))
    (Δ : List (SubexpSig.clSig.Z × CPMinus SubexpSig.clSig.Z PA NA)) :
    CUnfocused SubexpSig.clSig (Γ.map (Prod.map id CNPlus.toFormula))
      (Δ.map (Prod.map id CPMinus.toFormula)) ↔
      Nonempty (CProof SubexpSig.clSig (.neutral ⟨Γ, Δ⟩)) :=
  (csl_sound_and_complete_iff SubexpSig.clSig_isLinMinimal SubexpSig.clSig_isUnrTop Γ Δ).1

end CSLCompletenessMain

end Papers.arxiv_1006_3134

end
