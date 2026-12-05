module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hou Ping, Broes De Cat, Marc Denecker,
   "FO(FD): Extending classical logic with rule-based fixpoint definitions", arXiv:1007.3819,
   https://arxiv.org/abs/1007.3819, DOI: https://doi.org/10.1017/S1471068410000293. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1007_3819.ExpressivenessUniv
import Mathlib.Data.List.Dedup

/-!
# Strict Expressiveness Separation: Packing Lemma and Corollary 3.6

This module completes the unconditional proof of Corollary 3.6 (`main.tex:292-294`) under standard
Lean axioms: any multi-predicate GID over any relational expansion of `diagLang` packs into a
single `NNF` formula `ψ_D` whose well-founded model agrees with `D` at the diagonal coordinate,
yielding `diagRelation_not_gidDefinable` and `corollary_3_6_strict_expressiveness`.

## Main results

- `diagRelation_not_gidDefinable`: `diagRelation` is not GID-definable on `(ℕ, diagStruct)`.
- `corollary_3_6_strict_expressiveness`: on infinite structures, FO(ID) is strictly less
  expressive than FO(FD).
-/

public section

namespace Papers.arxiv_1007_3819

open FirstOrder Language

/-! ### Packing Multi-Predicate GIDs into Single-Predicate `NNF` Formulas -/

private def bindZero (d : ℕ) (k : ℕ → NNF) : NNF :=
  .ex (.conj (.relPos .zero 0 0 0) (k (d + 1)))

private def bindSucc (d s : ℕ) (k : ℕ → NNF) : NNF :=
  .ex (.conj (.relPos .succ (d - s) 0 0) (k (d + 1)))

private def bindNat (d : ℕ) : ℕ → (ℕ → ℕ → NNF) → NNF
  | 0, k => bindZero d (fun d' ↦ k d d')
  | n + 1, k => bindNat d n (fun s d' ↦ bindSucc d' s (fun d'' ↦ k d' d''))

private def bindPair (d s₁ s₂ : ℕ) (k : ℕ → NNF) : NNF :=
  .ex (.conj (.relPos .pair (d - s₁) (d - s₂) 0) (k (d + 1)))

private def bindCons (d s₁ s₂ : ℕ) (k : ℕ → NNF) : NNF :=
  .ex (.conj (.relPos .cons (d - s₁) (d - s₂) 0) (k (d + 1)))

private def bindTuple (d : ℕ) : ∀ {l : ℕ}, (Fin l → ℕ) → (ℕ → ℕ → NNF) → NNF
  | 0, _, k => bindZero d (fun d' ↦ k d d')
  | _ + 1, slots, k =>
    bindTuple d (slots ∘ Fin.succ) (fun sTail d' ↦
      bindCons d' (slots 0) sTail (fun d'' ↦ k d' d''))

private def iterEx : ℕ → NNF → NNF
  | 0, φ => φ
  | n + 1, φ => .ex (iterEx n φ)

private def pushFin : ∀ {n : ℕ}, (Fin n → ℕ) → List ℕ → List ℕ
  | 0, _, st => st
  | _ + 1, xs, st => pushFin (xs ∘ Fin.succ) (xs 0 :: st)

private def bigDisjNNF : List NNF → NNF
  | [] => .neqVar 0 0
  | φ :: φs => .disj φ (bigDisjNNF φs)

private theorem eval_bindZero (Pos Neg : ℕ → Prop) (d : ℕ) (k : ℕ → NNF) (st : List ℕ) :
    evalNNF Pos Neg (bindZero d k) (encodeEnv st) ↔
      evalNNF Pos Neg (k (d + 1)) (encodeEnv (0 :: st)) := by
  simp only [bindZero, evalNNF_ex, evalNNF_conj, evalNNF_relPos, diagRel_zero,
    encodeEnv_cons, envGet_zero_cons]
  exact ⟨fun ⟨a, ha, hk⟩ ↦ ha ▸ hk, fun hk ↦ ⟨0, rfl, hk⟩⟩

private theorem eval_bindSucc (Pos Neg : ℕ → Prop) {d s : ℕ} (k : ℕ → NNF) (st : List ℕ)
    (hd : st.length = d) (hs : s < d) :
    evalNNF Pos Neg (bindSucc d s k) (encodeEnv st) ↔
      evalNNF Pos Neg (k (d + 1)) (encodeEnv ((slotVal st s + 1) :: st)) := by
  have hsub : d - s = (st.length - 1 - s) + 1 := by omega
  simp only [bindSucc, evalNNF_ex, evalNNF_conj, evalNNF_relPos, diagRel_succ,
    encodeEnv_cons, hsub, envGet_succ_cons, envGet_zero_cons, ← slotVal_eq]
  exact ⟨fun ⟨a, ha, hk⟩ ↦ ha ▸ hk, fun hk ↦ ⟨slotVal st s + 1, rfl, hk⟩⟩

private theorem eval_bindPair (Pos Neg : ℕ → Prop) {d s₁ s₂ : ℕ} (k : ℕ → NNF) (st : List ℕ)
    (hd : st.length = d) (h₁ : s₁ < d) (h₂ : s₂ < d) :
    evalNNF Pos Neg (bindPair d s₁ s₂ k) (encodeEnv st) ↔
      evalNNF Pos Neg (k (d + 1)) (encodeEnv (Nat.pair (slotVal st s₁) (slotVal st s₂) :: st)) := by
  have hsub₁ : d - s₁ = (st.length - 1 - s₁) + 1 := by omega
  have hsub₂ : d - s₂ = (st.length - 1 - s₂) + 1 := by omega
  simp only [bindPair, evalNNF_ex, evalNNF_conj, evalNNF_relPos, diagRel_pair,
    encodeEnv_cons, hsub₁, hsub₂, envGet_succ_cons, envGet_zero_cons, ← slotVal_eq]
  exact ⟨fun ⟨a, ha, hk⟩ ↦ ha ▸ hk, fun hk ↦ ⟨Nat.pair (slotVal st s₁) (slotVal st s₂), rfl, hk⟩⟩

private theorem eval_bindCons (Pos Neg : ℕ → Prop) {d s₁ s₂ : ℕ} (k : ℕ → NNF) (st : List ℕ)
    (hd : st.length = d) (h₁ : s₁ < d) (h₂ : s₂ < d) :
    evalNNF Pos Neg (bindCons d s₁ s₂ k) (encodeEnv st) ↔
      evalNNF Pos Neg (k (d + 1))
        (encodeEnv ((Nat.pair (slotVal st s₁) (slotVal st s₂) + 1) :: st)) := by
  have hsub₁ : d - s₁ = (st.length - 1 - s₁) + 1 := by omega
  have hsub₂ : d - s₂ = (st.length - 1 - s₂) + 1 := by omega
  simp only [bindCons, evalNNF_ex, evalNNF_conj, evalNNF_relPos, diagRel_cons,
    encodeEnv_cons, hsub₁, hsub₂, envGet_succ_cons, envGet_zero_cons, ← slotVal_eq]
  exact ⟨fun ⟨a, ha, hk⟩ ↦ ha ▸ hk,
    fun hk ↦ ⟨Nat.pair (slotVal st s₁) (slotVal st s₂) + 1, rfl, hk⟩⟩

private theorem eval_bindNat (Pos Neg : ℕ → Prop) (n : ℕ) :
    ∀ {d : ℕ} (k : ℕ → ℕ → NNF) (st : List ℕ) (_ : st.length = d) {Q : Prop},
      (∀ (st' : List ℕ) (s : ℕ), d ≤ st'.length → s < st'.length →
        (∀ s' < d, slotVal st' s' = slotVal st s') → slotVal st' s = n →
        (evalNNF Pos Neg (k s st'.length) (encodeEnv st') ↔ Q)) →
      (evalNNF Pos Neg (bindNat d n k) (encodeEnv st) ↔ Q) := by
  induction n with
  | zero =>
    intro d k st hd Q hQ
    rw [bindNat, eval_bindZero]
    have hlen : (0 :: st).length = d + 1 := by simp [hd]
    rw [← hlen]
    exact hQ (0 :: st) d (by omega) (by omega)
      (fun s' hs' ↦ slotVal_cons_old 0 st (hd.symm ▸ hs'))
      (by rw [← hd]; exact slotVal_cons_top 0 st)
  | succ n ih =>
    intro d k st hd Q hQ
    rw [bindNat]
    refine ih (fun s d' ↦ bindSucc d' s (fun d'' ↦ k d' d'')) st hd
      (fun st' s hge hs hold hval ↦ ?_)
    rw [eval_bindSucc Pos Neg _ st' rfl hs]
    have hlen : ((slotVal st' s + 1) :: st').length = st'.length + 1 := rfl
    rw [← hlen]
    exact hQ ((slotVal st' s + 1) :: st') st'.length (by omega) (by omega)
      (fun s' hs' ↦ (slotVal_cons_old _ st' (by omega)).trans (hold s' hs'))
      (by rw [slotVal_cons_top, hval])

private theorem eval_bindTuple (Pos Neg : ℕ → Prop) {l : ℕ} :
    ∀ {d : ℕ} (slots : Fin l → ℕ) (k : ℕ → ℕ → NNF) (st : List ℕ) (_ : st.length = d)
      (_ : ∀ i : Fin l, slots i < d) {Q : Prop},
      (∀ (st' : List ℕ) (s : ℕ), d ≤ st'.length → s < st'.length →
        (∀ s' < d, slotVal st' s' = slotVal st s') →
        slotVal st' s = encodeTuple (fun i ↦ slotVal st (slots i)) →
        (evalNNF Pos Neg (k s st'.length) (encodeEnv st') ↔ Q)) →
      (evalNNF Pos Neg (bindTuple d slots k) (encodeEnv st) ↔ Q) := by
  induction l with
  | zero =>
    intro d slots k st hd _ Q hQ
    rw [bindTuple, eval_bindZero]
    have hlen : (0 :: st).length = d + 1 := by simp [hd]
    rw [← hlen]
    exact hQ (0 :: st) d (by omega) (by omega)
      (fun s' hs' ↦ slotVal_cons_old 0 st (hd.symm ▸ hs'))
      (by rw [← hd, encodeTuple_zero]; exact slotVal_cons_top 0 st)
  | succ l ih =>
    intro d slots k st hd hslots Q hQ
    rw [bindTuple]
    refine ih (slots ∘ Fin.succ) (fun sTail d' ↦ bindCons d' (slots 0) sTail (fun d'' ↦ k d' d''))
      st hd (fun j ↦ hslots j.succ) (fun st' sTail hge hsTail hold hval ↦ ?_)
    have h0lt : slots 0 < st'.length := Nat.lt_of_lt_of_le (hslots 0) hge
    rw [eval_bindCons Pos Neg _ st' rfl h0lt hsTail]
    have hlen : ((Nat.pair (slotVal st' (slots 0)) (slotVal st' sTail) + 1) :: st').length =
        st'.length + 1 := rfl
    rw [← hlen]
    refine hQ _ st'.length (by omega) (by omega)
      (fun s' hs' ↦ (slotVal_cons_old _ st' (by omega)).trans (hold s' hs')) ?_
    rw [slotVal_cons_top, hold (slots 0) (hslots 0), hval, encodeTuple_succ]
    rfl

private theorem pushFin_length {n : ℕ} (xs : Fin n → ℕ) (st : List ℕ) :
    (pushFin xs st).length = st.length + n := by
  induction n generalizing st with
  | zero => simp [pushFin]
  | succ n ih =>
    simp only [pushFin, ih, List.length_cons]
    omega

private theorem slotVal_pushFin_old {n : ℕ} (xs : Fin n → ℕ) (st : List ℕ)
    {s : ℕ} (hs : s < st.length) :
    slotVal (pushFin xs st) s = slotVal st s := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    simp only [pushFin]
    rw [ih _ _ (by simp; omega), slotVal_cons_old _ st hs]

private theorem slotVal_pushFin_new {n : ℕ} (xs : Fin n → ℕ) (st : List ℕ) (i : Fin n) :
    slotVal (pushFin xs st) (st.length + i.1) = xs i := by
  induction n generalizing st with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [pushFin]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_zero, Nat.add_zero]
      rw [slotVal_pushFin_old _ (xs 0 :: st) (by simp), slotVal_cons_top]
    · have h1 : st.length + (j.succ : ℕ) = (xs 0 :: st).length + j.1 := by simp; omega
      rw [h1]
      exact ih (xs ∘ Fin.succ) (xs 0 :: st) j

private theorem eval_iterEx (Pos Neg : ℕ → Prop) (n : ℕ) :
    ∀ (φ : NNF) (st : List ℕ),
      evalNNF Pos Neg (iterEx n φ) (encodeEnv st) ↔
        ∃ xs : Fin n → ℕ, evalNNF Pos Neg φ (encodeEnv (pushFin xs st)) := by
  induction n with
  | zero =>
    intro φ st
    exact ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | succ n ih =>
    intro φ st
    simp only [iterEx, evalNNF_ex, ← encodeEnv_cons, ih]
    constructor
    · rintro ⟨a, xs, h⟩
      refine ⟨Fin.cons a xs, ?_⟩
      simpa [pushFin, Fin.cons_zero, Function.comp_def, Fin.cons_succ] using h
    · rintro ⟨xs, h⟩
      exact ⟨xs 0, xs ∘ Fin.succ, h⟩

private theorem eval_bigDisjNNF (Pos Neg : ℕ → Prop) (φs : List NNF) (env : ℕ) :
    evalNNF Pos Neg (bigDisjNNF φs) env ↔ ∃ φ ∈ φs, evalNNF Pos Neg φ env := by
  induction φs with
  | nil => simp [bigDisjNNF, evalNNF_neqVar]
  | cons φ φs ih => simp [bigDisjNNF, evalNNF_disj, ih]

/-- Translate a bounded formula `φ` over `L` with polarity `pol` into an `NNF` formula. -/
private noncomputable def trFormula {L : Language.{0, 0}} (ι : diagLang →ᴸ L) (D : GID L)
    (idxOf : RelSym L → ℕ) (termVar : ∀ {α : Type}, L.Term α → α) {ar : ℕ} :
    ∀ {m : ℕ}, ℕ → (Fin ar → ℕ) → (Fin m → ℕ) → Bool → L.BoundedFormula (Fin ar) m → NNF
  | _, _, _, _, true, .falsum => .neqVar 0 0
  | _, _, _, _, false, .falsum => .eqVar 0 0
  | _, d, fS, bS, pol, .equal t₁ t₂ =>
    let s₁ := Sum.elim fS bS (termVar t₁)
    let s₂ := Sum.elim fS bS (termVar t₂)
    if pol then .eqVar (d - 1 - s₁) (d - 1 - s₂) else .neqVar (d - 1 - s₁) (d - 1 - s₂)
  | _, d, fS, bS, true, .imp φ₁ φ₂ =>
    .disj (trFormula ι D idxOf termVar d fS bS false φ₁)
      (trFormula ι D idxOf termVar d fS bS true φ₂)
  | _, d, fS, bS, false, .imp φ₁ φ₂ =>
    .conj (trFormula ι D idxOf termVar d fS bS true φ₁)
      (trFormula ι D idxOf termVar d fS bS false φ₂)
  | _, d, fS, bS, true, .all φ₁ =>
    .all (trFormula ι D idxOf termVar (d + 1) fS (Fin.snoc (α := fun _ ↦ ℕ) bS d) true φ₁)
  | _, d, fS, bS, false, .all φ₁ =>
    .ex (trFormula ι D idxOf termVar (d + 1) fS (Fin.snoc (α := fun _ ↦ ℕ) bS d) false φ₁)
  | _, d, fS, bS, pol, .rel (l := l) R ts =>
    by
    classical
    exact if (⟨l, R⟩ : RelSym L) ∈ D.definedPreds then
      bindNat d (idxOf ⟨l, R⟩) (fun sk d₁ ↦
        bindTuple d₁ (fun i ↦ Sum.elim fS bS (termVar (ts i))) (fun st d₂ ↦
          bindPair d₂ sk st (fun _ ↦ if pol then .posP 0 else .negP 0)))
    else if h : ∃ s : DiagSym, (⟨3, ι.onRelation (.sym s)⟩ : RelSym L) = ⟨l, R⟩ then
      let s := Classical.choose h
      have hl3 : 3 = l := congrArg Sigma.fst (Classical.choose_spec h)
      let s0 := Sum.elim fS bS (termVar (ts (Fin.cast hl3 0)))
      let s1 := Sum.elim fS bS (termVar (ts (Fin.cast hl3 1)))
      let s2 := Sum.elim fS bS (termVar (ts (Fin.cast hl3 2)))
      if pol then .relPos s (d - 1 - s0) (d - 1 - s1) (d - 1 - s2)
      else .relNeg s (d - 1 - s0) (d - 1 - s1) (d - 1 - s2)
    else .neqVar 0 0

/-- Second half of Corollary 3.6 (`main.tex:292-294`): `diagRelation` is NOT GID-definable on
`(ℕ, diagStruct)`. -/
theorem diagRelation_not_gidDefinable : ¬ GIDDefinable diagStruct diagRelation := by
  classical
  rw [gidDefinable_iff]
  rintro ⟨L, ι, hfun, hinj, D, P₀, hdisj, hopen, hP₀, I, hred, hMD, hR⟩
  let defsList : List (RelSym L) := ⟨1, P₀⟩ :: (D.rules.map Rule.headSym).dedup.erase ⟨1, P₀⟩
  have hmemDefs : ∀ p : RelSym L, p ∈ defsList ↔ p ∈ D.definedPreds := by
    intro p
    simp only [defsList, List.mem_cons]
    by_cases hp0 : p = ⟨1, P₀⟩
    · subst hp0; exact ⟨fun _ ↦ hP₀, fun _ ↦ Or.inl rfl⟩
    · rw [List.mem_erase_of_ne hp0, List.mem_dedup, GID.mem_definedPreds_iff]
      simp [hp0, List.mem_map]
  let idxOf : RelSym L → ℕ := fun p ↦ defsList.idxOf p
  have hidxP0 : idxOf ⟨1, P₀⟩ = 0 := by simp [idxOf, defsList]
  have hidxInj : ∀ {p q : RelSym L}, p ∈ D.definedPreds → q ∈ D.definedPreds →
      idxOf p = idxOf q → p = q := by
    intro p q hp hq heq
    have hp' : p ∈ defsList := (hmemDefs p).mpr hp
    have hq' : q ∈ defsList := (hmemDefs q).mpr hq
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hp')
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hq')
    rw [← h1, ← h2]
    congr 1
  let termVar : ∀ {α : Type}, L.Term α → α := fun t ↦
    match t with
    | .var x => x
    | .func f _ => Empty.elim (hfun _ f)
  have htermVar : ∀ {α : Type} (v : α → ℕ) (t : L.Term α),
      @Term.realize L ℕ I α v t = v (termVar t) := by
    intro α v t
    cases t with
    | var x => rfl
    | func f _ => exact Empty.elim (hfun _ f)
  let unpack : (ℕ → Prop) → RelAssignment L ℕ D.definedPreds :=
    fun S p xs ↦ S (Nat.pair (idxOf p.1) (encodeTuple xs))
  let pack : RelAssignment L ℕ D.definedPreds → (ℕ → Prop) :=
    fun X x ↦ ∃ (p : D.definedPreds) (xs : Fin p.1.1 → ℕ),
      x = Nat.pair (idxOf p.1) (encodeTuple xs) ∧ X p xs
  have hunpack_pack : ∀ X, unpack (pack X) = X := by
    intro X
    funext p xs
    apply propext
    constructor
    · rintro ⟨q, ys, hEq, hq⟩
      rcases pair_inj hEq with ⟨hidx, htup⟩
      have hpq : p.1 = q.1 := hidxInj p.2 q.2 hidx
      rcases p with ⟨⟨n₁, R₁⟩, hp⟩; rcases q with ⟨⟨n₂, R₂⟩, hq'⟩
      dsimp only at hpq htup
      cases hpq
      have hxy : xs = ys := encodeTuple_injective htup
      subst hxy; exact hq
    · intro hp; exact ⟨p, xs, rfl, hp⟩
  have htr_correct : ∀ {ar m : ℕ} (φ : L.BoundedFormula (Fin ar) m)
      (hOcc : ∀ p : RelSym L, OccursRel φ p →
        p ∈ D.definedPreds ∨ ∃ s : DiagSym, (⟨3, ι.onRelation (.sym s)⟩ : RelSym L) = p)
      (S T : ℕ → Prop) (pol : Bool) (d : ℕ) (st : List ℕ) (_ : st.length = d)
      (fS : Fin ar → ℕ) (_ : ∀ i, fS i < d) (bS : Fin m → ℕ) (_ : ∀ j, bS j < d),
      evalNNF S (fun z ↦ ¬ T z) (trFormula ι D idxOf termVar d fS bS pol φ) (encodeEnv st) ↔
        (if pol then evalTwo I (unpack S) (unpack T) φ (fun i ↦ slotVal st (fS i))
            (fun j ↦ slotVal st (bS j))
         else ¬ evalTwo I (unpack T) (unpack S) φ (fun i ↦ slotVal st (fS i))
            (fun j ↦ slotVal st (bS j))) := by
    intro ar m φ
    induction φ with
    | falsum =>
      intro _ S T pol d st _ _ _ _ _
      have hbot : ∀ {k}, (BoundedFormula.falsum : L.BoundedFormula (Fin ar) k) = ⊥ := rfl
      cases pol
      · simp only [trFormula, Bool.false_eq_true, ↓reduceIte, evalNNF_eqVar, hbot, evalTwo_bot]
        tauto
      · simp only [trFormula, ↓reduceIte, evalNNF_neqVar, hbot, evalTwo_bot]
        tauto
    | equal t₁ t₂ =>
      intro _ S T pol d st hd fS hf bS hb
      have hv : ∀ t : L.Term (Fin ar ⊕ Fin _),
          @Term.realize L ℕ I _
            (Sum.elim (fun i ↦ slotVal st (fS i)) (fun j ↦ slotVal st (bS j))) t =
          slotVal st (Sum.elim fS bS (termVar t)) := by
        intro t; rw [htermVar]; cases termVar t <;> rfl
      cases pol
      · simp only [trFormula, Bool.false_eq_true, ↓reduceIte, evalNNF_neqVar, evalTwo_equal, hv]
        rw [← hd, ← slotVal_eq, ← slotVal_eq]
      · simp only [trFormula, ↓reduceIte, evalNNF_eqVar, evalTwo_equal, hv]
        rw [← hd, ← slotVal_eq, ← slotVal_eq]
    | rel R ts =>
      intro hOcc S T pol d st hd fS hf bS hb
      have hts : ∀ i, @Term.realize L ℕ I _
          (Sum.elim (fun a ↦ slotVal st (fS a)) (fun j ↦ slotVal st (bS j))) (ts i) =
          slotVal st (Sum.elim fS bS (termVar (ts i))) := by
        intro i; rw [htermVar]; cases termVar (ts i) <;> rfl
      have hsl : ∀ i, Sum.elim fS bS (termVar (ts i)) < d := by
        intro i; cases termVar (ts i) with | inl a => exact hf a | inr j => exact hb j
      by_cases hm : (⟨_, R⟩ : RelSym L) ∈ D.definedPreds
      · simp only [trFormula, hm, ↓reduceIte]
        refine eval_bindNat S (fun z ↦ ¬ T z) (idxOf ⟨_, R⟩) _ st hd
          (fun st₁ sk hge₁ hsk hold₁ hval₁ ↦ ?_)
        have hsl₁ : ∀ i, Sum.elim fS bS (termVar (ts i)) < st₁.length :=
          fun i ↦ Nat.lt_of_lt_of_le (hsl i) hge₁
        refine eval_bindTuple S (fun z ↦ ¬ T z) _ _ st₁ rfl hsl₁
          (fun st₂ sT hge₂ hsT hold₂ hval₂ ↦ ?_)
        have hsk₂ : sk < st₂.length := Nat.lt_of_lt_of_le hsk hge₂
        rw [eval_bindPair S (fun z ↦ ¬ T z) _ st₂ rfl hsk₂ hsT]
        have hpairEq : Nat.pair (slotVal st₂ sk) (slotVal st₂ sT) =
            Nat.pair (idxOf ⟨_, R⟩)
              (encodeTuple (fun i ↦ @Term.realize L ℕ I _
                (Sum.elim (fun a ↦ slotVal st (fS a)) (fun j ↦ slotVal st (bS j))) (ts i))) := by
          rw [hold₂ sk hsk, hval₁, hval₂]
          congr 2; funext i; rw [hold₁ _ (hsl i), hts i]
        cases pol
        · simp only [Bool.false_eq_true, ↓reduceIte, evalNNF_negP, encodeEnv_cons, envGet_zero_cons,
            evalTwo_rel, dite_eq_left_of_eq_true (eq_true hm), unpack, hpairEq]
        · simp only [↓reduceIte, evalNNF_posP, encodeEnv_cons, envGet_zero_cons,
            evalTwo_rel, dite_eq_left_of_eq_true (eq_true hm), unpack, hpairEq]
      · have hex : ∃ s : DiagSym, (⟨3, ι.onRelation (.sym s)⟩ : RelSym L) = ⟨_, R⟩ := by
          rcases hOcc ⟨_, R⟩
            ((occursRel_iff ..).mpr (Or.inl ((occursWithPol_rel ..).mpr ⟨rfl, rfl⟩))) with h1 | h2
          · exact False.elim (hm h1)
          · exact h2
        simp only [trFormula, hm, ↓reduceIte, dite_eq_left_of_eq_true (eq_true hex)]
        set s := Classical.choose hex
        have hsEq : (⟨3, ι.onRelation (.sym s)⟩ : RelSym L) = ⟨_, R⟩ := Classical.choose_spec hex
        have hl3 : 3 = _ := congrArg Sigma.fst hsEq
        have hRelI : ∀ xs : Fin _ → ℕ, I.RelMap R xs ↔
            diagRel s (xs (Fin.cast hl3 0)) (xs (Fin.cast hl3 1)) (xs (Fin.cast hl3 2)) := by
          have hgen : ∀ (p' : RelSym L)
              (heq : (⟨3, ι.onRelation (.sym s)⟩ : RelSym L) = p') (xs : Fin p'.1 → ℕ),
              I.RelMap p'.2 xs ↔
                diagRel s (xs (Fin.cast (congrArg Sigma.fst heq) 0))
                  (xs (Fin.cast (congrArg Sigma.fst heq) 1))
                  (xs (Fin.cast (congrArg Sigma.fst heq) 2)) := by
            rintro _ rfl xs
            have hr := congrArg (fun S' : diagLang.Structure ℕ ↦ S'.RelMap (.sym s) xs) hred
            rw [reductStructure_relMap, diagStruct_relMap] at hr
            exact iff_of_eq hr
          exact hgen ⟨_, R⟩ hsEq
        cases pol
        · simp only [Bool.false_eq_true, ↓reduceIte, evalNNF_relNeg, evalTwo_rel,
            dite_eq_right_of_eq_false (eq_false hm), hRelI, hts]
          rw [← hd, ← slotVal_eq, ← slotVal_eq, ← slotVal_eq]
        · simp only [↓reduceIte, evalNNF_relPos, evalTwo_rel,
            dite_eq_right_of_eq_false (eq_false hm), hRelI, hts]
          rw [← hd, ← slotVal_eq, ← slotVal_eq, ← slotVal_eq]
    | imp φ₁ φ₂ ih₁ ih₂ =>
      intro hOcc S T pol d st hd fS hf bS hb
      have hOcc₁ : ∀ p, OccursRel φ₁ p →
          p ∈ D.definedPreds ∨ ∃ s : DiagSym, (⟨3, ι.onRelation (.sym s)⟩ : RelSym L) = p := by
        intro p hp; apply hOcc p
        rw [occursRel_iff, occursWithPol_imp, occursWithPol_imp]
        rcases (occursRel_iff ..).mp hp with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inl h)
      have hOcc₂ : ∀ p, OccursRel φ₂ p →
          p ∈ D.definedPreds ∨ ∃ s : DiagSym, (⟨3, ι.onRelation (.sym s)⟩ : RelSym L) = p := by
        intro p hp; apply hOcc p
        rw [occursRel_iff, occursWithPol_imp, occursWithPol_imp]
        rcases (occursRel_iff ..).mp hp with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
      cases pol
      · simp only [trFormula, Bool.false_eq_true, ↓reduceIte, evalNNF_conj, evalTwo_imp, not_imp]
        rw [ih₁ hOcc₁ S T true d st hd fS hf bS hb, ih₂ hOcc₂ S T false d st hd fS hf bS hb]
        simp
      · simp only [trFormula, ↓reduceIte, evalNNF_disj, evalTwo_imp]
        rw [ih₁ hOcc₁ S T false d st hd fS hf bS hb, ih₂ hOcc₂ S T true d st hd fS hf bS hb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        tauto
    | all φ₁ ih =>
      intro hOcc S T pol d st hd fS hf bS hb
      have hOcc₁ : ∀ p, OccursRel φ₁ p →
          p ∈ D.definedPreds ∨ ∃ s : DiagSym, (⟨3, ι.onRelation (.sym s)⟩ : RelSym L) = p := by
        intro p hp; apply hOcc p
        rw [occursRel_iff, occursWithPol_all, occursWithPol_all]
        exact (occursRel_iff ..).mp hp
      have hstep : ∀ (a : ℕ),
          (fun i ↦ slotVal (a :: st) (fS i)) = (fun i ↦ slotVal st (fS i)) ∧
          (fun j ↦ slotVal (a :: st) (Fin.snoc (α := fun _ ↦ ℕ) bS d j)) =
            Fin.snoc (fun j ↦ slotVal st (bS j)) a := by
        intro a
        refine ⟨funext (fun i ↦ slotVal_cons_old a st (hd.symm ▸ hf i)), funext (fun j ↦ ?_)⟩
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Fin.snoc_last]; rw [← hd]; exact slotVal_cons_top a st
        · simp only [Fin.snoc_castSucc]; exact slotVal_cons_old a st (hd.symm ▸ hb j')
      have hb' : ∀ j, Fin.snoc (α := fun _ ↦ ℕ) bS d j < d + 1 := fun j ↦
        Fin.lastCases (by simp) (fun j' ↦ by simp [Nat.lt_succ_of_lt (hb j')]) j
      cases pol
      · simp only [trFormula, Bool.false_eq_true, ↓reduceIte, evalNNF_ex, ← encodeEnv_cons,
          evalTwo_all, not_forall]
        refine exists_congr (fun a ↦ ?_)
        have hih := ih hOcc₁ S T false (d + 1) (a :: st) (by simp [hd]) fS
          (fun i ↦ Nat.lt_succ_of_lt (hf i)) (Fin.snoc (α := fun _ ↦ ℕ) bS d) hb'
        simp only [Bool.false_eq_true, ↓reduceIte, (hstep a).1, (hstep a).2] at hih
        exact hih
      · simp only [trFormula, ↓reduceIte, evalNNF_all, ← encodeEnv_cons, evalTwo_all]
        refine forall_congr' (fun a ↦ ?_)
        have hih := ih hOcc₁ S T true (d + 1) (a :: st) (by simp [hd]) fS
          (fun i ↦ Nat.lt_succ_of_lt (hf i)) (Fin.snoc (α := fun _ ↦ ℕ) bS d) hb'
        simp only [↓reduceIte, (hstep a).1, (hstep a).2] at hih
        exact hih
  let mkRuleNNF : Rule L → NNF := fun r ↦
    iterEx r.arity (
      bindNat (1 + r.arity) (idxOf r.headSym) (fun sk d₁ ↦
        bindTuple d₁ (fun i : Fin r.arity ↦ 1 + i.1) (fun sT d₂ ↦
          .conj (.relPos .pair (d₂ - 1 - sk) (d₂ - 1 - sT) (d₂ - 1 - 0))
            (trFormula ι D idxOf termVar d₂ (fun i : Fin r.arity ↦ 1 + i.1)
              Fin.elim0 true r.body))))
  let ψD : NNF := bigDisjNNF (D.rules.map mkRuleNNF)
  have hPsiPack : ∀ (S T : ℕ → Prop),
      nnfPsiHom ψD T S = pack (gidPsi D I (unpack S) (unpack T)) := by
    intro S T
    funext x
    apply propext
    rw [nnfPsiHom_apply, ← encodeEnv_nil, ← encodeEnv_cons, eval_bigDisjNNF]
    simp only [List.mem_map]
    have hRuleEval : ∀ r ∈ D.rules,
        evalNNF S (fun z ↦ ¬ T z) (mkRuleNNF r) (encodeEnv [x]) ↔
          ∃ xs : Fin r.arity → ℕ,
            x = Nat.pair (idxOf r.headSym) (encodeTuple xs) ∧
            evalTwo I (unpack S) (unpack T) r.body xs Fin.elim0 := by
      intro r hr
      simp only [mkRuleNNF]
      rw [eval_iterEx]
      refine exists_congr (fun xs ↦ ?_)
      have hlen : (pushFin xs [x]).length = 1 + r.arity := pushFin_length xs [x]
      refine eval_bindNat S (fun z ↦ ¬ T z) (idxOf r.headSym) _ (pushFin xs [x]) hlen
        (fun st₁ sk hge₁ hsk hold₁ hval₁ ↦ ?_)
      have hf₁ : ∀ i : Fin r.arity, 1 + i.1 < st₁.length := fun i ↦ by omega
      refine eval_bindTuple S (fun z ↦ ¬ T z) _ _ st₁ rfl hf₁
        (fun st₂ sT hge₂ hsT hold₂ hval₂ ↦ ?_)
      simp only [evalNNF_conj, evalNNF_relPos, diagRel_pair]
      have hslot0 : envGet (st₂.length - 1 - 0) (encodeEnv st₂) = x := by
        rw [← slotVal_eq, hold₂ 0 (by omega), hold₁ 0 (by omega),
          slotVal_pushFin_old xs [x] (by simp)]
        exact slotVal_cons_top x []
      have hslotSk : envGet (st₂.length - 1 - sk) (encodeEnv st₂) = idxOf r.headSym := by
        rw [← slotVal_eq, hold₂ sk hsk, hval₁]
      have hslotSt : envGet (st₂.length - 1 - sT) (encodeEnv st₂) = encodeTuple xs := by
        rw [← slotVal_eq, hval₂]
        congr 1; funext i
        rw [hold₁ (1 + i.1) (by omega)]
        exact slotVal_pushFin_new xs [x] i
      have hOccR : ∀ p : RelSym L, OccursRel r.body p →
          p ∈ D.definedPreds ∨ ∃ s : DiagSym, (⟨3, ι.onRelation (.sym s)⟩ : RelSym L) = p := by
        intro p hp
        by_cases hpd : p ∈ D.definedPreds
        · exact Or.inl hpd
        · right
          have hop : p ∈ D.openPreds := (GID.mem_openPreds_iff ..).mpr
            ⟨(GID.occursPred_iff ..).mpr ⟨r, hr, Or.inr hp⟩, hpd⟩
          rcases hopen p hop with ⟨⟨_, R₀⟩, hs⟩
          cases R₀ with
          | sym s => exact ⟨s, hs⟩
      have htr := htr_correct r.body hOccR S T true st₂.length st₂ rfl
        (fun i : Fin r.arity ↦ 1 + i.1) (fun i ↦ by omega) Fin.elim0 (fun j ↦ Fin.elim0 j)
      simp only [↓reduceIte] at htr
      have hvEq : (fun i : Fin r.arity ↦ slotVal st₂ (1 + i.1)) = xs := by
        funext i
        rw [hold₂ (1 + i.1) (by omega), hold₁ (1 + i.1) (by omega)]
        exact slotVal_pushFin_new xs [x] i
      have h0Eq : (fun j : Fin 0 ↦ slotVal st₂ (Fin.elim0 j)) = Fin.elim0 := Subsingleton.elim _ _
      rw [hvEq, h0Eq] at htr
      rw [hslot0, hslotSk, hslotSt, htr]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, hsat⟩
      rcases (hRuleEval r hr).mp hsat with ⟨xs, hx, hbody⟩
      refine ⟨⟨⟨r.arity, r.head⟩, (GID.mem_definedPreds_iff ..).mpr ⟨r, hr, rfl⟩⟩, xs, hx, ?_⟩
      rw [gidPsi_iff]
      exact ⟨r, hr, rfl, rfl, hbody⟩
    · rintro ⟨p, xs, hx, hpsi⟩
      rw [gidPsi_iff] at hpsi
      rcases hpsi with ⟨r, hr, hlen, hhead, hbody⟩
      rcases p with ⟨⟨n, P⟩, hp⟩
      rcases r with ⟨ar, hd, bd⟩
      dsimp only at hx hlen hhead hbody
      subst hlen; subst hhead
      exact ⟨mkRuleNNF ⟨ar, hd, bd⟩, ⟨⟨ar, hd, bd⟩, hr, rfl⟩,
        (hRuleEval ⟨ar, hd, bd⟩ hr).mpr ⟨xs, hx, hbody⟩⟩
  have hStablePack : ∀ T : ℕ → Prop, nnfStable ψD T = pack (gidStable D I (unpack T)) := by
    intro T
    apply le_antisymm
    · rw [nnfStable_eq_lfp]
      apply OrderHom.lfp_le
      rw [hPsiPack, hunpack_pack]
      have hfix : gidPsi D I (gidStable D I (unpack T)) (unpack T) = gidStable D I (unpack T) := by
        rw [← gidPsiHom_apply, gidStable_eq_lfp]; exact (gidPsiHom D I (unpack T)).map_lfp
      rw [hfix]
    · have hle : gidStable D I (unpack T) ≤ unpack (nnfStable ψD T) := by
        rw [gidStable_eq_lfp]
        apply OrderHom.lfp_le
        have hfix : nnfPsiHom ψD T (nnfStable ψD T) = nnfStable ψD T := by
          rw [nnfStable_eq_lfp]; exact (nnfPsiHom ψD T).map_lfp
        have h1 : gidPsi D I (unpack (nnfStable ψD T)) (unpack T) =
            unpack (pack (gidPsi D I (unpack (nnfStable ψD T)) (unpack T))) :=
          (hunpack_pack _).symm
        rw [gidPsiHom_apply, h1, ← hPsiPack, hfix]
      have hfix : nnfPsiHom ψD T (nnfStable ψD T) = nnfStable ψD T := by
        rw [nnfStable_eq_lfp]; exact (nnfPsiHom ψD T).map_lfp
      intro x ⟨p, xs, hx, hp⟩
      rw [← hfix, hPsiPack]
      have h2 := hle p xs hp
      have h4 : gidPsi D I (unpack (nnfStable ψD T)) (unpack T) = unpack (nnfStable ψD T) := by
        have h1 := (hunpack_pack (gidPsi D I (unpack (nnfStable ψD T)) (unpack T))).symm
        rw [h1, ← hPsiPack, hfix]
      exact ⟨p, xs, hx, h4.symm ▸ h2⟩
  have hWfLowerPack : nnfWfLower ψD = pack (wfLower D I) := by
    apply le_antisymm
    · rw [nnfWfLower_eq_lfp]
      apply OrderHom.lfp_le
      rw [nnfAltOp_apply, hStablePack, hStablePack, hunpack_pack, hunpack_pack]
      have hfix : gidStable D I (gidStable D I (wfLower D I)) = wfLower D I := by
        rw [← gidAltOp_apply, wfLower_eq_lfp]; exact (gidAltOp D I).map_lfp
      rw [hfix]
    · have hle : wfLower D I ≤ unpack (nnfWfLower ψD) := by
        rw [wfLower_eq_lfp]
        apply OrderHom.lfp_le
        have hfix : nnfStable ψD (nnfStable ψD (nnfWfLower ψD)) = nnfWfLower ψD := by
          rw [← nnfAltOp_apply, nnfWfLower_eq_lfp]; exact (nnfAltOp ψD).map_lfp
        rw [gidAltOp_apply]
        have h1 : gidStable D I (gidStable D I (unpack (nnfWfLower ψD))) =
            unpack (nnfStable ψD (nnfStable ψD (nnfWfLower ψD))) := by
          rw [hStablePack, hStablePack, hunpack_pack, hunpack_pack]
        rw [h1, hfix]
      have hfix : nnfStable ψD (nnfStable ψD (nnfWfLower ψD)) = nnfWfLower ψD := by
        rw [← nnfAltOp_apply, nnfWfLower_eq_lfp]; exact (nnfAltOp ψD).map_lfp
      intro x ⟨p, xs, hx, hp⟩
      have h1 : nnfWfLower ψD = pack (gidStable D I (gidStable D I (unpack (nnfWfLower ψD)))) := by
        conv_lhs => rw [← hfix]
        rw [hStablePack, hStablePack, hunpack_pack]
      have h2 := hle p xs hp
      rw [h1] at h2 ⊢
      rw [hunpack_pack] at h2
      exact ⟨p, xs, hx, h2⟩
  have hWfUpperPack : nnfWfUpper ψD = pack (wfUpper D I) := by
    rw [nnfWfUpper_eq, hWfLowerPack, hStablePack, hunpack_pack, wfUpper_eq_stable_wfLower]
  let e₀ : ℕ := encodeNNF ψD
  have h1 : diagRelation e₀ ↔ ¬ nnfWfUpper ψD (Nat.pair 0 (Nat.pair e₀ 0 + 1)) := by
    rw [diagRelation_iff]
    constructor
    · rintro ⟨ψ', hψ', hnot⟩; rw [encodeNNF_injective hψ'] at hnot; exact hnot
    · intro hnot; exact ⟨ψD, rfl, hnot⟩
  have h2 : nnfWfUpper ψD (Nat.pair 0 (Nat.pair e₀ 0 + 1)) ↔
      wfUpper D I ⟨⟨1, P₀⟩, hP₀⟩ ![e₀] := by
    rw [hWfUpperPack]
    have hpack : pack (wfUpper D I) (Nat.pair (idxOf ⟨1, P₀⟩) (encodeTuple ![e₀])) ↔
        wfUpper D I ⟨⟨1, P₀⟩, hP₀⟩ ![e₀] :=
      iff_of_eq (congrFun (congrFun (hunpack_pack (wfUpper D I)) ⟨⟨1, P₀⟩, hP₀⟩) ![e₀])
    simpa [hidxP0, encodeTuple_succ, encodeTuple_zero] using hpack
  have h3 : wfUpper D I ⟨⟨1, P₀⟩, hP₀⟩ ![e₀] ↔ diagRelation e₀ := by
    rcases (GID.models_iff I D).mp hMD with ⟨hlow, htot⟩
    have h4 := congrFun (congrFun (hlow.trans htot) ⟨⟨1, P₀⟩, hP₀⟩) ![e₀]
    exact (iff_of_eq h4.symm).trans (hR e₀)
  exact iff_not_self (h1.trans (not_congr (h2.trans h3)))

/-- Corollary 3.6 (`main.tex:292-294`): on infinite structures, FO(ID) is strictly less
expressive than FO(FD):
1. Every GID-definable relation on any structure is FD-definable (`gidDefinable_imp_fdDefinable`),
   and every FO(ID) theory translates to an equivalent FO(FD) theory
   (`foidTheory_to_fofdTheory_equiv`).
2. Conversely, there exists a finite relational structure `(ℕ, diagStruct)` and a relation
   `diagRelation : ℕ → Prop` that is FD-definable yet not GID-definable. -/
theorem corollary_3_6_strict_expressiveness :
    (∀ {L₀ : Language.{0, 0}} {M : Type} (I₀ : L₀.Structure M) (R : M → Prop),
      GIDDefinable I₀ R → FDDefinable I₀ R) ∧
    (∃ (L₀ : Language.{0, 0}) (M : Type) (_ : Infinite M) (I₀ : L₀.Structure M) (R : M → Prop),
      FDDefinable I₀ R ∧ ¬ GIDDefinable I₀ R) :=
  ⟨fun I₀ R ↦ gidDefinable_imp_fdDefinable I₀ R,
   ⟨diagLang, ℕ, inferInstance, diagStruct, diagRelation,
    diagRelation_fdDefinable, diagRelation_not_gidDefinable⟩⟩

end Papers.arxiv_1007_3819
