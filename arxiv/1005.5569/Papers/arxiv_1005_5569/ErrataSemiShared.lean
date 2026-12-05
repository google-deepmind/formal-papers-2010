module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Lochmann,
   "Shared Rough and Quasi-Isometries of Groups", arXiv:1005.5569 (arXiv:1005.5569v1),
   https://arxiv.org/abs/1005.5569. Original paper copyright (c) 2010 Andreas Lochmann, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_1005_5569.OptimalFamilies

/-!
# Counterexamples for Confirmed Source Discrepancies in Section 5B (Theorem 29)

This module formalizes genuine-carrier counterexamples on canonical types for the confirmed
mathematical errata in Section 5B of Andreas Lochmann's *"Shared Rough and Quasi-Isometries of
Groups"* (`arXiv:1005.5569v1`, `main.tex`, lines 1192–1206, 1258, and 1418–1466) under standard
Lean axioms:

- **Abelian counterexample (`ℤ × C₂`)**: literal second-case conditions of
  Theorem 29 hold for `φ = Prod.fst` and `S = {(1, 0), (1, 1)}`,
  refuting `"(In particular, G is not abelian.)"`.
- **Non-homomorphism counterexample (`ℤ ⋊ C₄`)**: literal second-case conditions hold on `ℤ ⋊ C₄`
  with `φ = SemidirectProduct.left` a `freeAbelianOptimalFamily`-semi-shared `(1, 1)`-quasi-isometry
  fixing `1` and `S = {(1, 0), (1, 1)}`, yet `φ` is not a group homomorphism.
- **Semidirect example (`ℤ ⋊ C₄`, `{(1, 1), (2, 1)}`)**: the paper's stated generating set
  generates `ℤ ⋊ C₄` yet violates the commutativity exclusion in literal case two.
-/

public section

namespace Papers.arxiv_1005_5569

open Group Metric
open scoped Pointwise

/-! ### Common Helpers -/

private lemma ofAdd_one_zpow_eq (x : Multiplicative ℤ) :
    (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x = x := by
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

private lemma inl_mem_closure_of_inl_one {N R : Type*} [Group N] [Group R]
    {α : R →* MulAut N} {S : Set (N ⋊[α] R)} {a : N}
    (ha : SemidirectProduct.inl a ∈ Subgroup.closure S) (k : ℤ) :
    SemidirectProduct.inl (a ^ k) ∈ Subgroup.closure S := by
  rw [map_zpow]; exact Subgroup.zpow_mem _ ha k

private lemma zmodTwo_cases (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd 1 := by
  have h : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 := by
    generalize Multiplicative.toAdd x = z; revert z; decide
  exact h.imp (fun h0 ↦ Multiplicative.toAdd.injective h0)
    (fun h1 ↦ Multiplicative.toAdd.injective h1)

private lemma zmod4_cases (k : ZMod 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide

private lemma inr_zmod4_mem_closure_of_inr_one {N : Type*} [Group N]
    {α : Multiplicative (ZMod 4) →* MulAut N} {S : Set (N ⋊[α] Multiplicative (ZMod 4))}
    (h1 : SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4)) ∈ Subgroup.closure S)
    (t : Multiplicative (ZMod 4)) :
    SemidirectProduct.inr t ∈ Subgroup.closure S := by
  have hk : SemidirectProduct.inr t =
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4)) :
        N ⋊[α] Multiplicative (ZMod 4)) ^ t.toAdd.val := by
    rw [← map_pow]
    congr 1
    apply Multiplicative.toAdd.injective
    simp [toAdd_pow]
  exact hk ▸ Subgroup.pow_mem _ h1 t.toAdd.val

private lemma wordLength_image_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {S : Set G} (hS : Subgroup.closure S = ⊤) (x : G) :
    wordLength (e '' S) (e x) = wordLength S x := by
  have hcl : Subgroup.closure (e '' S) = ⊤ := by
    change Subgroup.closure (e.toMonoidHom '' S) = ⊤
    rw [← MonoidHom.map_closure, hS, Subgroup.map_top_of_surjective _ e.surjective]
  refine le_antisymm
    (wordLength_map_le_of_image_subset hS e.toMonoidHom Set.Subset.rfl x) ?_
  have hsub : e.symm.toMonoidHom '' (e '' S) ⊆ S := by
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩; simpa using hs
  simpa using wordLength_map_le_of_image_subset hcl e.symm.toMonoidHom hsub (e x)

/-! ### Literal Case Two Definition and Word-Length Helpers -/

section LiteralCaseTwo

/-- Literal second-case hypotheses on `(φ : G → H, S : Set G)` from
Theorem 29. -/
def LiteralSemiSharedCaseTwo {G H : Type*} [Group G] [Group H] (φ : G → H) (S : Set G) : Prop :=
  Subgroup.closure S = ⊤ ∧
    (∀ x ∈ φ '' (S ∪ S⁻¹), x ^ 2 ≠ 1) ∧
    (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → x ^ 2 ≠ y ^ 2) ∧
    (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → (x * y) ^ 2 ≠ 1) ∧
    (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → y⁻¹ * x * y ≠ x) ∧
    (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → y⁻¹ * x * y ≠ x⁻¹) ∧
    (∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ s₁ ≠ s₂⁻¹)

lemma literalSemiSharedCaseTwo_def {G H : Type*} [Group G] [Group H] (φ : G → H) (S : Set G) :
    LiteralSemiSharedCaseTwo φ S =
      (Subgroup.closure S = ⊤ ∧
        (∀ x ∈ φ '' (S ∪ S⁻¹), x ^ 2 ≠ 1) ∧
        (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → x ^ 2 ≠ y ^ 2) ∧
        (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → (x * y) ^ 2 ≠ 1) ∧
        (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → y⁻¹ * x * y ≠ x) ∧
        (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → y⁻¹ * x * y ≠ x⁻¹) ∧
        (∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ s₁ ≠ s₂⁻¹)) := by
  rfl

lemma literalSemiSharedCaseTwo_iff {G H : Type*} [Group G] [Group H] {φ : G → H} {S : Set G} :
    LiteralSemiSharedCaseTwo φ S ↔
      Subgroup.closure S = ⊤ ∧
        (∀ x ∈ φ '' (S ∪ S⁻¹), x ^ 2 ≠ 1) ∧
        (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → x ^ 2 ≠ y ^ 2) ∧
        (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → (x * y) ^ 2 ≠ 1) ∧
        (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → y⁻¹ * x * y ≠ x) ∧
        (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → y⁻¹ * x * y ≠ x⁻¹) ∧
        (∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ s₁ ≠ s₂⁻¹) := by
  rfl

private lemma list_prod_filter_eq {M : Type*} [Monoid M] (p : M → Bool)
    (hp : ∀ x, p x = false → x = 1) : ∀ l : List M, (l.filter p).prod = l.prod
  | [] => rfl
  | a :: l => by
    rw [List.filter_cons]
    cases hpa : p a
    · simp [list_prod_filter_eq p hp l, hp a hpa]
    · simp [list_prod_filter_eq p hp l]

private lemma length_filter_lt_of_false_mem {M : Type*} (p : M → Bool) {l : List M}
    {a : M} (ha : a ∈ l) (hpa : p a = false) : (l.filter p).length + 1 ≤ l.length := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.filter_cons]
    rcases List.mem_cons.mp ha with rfl | hl
    · simp only [hpa, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := List.length_filter_le p l; omega
    · have := ih hl
      cases hpb : p b
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · simp only [↓reduceIte, List.length_cons]; omega

private def projSemidirectWord {R : Type*} [Group R] {α : R →* MulAut (Multiplicative ℤ)}
    (t₀ : R) : List (Multiplicative ℤ ⋊[α] R) → List (Multiplicative ℤ)
  | [] => []
  | q :: qs => α t₀ q.left :: projSemidirectWord (t₀ * q.right) qs

private lemma projSemidirectWord_prod {R : Type*} [Group R] {α : R →* MulAut (Multiplicative ℤ)}
    (t₀ : R) (w : List (Multiplicative ℤ ⋊[α] R)) :
    (projSemidirectWord t₀ w).prod = α t₀ w.prod.left := by
  induction w generalizing t₀ with
  | nil => simp [projSemidirectWord]
  | cons q qs ih =>
    rw [projSemidirectWord, List.prod_cons, ih (t₀ * q.right), List.prod_cons,
      SemidirectProduct.mul_left, map_mul, map_mul, MulAut.mul_apply]

private lemma projSemidirectWord_length {R : Type*} [Group R] {α : R →* MulAut (Multiplicative ℤ)}
    (t₀ : R) (w : List (Multiplicative ℤ ⋊[α] R)) :
    (projSemidirectWord t₀ w).length = w.length := by
  induction w generalizing t₀ with
  | nil => rfl
  | cons q qs ih => simp [projSemidirectWord, ih]

private lemma projSemidirectWord_mem {R : Type*} [Group R] {α : R →* MulAut (Multiplicative ℤ)}
    {t₀ : R} {w : List (Multiplicative ℤ ⋊[α] R)} {x : Multiplicative ℤ}
    (hx : x ∈ projSemidirectWord t₀ w) :
    ∃ (t : R) (q : Multiplicative ℤ ⋊[α] R), q ∈ w ∧ x = α t q.left := by
  induction w generalizing t₀ with
  | nil => simp [projSemidirectWord] at hx
  | cons q qs ih =>
    rw [projSemidirectWord, List.mem_cons] at hx
    rcases hx with rfl | hqs
    · exact ⟨t₀, q, List.mem_cons_self, rfl⟩
    · obtain ⟨t, r, hr, hrx⟩ := ih hqs; exact ⟨t, r, List.mem_cons_of_mem q hr, hrx⟩

private lemma projSemidirectWord_one_mem_of {R : Type*} [Group R]
    {α : R →* MulAut (Multiplicative ℤ)} {t₀ : R} {w : List (Multiplicative ℤ ⋊[α] R)}
    {q : Multiplicative ℤ ⋊[α] R} (hq : q ∈ w) (hleft : q.left = 1) :
    (1 : Multiplicative ℤ) ∈ projSemidirectWord t₀ w := by
  induction w generalizing t₀ with
  | nil => simp at hq
  | cons r rs ih =>
    rw [projSemidirectWord, List.mem_cons]
    rcases List.mem_cons.mp hq with rfl | hrs
    · left; simp [hleft]
    · exact Or.inr (ih hrs)

private lemma semidirectInt_wordLength_exact {R : Type*} [Group R] [DecidableEq R]
    {α : R →* MulAut (Multiplicative ℤ)} (hα : ∀ r x, α r x = x ∨ α r x = x⁻¹)
    {T : Set R} (hT : ∀ r : R, r ≠ 1 → r ∈ T ∨ r⁻¹ ∈ T)
    {S_H : Set (Multiplicative ℤ)} (hSH : Subgroup.closure S_H = ⊤)
    (p : Multiplicative ℤ ⋊[α] R) :
    let S_G : Set (Multiplicative ℤ ⋊[α] R) :=
      (SemidirectProduct.inl '' S_H) ∪ (SemidirectProduct.inr '' T)
    Subgroup.closure S_G = ⊤ ∧
      wordLength S_G p = wordLength S_H p.left + if p.right = 1 then 0 else 1 := by
  classical
  intro S_G
  have hSG : Subgroup.closure S_G = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, r⟩ -
    have hx : SemidirectProduct.inl x ∈ Subgroup.closure S_G := by
      have hx_cl : x ∈ Subgroup.closure S_H := hSH ▸ Subgroup.mem_top x
      induction hx_cl using Subgroup.closure_induction with
      | mem s hs => exact Subgroup.subset_closure (Or.inl ⟨s, hs, rfl⟩)
      | one => rw [map_one]; exact Subgroup.one_mem _
      | mul _ _ _ _ iha ihb => rw [map_mul]; exact Subgroup.mul_mem _ iha ihb
      | inv _ _ iha => rw [map_inv]; exact Subgroup.inv_mem _ iha
    have hr : SemidirectProduct.inr r ∈ Subgroup.closure S_G := by
      by_cases hr1 : r = 1
      · subst hr1; rw [map_one]; exact Subgroup.one_mem _
      · rcases hT r hr1 with hrT | hriT
        · exact Subgroup.subset_closure (Or.inr ⟨r, hrT, rfl⟩)
        · rw [← inv_inv r, map_inv]
          exact Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inr ⟨r⁻¹, hriT, rfl⟩))
    exact (SemidirectProduct.mk_eq_inl_mul_inr r x).symm ▸ Subgroup.mul_mem _ hx hr
  refine ⟨hSG, le_antisymm ?_ ?_⟩
  · have hleft : wordLength S_G (SemidirectProduct.inl p.left) ≤ wordLength S_H p.left :=
      wordLength_map_le_of_image_subset hSH SemidirectProduct.inl Set.subset_union_left p.left
    have hright :
        wordLength S_G (SemidirectProduct.inr p.right) ≤ if p.right = 1 then 0 else 1 := by
      by_cases hp1 : p.right = 1
      · simp [hp1]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp1]
        rcases hT p.right hp1 with hpT | hpiT
        · exact wordLength_le_one_of_mem (Or.inr ⟨p.right, hpT, rfl⟩)
        · rw [← wordLength_inv, ← map_inv]
          exact wordLength_le_one_of_mem (Or.inr ⟨p.right⁻¹, hpiT, rfl⟩)
    have hmul :=
      wordLength_mul_le hSG (SemidirectProduct.inl p.left) (SemidirectProduct.inr p.right)
    rw [SemidirectProduct.inl_left_mul_inr_right] at hmul
    exact hmul.trans (Nat.add_le_add hleft hright)
  · have hmem : p ∈ Submonoid.closure (symmUnit S_G) := by
      rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure, hSG]; trivial
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hmem
    have hq_left : ∀ q ∈ symmUnit S_G, q.left ∈ symmUnit S_H := fun q hq ↦ by
      rcases mem_symmUnit_iff.mp hq with hqG | hqGinv | rfl
      · rcases hqG with ⟨s, hs, rfl⟩ | ⟨_, _, rfl⟩
        · exact subset_symmUnit S_H hs
        · exact one_mem_symmUnit S_H
      · rcases hqGinv with ⟨s, hs, hseq⟩ | ⟨t, _, hseq⟩
        · have hq' := congrArg Inv.inv hseq
          rw [inv_inv, ← map_inv] at hq'
          rw [← hq', SemidirectProduct.left_inl]
          exact inv_mem_symmUnit_of_mem (subset_symmUnit S_H hs)
        · have hq' := congrArg Inv.inv hseq
          rw [inv_inv, ← map_inv] at hq'
          rw [← hq', SemidirectProduct.left_inr]
          exact one_mem_symmUnit S_H
      · exact one_mem_symmUnit S_H
    let neOne : Multiplicative ℤ → Bool := fun x ↦ decide (x ≠ 1)
    let w₀ : List (Multiplicative ℤ) := projSemidirectWord 1 w
    let w₁ : List (Multiplicative ℤ) := w₀.filter neOne
    have hw₁_over : Monoid.IsWordOver (symmUnit S_H) w₁ p.left := by
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · obtain ⟨t, q, hqw, rfl⟩ := projSemidirectWord_mem (List.mem_of_mem_filter hx)
        have hql := hq_left q (hw.1 q hqw)
        rcases hα t q.left with h | h <;> rw [h]
        · exact hql
        · exact inv_mem_symmUnit_of_mem hql
      · rw [list_prod_filter_eq neOne (fun x hx ↦ by simpa [neOne] using hx),
          projSemidirectWord_prod, map_one, MulAut.one_apply, hw.2]
    have hx_le : wordLength S_H p.left ≤ w₁.length := Monoid.setWordLength_le_length hw₁_over
    by_cases hp1 : p.right = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp1 h, add_zero, wordLength_def S_G p, ← hlen]
      exact hx_le.trans ((List.length_filter_le _ _).trans_eq (projSemidirectWord_length 1 w))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp1]
      have hex_right : ∃ q ∈ w, q.right ≠ 1 := by
        by_contra! hall
        have hprod_r : ∀ l : List (Multiplicative ℤ ⋊[α] R),
            (∀ q ∈ l, q.right = 1) → l.prod.right = 1 := by
          intro l hl
          induction l with
          | nil => rfl
          | cons q l ih =>
            simp only [List.prod_cons, SemidirectProduct.mul_right, hl q List.mem_cons_self,
              one_mul]
            exact ih fun r hr ↦ hl r (List.mem_cons_of_mem q hr)
        exact hp1 ((congrArg SemidirectProduct.right hw.2).symm.trans (hprod_r w hall))
      obtain ⟨q₀, hq₀_mem, hq₀_r⟩ := hex_right
      have hq₀_l : q₀.left = 1 := by
        rcases mem_symmUnit_iff.mp (hw.1 q₀ hq₀_mem) with hqG | hqGinv | rfl
        · rcases hqG with ⟨s, _, rfl⟩ | ⟨_, _, rfl⟩
          · exact absurd (SemidirectProduct.right_inl s) hq₀_r
          · exact SemidirectProduct.left_inr _
        · rcases hqGinv with ⟨s, _, hseq⟩ | ⟨t, _, hseq⟩
          · have hq' := congrArg Inv.inv hseq
            rw [inv_inv, ← map_inv] at hq'
            exact absurd (hq'.symm ▸ SemidirectProduct.right_inl s⁻¹) hq₀_r
          · have hq' := congrArg Inv.inv hseq
            rw [inv_inv, ← map_inv] at hq'
            rw [← hq', SemidirectProduct.left_inr]
        · exact absurd rfl hq₀_r
      have hlt := length_filter_lt_of_false_mem neOne
        (projSemidirectWord_one_mem_of (t₀ := 1) hq₀_mem hq₀_l) (by simp [neOne])
      rw [wordLength_def S_G p, ← hlen, ← projSemidirectWord_length 1 w]
      dsimp only [w₁, w₀] at hx_le
      omega

private lemma semidirectInt_isSemiShared {R : Type*} [Group R]
    {α : R →* MulAut (Multiplicative ℤ)} (hα : ∀ r x, α r x = x ∨ α r x = x⁻¹)
    {T : Set R} (hT_fin : T.Finite) (hT : ∀ r : R, r ≠ 1 → r ∈ T ∨ r⁻¹ ∈ T) :
    IsSemiSharedQuasiIsometryPair freeAbelianOptimalFamily 1 1
      (SemidirectProduct.left : Multiplicative ℤ ⋊[α] R → Multiplicative ℤ)
      SemidirectProduct.inl := by
  classical
  have hsep := hasOptimalSeparation_iff.mp hasOptimalSeparation_freeAbelian
  refine isSemiSharedQuasiIsometryPair_iff.mpr ⟨hsep.1, zero_le_one, zero_le_one, ?_⟩
  intro S_H hSH_mem
  obtain ⟨hSH, hSH_fin⟩ := hsep.2.1 S_H hSH_mem
  let S_G : Set (Multiplicative ℤ ⋊[α] R) :=
    (SemidirectProduct.inl '' S_H) ∪ (SemidirectProduct.inr '' T)
  have hSG : Subgroup.closure S_G = ⊤ := (semidirectInt_wordLength_exact hα hT hSH 1).1
  have hSG_fin : S_G.Finite := (hSH_fin.image _).union (hT_fin.image _)
  have : Fact (Subgroup.closure S_H = ⊤) := ⟨hSH⟩
  have : Fact (Subgroup.closure S_G = ⊤) := ⟨hSG⟩
  have hlen_inv : ∀ g₁ g₂ : Multiplicative ℤ ⋊[α] R,
      wordLength S_H (g₁⁻¹ * g₂).left = wordLength S_H (g₁.left⁻¹ * g₂.left) := fun g₁ g₂ ↦ by
    have heq : (g₁⁻¹ * g₂).left = α g₁.right⁻¹ (g₁.left⁻¹ * g₂.left) := by
      rw [SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
        map_mul]
    rw [heq]
    rcases hα g₁.right⁻¹ (g₁.left⁻¹ * g₂.left) with h | h <;> rw [h]
    exact wordLength_inv S_H _
  have hdist : ∀ g₁ g₂ : Multiplicative ℤ ⋊[α] R,
      wordDist S_G g₁ g₂ =
        wordDist S_H g₁.left g₂.left + if (g₁⁻¹ * g₂).right = 1 then 0 else 1 := fun g₁ g₂ ↦ by
    rw [wordDist_def, wordDist_def, (semidirectInt_wordLength_exact hα hT hSH (g₁⁻¹ * g₂)).2,
      hlen_inv g₁ g₂]
    push_cast; split_ifs <;> simp
  refine ⟨hSH, hSH_fin, S_G, hSG, hSG_fin, isQuasiIsometricPair_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · refine isQuasiIsometricEmbedding_iff.mpr ⟨le_rfl, zero_le_one, fun x x' ↦ ?_⟩
    simp only [dist_withWordDist]; rw [hdist x.toGroup x'.toGroup]
    split_ifs <;> constructor <;> linarith
  · refine isQuasiIsometricEmbedding_iff.mpr ⟨le_rfl, zero_le_one, fun y y' ↦ ?_⟩
    simp only [dist_withWordDist]
    rw [hdist (SemidirectProduct.inl y.toGroup) (SemidirectProduct.inl y'.toGroup)]
    have hr : ((SemidirectProduct.inl y.toGroup : Multiplicative ℤ ⋊[α] R)⁻¹ *
        SemidirectProduct.inl y'.toGroup).right = 1 := by
      rw [← map_inv, ← map_mul, SemidirectProduct.right_inl]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]
    simp only [SemidirectProduct.left_inl, add_zero]
    exact ⟨by linarith, by linarith⟩
  · refine areNear_iff.mpr ⟨zero_le_one, fun y ↦ ?_⟩; simp
  · refine areNear_iff.mpr ⟨zero_le_one, fun x ↦ ?_⟩
    simp only [Function.comp_apply, id_eq, dist_withWordDist, wordDist_def]
    have hdiff : (SemidirectProduct.inl x.toGroup.left : Multiplicative ℤ ⋊[α] R)⁻¹ * x.toGroup =
        SemidirectProduct.inr x.toGroup.right := by
      nth_rw 2 [← SemidirectProduct.inl_left_mul_inr_right x.toGroup]
      rw [← mul_assoc, inv_mul_cancel, one_mul]
    rw [hdiff, (semidirectInt_wordLength_exact hα hT hSH _).2, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, wordLength_one, zero_add]
    split_ifs <;> norm_num

private lemma literalCaseTwo_conds_on_int_pm_one {G : Type*} [Group G] (φ : G → Multiplicative ℤ)
    {S : Set G} (himg : φ '' (S ∪ S⁻¹) = {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)}) :
    (∀ x ∈ φ '' (S ∪ S⁻¹), x ^ 2 ≠ 1) ∧
      (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → x ^ 2 ≠ y ^ 2) ∧
      (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → (x * y) ^ 2 ≠ 1) ∧
      (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → y⁻¹ * x * y ≠ x) ∧
      (∀ x ∈ φ '' (S ∪ S⁻¹), ∀ y ∈ φ '' (S ∪ S⁻¹), x ≠ y → x ≠ y⁻¹ → y⁻¹ * x * y ≠ x⁻¹) := by
  rw [himg]
  have hdisj : ∀ x ∈ ({Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (-1)} :
      Set (Multiplicative ℤ)), ∀ y ∈ ({Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (-1)} :
      Set (Multiplicative ℤ)), x ≠ y → x ≠ y⁻¹ → False := by
    rintro x (rfl | rfl) y (rfl | rfl) h1 h2
    · exact h1 rfl
    · exact h2 (by ext; simp)
    · exact h2 (by ext; simp)
    · exact h1 rfl
  refine ⟨?_, fun x hx y hy h1 h2 ↦ (hdisj x hx y hy h1 h2).elim,
    fun x hx y hy h1 h2 ↦ (hdisj x hx y hy h1 h2).elim,
    fun x hx y hy h1 h2 ↦ (hdisj x hx y hy h1 h2).elim,
    fun x hx y hy h1 h2 ↦ (hdisj x hx y hy h1 h2).elim⟩
  rintro x (rfl | rfl) h <;> (have h0 := congrArg Multiplicative.toAdd h; simp [toAdd_pow] at h0)

end LiteralCaseTwo

/-! ### Abelian Group `ℤ × C₂` Satisfying Literal Case Two -/

section AbelianCounterexample

/-- Abelian group `ℤ × C₂` witnessing the non-abelianity counterexample in
Theorem 29. -/
abbrev SemiSharedErr4AGroup : Type := Multiplicative ℤ × Multiplicative (ZMod 2)

/-- First-coordinate projection `ℤ × C₂ → ℤ`. -/
def semiSharedErr4APhi : SemiSharedErr4AGroup → Multiplicative ℤ := Prod.fst

/-- Section `ℤ → ℤ × C₂`, `z ↦ (z, 1)`. -/
def semiSharedErr4APhi' : Multiplicative ℤ → SemiSharedErr4AGroup := fun z ↦ (z, 1)

/-- Generating set `{(1, 0), (1, 1)}` of `ℤ × C₂`. -/
def semiSharedErr4AS : Set SemiSharedErr4AGroup :=
  {(Multiplicative.ofAdd 1, 1), (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)}

lemma semiSharedErr4APhi_def : semiSharedErr4APhi = Prod.fst := by rfl
lemma semiSharedErr4APhi'_def :
    semiSharedErr4APhi' = fun z ↦ (z, (1 : Multiplicative (ZMod 2))) := by rfl
lemma semiSharedErr4AS_def :
    semiSharedErr4AS =
      {(Multiplicative.ofAdd 1, 1), (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)} := by rfl

@[simp] lemma semiSharedErr4APhi_apply (p : SemiSharedErr4AGroup) :
    semiSharedErr4APhi p = p.1 := by rfl

@[simp] lemma semiSharedErr4APhi'_apply (z : Multiplicative ℤ) :
    semiSharedErr4APhi' z = (z, 1) := by rfl

/-- `semiSharedErr4APhi 1 = 1`. -/
theorem semiSharedErr4APhi_one : semiSharedErr4APhi 1 = 1 := by simp

/-- `SemiSharedErr4AGroup = ℤ × C₂` is abelian. -/
theorem semiSharedErr4AGroup_isMulCommutative : IsMulCommutative SemiSharedErr4AGroup :=
  inferInstance

/-- `semiSharedErr4AS` is finite. -/
theorem semiSharedErr4AS_finite : semiSharedErr4AS.Finite :=
  (Set.finite_singleton _).insert _

/-- `(semiSharedErr4APhi, semiSharedErr4APhi')` is a `freeAbelianOptimalFamily`-semi-shared
`(1, 1)`-quasi-isometry pair. -/
theorem semiSharedErr4APhi_isSemiShared :
    IsSemiSharedQuasiIsometryPair freeAbelianOptimalFamily 1 1
      semiSharedErr4APhi semiSharedErr4APhi' := by
  let e : Multiplicative ℤ ⋊[(1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative ℤ))]
      Multiplicative (ZMod 2) ≃* SemiSharedErr4AGroup := SemidirectProduct.mulEquivProd
  have hsemi := semidirectInt_isSemiShared (α := (1 : Multiplicative (ZMod 2) →* _))
    (fun _ _ ↦ Or.inl rfl) (T := {Multiplicative.ofAdd 1}) (Set.finite_singleton _)
    (fun r hr ↦ Or.inl ((zmodTwo_cases r).resolve_left hr))
  obtain ⟨hne, hL, hC, hS_all⟩ := isSemiSharedQuasiIsometryPair_iff.mp hsemi
  refine isSemiSharedQuasiIsometryPair_iff.mpr ⟨hne, hL, hC, fun S_H hSH_mem ↦ ?_⟩
  obtain ⟨hSH, hSH_fin, S₀, hS₀, hS₀_fin, hp₀⟩ := hS_all S_H hSH_mem
  let S_G : Set SemiSharedErr4AGroup := e '' S₀
  have hSG : Subgroup.closure S_G = ⊤ := by
    change Subgroup.closure (e.toMonoidHom '' S₀) = ⊤
    rw [← MonoidHom.map_closure, hS₀, Subgroup.map_top_of_surjective _ e.surjective]
  have : Fact (Subgroup.closure S_H = ⊤) := ⟨hSH⟩
  have : Fact (Subgroup.closure S₀ = ⊤) := ⟨hS₀⟩
  have : Fact (Subgroup.closure S_G = ⊤) := ⟨hSG⟩
  have hd_e : ∀ g₁ g₂ : SemiSharedErr4AGroup,
      wordDist S_G g₁ g₂ = wordDist S₀ (e.symm g₁) (e.symm g₂) := fun g₁ g₂ ↦ by
    rw [wordDist_def, wordDist_def]
    congr 1
    have hinv : e.symm '' S_G = S₀ := by
      ext u; simp only [Set.mem_image, S_G]
      exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, h⟩ ↦ by simpa using h ▸ hv,
        fun hu ↦ ⟨e u, ⟨u, hu, rfl⟩, by simp⟩⟩
    simpa [hinv, map_mul, map_inv] using (wordLength_image_mulEquiv e.symm hSG (g₁⁻¹ * g₂)).symm
  have he_inl : ∀ z : Multiplicative ℤ, SemidirectProduct.inl z = e.symm (z, 1) := fun _ ↦ rfl
  have he_fst : ∀ g : SemiSharedErr4AGroup, (e.symm g).left = semiSharedErr4APhi g := fun _ ↦ rfl
  obtain ⟨he₁, he₂, hn₁, hn₂⟩ := isQuasiIsometricPair_iff.mp hp₀
  obtain ⟨_, _, hd₁⟩ := isQuasiIsometricEmbedding_iff.mp he₁
  obtain ⟨_, _, hd₂⟩ := isQuasiIsometricEmbedding_iff.mp he₂
  refine ⟨hSH, hSH_fin, S_G, hSG, hS₀_fin.image e, isQuasiIsometricPair_iff.mpr
    ⟨isQuasiIsometricEmbedding_iff.mpr ⟨le_rfl, zero_le_one, fun x x' ↦ ?_⟩,
     isQuasiIsometricEmbedding_iff.mpr ⟨le_rfl, zero_le_one, fun y y' ↦ ?_⟩,
     areNear_iff.mpr ⟨zero_le_one, fun y ↦ ?_⟩,
     areNear_iff.mpr ⟨zero_le_one, fun x ↦ ?_⟩⟩⟩
  · simpa [dist_withWordDist, hd_e, he_fst] using
      hd₁ (.ofGroup (e.symm x.toGroup)) (.ofGroup (e.symm x'.toGroup))
  · simpa [dist_withWordDist, hd_e, semiSharedErr4APhi', ← he_inl] using hd₂ y y'
  · simp [semiSharedErr4APhi, semiSharedErr4APhi']
  · simpa [dist_withWordDist, hd_e, semiSharedErr4APhi', ← he_inl, he_fst] using
      (areNear_iff.mp hn₂).2 (.ofGroup (e.symm x.toGroup))

/-- Counterexample to Theorem 29 (abelianity remark):
`semiSharedErr4AS` satisfies `LiteralSemiSharedCaseTwo semiSharedErr4APhi semiSharedErr4AS` while
`SemiSharedErr4AGroup` is abelian. -/
theorem erratum4A_abelian_literalCaseTwo :
    LiteralSemiSharedCaseTwo semiSharedErr4APhi semiSharedErr4AS ∧
      IsMulCommutative SemiSharedErr4AGroup := by
  have hcl : Subgroup.closure semiSharedErr4AS = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, c⟩ -
    have hs1 : (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative (ZMod 2))) ∈
        Subgroup.closure semiSharedErr4AS :=
      Subgroup.subset_closure (by simp [semiSharedErr4AS_def])
    have hs2 : (Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (1 : ZMod 2)) ∈
        Subgroup.closure semiSharedErr4AS :=
      Subgroup.subset_closure (by simp [semiSharedErr4AS_def])
    have hc1 : ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ZMod 2)) ∈
        Subgroup.closure semiSharedErr4AS := by
      have heq : (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative (ZMod 2)))⁻¹ *
          (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) = (1, Multiplicative.ofAdd 1) := by
        ext <;> simp
      exact heq ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ hs1) hs2
    have hx : (x, (1 : Multiplicative (ZMod 2))) ∈ Subgroup.closure semiSharedErr4AS := by
      have hpow : (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative (ZMod 2))) ^
          Multiplicative.toAdd x = (x, 1) := by
        ext
        · exact ofAdd_one_zpow_eq x
        · simp
      exact hpow ▸ Subgroup.zpow_mem _ hs1 (Multiplicative.toAdd x)
    have hc : ((1 : Multiplicative ℤ), c) ∈ Subgroup.closure semiSharedErr4AS := by
      rcases zmodTwo_cases c with rfl | rfl
      · exact Subgroup.one_mem _
      · exact hc1
    exact (show (x, c) = (x, 1) * (1, c) by simp) ▸ Subgroup.mul_mem _ hx hc
  have himg : semiSharedErr4APhi '' (semiSharedErr4AS ∪ semiSharedErr4AS⁻¹) =
      {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)} := by
    ext u
    simp only [Set.mem_image, Set.mem_union, Set.mem_inv, semiSharedErr4AS_def,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, (rfl | rfl) | (hp | hp), rfl⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · have h1 := congrArg (fun q : SemiSharedErr4AGroup ↦ Multiplicative.toAdd q.1⁻¹) hp
        exact Or.inr (Multiplicative.toAdd.injective (by simpa [← ofAdd_neg] using h1.symm)).symm
      · have h1 := congrArg (fun q : SemiSharedErr4AGroup ↦ Multiplicative.toAdd q.1⁻¹) hp
        exact Or.inr (Multiplicative.toAdd.injective (by simpa [← ofAdd_neg] using h1.symm)).symm
    · rintro (rfl | rfl)
      · exact ⟨(Multiplicative.ofAdd 1, 1), Or.inl (Or.inl rfl), rfl⟩
      · exact ⟨(Multiplicative.ofAdd (-1), 1), Or.inr (Or.inl (by ext <;> simp [← ofAdd_neg])), rfl⟩
  have hconds := literalCaseTwo_conds_on_int_pm_one semiSharedErr4APhi himg
  refine ⟨literalSemiSharedCaseTwo_iff.mpr ⟨hcl, hconds.1, hconds.2.1, hconds.2.2.1,
    hconds.2.2.2.1, hconds.2.2.2.2, ?_⟩, semiSharedErr4AGroup_isMulCommutative⟩
  refine ⟨(Multiplicative.ofAdd 1, 1), by simp [semiSharedErr4AS_def],
    (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1), by simp [semiSharedErr4AS_def], ?_, ?_⟩
  · intro h; have := congrArg Prod.snd h; revert this; decide
  · intro h; have := congrArg (fun p : SemiSharedErr4AGroup ↦ Multiplicative.toAdd p.1) h
    simp [toAdd_inv] at this

end AbelianCounterexample

/-! ### Semidirect Group `ℤ ⋊ C₄` Counterexamples -/

section SemidirectCounterexamples

/-- Inversion action of `Multiplicative (ZMod 4)` on `Multiplicative ℤ`: even elements act
trivially, odd elements act by inversion. -/
def zMod4InvActionErr : Multiplicative (ZMod 4) →* MulAut (Multiplicative ℤ) where
  toFun t :=
    if ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) t.toAdd = 0 then 1
    else
      { toFun := Inv.inv
        invFun := Inv.inv
        left_inv := inv_inv
        right_inv := inv_inv
        map_mul' := fun a b ↦ by rw [mul_inv_rev, mul_comm] }
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, map_add]
    set ca := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a.toAdd
    set cb := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b.toAdd
    have hca : ca = 0 ∨ ca = 1 := by generalize ca = z; revert z; decide
    have hcb : cb = 0 ∨ cb = 1 := by generalize cb = z; revert z; decide
    rcases hca with h0 | h1 <;> rcases hcb with k0 | k1
    · simp [h0, k0]
    · simp [h0, k1]
    · simp [h1, k0]
    · simp only [h1, k1, show (1 : ZMod 2) + 1 = 0 by decide, ↓reduceIte, one_ne_zero]
      ext x; simp

lemma zMod4InvActionErr_def :
    zMod4InvActionErr =
      { toFun := fun t ↦
          if ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) t.toAdd = 0 then 1
          else
            { toFun := Inv.inv
              invFun := Inv.inv
              left_inv := inv_inv
              right_inv := inv_inv
              map_mul' := fun a b ↦ by rw [mul_inv_rev, mul_comm] }
        map_one' := by simp
        map_mul' := fun a b ↦ by
          rw [toAdd_mul, map_add]
          set ca := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a.toAdd
          set cb := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b.toAdd
          have hca : ca = 0 ∨ ca = 1 := by generalize ca = z; revert z; decide
          have hcb : cb = 0 ∨ cb = 1 := by generalize cb = z; revert z; decide
          rcases hca with h0 | h1 <;> rcases hcb with k0 | k1
          · simp [h0, k0]
          · simp [h0, k1]
          · simp [h1, k0]
          · simp only [h1, k1, show (1 : ZMod 2) + 1 = 0 by decide, ↓reduceIte, one_ne_zero]
            ext x; simp } := by
  rfl

private lemma zMod4InvActionErr_apply_cases (t : Multiplicative (ZMod 4)) (x : Multiplicative ℤ) :
    zMod4InvActionErr t x = x ∨ zMod4InvActionErr t x = x⁻¹ := by
  have h : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) t.toAdd = 0 ∨
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) t.toAdd = 1 := by
    generalize ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) t.toAdd = z; revert z; decide
  rw [zMod4InvActionErr_def]
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rcases h with h0 | h1
  · left; simp [h0]
  · right; simp [h1]

@[simp] lemma zMod4InvActionErr_ofAdd_one (x : Multiplicative ℤ) :
    zMod4InvActionErr (Multiplicative.ofAdd 1) x = x⁻¹ := by
  rw [zMod4InvActionErr_def]
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [toAdd_ofAdd,
    show ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (1 : ZMod 4) = 1 by decide]
  simp

/-- Semidirect product `ℤ ⋊ C₄` with `C₄` acting by parity-controlled inversion. -/
abbrev ZSemiC4Err : Type :=
  SemidirectProduct (Multiplicative ℤ) (Multiplicative (ZMod 4)) zMod4InvActionErr

/-- Left-coordinate projection `ZSemiC4Err → Multiplicative ℤ`. -/
def semiSharedErr4BPhi : ZSemiC4Err → Multiplicative ℤ := SemidirectProduct.left

/-- Canonical section `Multiplicative ℤ → ZSemiC4Err`, `g ↦ (g, 0)`. -/
def semiSharedErr4BPhi' : Multiplicative ℤ → ZSemiC4Err := SemidirectProduct.inl

/-- Generating set `{(1, 0), (1, 1)}` of `ℤ ⋊ C₄`. -/
def semiSharedErr4BS : Set ZSemiC4Err :=
  {SemidirectProduct.mk (Multiplicative.ofAdd 1) 1,
    SemidirectProduct.mk (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)}

/-- Paper example generating set `{(1, 1), (2, 1)}` of `ℤ ⋊ C₄`. -/
def semiSharedErr4CS : Set ZSemiC4Err :=
  {SemidirectProduct.mk (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1),
    SemidirectProduct.mk (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 1)}

lemma semiSharedErr4BPhi_def : semiSharedErr4BPhi = SemidirectProduct.left := by rfl
lemma semiSharedErr4BPhi'_def : semiSharedErr4BPhi' = SemidirectProduct.inl := by rfl
lemma semiSharedErr4BS_def :
    semiSharedErr4BS =
      {SemidirectProduct.mk (Multiplicative.ofAdd 1) 1,
        SemidirectProduct.mk (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)} := by rfl
lemma semiSharedErr4CS_def :
    semiSharedErr4CS =
      {SemidirectProduct.mk (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1),
        SemidirectProduct.mk (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 1)} := by rfl

@[simp] lemma semiSharedErr4BPhi_apply (p : ZSemiC4Err) :
    semiSharedErr4BPhi p = p.left := by rfl

@[simp] lemma semiSharedErr4BPhi'_apply (z : Multiplicative ℤ) :
    semiSharedErr4BPhi' z = SemidirectProduct.inl z := by rfl

/-- `semiSharedErr4BPhi 1 = 1`. -/
theorem semiSharedErr4BPhi_one : semiSharedErr4BPhi 1 = 1 := by simp

/-- `semiSharedErr4BS` is finite. -/
theorem semiSharedErr4BS_finite : semiSharedErr4BS.Finite :=
  (Set.finite_singleton _).insert _

/-- `(semiSharedErr4BPhi, semiSharedErr4BPhi')` is a `freeAbelianOptimalFamily`-semi-shared
`(1, 1)`-quasi-isometry pair on `ℤ ⋊ C₄`. -/
theorem semiSharedErr4BPhi_isSemiShared :
    IsSemiSharedQuasiIsometryPair freeAbelianOptimalFamily 1 1
      semiSharedErr4BPhi semiSharedErr4BPhi' :=
  semidirectInt_isSemiShared zMod4InvActionErr_apply_cases
    ((Set.finite_singleton _).insert _)
    (fun r hr ↦ by
      have hk : r = .ofAdd r.toAdd := rfl
      generalize hk_eq : r.toAdd = k at hk
      rw [hk] at hr ⊢
      rcases zmod4_cases k with rfl | rfl | rfl | rfl
      · exact absurd rfl hr
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl (by apply Multiplicative.toAdd.injective; decide)))

/-- Counterexample to Theorem 29 (homomorphism claim): on `ℤ ⋊ C₄`,
`semiSharedErr4BS` satisfies all literal second-case hypotheses with `φ = semiSharedErr4BPhi` a
`(1, 1)`-semi-shared quasi-isometry fixing `1`, yet `φ` is not a group homomorphism. -/
theorem erratum4B_not_monoidHom_literalCaseTwo :
    LiteralSemiSharedCaseTwo semiSharedErr4BPhi semiSharedErr4BS ∧
      ¬ ∃ f : ZSemiC4Err →* Multiplicative ℤ, (f : ZSemiC4Err → Multiplicative ℤ) =
        semiSharedErr4BPhi := by
  let s₁ : ZSemiC4Err := SemidirectProduct.mk (Multiplicative.ofAdd 1) 1
  let s₂ : ZSemiC4Err := SemidirectProduct.mk (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  have hs₁_inl : s₁ = SemidirectProduct.inl (Multiplicative.ofAdd 1) := rfl
  have hcl : Subgroup.closure semiSharedErr4BS = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, t⟩ -
    have hs1 : s₁ ∈ Subgroup.closure semiSharedErr4BS :=
      Subgroup.subset_closure (by simp [s₁, semiSharedErr4BS_def])
    have hs2 : s₂ ∈ Subgroup.closure semiSharedErr4BS :=
      Subgroup.subset_closure (by simp [s₂, semiSharedErr4BS_def])
    have ht1 : SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4)) ∈
        Subgroup.closure semiSharedErr4BS := by
      have heq : s₁⁻¹ * s₂ = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4)) := by
        ext <;> simp [s₁, s₂]
      exact heq ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ hs1) hs2
    have hx : SemidirectProduct.inl x ∈ Subgroup.closure semiSharedErr4BS :=
      ofAdd_one_zpow_eq x ▸ inl_mem_closure_of_inl_one (hs₁_inl ▸ hs1) (Multiplicative.toAdd x)
    exact (SemidirectProduct.mk_eq_inl_mul_inr t x).symm ▸
      Subgroup.mul_mem _ hx (inr_zmod4_mem_closure_of_inr_one ht1 t)
  have hs₂_inv : s₂⁻¹ =
      SemidirectProduct.mk (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 3) := by
    apply inv_eq_of_mul_eq_one_right
    ext
    · simp [s₂]
    · simp only [s₂, SemidirectProduct.mul_right, SemidirectProduct.one_right, ← ofAdd_add]
      decide
  have himg : semiSharedErr4BPhi '' (semiSharedErr4BS ∪ semiSharedErr4BS⁻¹) =
      {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)} := by
    ext u
    simp only [Set.mem_image, Set.mem_union, Set.mem_inv, semiSharedErr4BS_def,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, (rfl | rfl) | (hp | hp), rfl⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · have hp' : p = s₁⁻¹ := by rw [← inv_inv p, hp]
        rw [hp', semiSharedErr4BPhi_apply]; exact Or.inr (by simp [s₁, ← ofAdd_neg])
      · have hp' : p = s₂⁻¹ := by rw [← inv_inv p, hp]
        rw [hp', hs₂_inv]; exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact ⟨s₁, Or.inl (Or.inl rfl), rfl⟩
      · exact ⟨s₁⁻¹, Or.inr (Or.inl (by simp [s₁])), by simp [s₁, ← ofAdd_neg]⟩
  have hconds := literalCaseTwo_conds_on_int_pm_one semiSharedErr4BPhi himg
  refine ⟨literalSemiSharedCaseTwo_iff.mpr ⟨hcl, hconds.1, hconds.2.1, hconds.2.2.1,
    hconds.2.2.2.1, hconds.2.2.2.2, ⟨s₁, by simp [s₁, semiSharedErr4BS_def],
      s₂, by simp [s₂, semiSharedErr4BS_def], ?_, ?_⟩⟩, ?_⟩
  · intro h; have := congrArg (fun p : ZSemiC4Err ↦ Multiplicative.toAdd p.right) h
    revert this; decide
  · intro h; have := congrArg (fun p : ZSemiC4Err ↦ Multiplicative.toAdd p.right) h
    simp only [s₁, s₂, SemidirectProduct.inv_right, toAdd_inv, toAdd_one, toAdd_ofAdd] at this
    revert this; decide
  · rintro ⟨f, hf⟩
    have hmul_val : semiSharedErr4BPhi (s₂ * s₂) = 1 := by simp [s₂]
    have hmul_f : semiSharedErr4BPhi (s₂ * s₂) = semiSharedErr4BPhi s₂ * semiSharedErr4BPhi s₂ := by
      rw [← hf, map_mul]
    rw [hmul_val] at hmul_f
    have h0 := congrArg Multiplicative.toAdd hmul_f
    simp [s₂, toAdd_mul] at h0

/-- `semiSharedErr4CS` generates `ZSemiC4Err` and is finite. -/
theorem semiSharedErr4CS_mem_gen :
    Subgroup.closure semiSharedErr4CS = ⊤ ∧ semiSharedErr4CS.Finite := by
  refine ⟨?_, (Set.finite_singleton _).insert _⟩
  rw [eq_top_iff]; rintro ⟨x, t⟩ -
  let s₁ : ZSemiC4Err := SemidirectProduct.mk (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  let s₂ : ZSemiC4Err := SemidirectProduct.mk (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 1)
  have hs1 : s₁ ∈ Subgroup.closure semiSharedErr4CS :=
    Subgroup.subset_closure (by simp [s₁, semiSharedErr4CS_def])
  have hs2 : s₂ ∈ Subgroup.closure semiSharedErr4CS :=
    Subgroup.subset_closure (by simp [s₂, semiSharedErr4CS_def])
  have hx1 : SemidirectProduct.inl (Multiplicative.ofAdd (1 : ℤ)) ∈
      Subgroup.closure semiSharedErr4CS := by
    have hs₂_inv : s₂⁻¹ =
        SemidirectProduct.mk (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 3) := by
      apply inv_eq_of_mul_eq_one_right
      ext
      · simp [s₂]
      · simp only [s₂, SemidirectProduct.mul_right, SemidirectProduct.one_right, ← ofAdd_add]
        decide
    have heq : (s₁ * s₂⁻¹)⁻¹ = SemidirectProduct.inl (Multiplicative.ofAdd (1 : ℤ)) := by
      have hmul : s₁ * s₂⁻¹ = SemidirectProduct.inl (Multiplicative.ofAdd (-1 : ℤ)) := by
        rw [hs₂_inv]
        ext
        · simp only [s₁, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
            zMod4InvActionErr_ofAdd_one]
          decide
        · simp only [s₁, SemidirectProduct.mul_right, SemidirectProduct.right_inl, ← ofAdd_add]
          decide
      rw [hmul, ← map_inv, ← ofAdd_neg, neg_neg]
    exact heq ▸ Subgroup.inv_mem _ (Subgroup.mul_mem _ hs1 (Subgroup.inv_mem _ hs2))
  have ht1 : SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4)) ∈
      Subgroup.closure semiSharedErr4CS := by
    have heq : (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ℤ)) : ZSemiC4Err)⁻¹ * s₁ =
        SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
      ext <;> simp [s₁]
    exact heq ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ hx1) hs1
  have hx : SemidirectProduct.inl x ∈ Subgroup.closure semiSharedErr4CS :=
    ofAdd_one_zpow_eq x ▸ inl_mem_closure_of_inl_one hx1 (Multiplicative.toAdd x)
  exact (SemidirectProduct.mk_eq_inl_mul_inr t x).symm ▸
    Subgroup.mul_mem _ hx (inr_zmod4_mem_closure_of_inr_one ht1 t)

/-- Counterexample to Example 31 (`ℤ ⋊ C₄`):
`semiSharedErr4CS = {(1, 1), (2, 1)}` violates the commutativity exclusion in literal case two. -/
theorem not_literalSemiSharedCaseTwo_semiSharedErr4CS :
    ¬ LiteralSemiSharedCaseTwo semiSharedErr4BPhi semiSharedErr4CS := by
  intro h
  have h2d := (literalSemiSharedCaseTwo_iff.mp h).2.2.2.2.1
  have hx : Multiplicative.ofAdd (1 : ℤ) ∈
      semiSharedErr4BPhi '' (semiSharedErr4CS ∪ semiSharedErr4CS⁻¹) :=
    ⟨SemidirectProduct.mk (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1),
      Or.inl (by simp [semiSharedErr4CS_def]), rfl⟩
  have hy : Multiplicative.ofAdd (2 : ℤ) ∈
      semiSharedErr4BPhi '' (semiSharedErr4CS ∪ semiSharedErr4CS⁻¹) :=
    ⟨SemidirectProduct.mk (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 1),
      Or.inl (by simp [semiSharedErr4CS_def]), rfl⟩
  have hne : Multiplicative.ofAdd (1 : ℤ) ≠ Multiplicative.ofAdd 2 := by
    intro heq; have h0 := congrArg Multiplicative.toAdd heq; simp at h0
  have hnei : Multiplicative.ofAdd (1 : ℤ) ≠ (Multiplicative.ofAdd (2 : ℤ))⁻¹ := by
    intro heq; have h0 := congrArg Multiplicative.toAdd heq; simp [toAdd_inv] at h0
  exact h2d (Multiplicative.ofAdd 1) hx (Multiplicative.ofAdd 2) hy hne hnei (by simp)

end SemidirectCounterexamples

end Papers.arxiv_1005_5569

end
