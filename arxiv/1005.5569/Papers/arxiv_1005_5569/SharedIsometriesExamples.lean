module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Lochmann,
   "Shared Rough and Quasi-Isometries of Groups", arXiv:1005.5569 (arXiv:1005.5569v1),
   https://arxiv.org/abs/1005.5569. Original paper copyright (c) 2010 Andreas Lochmann, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_1005_5569.SharedIsometries

/-!
# Shared Isometries: Examples 15–18 and Example 20

This module formalizes the concrete examples from Section 4 of Andreas Lochmann's *"Shared Rough
and Quasi-Isometries of Groups"* (`arXiv:1005.5569v1`, `main.tex`) under standard Lean axioms,
applying Theorem 14 and Lemma 19 from
`Papers.«arxiv-1005.5569».SharedIsometries`.

## Main declarations

- `Papers.«arxiv-1005.5569».Exa15Group`, `Papers.«arxiv-1005.5569».exa15GenSet`,
  `Papers.«arxiv-1005.5569».isBartholdiGenSet_exa15GenSet`,
  `Papers.«arxiv-1005.5569».exa15SharedIsomMulEquiv`: Example 15 on `(ℤ ∗ ℤ) × ℤ`.
- `Papers.«arxiv-1005.5569».sharedIsomSubgroup_zmodTwo_mulEquiv`,
  `Papers.«arxiv-1005.5569».sharedIsomSubgroup_funZModTwo_mulEquiv`: Example 16 on `(C₂)^n`.

## Source correspondence

- Example 15 (`main.tex`, lines 781–790): `Exa15Group`, `exa15GenSet`, `exa15SharedIsomMulEquiv`.
- Example 16 (`main.tex`, lines 792–802): `sharedIsomSubgroup_zmodTwo_mulEquiv`,
  `sharedIsomSubgroup_funZModTwo_mulEquiv`.
- Example 17 (`main.tex`, lines 804–824):
  `invAction_sharedIsomMulEquiv`, `inv_notMem_sharedIsomSubgroup_invAction`.
- Example 18 (`main.tex`, lines 826–850):
  `ZSemiZ`, `zSemiZGenSet`, `zSemiZ_sharedIsomMulEquiv`.
- Example 20 (`main.tex`, lines 899–922): `ex20_G1_sharedIsomMulEquiv`,
  `ex20_G2_sharedIsomMulEquiv`, `ex20_G3_sharedIsomMulEquiv`,
  `not_nonempty_int_mulEquiv_invAction`, `not_exists_fine_transfer_int_invAction`.

## Formalization notes

For Example 18 (`main.tex`, lines 826–844), the general statement
is false as stated (for instance when `α h₀` acts as inversion, yielding `(g * h₀)^2 = h₀^2` and
violating Bartholdi condition (2)); here we formalize the valid `ℤ ⋊ ℤ` specialization using the
even element `h₀ = y^2`. See `Papers/arxiv-1005.5569/README.md` (`Formalization Notes`).
-/

public section

namespace Papers.arxiv_1005_5569

open Group Metric
open scoped Pointwise

/-! ### Example 15: `(ℤ ∗ ℤ) × ℤ` -/

section Example15

/-- The group `G = ⟨a, b, c | [a, c], [b, c]⟩ ≅ (ℤ ∗ ℤ) × ℤ` of Example 15. -/
abbrev Exa15Group : Type :=
  Monoid.Coprod (Multiplicative ℤ) (Multiplicative ℤ) × Multiplicative ℤ

/-- Generator `a` in `Exa15Group`. -/
def exa15A : Exa15Group := (Monoid.Coprod.inl (Multiplicative.ofAdd 1), 1)

/-- Generator `b` in `Exa15Group`. -/
def exa15B : Exa15Group := (Monoid.Coprod.inr (Multiplicative.ofAdd 1), 1)

/-- Central generator `c` in `Exa15Group`. -/
def exa15C : Exa15Group := (1, Multiplicative.ofAdd 1)

/-- The finite symmetric generating set `S₀ = {a^{±1}, (bc)^{±1}, (ab)^{±1}}` of Example 15. -/
def exa15GenSet : Set Exa15Group :=
  {exa15A, exa15A⁻¹, exa15B * exa15C, (exa15B * exa15C)⁻¹, exa15A * exa15B, (exa15A * exa15B)⁻¹}

lemma exa15GenSet_def :
    exa15GenSet =
      {exa15A, exa15A⁻¹, exa15B * exa15C, (exa15B * exa15C)⁻¹,
        exa15A * exa15B, (exa15A * exa15B)⁻¹} := by rfl

@[simp, grind =] lemma mem_exa15GenSet_iff {x : Exa15Group} :
    x ∈ exa15GenSet ↔
      x = exa15A ∨ x = exa15A⁻¹ ∨ x = exa15B * exa15C ∨ x = (exa15B * exa15C)⁻¹ ∨
        x = exa15A * exa15B ∨ x = (exa15A * exa15B)⁻¹ := by
  simp [exa15GenSet_def]

private def exa15Coords (x : Exa15Group) : ℤ × ℤ × ℤ :=
  let p := Monoid.Coprod.toProd x.1
  (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2, Multiplicative.toAdd x.2)

private lemma exa15Coords_one : exa15Coords 1 = (0, 0, 0) := by
  simp [exa15Coords]

private lemma exa15Coords_mul (x y : Exa15Group) :
    exa15Coords (x * y) =
      ((exa15Coords x).1 + (exa15Coords y).1,
       (exa15Coords x).2.1 + (exa15Coords y).2.1,
       (exa15Coords x).2.2 + (exa15Coords y).2.2) := by
  simp [exa15Coords, map_mul, toAdd_mul]

private lemma exa15Coords_inv (x : Exa15Group) :
    exa15Coords x⁻¹ = (-(exa15Coords x).1, -(exa15Coords x).2.1, -(exa15Coords x).2.2) := by
  simp [exa15Coords, map_inv, toAdd_inv]

private lemma exa15Coords_A : exa15Coords exa15A = (1, 0, 0) := by
  simp [exa15Coords, exa15A]

private lemma exa15Coords_B : exa15Coords exa15B = (0, 1, 0) := by
  simp [exa15Coords, exa15B]

private lemma exa15Coords_C : exa15Coords exa15C = (0, 0, 1) := by
  simp [exa15Coords, exa15C]

private lemma exa15Coords_mem_genSet {s : Exa15Group} (hs : s ∈ exa15GenSet) :
    exa15Coords s ∈ ({(1, 0, 0), (-1, 0, 0), (0, 1, 1), (0, -1, -1),
      (1, 1, 0), (-1, -1, 0)} : Finset (ℤ × ℤ × ℤ)) := by
  rcases mem_exa15GenSet_iff.mp hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [exa15Coords_mul, exa15Coords_inv, exa15Coords_A, exa15Coords_B, exa15Coords_C]

private def exa15Rep : Exa15Group →* Equiv.Perm (Fin 3) :=
  (Monoid.Coprod.lift
    { toFun := fun n : Multiplicative ℤ ↦ (Equiv.swap (0 : Fin 3) 1) ^ Multiplicative.toAdd n
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [toAdd_mul, zpow_add] }
    { toFun := fun n : Multiplicative ℤ ↦ (Equiv.swap (1 : Fin 3) 2) ^ Multiplicative.toAdd n
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [toAdd_mul, zpow_add] }).comp (MonoidHom.fst _ _)

private lemma exa15Rep_A : exa15Rep exa15A = Equiv.swap 0 1 := by
  simp [exa15Rep, exa15A]

private lemma exa15Rep_B : exa15Rep exa15B = Equiv.swap 1 2 := by
  simp [exa15Rep, exa15B]

private lemma exa15Rep_C : exa15Rep exa15C = 1 := by
  simp [exa15Rep, exa15C]

private lemma exa15Coords_injOn : Set.InjOn exa15Coords exa15GenSet := by
  intro s₁ hs₁ s₂ hs₂ heq
  rcases mem_exa15GenSet_iff.mp hs₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases mem_exa15GenSet_iff.mp hs₂ with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | rfl
    | (exfalso
       simp only [exa15Coords_mul, exa15Coords_inv, exa15Coords_A,
         exa15Coords_B, exa15Coords_C] at heq
       revert heq; decide)

private lemma exa15_genSet_symm : exa15GenSet⁻¹ = exa15GenSet := by
  ext u; simp only [Set.mem_inv, mem_exa15GenSet_iff]
  constructor
  · rintro (h | h | h | h | h | h) <;>
      (have hi := congrArg Inv.inv h; simp only [inv_inv] at hi; simp [hi])
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

private lemma exa15_no_triangle_coords :
    ∀ v₁ ∈ ({(1, 0, 0), (-1, 0, 0), (0, 1, 1), (0, -1, -1),
        (1, 1, 0), (-1, -1, 0)} : Finset (ℤ × ℤ × ℤ)),
      ∀ v₂ ∈ ({(1, 0, 0), (-1, 0, 0), (0, 1, 1), (0, -1, -1),
        (1, 1, 0), (-1, -1, 0)} : Finset (ℤ × ℤ × ℤ)),
      ∀ v₃ ∈ ({(1, 0, 0), (-1, 0, 0), (0, 1, 1), (0, -1, -1),
        (1, 1, 0), (-1, -1, 0)} : Finset (ℤ × ℤ × ℤ)),
      (v₁.1 + v₂.1, v₁.2.1 + v₂.2.1, v₁.2.2 + v₂.2.2) ≠ v₃ := by decide

private lemma exa15_no_sq_coords :
    ∀ v₁ ∈ ({(1, 0, 0), (-1, 0, 0), (0, 1, 1), (0, -1, -1),
        (1, 1, 0), (-1, -1, 0)} : Finset (ℤ × ℤ × ℤ)),
      ∀ v₂ ∈ ({(1, 0, 0), (-1, 0, 0), (0, 1, 1), (0, -1, -1),
        (1, 1, 0), (-1, -1, 0)} : Finset (ℤ × ℤ × ℤ)),
      (v₁.1 + v₁.1 + (v₂.1 + v₂.1), v₁.2.1 + v₁.2.1 + (v₂.2.1 + v₂.2.1),
        v₁.2.2 + v₁.2.2 + (v₂.2.2 + v₂.2.2)) = (0, 0, 0) →
      v₁ = (-v₂.1, -v₂.2.1, -v₂.2.2) := by decide

private lemma exa15_no_neg_coords :
    ∀ v₁ ∈ ({(1, 0, 0), (-1, 0, 0), (0, 1, 1), (0, -1, -1),
        (1, 1, 0), (-1, -1, 0)} : Finset (ℤ × ℤ × ℤ)),
      v₁ ≠ (-v₁.1, -v₁.2.1, -v₁.2.2) := by decide

/-- Verification of the Bartholdi generating-set conditions (Theorem 14(B)) for `exa15GenSet`. -/
theorem isBartholdiGenSet_exa15GenSet : IsBartholdiGenSet exa15GenSet := by
  refine isBartholdiGenSet_iff.mpr
    ⟨mem_symmGenFamilies_iff.mpr ⟨?_, ?_, exa15_genSet_symm⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    rintro ⟨w, z⟩ -
    have ha : exa15A ∈ Subgroup.closure exa15GenSet :=
      Subgroup.subset_closure (mem_exa15GenSet_iff.mpr (Or.inl rfl))
    have hab : exa15A * exa15B ∈ Subgroup.closure exa15GenSet :=
      Subgroup.subset_closure
        (mem_exa15GenSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have hbc : exa15B * exa15C ∈ Subgroup.closure exa15GenSet :=
      Subgroup.subset_closure (mem_exa15GenSet_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))
    have hb : exa15B ∈ Subgroup.closure exa15GenSet := by
      have := Subgroup.mul_mem _ (Subgroup.inv_mem _ ha) hab
      simpa [mul_assoc] using this
    have hc : exa15C ∈ Subgroup.closure exa15GenSet := by
      have := Subgroup.mul_mem _ (Subgroup.inv_mem _ hb) hbc
      simpa [mul_assoc] using this
    have hw : (w, (1 : Multiplicative ℤ)) ∈ Subgroup.closure exa15GenSet := by
      induction w using Monoid.Coprod.induction_on with
      | inl x =>
        have hpow : exa15A ^ Multiplicative.toAdd x = (Monoid.Coprod.inl x, 1) := by
          ext
          · have hx : (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x = x := by
              rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
            simp [exa15A, ← map_zpow, hx]
          · simp [exa15A]
        exact hpow ▸ Subgroup.zpow_mem _ ha (Multiplicative.toAdd x)
      | inr y =>
        have hpow : exa15B ^ Multiplicative.toAdd y = (Monoid.Coprod.inr y, 1) := by
          ext
          · have hy : (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd y = y := by
              rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
            simp [exa15B, ← map_zpow, hy]
          · simp [exa15B]
        exact hpow ▸ Subgroup.zpow_mem _ hb (Multiplicative.toAdd y)
      | mul u v ihu ihv =>
        have hmul : (u * v, (1 : Multiplicative ℤ)) = (u, 1) * (v, 1) := by simp
        exact hmul ▸ Subgroup.mul_mem _ ihu ihv
    have hz : ((1 : Monoid.Coprod (Multiplicative ℤ) (Multiplicative ℤ)), z) ∈
        Subgroup.closure exa15GenSet := by
      have hpow : exa15C ^ Multiplicative.toAdd z = (1, z) := by
        ext
        · simp [exa15C]
        · simp [exa15C]
      exact hpow ▸ Subgroup.zpow_mem _ hc (Multiplicative.toAdd z)
    have hsplit : (w, z) = (w, 1) * (1, z) := by simp
    exact hsplit ▸ Subgroup.mul_mem _ hw hz
  · rw [exa15GenSet_def]; simp
  · intro s₁ hs₁ s₂ hs₂ s₃ hs₃ hmul
    have hadd := congrArg exa15Coords hmul
    rw [exa15Coords_mul] at hadd
    exact exa15_no_triangle_coords _ (exa15Coords_mem_genSet hs₁)
      _ (exa15Coords_mem_genSet hs₂) _ (exa15Coords_mem_genSet hs₃) hadd
  · intro s₁ hs₁ s₂ hs₂ _ hinv hsq
    have hzero := congrArg exa15Coords hsq
    rw [pow_two, pow_two, exa15Coords_mul, exa15Coords_mul, exa15Coords_mul, exa15Coords_one]
      at hzero
    have heq := exa15_no_sq_coords _ (exa15Coords_mem_genSet hs₁)
      _ (exa15Coords_mem_genSet hs₂) hzero
    have hs₂i : s₂⁻¹ ∈ exa15GenSet := by rw [← exa15_genSet_symm]; simpa using hs₂
    exact hinv (exa15Coords_injOn hs₁ hs₂i (heq.trans (exa15Coords_inv s₂).symm))
  · intro s₁ hs₁ s₂ hs₂ _ _ hconj
    have heq := congrArg exa15Coords hconj
    simp only [exa15Coords_mul, exa15Coords_inv] at heq
    have hneg : exa15Coords s₁ =
        (-(exa15Coords s₁).1, -(exa15Coords s₁).2.1, -(exa15Coords s₁).2.2) := by
      simp only [Prod.mk.injEq] at heq
      ext <;> dsimp only <;> omega
    exact exa15_no_neg_coords _ (exa15Coords_mem_genSet hs₁) hneg
  · intro s₁ hs₁ s₂ hs₂ hne hinv hcomm
    have hrep := congrArg exa15Rep hcomm
    simp only [map_mul, map_inv] at hrep
    rcases mem_exa15GenSet_iff.mp hs₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases mem_exa15GenSet_iff.mp hs₂ with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hne
    all_goals try (exfalso; apply hinv; simp only [inv_inv])
    all_goals
      simp only [map_mul, map_inv, exa15Rep_A, exa15Rep_B, exa15Rep_C] at hrep
      have hrep3 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ (σ 0, σ 1, σ 2)) hrep
      simp only [Equiv.Perm.coe_mul, Equiv.Perm.coe_inv, Function.comp_apply,
        Equiv.Perm.one_apply] at hrep3
      exact absurd hrep3 (by decide)
  · refine ⟨exa15A, mem_exa15GenSet_iff.mpr (Or.inl rfl),
      exa15B * exa15C, mem_exa15GenSet_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), ?_, ?_⟩
    · intro h; have := congrArg exa15Coords h
      simp [exa15Coords_mul, exa15Coords_A, exa15Coords_B, exa15Coords_C] at this
    · intro h; have := congrArg exa15Coords h
      simp [exa15Coords_mul, exa15Coords_inv, exa15Coords_A, exa15Coords_B, exa15Coords_C] at this

/-- **Example 15**: `SharedIsomSubgroup Exa15Group (symmGenFamilies Exa15Group)` is isomorphic
to `Exa15Group = (ℤ ∗ ℤ) × ℤ`. -/
def exa15SharedIsomMulEquiv :
    Exa15Group ≃* SharedIsomSubgroup Exa15Group (symmGenFamilies Exa15Group) :=
  sharedSymmIsomMulEquivOfBartholdi isBartholdiGenSet_exa15GenSet

end Example15

/-! ### Example 16: Groups of Exponent 2 -/

section Example16

/-- **Example 16 (single `C₂`)**: `SharedIsomSubgroup (Multiplicative (ZMod 2)) (symmGenFamilies _)`
is canonically isomorphic to `Multiplicative (ZMod 2)`. -/
def sharedIsomSubgroup_zmodTwo_mulEquiv :
    Multiplicative (ZMod 2) ≃*
      SharedIsomSubgroup (Multiplicative (ZMod 2)) (symmGenFamilies (Multiplicative (ZMod 2))) :=
  sharedSymmIsomMulEquivOfOrderTwoGen
    (S₀ := {Multiplicative.ofAdd (1 : ZMod 2)})
    (isMinimalGenSet_iff.mpr ⟨mem_symmGenFamilies_iff.mpr ⟨by
      rw [eq_top_iff]
      rintro x -
      have hx : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 := by
        generalize Multiplicative.toAdd x = z; revert z; decide
      rcases hx with h0 | h1
      · rw [Multiplicative.toAdd.injective h0]; exact Subgroup.one_mem _
      · rw [Multiplicative.toAdd.injective h1]
        exact Subgroup.subset_closure (Set.mem_singleton _),
      Set.finite_singleton _,
      by
        ext u; simp only [Set.mem_inv, Set.mem_singleton_iff]
        have hneg : -(1 : ZMod 2) = 1 := by decide
        constructor
        · intro hu; have := congrArg Inv.inv hu; simpa [← ofAdd_neg, hneg] using this
        · intro hu; rw [hu, ← ofAdd_neg, hneg]⟩,
      fun s hs hcl ↦ by
        rw [Set.mem_singleton_iff.mp hs, Set.sdiff_self, Subgroup.closure_empty] at hcl
        have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
        exact hne (Subgroup.mem_bot.mp (hcl ▸ Subgroup.mem_top _))⟩)
    (fun s hs ↦ by
      rw [Set.mem_singleton_iff.mp hs]
      decide)

/-- **Example 16 (product `(C₂)^n`)**:
`SharedIsomSubgroup (Fin n → Multiplicative (ZMod 2)) (symmGenFamilies _)` is canonically
isomorphic to `Fin n → Multiplicative (ZMod 2)`. -/
def sharedIsomSubgroup_funZModTwo_mulEquiv (n : ℕ) :
    (Fin n → Multiplicative (ZMod 2)) ≃*
      SharedIsomSubgroup (Fin n → Multiplicative (ZMod 2))
        (symmGenFamilies (Fin n → Multiplicative (ZMod 2))) :=
  let g : Fin n → (Fin n → Multiplicative (ZMod 2)) :=
    fun i ↦ Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2))
  sharedSymmIsomMulEquivOfOrderTwoGen
    (S₀ := Set.range g)
    (isMinimalGenSet_iff.mpr ⟨mem_symmGenFamilies_iff.mpr ⟨by
      rw [eq_top_iff]
      rintro f -
      have hprod : f = ∏ i : Fin n, if f i = 1 then 1 else g i := by
        ext j
        rw [Finset.prod_apply, Finset.prod_eq_single j]
        · have hf : Multiplicative.toAdd (f j) = 0 ∨ Multiplicative.toAdd (f j) = 1 := by
            generalize Multiplicative.toAdd (f j) = z; revert z; decide
          rcases hf with h0 | h1
          · have hfj : f j = 1 := Multiplicative.toAdd.injective h0
            simp [hfj]
          · have hfj : f j = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h1
            have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
            simp [hfj, hne, g]
        · intro i _ hij
          split_ifs <;> simp [g, hij.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hprod]
      refine Subgroup.prod_mem _ fun i _ ↦ ?_
      split_ifs
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure ⟨i, rfl⟩,
      Set.finite_range g,
      by
        have hord : ∀ i : Fin n, (g i)⁻¹ = g i := fun i ↦ by
          ext j
          by_cases hj : j = i
          · subst hj; simp only [Pi.inv_apply, Pi.mulSingle_eq_same, g]
            have : -(1 : ZMod 2) = 1 := by decide
            rw [← ofAdd_neg, this]
          · simp [g, hj]
        ext u; simp only [Set.mem_inv, Set.mem_range]
        constructor
        · rintro ⟨i, hi⟩; refine ⟨i, ?_⟩
          have := congrArg Inv.inv hi
          simpa [hord i] using this
        · rintro ⟨i, rfl⟩; exact ⟨i, (hord i).symm⟩⟩,
      fun s ⟨i, hi⟩ hcl ↦ by
        subst hi
        let K : Subgroup (Fin n → Multiplicative (ZMod 2)) :=
          { carrier := {f | f i = 1}
            mul_mem' := fun ha hb ↦ by simp_all
            one_mem' := by simp
            inv_mem' := fun ha ↦ by simp_all }
        have hle : Subgroup.closure (Set.range g \ {g i}) ≤ K := by
          rw [Subgroup.closure_le]
          rintro u ⟨⟨j, rfl⟩, hne⟩
          have hij : i ≠ j := fun h ↦ hne (congrArg g h.symm)
          simp [K, g, hij]
        have hin : g i ∈ K := hle (hcl ▸ Subgroup.mem_top (g i))
        have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
        exact hne (by simp [K, g] at hin)⟩)
    (fun s ⟨i, hi⟩ ↦ by
      subst hi; ext j
      have hsq : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by decide
      by_cases hj : j = i
      · subst hj; simp [g, hsq]
      · simp [g, hj])

end Example16

/-! ### Example 17: Inverting Semidirect Products `G₀ ⋊ C₂` -/

section Example17

private lemma invAction_zmod_two_cases (a : Multiplicative (ZMod 2)) :
    a = 1 ∨ a = Multiplicative.ofAdd 1 := by
  have h : Multiplicative.toAdd a = 0 ∨ Multiplicative.toAdd a = 1 := by
    generalize Multiplicative.toAdd a = z; revert z; decide
  exact h.imp (fun h0 ↦ Multiplicative.toAdd.injective h0)
    (fun h1 ↦ Multiplicative.toAdd.injective h1)

private lemma invAction_ofAdd_one_sq_one {G₀ : Type*} [CommGroup G₀] (g : G₀) :
    (⟨g, Multiplicative.ofAdd (1 : ZMod 2)⟩ : InvAction G₀) ^ 2 = 1 := by
  ext
  · simp [pow_two, SemidirectProduct.mul_left]
  · apply Multiplicative.toAdd.injective
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [pow_two, SemidirectProduct.mul_right, toAdd_mul, h11]

private lemma exists_minimal_finset_gen_of_fg {G₀ : Type*} [Group G₀] [hFG : Group.FG G₀] :
    ∃ S₀ : Finset G₀, Subgroup.closure (S₀ : Set G₀) = ⊤ ∧
      ∀ s ∈ S₀, Subgroup.closure ((S₀ : Set G₀) \ {s}) ≠ ⊤ := by
  classical
  have hex : ∃ n : ℕ, ∃ S : Finset G₀, S.card = n ∧ Subgroup.closure (S : Set G₀) = ⊤ := by
    obtain ⟨S, hcl, hfin⟩ := Group.fg_iff.mp hFG
    exact ⟨hfin.toFinset.card, hfin.toFinset, rfl, by simpa using hcl⟩
  obtain ⟨S₀, hcard, hcl⟩ := Nat.find_spec hex
  refine ⟨S₀, hcl, fun s hs htop ↦ ?_⟩
  have hlt : (S₀.erase s).card < Nat.find hex := by
    rw [← hcard]; exact Finset.card_erase_lt_of_mem hs
  have hspec := Nat.find_min hex hlt
  refine hspec ⟨S₀.erase s, rfl, ?_⟩
  simpa [Finset.coe_erase] using htop

/-- **Example 17 (`EXA_inverting_group_1`, part 1)**: Every `InvAction G₀` with `[CommGroup G₀]`
and `[Group.FG G₀]` admits a minimal symmetric generating set whose elements all have order 2. -/
theorem invAction_exists_minimal_orderTwo_genSet (G₀ : Type*) [CommGroup G₀] [Group.FG G₀] :
    ∃ S : Set (InvAction G₀), IsMinimalGenSet S ∧ ∀ s ∈ S, s ^ 2 = 1 := by
  classical
  obtain ⟨S₀, hS₀_cl, hS₀_min⟩ := exists_minimal_finset_gen_of_fg (G₀ := G₀)
  have h1_notMem : (1 : G₀) ∉ S₀ := fun h1 ↦ by
    refine hS₀_min 1 h1 ?_
    rw [eq_top_iff, ← hS₀_cl, Subgroup.closure_le]
    intro u hu
    by_cases hu1 : u = 1
    · subst hu1; exact Subgroup.one_mem _
    · exact Subgroup.subset_closure ⟨hu, hu1⟩
  let A : Set (InvAction G₀) := (fun g ↦ ⟨g, Multiplicative.ofAdd 1⟩) '' (S₀ : Set G₀)
  let e0 : InvAction G₀ := ⟨1, Multiplicative.ofAdd 1⟩
  let S : Set (InvAction G₀) := if Subgroup.closure A = ⊤ then A else insert e0 A
  have he0_notMem_A : e0 ∉ A := by
    rintro ⟨g, hg, hge⟩
    have hg1 : g = 1 := congrArg SemidirectProduct.left hge
    exact h1_notMem (hg1 ▸ hg)
  have hord : ∀ s ∈ S, s ^ 2 = 1 := fun s hs ↦ by
    dsimp only [S] at hs
    split_ifs at hs with hA
    · rcases hs with ⟨g, _, rfl⟩
      exact invAction_ofAdd_one_sq_one g
    · rcases hs with rfl | ⟨g, _, rfl⟩
      · exact invAction_ofAdd_one_sq_one 1
      · exact invAction_ofAdd_one_sq_one g
  have hS_symm : S⁻¹ = S := by
    ext u; simp only [Set.mem_inv]
    refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · have hu2 : u⁻¹ * u⁻¹ = 1 := pow_two u⁻¹ ▸ hord u⁻¹ hu
      have heq := inv_eq_of_mul_eq_one_right hu2
      rw [inv_inv] at heq
      exact heq ▸ hu
    · have hu2 : u * u = 1 := pow_two u ▸ hord u hu
      have heq : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu2
      rwa [heq]
  have hS_fin : S.Finite := by
    dsimp only [S]
    split_ifs
    · exact S₀.finite_toSet.image _
    · exact (S₀.finite_toSet.image _).insert _
  have hS_cl : Subgroup.closure S = ⊤ := by
    dsimp only [S]
    split_ifs with hA
    · exact hA
    · rw [eq_top_iff]
      rintro ⟨x, a⟩ -
      have he0_cl : e0 ∈ Subgroup.closure (insert e0 A) :=
        Subgroup.subset_closure (Set.mem_insert _ _)
      have hinl_S₀ : ∀ g ∈ S₀, SemidirectProduct.inl g ∈ Subgroup.closure (insert e0 A) :=
        fun g hg ↦ by
        have hg_cl : (⟨g, Multiplicative.ofAdd 1⟩ : InvAction G₀) ∈
            Subgroup.closure (insert e0 A) :=
          Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨g, hg, rfl⟩)
        have hmul : (⟨g, Multiplicative.ofAdd 1⟩ : InvAction G₀) * e0 =
            SemidirectProduct.inl g := by
          ext
          · simp [e0, SemidirectProduct.mul_left]
          · apply Multiplicative.toAdd.injective
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            simp [e0, SemidirectProduct.mul_right, toAdd_mul, h11]
        exact hmul ▸ Subgroup.mul_mem _ hg_cl he0_cl
      have hinl_all : ∀ y : G₀, SemidirectProduct.inl y ∈ Subgroup.closure (insert e0 A) :=
        fun y ↦ by
        have hy : y ∈ Subgroup.closure (S₀ : Set G₀) := hS₀_cl ▸ Subgroup.mem_top y
        induction hy using Subgroup.closure_induction with
        | mem u hu => exact hinl_S₀ u hu
        | one => rw [map_one]; exact Subgroup.one_mem _
        | mul u v _ _ ihu ihv => rw [map_mul]; exact Subgroup.mul_mem _ ihu ihv
        | inv u _ ihu => rw [map_inv]; exact Subgroup.inv_mem _ ihu
      rcases invAction_zmod_two_cases a with rfl | rfl
      · exact hinl_all x
      · have hmul : SemidirectProduct.inl x * e0 =
            (⟨x, Multiplicative.ofAdd 1⟩ : InvAction G₀) := by
          ext <;> simp [e0, SemidirectProduct.mul_left, SemidirectProduct.mul_right]
        exact hmul ▸ Subgroup.mul_mem _ (hinl_all x) he0_cl
  refine ⟨S, isMinimalGenSet_iff.mpr ⟨mem_symmGenFamilies_iff.mpr ⟨hS_cl, hS_fin, hS_symm⟩, ?_⟩,
    hord⟩
  intro s hs htop
  dsimp only [S] at hs htop
  have hdrop : ∀ g₀ ∈ S₀, Subgroup.closure (S \ {⟨g₀, Multiplicative.ofAdd 1⟩}) ≠ ⊤ :=
    fun g₀ hg₀ hcl ↦ by
    let H : Subgroup G₀ := Subgroup.closure ((S₀ : Set G₀) \ {g₀})
    have hH_ne : H ≠ ⊤ := hS₀_min g₀ hg₀
    let K : Subgroup (InvAction G₀) :=
      { carrier := {p | p.left ∈ H}
        one_mem' := by simp [H]
        mul_mem' := fun {p q} hp hq ↦ by
          change p.left * invMulAut G₀ p.right q.left ∈ H
          refine Subgroup.mul_mem _ hp ?_
          rcases invAction_zmod_two_cases p.right with h1 | h1
          · simpa [h1] using hq
          · rw [h1, invMulAut_apply_ofAdd_one]; exact Subgroup.inv_mem _ hq
        inv_mem' := fun {p} hp ↦ by
          have hmul : (p⁻¹ * p).left = 1 := by simp
          rw [SemidirectProduct.mul_left] at hmul
          have hact : invMulAut G₀ (p⁻¹).right p.left ∈ H := by
            rcases invAction_zmod_two_cases (p⁻¹).right with h1 | h1
            · simpa [h1] using hp
            · rw [h1, invMulAut_apply_ofAdd_one]; exact Subgroup.inv_mem _ hp
          have heq : (p⁻¹).left = (invMulAut G₀ (p⁻¹).right p.left)⁻¹ :=
            eq_inv_of_mul_eq_one_left hmul
          change (p⁻¹).left ∈ H
          exact heq ▸ Subgroup.inv_mem _ hact }
    have hle : Subgroup.closure (S \ {⟨g₀, Multiplicative.ofAdd 1⟩}) ≤ K := by
      rw [Subgroup.closure_le]
      intro u ⟨huS, hune⟩
      dsimp only [S] at huS
      split_ifs at huS with hA
      · rcases huS with ⟨g, hg, rfl⟩
        have hgne : g ≠ g₀ := fun h ↦ hune (by subst h; rfl)
        exact Subgroup.subset_closure ⟨hg, hgne⟩
      · rcases huS with rfl | ⟨g, hg, rfl⟩
        · exact K.one_mem'
        · have hgne : g ≠ g₀ := fun h ↦ hune (by subst h; rfl)
          exact Subgroup.subset_closure ⟨hg, hgne⟩
    have hg₀_mem : g₀ ∈ H := by
      have hin : (⟨g₀, (1 : Multiplicative (ZMod 2))⟩ : InvAction G₀) ∈ K :=
        hle (hcl ▸ Subgroup.mem_top _)
      exact hin
    apply hH_ne
    rw [eq_top_iff, ← hS₀_cl, Subgroup.closure_le]
    intro g hg
    by_cases hgg : g = g₀
    · exact hgg ▸ hg₀_mem
    · exact Subgroup.subset_closure ⟨hg, hgg⟩
  split_ifs at hs htop with hA
  · rcases hs with ⟨g₀, hg₀, rfl⟩
    exact hdrop g₀ hg₀ (by simpa [S, hA] using htop)
  · rcases hs with rfl | ⟨g₀, hg₀, rfl⟩
    · have hsub : insert e0 A \ {e0} = A := by
        ext u; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2,
          fun h ↦ ⟨Or.inr h, fun h' ↦ he0_notMem_A (h' ▸ h)⟩⟩
      rw [hsub] at htop
      exact hA htop
    · exact hdrop g₀ hg₀ (by simpa [S, hA] using htop)

/-- **Example 17 (`EXA_inverting_group_1`, part 2)**: For any finitely generated abelian group `G₀`,
`SharedIsomSubgroup (InvAction G₀) (symmGenFamilies (InvAction G₀))` is isomorphic to
`InvAction G₀`. -/
noncomputable def invAction_sharedIsomMulEquiv (G₀ : Type*) [CommGroup G₀] [Group.FG G₀] :
    InvAction G₀ ≃* SharedIsomSubgroup (InvAction G₀) (symmGenFamilies (InvAction G₀)) :=
  let h := (invAction_exists_minimal_orderTwo_genSet G₀).choose_spec
  sharedSymmIsomMulEquivOfOrderTwoGen h.1 h.2

/-- **Example 17 (`EXA_inverting_group_1`, part 3)**: Whenever `G₀` has an element `s` with
`s ^ 2 ≠ 1`, group inversion on `InvAction G₀` does not belong to
`SharedIsomSubgroup (InvAction G₀) (symmGenFamilies (InvAction G₀))`. -/
theorem inv_notMem_sharedIsomSubgroup_invAction {G₀ : Type*} [CommGroup G₀] [Group.FG G₀]
    {s : G₀} (hs2 : s ^ 2 ≠ 1) :
    Equiv.inv (InvAction G₀) ∉
      SharedIsomSubgroup (InvAction G₀) (symmGenFamilies (InvAction G₀)) := by
  intro hmem
  obtain ⟨S_base, hS_base⟩ := symmGenFamilies_nonempty G₀
  obtain ⟨hSb_cl, hSb_fin, hSb_symm⟩ := mem_symmGenFamilies_iff.mp hS_base
  let S₀ : Set G₀ := insert s (insert s⁻¹ S_base)
  have hS₀_cl : Subgroup.closure S₀ = ⊤ :=
    top_unique (hSb_cl ▸ Subgroup.closure_mono (fun u hu ↦ Or.inr (Or.inr hu)))
  have hS₀_fin : S₀.Finite := (hSb_fin.insert _).insert _
  have hS₀_symm : S₀⁻¹ = S₀ := by
    ext u; simp only [S₀, Set.mem_inv, Set.mem_insert_iff]
    constructor
    · rintro (h | h | h)
      · exact Or.inr (Or.inl (by have := congrArg Inv.inv h; simpa using this))
      · exact Or.inl (by rw [← inv_inv u, h, inv_inv])
      · rw [← Set.mem_inv, hSb_symm] at h; exact Or.inr (Or.inr h)
    · rintro (rfl | rfl | h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (inv_inv s)
      · rw [← hSb_symm] at h; exact Or.inr (Or.inr h)
  let gen_inv : InvAction G₀ := ⟨s, Multiplicative.ofAdd 1⟩
  let S' : Set (InvAction G₀) := (SemidirectProduct.inl '' S₀) ∪ {gen_inv}
  have hS'_cl : Subgroup.closure S' = ⊤ := by
    rw [eq_top_iff]
    have hinl_S₀ : ∀ u ∈ S₀, SemidirectProduct.inl u ∈ Subgroup.closure S' :=
      fun u hu ↦ Subgroup.subset_closure (Or.inl ⟨u, hu, rfl⟩)
    have hinl_all : ∀ u : G₀, SemidirectProduct.inl u ∈ Subgroup.closure S' := fun u ↦ by
      have hu : u ∈ Subgroup.closure S₀ := hS₀_cl ▸ Subgroup.mem_top u
      induction hu using Subgroup.closure_induction with
      | mem z hz => exact hinl_S₀ z hz
      | one => rw [map_one]; exact Subgroup.one_mem _
      | mul a b _ _ iha ihb => rw [map_mul]; exact Subgroup.mul_mem _ iha ihb
      | inv a _ iha => rw [map_inv]; exact Subgroup.inv_mem _ iha
    have he0 : (⟨1, Multiplicative.ofAdd (1 : ZMod 2)⟩ : InvAction G₀) ∈ Subgroup.closure S' := by
      have hgen : gen_inv ∈ Subgroup.closure S' := Subgroup.subset_closure (Or.inr rfl)
      have hmul : (SemidirectProduct.inl s)⁻¹ * gen_inv =
          (⟨1, Multiplicative.ofAdd (1 : ZMod 2)⟩ : InvAction G₀) := by
        ext
        · simp [gen_inv]
        · simp [gen_inv]
      exact hmul ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ (hinl_all s)) hgen
    rintro ⟨x, a⟩ -
    rcases invAction_zmod_two_cases a with rfl | rfl
    · exact hinl_all x
    · have hmul : SemidirectProduct.inl x * ⟨1, Multiplicative.ofAdd (1 : ZMod 2)⟩ =
          (⟨x, Multiplicative.ofAdd (1 : ZMod 2)⟩ : InvAction G₀) := by
        ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right]
      exact hmul ▸ Subgroup.mul_mem _ (hinl_all x) he0
  have hS'_symm : S'⁻¹ = S' := by
    have hgen_inv : gen_inv⁻¹ = gen_inv :=
      inv_eq_of_mul_eq_one_right (pow_two gen_inv ▸ invAction_ofAdd_one_sq_one s)
    ext u; simp only [S', Set.mem_inv, Set.mem_union, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro (⟨g, hg, hge⟩ | hge)
      · refine Or.inl ⟨g⁻¹, by rw [← hS₀_symm]; exact Set.mem_inv.mp (by simpa using hg), ?_⟩
        rw [← inv_inv u, ← hge, map_inv]
      · exact Or.inr (by have := congrArg Inv.inv hge; simpa [hgen_inv] using this)
    · rintro (⟨g, hg, rfl⟩ | rfl)
      · refine Or.inl ⟨g⁻¹, by rw [← hS₀_symm]; exact Set.mem_inv.mp (by simpa using hg), ?_⟩
        rw [map_inv]
      · exact Or.inr hgen_inv
  have hS' : S' ∈ symmGenFamilies (InvAction G₀) :=
    mem_symmGenFamilies_iff.mpr ⟨hS'_cl, (hS₀_fin.image _).union (Set.finite_singleton _), hS'_symm⟩
  let x : InvAction G₀ := ⟨1, Multiplicative.ofAdd 1⟩
  let y : InvAction G₀ := ⟨s⁻¹, 1⟩
  have hxy_ne : x ≠ y := by
    intro h
    have hr := congrArg SemidirectProduct.right h
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    exact h10 (Multiplicative.ofAdd.injective hr)
  have hxy_mul : x⁻¹ * y = gen_inv := by
    have hx_inv : x⁻¹ = x :=
      inv_eq_of_mul_eq_one_right (pow_two x ▸ invAction_ofAdd_one_sq_one 1)
    rw [hx_inv]
    ext
    · simp [x, y, gen_inv, SemidirectProduct.mul_left]
    · simp [x, y, gen_inv, SemidirectProduct.mul_right]
  have hd1 : wordDist S' x y = 1 :=
    (wordDist_eq_one_iff_of_symm hS'_cl hS'_symm).mpr ⟨hxy_ne, hxy_mul ▸ Or.inr rfl⟩
  have hde1 : wordDist S' x⁻¹ y⁻¹ = 1 :=
    ((mem_sharedIsomSubgroup_iff.mp hmem) S' hS' x y).trans hd1
  obtain ⟨_, hmem'⟩ := (wordDist_eq_one_iff_of_symm hS'_cl hS'_symm).mp hde1
  have hprod : (x⁻¹)⁻¹ * y⁻¹ = ⟨s⁻¹, Multiplicative.ofAdd 1⟩ := by
    have hx_inv : x⁻¹ = x :=
      inv_eq_of_mul_eq_one_right (pow_two x ▸ invAction_ofAdd_one_sq_one 1)
    have hy_inv : y⁻¹ = ⟨s, 1⟩ := by
      ext
      · simp [y]
      · simp [y]
    rw [inv_inv, hy_inv]
    ext
    · simp [x, SemidirectProduct.mul_left]
    · simp [x, SemidirectProduct.mul_right]
  rw [hprod] at hmem'
  rcases hmem' with ⟨g, _, hge⟩ | hge
  · have hr := congrArg SemidirectProduct.right hge
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    exact h01 (Multiplicative.ofAdd.injective hr)
  · have hl : s⁻¹ = s := congrArg SemidirectProduct.left hge
    exact hs2 (by rw [pow_two]; nth_rw 2 [← hl]; rw [mul_inv_cancel])

/-- **Example 17 (`EXA_inverting_group_1`, part 3b)**: Whenever `G₀` has an element `s` with
`s ^ 2 ≠ 1`, inversion `(fun x ↦ x⁻¹)` does not belong to
`SharedIsomSet (InvAction G₀) (symmGenFamilies (InvAction G₀))`. -/
theorem inv_notMem_sharedIsomSet_invAction {G₀ : Type*} [CommGroup G₀] [Group.FG G₀]
    {s : G₀} (hs2 : s ^ 2 ≠ 1) :
    (fun x : InvAction G₀ ↦ x⁻¹) ∉
      SharedIsomSet (InvAction G₀) (symmGenFamilies (InvAction G₀)) := by
  intro hmem
  obtain ⟨S_min, hmin, _⟩ := invAction_exists_minimal_orderTwo_genSet G₀
  obtain ⟨e, he, hcoe⟩ := (mem_sharedIsomSet_iff_exists_sharedIsomSubgroup
    ⟨S_min, (isMinimalGenSet_iff.mp hmin).1⟩
    (fun S hS ↦ (mem_symmGenFamilies_iff.mp hS).1)).mp hmem
  have heq : e = Equiv.inv (InvAction G₀) := Equiv.ext (congrFun hcoe)
  exact inv_notMem_sharedIsomSubgroup_invAction hs2 (heq ▸ he)

end Example17

/-! ### Example 18: `ℤ ⋊ ℤ` Specialization via Even Parity -/

section Example18

/-- Homomorphism `Multiplicative ℤ →* MulAut (Multiplicative ℤ)` acting trivially on even
integers and by inversion on odd integers. -/
def evenOddInvAut : Multiplicative ℤ →* MulAut (Multiplicative ℤ) :=
  (invMulAut (Multiplicative ℤ)).comp
    { toFun := fun n ↦ Multiplicative.ofAdd ((Multiplicative.toAdd n : ℤ) : ZMod 2)
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [toAdd_mul] }

/-- The semidirect product `ℤ ⋊ ℤ = ⟨x, y | x^y = x⁻¹⟩` of Example 18. -/
abbrev ZSemiZ : Type := SemidirectProduct (Multiplicative ℤ) (Multiplicative ℤ) evenOddInvAut

/-- Right-factor generator `y` in `ZSemiZ`. -/
def zSemiZY : ZSemiZ := SemidirectProduct.inr (Multiplicative.ofAdd 1)

/-- Shifted generator `x * y^2` in `ZSemiZ`. -/
def zSemiZU : ZSemiZ := SemidirectProduct.inl (Multiplicative.ofAdd 1) * zSemiZY ^ 2

/-- The Bartholdi generating set `{y^{±1}, (x y^2)^{±1}}` of `ZSemiZ`. -/
def zSemiZGenSet : Set ZSemiZ := {zSemiZY, zSemiZY⁻¹, zSemiZU, zSemiZU⁻¹}

lemma zSemiZGenSet_def : zSemiZGenSet = {zSemiZY, zSemiZY⁻¹, zSemiZU, zSemiZU⁻¹} := by rfl

@[simp, grind =] lemma mem_zSemiZGenSet_iff {p : ZSemiZ} :
    p ∈ zSemiZGenSet ↔ p = zSemiZY ∨ p = zSemiZY⁻¹ ∨ p = zSemiZU ∨ p = zSemiZU⁻¹ := by
  simp [zSemiZGenSet_def]

private def zSemiZCoords (p : ZSemiZ) : ℤ × ℤ :=
  (Multiplicative.toAdd p.left, Multiplicative.toAdd p.right)

private def mulZSemiZCoords (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 + if a.2 % 2 = 0 then b.1 else -b.1, a.2 + b.2)

private def invZSemiZCoords (a : ℤ × ℤ) : ℤ × ℤ :=
  (if a.2 % 2 = 0 then -a.1 else a.1, -a.2)

private lemma zSemiZCoords_injective : Function.Injective zSemiZCoords := fun p q h ↦ by
  simp only [zSemiZCoords, Prod.mk.injEq] at h
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective h.1)
    (Multiplicative.toAdd.injective h.2)

private lemma zSemiZCoords_one : zSemiZCoords 1 = (0, 0) := by
  simp [zSemiZCoords]

private lemma evenOddInvAut_apply_ofAdd (n x : Multiplicative ℤ) :
    evenOddInvAut n x =
      if Multiplicative.toAdd n % 2 = 0 then x else x⁻¹ := by
  dsimp only [evenOddInvAut, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk]
  rcases Int.emod_two_eq_zero_or_one (Multiplicative.toAdd n) with h0 | h1
  · have hdvd : (2 : ℤ) ∣ Multiplicative.toAdd n := Int.dvd_of_emod_eq_zero h0
    have hz : ((Multiplicative.toAdd n : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast hdvd
    rw [ite_eq_left_iff.mpr (fun hne ↦ absurd h0 hne)]
    simp [hz]
  · have hne : Multiplicative.toAdd n % 2 ≠ 0 := by omega
    have hndvd : ¬ ((2 : ℤ) ∣ Multiplicative.toAdd n) := fun hd ↦
      hne (Int.emod_eq_zero_of_dvd hd)
    have hnz : ((Multiplicative.toAdd n : ℤ) : ZMod 2) ≠ 0 := by
      rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast hndvd
    have hz : ((Multiplicative.toAdd n : ℤ) : ZMod 2) = 1 := by
      have h2 : ((Multiplicative.toAdd n : ℤ) : ZMod 2) = 0 ∨
          ((Multiplicative.toAdd n : ℤ) : ZMod 2) = 1 := by
        generalize ((Multiplicative.toAdd n : ℤ) : ZMod 2) = z; revert z; decide
      exact h2.resolve_left hnz
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hz, invMulAut_apply_ofAdd_one]

private lemma zSemiZCoords_mul (p q : ZSemiZ) :
    zSemiZCoords (p * q) = mulZSemiZCoords (zSemiZCoords p) (zSemiZCoords q) := by
  rw [zSemiZCoords, mulZSemiZCoords, zSemiZCoords, zSemiZCoords, SemidirectProduct.mul_left,
    SemidirectProduct.mul_right, toAdd_mul, toAdd_mul, evenOddInvAut_apply_ofAdd]
  split_ifs <;> simp [toAdd_inv]

private lemma zSemiZCoords_inv (p : ZSemiZ) :
    zSemiZCoords p⁻¹ = invZSemiZCoords (zSemiZCoords p) := by
  have h1 : zSemiZCoords (p⁻¹ * p) = (0, 0) := by rw [inv_mul_cancel]; exact zSemiZCoords_one
  rw [zSemiZCoords_mul, mulZSemiZCoords] at h1
  simp only [Prod.mk.injEq] at h1
  have hr : (zSemiZCoords p⁻¹).2 = -(zSemiZCoords p).2 := by omega
  have hmod : (zSemiZCoords p⁻¹).2 % 2 = (zSemiZCoords p).2 % 2 := by rw [hr]; omega
  rw [invZSemiZCoords]
  ext
  · dsimp only; rw [hmod] at h1; split_ifs at h1 ⊢ <;> omega
  · exact hr

private lemma zSemiZCoords_Y : zSemiZCoords zSemiZY = (0, 1) := by
  simp [zSemiZCoords, zSemiZY]

private lemma zSemiZCoords_U : zSemiZCoords zSemiZU = (1, 2) := by
  rw [zSemiZU, pow_two, zSemiZCoords_mul, zSemiZCoords_mul, zSemiZCoords_Y]
  simp [zSemiZCoords, mulZSemiZCoords]

private lemma zSemiZCoords_mem_genSet {p : ZSemiZ} (hp : p ∈ zSemiZGenSet) :
    zSemiZCoords p ∈ ({(0, 1), (0, -1), (1, 2), (-1, -2)} : Finset (ℤ × ℤ)) := by
  rcases mem_zSemiZGenSet_iff.mp hp with rfl | rfl | rfl | rfl
  · simp [zSemiZCoords_Y]
  · simp [zSemiZCoords_inv, zSemiZCoords_Y, invZSemiZCoords]
  · simp [zSemiZCoords_U]
  · simp [zSemiZCoords_inv, zSemiZCoords_U, invZSemiZCoords]

private lemma zSemiZ_coords_no_triangle :
    ∀ a ∈ ({(0, 1), (0, -1), (1, 2), (-1, -2)} : Finset (ℤ × ℤ)),
      ∀ b ∈ ({(0, 1), (0, -1), (1, 2), (-1, -2)} : Finset (ℤ × ℤ)),
      ∀ c ∈ ({(0, 1), (0, -1), (1, 2), (-1, -2)} : Finset (ℤ × ℤ)),
      mulZSemiZCoords a b ≠ c := by decide

private lemma zSemiZ_coords_no_sq :
    ∀ a ∈ ({(0, 1), (0, -1), (1, 2), (-1, -2)} : Finset (ℤ × ℤ)),
      ∀ b ∈ ({(0, 1), (0, -1), (1, 2), (-1, -2)} : Finset (ℤ × ℤ)),
      a ≠ b → a ≠ invZSemiZCoords b →
      mulZSemiZCoords (mulZSemiZCoords a a) (mulZSemiZCoords b b) ≠ (0, 0) := by decide

private lemma zSemiZ_coords_no_conj_inv :
    ∀ a ∈ ({(0, 1), (0, -1), (1, 2), (-1, -2)} : Finset (ℤ × ℤ)),
      ∀ b ∈ ({(0, 1), (0, -1), (1, 2), (-1, -2)} : Finset (ℤ × ℤ)),
      a ≠ b → a ≠ invZSemiZCoords b →
      mulZSemiZCoords (mulZSemiZCoords (invZSemiZCoords b) a) b ≠ invZSemiZCoords a := by decide

private lemma zSemiZ_coords_no_comm :
    ∀ a ∈ ({(0, 1), (0, -1), (1, 2), (-1, -2)} : Finset (ℤ × ℤ)),
      ∀ b ∈ ({(0, 1), (0, -1), (1, 2), (-1, -2)} : Finset (ℤ × ℤ)),
      a ≠ b → a ≠ invZSemiZCoords b →
      mulZSemiZCoords (mulZSemiZCoords (invZSemiZCoords b) a) b ≠ a := by decide

/-- Verification of the Bartholdi generating-set conditions (Theorem 14(B)) for `zSemiZGenSet`. -/
theorem isBartholdiGenSet_zSemiZGenSet : IsBartholdiGenSet zSemiZGenSet := by
  have hsymm : zSemiZGenSet⁻¹ = zSemiZGenSet := by
    ext u; simp only [Set.mem_inv, mem_zSemiZGenSet_iff]
    constructor
    · rintro (h | h | h | h) <;>
        (have hi := congrArg Inv.inv h; simp only [inv_inv] at hi; simp [hi])
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  refine isBartholdiGenSet_iff.mpr ⟨mem_symmGenFamilies_iff.mpr ⟨?_, ?_, hsymm⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    rintro ⟨x, b⟩ -
    have hy : zSemiZY ∈ Subgroup.closure zSemiZGenSet :=
      Subgroup.subset_closure (mem_zSemiZGenSet_iff.mpr (Or.inl rfl))
    have hu : zSemiZU ∈ Subgroup.closure zSemiZGenSet :=
      Subgroup.subset_closure (mem_zSemiZGenSet_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))
    have hx1 : SemidirectProduct.inl (Multiplicative.ofAdd (1 : ℤ)) ∈
        Subgroup.closure zSemiZGenSet := by
      have heq : zSemiZU * (zSemiZY ^ 2)⁻¹ = SemidirectProduct.inl (Multiplicative.ofAdd 1) := by
        simp [zSemiZU]
      exact heq ▸ Subgroup.mul_mem _ hu (Subgroup.inv_mem _ (Subgroup.pow_mem _ hy 2))
    have hinl : SemidirectProduct.inl x ∈ Subgroup.closure zSemiZGenSet := by
      have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x = x := by
        rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
      have hpow' : (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ℤ)) : ZSemiZ) ^
          Multiplicative.toAdd x = SemidirectProduct.inl x := by
        rw [← map_zpow, hpow]
      exact hpow' ▸ Subgroup.zpow_mem _ hx1 (Multiplicative.toAdd x)
    have hinr : SemidirectProduct.inr b ∈ Subgroup.closure zSemiZGenSet := by
      have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd b = b := by
        rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
      have hpow' : zSemiZY ^ Multiplicative.toAdd b = SemidirectProduct.inr b := by
        rw [zSemiZY, ← map_zpow, hpow]
      exact hpow' ▸ Subgroup.zpow_mem _ hy (Multiplicative.toAdd b)
    have hsplit : (⟨x, b⟩ : ZSemiZ) = SemidirectProduct.inl x * SemidirectProduct.inr b := by
      ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right]
    exact hsplit ▸ Subgroup.mul_mem _ hinl hinr
  · rw [zSemiZGenSet_def]; simp
  · intro s₁ hs₁ s₂ hs₂ s₃ hs₃ hmul
    have h := congrArg zSemiZCoords hmul
    rw [zSemiZCoords_mul] at h
    exact zSemiZ_coords_no_triangle _ (zSemiZCoords_mem_genSet hs₁)
      _ (zSemiZCoords_mem_genSet hs₂) _ (zSemiZCoords_mem_genSet hs₃) h
  · intro s₁ hs₁ s₂ hs₂ hne hinv hsq
    have h := congrArg zSemiZCoords hsq
    rw [pow_two, pow_two, zSemiZCoords_mul, zSemiZCoords_mul, zSemiZCoords_mul,
      zSemiZCoords_one] at h
    exact zSemiZ_coords_no_sq _ (zSemiZCoords_mem_genSet hs₁) _ (zSemiZCoords_mem_genSet hs₂)
      (fun hc ↦ hne (zSemiZCoords_injective hc))
      (fun hc ↦ hinv (zSemiZCoords_injective (hc.trans (zSemiZCoords_inv s₂).symm))) h
  · intro s₁ hs₁ s₂ hs₂ hne hinv hconj
    have h := congrArg zSemiZCoords hconj
    rw [zSemiZCoords_mul, zSemiZCoords_mul, zSemiZCoords_inv, zSemiZCoords_inv] at h
    exact zSemiZ_coords_no_conj_inv _ (zSemiZCoords_mem_genSet hs₁) _ (zSemiZCoords_mem_genSet hs₂)
      (fun hc ↦ hne (zSemiZCoords_injective hc))
      (fun hc ↦ hinv (zSemiZCoords_injective (hc.trans (zSemiZCoords_inv s₂).symm))) h
  · intro s₁ hs₁ s₂ hs₂ hne hinv hcomm
    have h := congrArg zSemiZCoords hcomm
    rw [zSemiZCoords_mul, zSemiZCoords_mul, zSemiZCoords_inv] at h
    exact zSemiZ_coords_no_comm _ (zSemiZCoords_mem_genSet hs₁) _ (zSemiZCoords_mem_genSet hs₂)
      (fun hc ↦ hne (zSemiZCoords_injective hc))
      (fun hc ↦ hinv (zSemiZCoords_injective (hc.trans (zSemiZCoords_inv s₂).symm))) h
  · refine ⟨zSemiZY, mem_zSemiZGenSet_iff.mpr (Or.inl rfl),
      zSemiZU, mem_zSemiZGenSet_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), ?_, ?_⟩
    · intro h; have := congrArg zSemiZCoords h; simp [zSemiZCoords_Y, zSemiZCoords_U] at this
    · intro h; have := congrArg zSemiZCoords h
      simp [zSemiZCoords_inv, invZSemiZCoords, zSemiZCoords_Y, zSemiZCoords_U] at this

/-- **Example 18 (`EXA_inverting_group_2`, `ℤ ⋊ ℤ` specialization)**:
`SharedIsomSubgroup ZSemiZ (symmGenFamilies ZSemiZ)` is canonically isomorphic to `ZSemiZ`. -/
def zSemiZ_sharedIsomMulEquiv :
    ZSemiZ ≃* SharedIsomSubgroup ZSemiZ (symmGenFamilies ZSemiZ) :=
  sharedSymmIsomMulEquivOfBartholdi isBartholdiGenSet_zSemiZGenSet

end Example18

/-! ### Example 20: Commensurable Groups `ℤ`, `ℤ ⋊ C₂`, and `ℤ × C₂` -/

section Example20

private lemma mulZ_no_two_torsion (x : Multiplicative ℤ) (hx : x ^ 2 = 1) : x = 1 := by
  apply Multiplicative.toAdd.injective
  have h := congrArg Multiplicative.toAdd hx
  rw [pow_two, toAdd_mul, toAdd_one] at h
  rw [toAdd_one]
  omega

/-- **Example 20 (`G₁ = ℤ`)**: `SharedIsomSubgroup (Multiplicative ℤ) (symmGenFamilies _)` is
isomorphic to `InvAction (Multiplicative ℤ)`. -/
noncomputable def ex20_G1_sharedIsomMulEquiv :
    SharedIsomSubgroup (Multiplicative ℤ) (symmGenFamilies (Multiplicative ℤ)) ≃*
      InvAction (Multiplicative ℤ) :=
  (sharedSymmIsomMulEquivOfCommNoTwoTorsion mulZ_no_two_torsion).symm

/-- **Example 20 (`G₂ = ℤ ⋊ C₂`)**:
`SharedIsomSubgroup (InvAction (Multiplicative ℤ)) (symmGenFamilies _)` is isomorphic to
`InvAction (Multiplicative ℤ)`. -/
noncomputable def ex20_G2_sharedIsomMulEquiv :
    SharedIsomSubgroup (InvAction (Multiplicative ℤ))
        (symmGenFamilies (InvAction (Multiplicative ℤ))) ≃*
      InvAction (Multiplicative ℤ) :=
  (invAction_sharedIsomMulEquiv (Multiplicative ℤ)).symm

private lemma zmodTwo_inv_eq_self (c : Multiplicative (ZMod 2)) : c⁻¹ = c := by
  rcases invAction_zmod_two_cases c with rfl | rfl
  · simp
  · decide

private lemma invMulAut_prod_zmodTwo (a : Multiplicative (ZMod 2))
    (x : Multiplicative ℤ) (c : Multiplicative (ZMod 2)) :
    invMulAut (Multiplicative ℤ × Multiplicative (ZMod 2)) a (x, c) =
      (invMulAut (Multiplicative ℤ) a x, c) := by
  rcases invAction_zmod_two_cases a with rfl | rfl
  · rw [invMulAut_apply_one, invMulAut_apply_one]
  · rw [invMulAut_apply_ofAdd_one, invMulAut_apply_ofAdd_one]
    exact Prod.ext rfl (zmodTwo_inv_eq_self c)

/-- Canonical isomorphism `InvAction (ℤ × C₂) ≃* (InvAction ℤ) × C₂`. -/
def invActionProdZModTwoMulEquiv :
    InvAction (Multiplicative ℤ × Multiplicative (ZMod 2)) ≃*
      (InvAction (Multiplicative ℤ) × Multiplicative (ZMod 2)) where
  toFun p := (⟨p.left.1, p.right⟩, p.left.2)
  invFun q := ⟨⟨q.1.left, q.2⟩, q.1.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' p q := by
    rcases p with ⟨⟨px, pc⟩, pa⟩
    rcases q with ⟨⟨qx, qc⟩, qa⟩
    ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right, invMulAut_prod_zmodTwo]

private abbrev Ex20G3 : Type := Multiplicative ℤ × Multiplicative (ZMod 2)

private def ex20EPlus : Ex20G3 := (Multiplicative.ofAdd 1, 1)
private def ex20EMinus : Ex20G3 := (Multiplicative.ofAdd (-1), 1)
private def ex20VRung : Ex20G3 := (1, Multiplicative.ofAdd 1)
private def ex20LadderGen : Set Ex20G3 := {ex20EPlus, ex20EMinus, ex20VRung}

private lemma mem_ex20LadderGen_iff {x : Ex20G3} :
    x ∈ ex20LadderGen ↔ x = ex20EPlus ∨ x = ex20EMinus ∨ x = ex20VRung := by
  simp [ex20LadderGen]

private lemma ex20_ladder_fst_abs_le_one {p : Ex20G3} (hp : p ∈ ex20LadderGen) :
    |Multiplicative.toAdd p.1| ≤ 1 := by
  rcases mem_ex20LadderGen_iff.mp hp with rfl | rfl | rfl <;>
    simp [ex20EPlus, ex20EMinus, ex20VRung]

private lemma ex20LadderGen_mem_symmGenFamilies :
    ex20LadderGen ∈ symmGenFamilies Ex20G3 := by
  refine mem_symmGenFamilies_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [eq_top_iff]
    rintro ⟨x, c⟩ -
    have hep : ex20EPlus ∈ Subgroup.closure ex20LadderGen :=
      Subgroup.subset_closure (mem_ex20LadderGen_iff.mpr (Or.inl rfl))
    have hvr : ex20VRung ∈ Subgroup.closure ex20LadderGen :=
      Subgroup.subset_closure (mem_ex20LadderGen_iff.mpr (Or.inr (Or.inr rfl)))
    have hx : (x, (1 : Multiplicative (ZMod 2))) ∈ Subgroup.closure ex20LadderGen := by
      have hpow : ex20EPlus ^ Multiplicative.toAdd x = (x, 1) := by
        ext
        · change (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x = x
          rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
        · simp [ex20EPlus]
      exact hpow ▸ Subgroup.zpow_mem _ hep (Multiplicative.toAdd x)
    have hc : ((1 : Multiplicative ℤ), c) ∈ Subgroup.closure ex20LadderGen := by
      rcases invAction_zmod_two_cases c with rfl | rfl
      · exact Subgroup.one_mem _
      · exact hvr
    have hsplit : (x, c) = (x, 1) * (1, c) := by simp
    exact hsplit ▸ Subgroup.mul_mem _ hx hc
  · rw [ex20LadderGen]; exact ((Set.finite_singleton _).insert _).insert _
  · have hep_inv : ex20EPlus⁻¹ = ex20EMinus := by
      ext <;> simp [ex20EPlus, ex20EMinus, ← ofAdd_neg]
    have hem_inv : ex20EMinus⁻¹ = ex20EPlus := by
      ext <;> simp [ex20EPlus, ex20EMinus, ← ofAdd_neg]
    have hvr_inv : ex20VRung⁻¹ = ex20VRung := by
      ext <;> simp [ex20VRung, zmodTwo_inv_eq_self]
    ext u; simp only [Set.mem_inv, mem_ex20LadderGen_iff]
    constructor
    · rintro (h | h | h)
      · exact Or.inr (Or.inl (by rw [← inv_inv u, h, hep_inv]))
      · exact Or.inl (by rw [← inv_inv u, h, hem_inv])
      · exact Or.inr (Or.inr (by rw [← inv_inv u, h, hvr_inv]))
    · rintro (rfl | rfl | rfl)
      · exact Or.inr (Or.inl hep_inv)
      · exact Or.inl hem_inv
      · exact Or.inr (Or.inr hvr_inv)

private lemma ex20_one_notMem_ladder : (1 : Ex20G3) ∉ ex20LadderGen := by
  rw [mem_ex20LadderGen_iff]
  rintro (h | h | h)
  · have := congrArg (fun p : Ex20G3 ↦ Multiplicative.toAdd p.1) h
    simp [ex20EPlus] at this
  · have := congrArg (fun p : Ex20G3 ↦ Multiplicative.toAdd p.1) h
    simp [ex20EMinus] at this
  · have := congrArg (fun p : Ex20G3 ↦ Multiplicative.toAdd p.2) h
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    exact h01 (by simp [ex20VRung] at this)

private lemma ex20_ladder_dist_one_iff (u v : Ex20G3) :
    wordDist ex20LadderGen u v = 1 ↔ u⁻¹ * v ∈ ex20LadderGen := by
  have hcl := (mem_symmGenFamilies_iff.mp ex20LadderGen_mem_symmGenFamilies).1
  have hsym := (mem_symmGenFamilies_iff.mp ex20LadderGen_mem_symmGenFamilies).2.2
  rw [wordDist_eq_one_iff_of_symm hcl hsym]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
  subst heq; rw [inv_mul_cancel] at h; exact ex20_one_notMem_ladder h

private lemma ex20_hasTwoSquares_vRung :
    ∃ w₁ w₂ : Ex20G3, w₁ ≠ w₂ ∧ w₁ ≠ 1 ∧ w₂ ≠ 1 ∧
      wordDist ex20LadderGen ex20VRung w₁ = 1 ∧
      wordDist ex20LadderGen ex20VRung w₂ = 1 ∧
      (∃ u₁ ∈ ex20LadderGen, u₁ ≠ ex20VRung ∧ wordDist ex20LadderGen u₁ w₁ = 1) ∧
      (∃ u₂ ∈ ex20LadderGen, u₂ ≠ ex20VRung ∧ wordDist ex20LadderGen u₂ w₂ = 1) := by
  refine ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 1),
    (Multiplicative.ofAdd (-1), Multiplicative.ofAdd 1), ?_, ?_, ?_, ?_, ?_,
    ⟨ex20EPlus, mem_ex20LadderGen_iff.mpr (Or.inl rfl), ?_, ?_⟩,
    ⟨ex20EMinus, mem_ex20LadderGen_iff.mpr (Or.inr (Or.inl rfl)), ?_, ?_⟩⟩
  · intro h; have := congrArg (fun p : Ex20G3 ↦ Multiplicative.toAdd p.1) h; simp at this
  · intro h; have := congrArg (fun p : Ex20G3 ↦ Multiplicative.toAdd p.1) h; simp at this
  · intro h; have := congrArg (fun p : Ex20G3 ↦ Multiplicative.toAdd p.1) h; simp at this
  · rw [ex20_ladder_dist_one_iff]
    have heq : ex20VRung⁻¹ * (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) = ex20EPlus := by
      refine Prod.ext (by simp [ex20VRung, ex20EPlus]) ?_
      simp only [ex20VRung, ex20EPlus, Prod.snd_mul, Prod.snd_inv, zmodTwo_inv_eq_self]
      decide
    exact heq ▸ mem_ex20LadderGen_iff.mpr (Or.inl rfl)
  · rw [ex20_ladder_dist_one_iff]
    have heq : ex20VRung⁻¹ * (Multiplicative.ofAdd (-1), Multiplicative.ofAdd 1) = ex20EMinus := by
      refine Prod.ext (by simp [ex20VRung, ex20EMinus]) ?_
      simp only [ex20VRung, ex20EMinus, Prod.snd_mul, Prod.snd_inv, zmodTwo_inv_eq_self]
      decide
    exact heq ▸ mem_ex20LadderGen_iff.mpr (Or.inr (Or.inl rfl))
  · intro h; have := congrArg (fun p : Ex20G3 ↦ Multiplicative.toAdd p.1) h
    simp [ex20EPlus, ex20VRung] at this
  · rw [ex20_ladder_dist_one_iff]
    have heq : ex20EPlus⁻¹ * (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) = ex20VRung := by
      ext <;> simp [ex20EPlus, ex20VRung]
    exact heq ▸ mem_ex20LadderGen_iff.mpr (Or.inr (Or.inr rfl))
  · intro h; have := congrArg (fun p : Ex20G3 ↦ Multiplicative.toAdd p.1) h
    simp [ex20EMinus, ex20VRung] at this
  · rw [ex20_ladder_dist_one_iff]
    have heq : ex20EMinus⁻¹ * (Multiplicative.ofAdd (-1), Multiplicative.ofAdd 1) = ex20VRung := by
      ext <;> simp [ex20EMinus, ex20VRung]
    exact heq ▸ mem_ex20LadderGen_iff.mpr (Or.inr (Or.inr rfl))

private lemma ex20_square_edge_of_ePlus {w u : Ex20G3} (hw1 : w ≠ 1)
    (hw_ep : wordDist ex20LadderGen ex20EPlus w = 1) (hu_mem : u ∈ ex20LadderGen)
    (hu_ne : u ≠ ex20EPlus) (hw_u : wordDist ex20LadderGen u w = 1) :
    w = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) := by
  rw [ex20_ladder_dist_one_iff] at hw_ep hw_u
  have hw_eq : w = ex20EPlus * ex20EPlus ∨ w = ex20EPlus * ex20EMinus ∨
      w = ex20EPlus * ex20VRung := by
    rcases mem_ex20LadderGen_iff.mp hw_ep with h | h | h <;>
      [left; (right; left); (right; right)] <;> exact eq_mul_of_inv_mul_eq h
  rcases hw_eq with rfl | rfl | rfl
  · exfalso
    have hle := ex20_ladder_fst_abs_le_one hw_u
    rcases mem_ex20LadderGen_iff.mp hu_mem with rfl | rfl | rfl
    · exact hu_ne rfl
    · simp [ex20EMinus, ex20EPlus, toAdd_mul] at hle
    · simp [ex20VRung, ex20EPlus, toAdd_mul] at hle
  · exfalso; apply hw1; ext <;> simp [ex20EPlus, ex20EMinus]
  · ext <;> simp [ex20EPlus, ex20VRung]

private lemma ex20_square_edge_of_eMinus {w u : Ex20G3} (hw1 : w ≠ 1)
    (hw_em : wordDist ex20LadderGen ex20EMinus w = 1) (hu_mem : u ∈ ex20LadderGen)
    (hu_ne : u ≠ ex20EMinus) (hw_u : wordDist ex20LadderGen u w = 1) :
    w = (Multiplicative.ofAdd (-1), Multiplicative.ofAdd 1) := by
  rw [ex20_ladder_dist_one_iff] at hw_em hw_u
  have hw_eq : w = ex20EMinus * ex20EPlus ∨ w = ex20EMinus * ex20EMinus ∨
      w = ex20EMinus * ex20VRung := by
    rcases mem_ex20LadderGen_iff.mp hw_em with h | h | h <;>
      [left; (right; left); (right; right)] <;> exact eq_mul_of_inv_mul_eq h
  rcases hw_eq with rfl | rfl | rfl
  · exfalso; apply hw1; ext <;> simp [ex20EPlus, ex20EMinus]
  · exfalso
    have hle := ex20_ladder_fst_abs_le_one hw_u
    rcases mem_ex20LadderGen_iff.mp hu_mem with rfl | rfl | rfl
    · simp [ex20EMinus, ex20EPlus, toAdd_mul] at hle
    · exact hu_ne rfl
    · simp [ex20VRung, ex20EMinus, toAdd_mul] at hle
  · ext <;> simp [ex20EMinus, ex20VRung]

private lemma ex20_G3_fix_one_preserves
    (f : SharedIsomSubgroup Ex20G3 (symmGenFamilies Ex20G3)) (hf1 : f.1 1 = 1) :
    f.1 ex20VRung = ex20VRung ∧
      (f.1 ex20EPlus = ex20EPlus ∨ f.1 ex20EPlus = ex20EMinus) ∧
      (f.1 ex20EMinus = ex20EPlus ∨ f.1 ex20EMinus = ex20EMinus) := by
  have hisom := (mem_sharedIsomSubgroup_iff.mp f.2) ex20LadderGen ex20LadderGen_mem_symmGenFamilies
  have hf_mem : ∀ s ∈ ex20LadderGen, f.1 s ∈ ex20LadderGen := fun s hs ↦ by
    have hd : wordDist ex20LadderGen 1 (f.1 s) = 1 := by
      rw [← hf1, hisom 1 s, ex20_ladder_dist_one_iff, inv_one, one_mul]; exact hs
    have h' := (ex20_ladder_dist_one_iff 1 (f.1 s)).mp hd
    rwa [inv_one, one_mul] at h'
  have hvr_two : ∃ w₁ w₂ : Ex20G3, w₁ ≠ w₂ ∧ w₁ ≠ 1 ∧ w₂ ≠ 1 ∧
      wordDist ex20LadderGen (f.1 ex20VRung) w₁ = 1 ∧
      wordDist ex20LadderGen (f.1 ex20VRung) w₂ = 1 ∧
      (∃ u₁ ∈ ex20LadderGen, u₁ ≠ f.1 ex20VRung ∧ wordDist ex20LadderGen u₁ w₁ = 1) ∧
      (∃ u₂ ∈ ex20LadderGen, u₂ ≠ f.1 ex20VRung ∧ wordDist ex20LadderGen u₂ w₂ = 1) := by
    obtain ⟨w₁, w₂, hwne, hw1, hw2, hdw1, hdw2, ⟨u₁, hu1, hu1_ne, hdu1⟩,
      ⟨u₂, hu2, hu2_ne, hdu2⟩⟩ := ex20_hasTwoSquares_vRung
    refine ⟨f.1 w₁, f.1 w₂, fun h ↦ hwne (f.1.injective h),
      fun h ↦ hw1 (f.1.injective (h.trans hf1.symm)),
      fun h ↦ hw2 (f.1.injective (h.trans hf1.symm)),
      (hisom _ _).trans hdw1, (hisom _ _).trans hdw2,
      ⟨f.1 u₁, hf_mem u₁ hu1, fun h ↦ hu1_ne (f.1.injective h), (hisom _ _).trans hdu1⟩,
      ⟨f.1 u₂, hf_mem u₂ hu2, fun h ↦ hu2_ne (f.1.injective h), (hisom _ _).trans hdu2⟩⟩
  have hvr : f.1 ex20VRung = ex20VRung := by
    rcases mem_ex20LadderGen_iff.mp
        (hf_mem ex20VRung (mem_ex20LadderGen_iff.mpr (Or.inr (Or.inr rfl)))) with
      h | h | h
    · exfalso; rw [h] at hvr_two
      obtain ⟨w₁, w₂, hwne, hw1, hw2, hdw1, hdw2, ⟨u₁, hu1, hu1_ne, hdu1⟩,
        ⟨u₂, hu2, hu2_ne, hdu2⟩⟩ := hvr_two
      exact hwne ((ex20_square_edge_of_ePlus hw1 hdw1 hu1 hu1_ne hdu1).trans
        (ex20_square_edge_of_ePlus hw2 hdw2 hu2 hu2_ne hdu2).symm)
    · exfalso; rw [h] at hvr_two
      obtain ⟨w₁, w₂, hwne, hw1, hw2, hdw1, hdw2, ⟨u₁, hu1, hu1_ne, hdu1⟩,
        ⟨u₂, hu2, hu2_ne, hdu2⟩⟩ := hvr_two
      exact hwne ((ex20_square_edge_of_eMinus hw1 hdw1 hu1 hu1_ne hdu1).trans
        (ex20_square_edge_of_eMinus hw2 hdw2 hu2 hu2_ne hdu2).symm)
    · exact h
  refine ⟨hvr, ?_, ?_⟩
  · rcases mem_ex20LadderGen_iff.mp
        (hf_mem ex20EPlus (mem_ex20LadderGen_iff.mpr (Or.inl rfl))) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      have heq := f.1.injective (h.trans hvr.symm)
      have := congrArg (fun p : Ex20G3 ↦ Multiplicative.toAdd p.1) heq
      simp [ex20EPlus, ex20VRung] at this
  · rcases mem_ex20LadderGen_iff.mp
        (hf_mem ex20EMinus (mem_ex20LadderGen_iff.mpr (Or.inr (Or.inl rfl)))) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      have heq := f.1.injective (h.trans hvr.symm)
      have := congrArg (fun p : Ex20G3 ↦ Multiplicative.toAdd p.1) heq
      simp [ex20EMinus, ex20VRung] at this

private lemma ex20_G3_fix_three_eq_one
    (f : SharedIsomSubgroup Ex20G3 (symmGenFamilies Ex20G3))
    (hf1 : f.1 1 = 1) (hfep : f.1 ex20EPlus = ex20EPlus) : f = 1 := by
  have hpres := ex20_G3_fix_one_preserves f hf1
  have hfem : f.1 ex20EMinus = ex20EMinus := by
    rcases hpres.2.2 with h | h
    · exfalso; have heq := f.1.injective (h.trans hfep.symm)
      have := congrArg (fun p : Ex20G3 ↦ Multiplicative.toAdd p.1) heq
      simp [ex20EMinus, ex20EPlus] at this
    · exact h
  have hstep : ∀ x : Ex20G3, f.1 (x * ex20VRung) = f.1 x * ex20VRung ∧
      (f.1 (x * ex20EPlus) = f.1 x * ex20EPlus ∨ f.1 (x * ex20EPlus) = f.1 x * ex20EMinus) ∧
      (f.1 (x * ex20EMinus) = f.1 x * ex20EMinus ∨ f.1 (x * ex20EMinus) = f.1 x * ex20EPlus) :=
    fun x ↦ by
    let g : SharedIsomSubgroup Ex20G3 (symmGenFamilies Ex20G3) :=
      (invActionHom Ex20G3 ⟨f.1 x, 1⟩)⁻¹ * f * invActionHom Ex20G3 ⟨x, 1⟩
    have hg_apply : ∀ y : Ex20G3, g.1 y = (f.1 x)⁻¹ * f.1 (x * y) := fun y ↦ by
      have hcinv : ∀ z : Ex20G3, ((invActionHom Ex20G3 ⟨f.1 x, 1⟩).1)⁻¹ z = (f.1 x)⁻¹ * z :=
        fun z ↦ by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, invActionHom_apply, invMulAut_apply_one,
          mul_inv_cancel_left]
      change ((invActionHom Ex20G3 ⟨f.1 x, 1⟩).1)⁻¹ (f.1 ((invActionHom Ex20G3 ⟨x, 1⟩).1 y)) = _
      rw [hcinv, invActionHom_apply, invMulAut_apply_one]
    have hg1 : g.1 1 = 1 := by rw [hg_apply, mul_one, inv_mul_cancel]
    have hg_pres := ex20_G3_fix_one_preserves g hg1
    refine ⟨?_, ?_, ?_⟩
    · have h := hg_pres.1; rw [hg_apply] at h; exact eq_mul_of_inv_mul_eq h
    · rcases hg_pres.2.1 with h | h <;> rw [hg_apply] at h
      · exact Or.inl (eq_mul_of_inv_mul_eq h)
      · exact Or.inr (eq_mul_of_inv_mul_eq h)
    · rcases hg_pres.2.2 with h | h <;> rw [hg_apply] at h
      · exact Or.inr (eq_mul_of_inv_mul_eq h)
      · exact Or.inl (eq_mul_of_inv_mul_eq h)
  have hnat_pos : ∀ n : ℕ, f.1 (Multiplicative.ofAdd (n : ℤ), 1) =
      (Multiplicative.ofAdd (n : ℤ), 1) := fun n ↦ by
    refine Nat.strong_induction_on n fun n ih ↦ ?_
    rcases n with _ | _ | k
    · rw [Nat.cast_zero, ofAdd_zero]; exact hf1
    · simpa [ex20EPlus] using hfep
    · have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hm1 : (Multiplicative.ofAdd ((k + 1 : ℕ) : ℤ), (1 : Multiplicative (ZMod 2))) *
          ex20EPlus = (Multiplicative.ofAdd ((k + 2 : ℕ) : ℤ), 1) := by
        ext <;> simp [ex20EPlus]; omega
      have hm2 : (Multiplicative.ofAdd ((k + 1 : ℕ) : ℤ), (1 : Multiplicative (ZMod 2))) *
          ex20EMinus = (Multiplicative.ofAdd (k : ℤ), 1) := by
        ext <;> simp [ex20EMinus]
      rcases (hstep (Multiplicative.ofAdd ((k + 1 : ℕ) : ℤ), 1)).2.1 with h | h
      · rwa [hm1, ih1, hm1] at h
      · exfalso; rw [hm1, ih1, hm2] at h
        have heq := f.1.injective (h.trans ih0.symm)
        have := congrArg (fun p : Ex20G3 ↦ Multiplicative.toAdd p.1) heq; simp at this
  have hnat_neg : ∀ n : ℕ, f.1 (Multiplicative.ofAdd (-(n : ℤ)), 1) =
      (Multiplicative.ofAdd (-(n : ℤ)), 1) := fun n ↦ by
    refine Nat.strong_induction_on n fun n ih ↦ ?_
    rcases n with _ | _ | k
    · rw [Nat.cast_zero, neg_zero, ofAdd_zero]; exact hf1
    · simpa [ex20EMinus] using hfem
    · have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hm1 : (Multiplicative.ofAdd (-((k + 1 : ℕ) : ℤ)), (1 : Multiplicative (ZMod 2))) *
          ex20EMinus = (Multiplicative.ofAdd (-((k + 2 : ℕ) : ℤ)), 1) := by
        ext <;> simp [ex20EMinus]; omega
      have hm2 : (Multiplicative.ofAdd (-((k + 1 : ℕ) : ℤ)), (1 : Multiplicative (ZMod 2))) *
          ex20EPlus = (Multiplicative.ofAdd (-(k : ℤ)), 1) := by
        ext <;> simp [ex20EPlus]
      rcases (hstep (Multiplicative.ofAdd (-((k + 1 : ℕ) : ℤ)), 1)).2.2 with h | h
      · rwa [hm1, ih1, hm1] at h
      · exfalso; rw [hm1, ih1, hm2] at h
        have heq := f.1.injective (h.trans ih0.symm)
        have := congrArg (fun p : Ex20G3 ↦ Multiplicative.toAdd p.1) heq; simp at this
  have hint : ∀ k : ℤ, f.1 (Multiplicative.ofAdd k, 1) = (Multiplicative.ofAdd k, 1) := fun k ↦ by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact hnat_pos n
    · exact hnat_neg n
  refine Subtype.ext (Equiv.ext fun ⟨x, c⟩ ↦ ?_)
  have hfst : f.1 (x, 1) = (x, 1) := by simpa using hint (Multiplicative.toAdd x)
  rcases invAction_zmod_two_cases c with rfl | rfl
  · exact hfst
  · have hmul : (x, (1 : Multiplicative (ZMod 2))) * ex20VRung =
        (x, Multiplicative.ofAdd 1) := by ext <;> simp [ex20VRung]
    rw [← hmul, (hstep (x, 1)).1, hfst]; rfl

/-- **Example 20 (`G₃ = ℤ × C₂`, `InvAction` form)**:
`SharedIsomSubgroup (ℤ × C₂) (symmGenFamilies (ℤ × C₂))` is canonically isomorphic to
`InvAction (ℤ × C₂)`. -/
noncomputable def ex20_G3_sharedIsomMulEquiv_invAction :
    SharedIsomSubgroup (Multiplicative ℤ × Multiplicative (ZMod 2))
        (symmGenFamilies (Multiplicative ℤ × Multiplicative (ZMod 2))) ≃*
      InvAction (Multiplicative ℤ × Multiplicative (ZMod 2)) := by
  classical
  have hinj : Function.Injective (invActionHom Ex20G3) := fun p q hpq ↦ by
    have h1 := congrArg (fun e : SharedIsomSubgroup Ex20G3 (symmGenFamilies Ex20G3) ↦ e.1 1) hpq
    simp only [invActionHom_apply, map_one, mul_one] at h1
    have hep := congrArg
      (fun e : SharedIsomSubgroup Ex20G3 (symmGenFamilies Ex20G3) ↦ e.1 ex20EPlus) hpq
    simp only [invActionHom_apply, h1] at hep
    have heq := mul_left_cancel hep
    apply SemidirectProduct.ext h1
    rcases invAction_zmod_two_cases p.right with hp | hp <;>
      rcases invAction_zmod_two_cases q.right with hq | hq
    · rw [hp, hq]
    · exfalso; rw [hp, hq, invMulAut_apply_one, invMulAut_apply_ofAdd_one] at heq
      have h' := congrArg (fun u : Ex20G3 ↦ Multiplicative.toAdd u.1) heq
      simp [ex20EPlus] at h'
    · exfalso; rw [hp, hq, invMulAut_apply_ofAdd_one, invMulAut_apply_one] at heq
      have h' := congrArg (fun u : Ex20G3 ↦ Multiplicative.toAdd u.1) heq
      simp [ex20EPlus] at h'
    · rw [hp, hq]
  have hsurj : Function.Surjective (invActionHom Ex20G3) := fun e ↦ by
    let c := e.1 1
    let f₁ : SharedIsomSubgroup Ex20G3 (symmGenFamilies Ex20G3) :=
      (invActionHom Ex20G3 ⟨c, 1⟩)⁻¹ * e
    have hf₁_1 : f₁.1 1 = 1 := by
      have hcinv : ∀ z : Ex20G3, ((invActionHom Ex20G3 ⟨c, 1⟩).1)⁻¹ z = c⁻¹ * z := fun z ↦ by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, invActionHom_apply, invMulAut_apply_one,
          mul_inv_cancel_left]
      change ((invActionHom Ex20G3 ⟨c, 1⟩).1)⁻¹ (e.1 1) = 1
      rw [hcinv]; simp [c]
    let a : Multiplicative (ZMod 2) :=
      if f₁.1 ex20EPlus = ex20EPlus then 1 else Multiplicative.ofAdd 1
    let f : SharedIsomSubgroup Ex20G3 (symmGenFamilies Ex20G3) :=
      invActionHom Ex20G3 ⟨1, a⟩ * f₁
    have hf1 : f.1 1 = 1 := by
      change (invActionHom Ex20G3 ⟨1, a⟩).1 (f₁.1 1) = 1
      rw [hf₁_1, invActionHom_apply, map_one, one_mul]
    have hfep : f.1 ex20EPlus = ex20EPlus := by
      change (invActionHom Ex20G3 ⟨1, a⟩).1 (f₁.1 ex20EPlus) = ex20EPlus
      rw [invActionHom_apply, one_mul]
      dsimp only [a]
      split_ifs with h
      · rw [invMulAut_apply_one, h]
      · have hfem : f₁.1 ex20EPlus = ex20EMinus :=
          (ex20_G3_fix_one_preserves f₁ hf₁_1).2.1.resolve_left h
        rw [hfem, invMulAut_apply_ofAdd_one]
        ext <;> simp [ex20EPlus, ex20EMinus, ← ofAdd_neg]
    have hf_eq : f = 1 := ex20_G3_fix_three_eq_one f hf1 hfep
    refine ⟨⟨c, 1⟩ * ⟨1, a⟩, ?_⟩
    rw [map_mul]
    have ha_inv : (⟨1, a⟩ : InvAction Ex20G3)⁻¹ = ⟨1, a⟩ := by
      apply inv_eq_of_mul_eq_one_right
      apply SemidirectProduct.ext
      · simp [SemidirectProduct.mul_left]
      · simp only [SemidirectProduct.mul_right, SemidirectProduct.one_right]
        nth_rw 2 [← zmodTwo_inv_eq_self a]
        exact mul_inv_cancel a
    have hinv_a : (invActionHom Ex20G3 ⟨1, a⟩)⁻¹ = invActionHom Ex20G3 ⟨1, a⟩ := by
      rw [← map_inv, ha_inv]
    have heq1 : f₁ = (invActionHom Ex20G3 ⟨1, a⟩)⁻¹ := eq_inv_of_mul_eq_one_right hf_eq
    rw [hinv_a] at heq1
    have heq2 : e = invActionHom Ex20G3 ⟨c, 1⟩ * f₁ := eq_mul_of_inv_mul_eq rfl
    rw [heq2, heq1]
  exact (MulEquiv.ofBijective (invActionHom Ex20G3) ⟨hinj, hsurj⟩).symm

/-- **Example 20 (`G₃ = ℤ × C₂`, product form)**:
`SharedIsomSubgroup (ℤ × C₂) (symmGenFamilies (ℤ × C₂))` is isomorphic to
`InvAction (Multiplicative ℤ) × Multiplicative (ZMod 2)`. -/
noncomputable def ex20_G3_sharedIsomMulEquiv :
    SharedIsomSubgroup (Multiplicative ℤ × Multiplicative (ZMod 2))
        (symmGenFamilies (Multiplicative ℤ × Multiplicative (ZMod 2))) ≃*
      (InvAction (Multiplicative ℤ) × Multiplicative (ZMod 2)) :=
  ex20_G3_sharedIsomMulEquiv_invAction.trans invActionProdZModTwoMulEquiv

/-- **Example 20 (non-isomorphism)**: `G₁ = ℤ` and `G₂ = ℤ ⋊ C₂` are not isomorphic. -/
theorem not_nonempty_int_mulEquiv_invAction :
    ¬ Nonempty (Multiplicative ℤ ≃* InvAction (Multiplicative ℤ)) := by
  rintro ⟨e⟩
  let a : InvAction (Multiplicative ℤ) := ⟨Multiplicative.ofAdd 1, 1⟩
  let b : InvAction (Multiplicative ℤ) := ⟨1, Multiplicative.ofAdd 1⟩
  have hcomm : a * b = b * a := e.symm.injective (by simp [mul_comm])
  have hl := congrArg (fun p : InvAction (Multiplicative ℤ) ↦ Multiplicative.toAdd p.left) hcomm
  simp [a, b, SemidirectProduct.mul_left] at hl

/-- **Example 20 (impossibility of `LEM_fine_transfer` bijection)**: There is no bijection
`η : ℤ ≃ (ℤ ⋊ C₂)` inducing bidirectional `wordDist` isometries across `symmGenFamilies`. -/
theorem not_exists_fine_transfer_int_invAction :
    ¬ ∃ η : Multiplicative ℤ ≃ InvAction (Multiplicative ℤ),
      (∀ S₁ ∈ symmGenFamilies (Multiplicative ℤ),
        ∃ S₂ ∈ symmGenFamilies (InvAction (Multiplicative ℤ)),
          ∀ x y : Multiplicative ℤ, wordDist S₂ (η x) (η y) = wordDist S₁ x y) ∧
      (∀ S₂ ∈ symmGenFamilies (InvAction (Multiplicative ℤ)),
        ∃ S₁ ∈ symmGenFamilies (Multiplicative ℤ),
          ∀ x y : InvAction (Multiplicative ℤ),
            wordDist S₁ (η.symm x) (η.symm y) = wordDist S₂ x y) := by
  classical
  rintro ⟨η, _, hbwd⟩
  let g₁ : InvAction (Multiplicative ℤ) := ⟨Multiplicative.ofAdd 1, 1⟩
  let g₂ : InvAction (Multiplicative ℤ) := ⟨Multiplicative.ofAdd (-1), 1⟩
  let g₃ : InvAction (Multiplicative ℤ) := ⟨1, Multiplicative.ofAdd 1⟩
  let S₂ : Set (InvAction (Multiplicative ℤ)) := {g₁, g₂, g₃}
  have hS₂_cl : Subgroup.closure S₂ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, a⟩ -
    have hg₁ : g₁ ∈ Subgroup.closure S₂ := Subgroup.subset_closure (by simp [S₂])
    have hg₃ : g₃ ∈ Subgroup.closure S₂ := Subgroup.subset_closure (by simp [S₂])
    have hx : SemidirectProduct.inl x ∈ Subgroup.closure S₂ := by
      have hp : SemidirectProduct.inl (Multiplicative.ofAdd (1 : ℤ)) = g₁ := rfl
      have h : (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x = x := by
        rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
      have hpow : g₁ ^ Multiplicative.toAdd x = SemidirectProduct.inl x := by
        rw [← hp, ← map_zpow, h]
      exact hpow ▸ Subgroup.zpow_mem _ hg₁ (Multiplicative.toAdd x)
    rcases invAction_zmod_two_cases a with rfl | rfl
    · exact hx
    · have hmul : SemidirectProduct.inl x * g₃ = ⟨x, Multiplicative.ofAdd 1⟩ := by
        ext <;> simp [g₃, SemidirectProduct.mul_left, SemidirectProduct.mul_right]
      exact hmul ▸ Subgroup.mul_mem _ hx hg₃
  have hS₂_symm : S₂⁻¹ = S₂ := by
    have h12 : g₁⁻¹ = g₂ := by ext <;> simp [g₁, g₂, ← ofAdd_neg]
    have h21 : g₂⁻¹ = g₁ := by ext <;> simp [g₁, g₂, ← ofAdd_neg]
    have h33 : g₃⁻¹ = g₃ := inv_eq_of_mul_eq_one_right (pow_two g₃ ▸ invAction_ofAdd_one_sq_one 1)
    ext u; simp only [S₂, Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h | h)
      · exact Or.inr (Or.inl (by rw [← inv_inv u, h, h12]))
      · exact Or.inl (by rw [← inv_inv u, h, h21])
      · exact Or.inr (Or.inr (by rw [← inv_inv u, h, h33]))
    · rintro (rfl | rfl | rfl)
      · exact Or.inr (Or.inl h12)
      · exact Or.inl h21
      · exact Or.inr (Or.inr h33)
  have hS₂_mem : S₂ ∈ symmGenFamilies (InvAction (Multiplicative ℤ)) :=
    mem_symmGenFamilies_iff.mpr
      ⟨hS₂_cl, ((Set.finite_singleton _).insert _).insert _, hS₂_symm⟩
  obtain ⟨S₁, hS₁_mem, hisom⟩ := hbwd S₂ hS₂_mem
  obtain ⟨hS₁_cl, hS₁_fin, hS₁_symm⟩ := mem_symmGenFamilies_iff.mp hS₁_mem
  have h1_not_S₂ : (1 : InvAction (Multiplicative ℤ)) ∉ S₂ := by
    simp only [S₂, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h)
    · have := congrArg (fun p : InvAction (Multiplicative ℤ) ↦ Multiplicative.toAdd p.left) h
      simp [g₁] at this
    · have := congrArg (fun p : InvAction (Multiplicative ℤ) ↦ Multiplicative.toAdd p.left) h
      simp [g₂] at this
    · have := congrArg (fun p : InvAction (Multiplicative ℤ) ↦ Multiplicative.toAdd p.right) h
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      exact h01 (by simp [g₃] at this)
  have hd_S₂ : ∀ y : InvAction (Multiplicative ℤ), wordDist S₂ 1 y = 1 ↔ y ∈ S₂ := fun y ↦ by
    rw [wordDist_eq_one_iff_of_symm hS₂_cl hS₂_symm, inv_one, one_mul]
    exact ⟨fun h ↦ h.2, fun hy ↦ ⟨fun h ↦ h1_not_S₂ (h ▸ hy), hy⟩⟩
  let F₂ : Finset (InvAction (Multiplicative ℤ)) := {g₁, g₂, g₃}
  let F₁ : Finset (Multiplicative ℤ) := (hS₁_fin.sdiff (t := {1})).toFinset
  have hcard₂ : F₂.card = 3 := by
    have h12 : g₁ ≠ g₂ := fun h ↦ by
      have := congrArg (fun p : InvAction (Multiplicative ℤ) ↦ Multiplicative.toAdd p.left) h
      simp [g₁, g₂] at this
    have h13 : g₁ ≠ g₃ := fun h ↦ by
      have := congrArg (fun p : InvAction (Multiplicative ℤ) ↦ Multiplicative.toAdd p.left) h
      simp [g₁, g₃] at this
    have h23 : g₂ ≠ g₃ := fun h ↦ by
      have := congrArg (fun p : InvAction (Multiplicative ℤ) ↦ Multiplicative.toAdd p.left) h
      simp [g₂, g₃] at this
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hcard_eq : F₂.card = F₁.card := by
    refine Finset.card_bij (fun y _ ↦ (η.symm 1)⁻¹ * η.symm y) ?_ ?_ ?_
    · intro y hy
      have hyS : y ∈ S₂ := by simpa [F₂, S₂] using hy
      have hd1 : wordDist S₁ (η.symm 1) (η.symm y) = 1 :=
        (hisom 1 y).trans ((hd_S₂ y).mpr hyS)
      obtain ⟨hne, hin⟩ := (wordDist_eq_one_iff_of_symm hS₁_cl hS₁_symm).mp hd1
      exact (hS₁_fin.sdiff (t := {1})).mem_toFinset.mpr
        ⟨hin, fun h ↦ hne (inv_mul_eq_one.mp h)⟩
    · intro y₁ _ y₂ _ heq
      exact η.symm.injective (mul_left_cancel heq)
    · intro x hx
      obtain ⟨hxS, hx1⟩ := (hS₁_fin.sdiff (t := {1})).mem_toFinset.mp hx
      have hne : η.symm 1 ≠ η.symm 1 * x := fun h ↦
        hx1 (mul_left_cancel (h.symm.trans (mul_one _).symm))
      have hmul : (η.symm 1)⁻¹ * (η.symm 1 * x) = x := by simp
      have hd1 : wordDist S₂ 1 (η (η.symm 1 * x)) = 1 := by
        have := (hisom 1 (η (η.symm 1 * x))).symm
        rw [η.symm_apply_apply] at this
        exact this.trans
          ((wordDist_eq_one_iff_of_symm hS₁_cl hS₁_symm).mpr ⟨hne, hmul.symm ▸ hxS⟩)
      have hyS : η (η.symm 1 * x) ∈ F₂ := by simpa [F₂, S₂] using (hd_S₂ _).mp hd1
      exact ⟨η (η.symm 1 * x), hyS, by simp⟩
  let F₁_pos := F₁.filter (fun z ↦ 0 < Multiplicative.toAdd z)
  let F₁_neg := F₁.filter (fun z ↦ Multiplicative.toAdd z < 0)
  have hdisj : Disjoint F₁_pos F₁_neg := Finset.disjoint_filter.mpr fun z _ hp hn ↦ by omega
  have hunion : F₁ = F₁_pos ∪ F₁_neg := by
    ext z; simp only [F₁_pos, F₁_neg, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hz ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hz1 : z ≠ 1 := ((hS₁_fin.sdiff (t := {1})).mem_toFinset.mp hz).2
    have hne0 : Multiplicative.toAdd z ≠ 0 := fun h ↦ hz1 (Multiplicative.toAdd.injective h)
    rcases lt_trichotomy (Multiplicative.toAdd z) 0 with hlt | heq | hgt
    · exact Or.inr ⟨hz, hlt⟩
    · exact absurd heq hne0
    · exact Or.inl ⟨hz, hgt⟩
  have heven : F₁_pos.card = F₁_neg.card := by
    refine Finset.card_bij (fun z _ ↦ z⁻¹) ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      obtain ⟨hzF, hpos⟩ := hz
      obtain ⟨hzS, hz1⟩ := (hS₁_fin.sdiff (t := {1})).mem_toFinset.mp hzF
      refine ⟨(hS₁_fin.sdiff (t := {1})).mem_toFinset.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [← hS₁_symm]; exact Set.mem_inv.mp (by simpa using hzS)
      · intro h; exact hz1 (inv_eq_one.mp h)
      · rw [toAdd_inv]; omega
    · intro z₁ _ z₂ _ heq; exact inv_injective heq
    · intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzF, hneg⟩ := hz
      obtain ⟨hzS, hz1⟩ := (hS₁_fin.sdiff (t := {1})).mem_toFinset.mp hzF
      refine ⟨z⁻¹, Finset.mem_filter.mpr ⟨(hS₁_fin.sdiff (t := {1})).mem_toFinset.mpr
        ⟨by rw [← hS₁_symm]; exact Set.mem_inv.mp (by simpa using hzS),
          fun h ↦ hz1 (inv_eq_one.mp h)⟩, by rw [toAdd_inv]; omega⟩, inv_inv z⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, ← heven] at hcard_eq
  omega

end Example20

end Papers.arxiv_1005_5569

end
