module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Lochmann,
   "Shared Rough and Quasi-Isometries of Groups", arXiv:1005.5569 (arXiv:1005.5569v1),
   https://arxiv.org/abs/1005.5569. Original paper copyright (c) 2010 Andreas Lochmann, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_1005_5569.ExponentialGrowth
public import Papers.arxiv_1005_5569.SharedIsometriesExamples
public import Papers.arxiv_1005_5569.OptimalFreeGroup

/-!
# Counterexamples for Confirmed Source Discrepancies (Sections 2, 4, and 5A)

This module formalizes genuine-carrier counterexamples on canonical types for four confirmed
mathematical errata in Andreas Lochmann's *"Shared Rough and Quasi-Isometries of Groups"*
(`arXiv:1005.5569v1`, `main.tex`) under standard Lean axioms (the counterexamples for
Theorem 29 live in `Papers.«arxiv-1005.5569».ErrataSemiShared`):

1. **Example 10 (`main.tex`, lines 409–416)**: the standard Schreier
   finite-index embedding `schreierF4ToF2 : FreeGroup (Fin 4) →* FreeGroup (Fin 2)` fails to be a
   rough isometry from `Cay(F₄, S₄)` to `Cay(F₂, S₂ ∪ π(S₄))`, witnessing unbounded word-metric
   distortion on `(x₀ x₁ x₀⁻¹ x₂)^n`.
2. **Example 18 (`main.tex`, lines 826–850)**:
   - On `G₀ = Multiplicative (ZMod 2)` and `H = Multiplicative ℤ` with nontrivial parity action
     `ex18CounterAlpha`, all stated hypotheses hold yet `G₀ ⋊ H ≃* ℤ × C₂` is abelian while its
     shared isometry group is non-abelian (`InvAction ℤ × C₂`).
   - On `ZSemiZErr` (`ℤ ⋊ ℤ`), the literal generating set `{y^{±1}, (x y)^{±1}}` is finite,
     symmetric, and symmetrically minimal, yet violates Bartholdi's square relation condition via
     `y^2 * ((x y)⁻¹)^2 = 1`.
3. **Example 24 (`main.tex`, lines 1028–1047)**:
   - On `FreeGroup (Fin 2)`, the literal `P = max R ‖h‖` construction fails for `g = a`,
     `h = a^8 b`, `R = 5`.
   - More generally, the one-sided formula `{g, g^{N_a} a, g^{N_b} b}` fails for all `N_a, N_b : ℕ`
     on `g = a b a⁻¹`, `h = b`, `R = 4`.
4. **Section 4 quotient-group remark (`main.tex`, lines 639–640)**:
   - On `G = Multiplicative (ℤ × ℤ)` with the infinite family `zzErrFamily` of finite symmetric
     generating sets `zzErrGenSet k = {±(1, 0), ±(2k, 1)}`, the doubling map `zzErrDouble` belongs
     to `UniformQuasiIsomSet G zzErrFamily 2 2 ⊆ UQIsom G zzErrFamily`, yet admits no uniform right
     inverse modulo `Iden G zzErrFamily`; hence its class in `UQIsomQuotient G zzErrFamily _` is
     not a unit and `UQIsom_𝔖(G) / Iden_𝔖(G)` fails to be a group in general.
-/

public section

namespace Papers.arxiv_1005_5569

open Group Metric
open scoped Pointwise

private lemma ofAdd_one_zpow_eq (x : Multiplicative ℤ) :
    (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x = x := by
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

private lemma zmodTwo_cases (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd 1 := by
  have h : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 := by
    generalize Multiplicative.toAdd x = z; revert z; decide
  exact h.imp (fun h0 ↦ Multiplicative.toAdd.injective h0)
    (fun h1 ↦ Multiplicative.toAdd.injective h1)

/-! ### Finite-Index Embedding `F₄ ↪ F₂` and `S₂ ∪ π(S₄)` (Example 10) -/

section Erratum1

/-- Standard Schreier finite-index embedding `F₄ →* F₂` sending the four basis generators to
`a^3`, `b`, `a b a⁻¹`, and `a^2 b a⁻²`. -/
def schreierF4ToF2 : FreeGroup (Fin 4) →* FreeGroup (Fin 2) :=
  FreeGroup.lift fun i ↦ match i with
    | 0 => FreeGroup.of 0 ^ 3
    | 1 => FreeGroup.of 1
    | 2 => FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹
    | 3 => FreeGroup.of 0 ^ 2 * FreeGroup.of 1 * (FreeGroup.of 0 ^ 2)⁻¹

lemma schreierF4ToF2_def :
    schreierF4ToF2 =
      FreeGroup.lift fun i : Fin 4 ↦ match i with
        | 0 => FreeGroup.of 0 ^ 3
        | 1 => FreeGroup.of 1
        | 2 => FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹
        | 3 => FreeGroup.of 0 ^ 2 * FreeGroup.of 1 * (FreeGroup.of 0 ^ 2)⁻¹ := by
  rfl

@[simp] lemma schreierF4ToF2_of_zero :
    schreierF4ToF2 (FreeGroup.of 0) = FreeGroup.of 0 ^ 3 := by
  simp [schreierF4ToF2_def]

@[simp] lemma schreierF4ToF2_of_one :
    schreierF4ToF2 (FreeGroup.of 1) = FreeGroup.of 1 := by
  simp [schreierF4ToF2_def]

@[simp] lemma schreierF4ToF2_of_two :
    schreierF4ToF2 (FreeGroup.of 2) = FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ := by
  simp [schreierF4ToF2_def]

@[simp] lemma schreierF4ToF2_of_three :
    schreierF4ToF2 (FreeGroup.of 3) =
      FreeGroup.of 0 ^ 2 * FreeGroup.of 1 * (FreeGroup.of 0 ^ 2)⁻¹ := by
  simp [schreierF4ToF2_def]

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by revert i; decide
private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
private lemma zmod3_cases (k : ZMod 3) : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide

private def schreierCosetRep (k : ZMod 3) : FreeGroup (Fin 2) :=
  if k = 0 then 1 else if k = 1 then FreeGroup.of 0 else FreeGroup.of 0 ^ 2

private lemma schreierCosetRep_zero : schreierCosetRep 0 = 1 := by simp [schreierCosetRep]
private lemma schreierCosetRep_one : schreierCosetRep 1 = FreeGroup.of 0 := by
  simp [schreierCosetRep]
private lemma schreierCosetRep_two : schreierCosetRep 2 = FreeGroup.of 0 ^ 2 := by
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  simp [schreierCosetRep, h20, h21]

private lemma schreier_step_mem_range (i : Fin 2) (k : ZMod 3) :
    schreierCosetRep k * FreeGroup.of i *
      (schreierCosetRep (k + Multiplicative.toAdd (Group.f2ModThreeHom (FreeGroup.of i))))⁻¹ ∈
        schreierF4ToF2.range := by
  rcases fin2_cases i with rfl | rfl
  · rw [Group.f2ModThreeHom_of_zero, toAdd_ofAdd]
    rcases zmod3_cases k with rfl | rfl | rfl
    · rw [show (0 : ZMod 3) + 1 = 1 by decide, schreierCosetRep_zero, schreierCosetRep_one,
        one_mul, mul_inv_cancel]; exact Subgroup.one_mem _
    · rw [show (1 : ZMod 3) + 1 = 2 by decide, schreierCosetRep_one, schreierCosetRep_two,
        ← pow_two, mul_inv_cancel]; exact Subgroup.one_mem _
    · rw [show (2 : ZMod 3) + 1 = 0 by decide, schreierCosetRep_two, schreierCosetRep_zero,
        inv_one, mul_one, ← pow_succ]
      exact ⟨FreeGroup.of 0, schreierF4ToF2_of_zero⟩
  · rw [Group.f2ModThreeHom_of_one, toAdd_one, add_zero]
    rcases zmod3_cases k with rfl | rfl | rfl
    · rw [schreierCosetRep_zero, one_mul, inv_one, mul_one]
      exact ⟨FreeGroup.of 1, schreierF4ToF2_of_one⟩
    · rw [schreierCosetRep_one]; exact ⟨FreeGroup.of 2, schreierF4ToF2_of_two⟩
    · rw [schreierCosetRep_two]; exact ⟨FreeGroup.of 3, schreierF4ToF2_of_three⟩

/-- The image of `schreierF4ToF2` equals the index-three kernel `Group.f2ModThreeKer`. -/
theorem schreierF4ToF2_range_eq : schreierF4ToF2.range = Group.f2ModThreeKer := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    induction w using FreeGroup.induction_on with
    | one => simp
    | of i =>
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · rw [Group.mem_f2ModThreeKer_iff, schreierF4ToF2_of_zero, map_pow,
          Group.f2ModThreeHom_of_zero]; decide
      · rw [Group.mem_f2ModThreeKer_iff, schreierF4ToF2_of_one, Group.f2ModThreeHom_of_one]
      · rw [Group.mem_f2ModThreeKer_iff, schreierF4ToF2_of_two, map_mul, map_mul, map_inv,
          Group.f2ModThreeHom_of_zero, Group.f2ModThreeHom_of_one]; decide
      · rw [Group.mem_f2ModThreeKer_iff, schreierF4ToF2_of_three, map_mul, map_mul, map_inv,
          map_pow, Group.f2ModThreeHom_of_zero, Group.f2ModThreeHom_of_one]; decide
    | inv_of _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
    | mul _ _ ihu ihv => rw [map_mul]; exact Subgroup.mul_mem _ ihu ihv
  · intro w hw
    have hreid : ∀ u : FreeGroup (Fin 2), ∀ k : ZMod 3,
        schreierCosetRep k * u *
          (schreierCosetRep (k + Multiplicative.toAdd (Group.f2ModThreeHom u)))⁻¹ ∈
            schreierF4ToF2.range := by
      intro u
      induction u using FreeGroup.induction_on with
      | one =>
        intro k; simp only [map_one, toAdd_one, add_zero, mul_one, mul_inv_cancel]
        exact Subgroup.one_mem _
      | of i => exact schreier_step_mem_range i
      | inv_of i =>
        intro k
        let k' : ZMod 3 := k + Multiplicative.toAdd (Group.f2ModThreeHom (FreeGroup.of i)⁻¹)
        have hk : k' + Multiplicative.toAdd (Group.f2ModThreeHom (FreeGroup.of i)) = k := by
          simp only [k', map_inv, toAdd_inv]; ring
        have hstep := schreierF4ToF2.range.inv_mem (schreier_step_mem_range i k')
        rw [hk] at hstep
        have heq : (schreierCosetRep k' * FreeGroup.of i * (schreierCosetRep k)⁻¹)⁻¹ =
            schreierCosetRep k * (FreeGroup.of i)⁻¹ * (schreierCosetRep k')⁻¹ := by group
        rwa [heq] at hstep
      | mul u v ihu ihv =>
        intro k
        have hmul := schreierF4ToF2.range.mul_mem (ihu k)
          (ihv (k + Multiplicative.toAdd (Group.f2ModThreeHom u)))
        have heq : (schreierCosetRep k * u *
            (schreierCosetRep (k + Multiplicative.toAdd (Group.f2ModThreeHom u)))⁻¹) *
            (schreierCosetRep (k + Multiplicative.toAdd (Group.f2ModThreeHom u)) * v *
              (schreierCosetRep (k + Multiplicative.toAdd (Group.f2ModThreeHom u) +
                Multiplicative.toAdd (Group.f2ModThreeHom v)))⁻¹) =
            schreierCosetRep k * (u * v) *
              (schreierCosetRep (k + Multiplicative.toAdd (Group.f2ModThreeHom (u * v))))⁻¹ := by
          rw [map_mul, toAdd_mul, add_assoc]; group
        rwa [heq] at hmul
    have hw0 : Group.f2ModThreeHom w = 1 := (Group.mem_f2ModThreeKer_iff w).mp hw
    simpa [hw0, schreierCosetRep_zero] using hreid w 0

/-- The Schreier embedding `schreierF4ToF2 : FreeGroup (Fin 4) →* FreeGroup (Fin 2)` is
injective. -/
theorem schreierF4ToF2_injective : Function.Injective schreierF4ToF2 := by
  classical
  have hFG : Group.FG Group.f2ModThreeKer :=
    (fg_iff_fg_of_finiteIndex Group.f2ModThreeKer).mp inferInstance
  have : Finite (IsFreeGroup.Generators Group.f2ModThreeKer) := IsFreeGroup.finite_generators
  have hcard : Nat.card (IsFreeGroup.Generators Group.f2ModThreeKer) = Nat.card (Fin 4) := by
    rw [← IsFreeGroup.rank_eq_card_generators Group.f2ModThreeKer, Group.rank_f2ModThreeKer,
      Nat.card_fin]
  obtain ⟨σ⟩ := Finite.card_eq.mp hcard
  let e : Group.f2ModThreeKer ≃* FreeGroup (Fin 4) :=
    (IsFreeGroup.toFreeGroup Group.f2ModThreeKer).trans (FreeGroup.freeGroupCongr σ)
  let ψ : FreeGroup (Fin 4) →* FreeGroup (Fin 4) :=
    e.toMonoidHom.comp
      ((MulEquiv.subgroupCongr schreierF4ToF2_range_eq).toMonoidHom.comp
        schreierF4ToF2.rangeRestrict)
  have hψ_inj : Function.Injective ψ :=
    Group.IsHopfian.injective_of_surjective
      (e.surjective.comp ((MulEquiv.subgroupCongr schreierF4ToF2_range_eq).surjective.comp
        schreierF4ToF2.rangeRestrict_surjective))
  intro x y hxy
  apply hψ_inj
  have hrr : schreierF4ToF2.rangeRestrict x = schreierF4ToF2.rangeRestrict y := Subtype.ext hxy
  change e (MulEquiv.subgroupCongr schreierF4ToF2_range_eq (schreierF4ToF2.rangeRestrict x)) =
    e (MulEquiv.subgroupCongr schreierF4ToF2_range_eq (schreierF4ToF2.rangeRestrict y))
  rw [hrr]

/-- The image of `schreierF4ToF2` has index `3` in `FreeGroup (Fin 2)`. -/
theorem schreierF4ToF2_range_index : schreierF4ToF2.range.index = 3 := by
  rw [schreierF4ToF2_range_eq, Group.index_f2ModThreeKer]

/-- The image of `schreierF4ToF2` has finite index in `FreeGroup (Fin 2)`. -/
theorem schreierF4ToF2_range_finiteIndex : schreierF4ToF2.range.FiniteIndex := by
  rw [schreierF4ToF2_range_eq]; exact Group.instFiniteIndexF2ModThreeKer

/-- The union generating set `S₂ ∪ π(S₄)` on `FreeGroup (Fin 2)` for `π = schreierF4ToF2`. -/
def schreierUnionGenSet : Set (FreeGroup (Fin 2)) :=
  (FreeGroup.stdGenFinset (Fin 2) : Set (FreeGroup (Fin 2))) ∪
    (schreierF4ToF2 '' (FreeGroup.stdGenFinset (Fin 4) : Set (FreeGroup (Fin 4))))

lemma schreierUnionGenSet_def :
    schreierUnionGenSet =
      (FreeGroup.stdGenFinset (Fin 2) : Set (FreeGroup (Fin 2))) ∪
        (schreierF4ToF2 '' (FreeGroup.stdGenFinset (Fin 4) : Set (FreeGroup (Fin 4)))) := by
  rfl

/-- `schreierUnionGenSet` generates `FreeGroup (Fin 2)`. -/
theorem closure_schreierUnionGenSet_eq_top : Subgroup.closure schreierUnionGenSet = ⊤ :=
  top_unique ((FreeGroup.closure_stdGenFinset_eq_top (Fin 2)).symm.le.trans
    (Subgroup.closure_mono Set.subset_union_left))

/-- `schreierUnionGenSet` is finite. -/
theorem schreierUnionGenSet_finite : schreierUnionGenSet.Finite :=
  (FreeGroup.stdGenFinset (Fin 2)).finite_toSet.union
    ((FreeGroup.stdGenFinset (Fin 4)).finite_toSet.image schreierF4ToF2)

private lemma reduce_schreierWitness_pow (n : ℕ) :
    FreeGroup.reduce
        (List.replicate n ([(0, true), (1, true), (0, false), (2, true)] :
          List (Fin 4 × Bool))).flatten =
      (List.replicate n ([(0, true), (1, true), (0, false), (2, true)] :
        List (Fin 4 × Bool))).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    have hs4 : FreeGroup.reduce (((2 : Fin 4), true) ::
        (List.replicate n ([(0, true), (1, true), (0, false), (2, true)] :
          List (Fin 4 × Bool))).flatten) =
        ((2 : Fin 4), true) ::
          (List.replicate n ([(0, true), (1, true), (0, false), (2, true)] :
            List (Fin 4 × Bool))).flatten := by
      rw [FreeGroup.reduce.cons, ih]
      cases n with
      | zero => rfl
      | succ m => rw [List.replicate_succ, List.flatten_cons]; simp
    have hs3 : FreeGroup.reduce (((0 : Fin 4), false) :: (2, true) ::
        (List.replicate n ([(0, true), (1, true), (0, false), (2, true)] :
          List (Fin 4 × Bool))).flatten) =
        ((0 : Fin 4), false) :: (2, true) ::
          (List.replicate n ([(0, true), (1, true), (0, false), (2, true)] :
            List (Fin 4 × Bool))).flatten := by
      rw [FreeGroup.reduce.cons, hs4]; simp
    have hs2 : FreeGroup.reduce (((1 : Fin 4), true) :: (0, false) :: (2, true) ::
        (List.replicate n ([(0, true), (1, true), (0, false), (2, true)] :
          List (Fin 4 × Bool))).flatten) =
        ((1 : Fin 4), true) :: (0, false) :: (2, true) ::
          (List.replicate n ([(0, true), (1, true), (0, false), (2, true)] :
            List (Fin 4 × Bool))).flatten := by
      rw [FreeGroup.reduce.cons, hs3]; simp
    change FreeGroup.reduce (((0 : Fin 4), true) :: (1, true) :: (0, false) :: (2, true) ::
        (List.replicate n ([(0, true), (1, true), (0, false), (2, true)] :
          List (Fin 4 × Bool))).flatten) =
      ((0 : Fin 4), true) :: (1, true) :: (0, false) :: (2, true) ::
        (List.replicate n ([(0, true), (1, true), (0, false), (2, true)] :
          List (Fin 4 × Bool))).flatten
    rw [FreeGroup.reduce.cons, hs2]; simp

private lemma wordLength_schreierWitness_pow (n : ℕ) :
    let u : FreeGroup (Fin 4) :=
      FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 2
    wordLength (FreeGroup.stdGenFinset (Fin 4) : Set (FreeGroup (Fin 4))) (u ^ n) = 4 * n := by
  intro u
  let L : List (Fin 4 × Bool) := [(0, true), (1, true), (0, false), (2, true)]
  have hpow : ∀ m : ℕ, u ^ m = FreeGroup.mk (List.replicate m L).flatten := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', ih, show u = FreeGroup.mk L from rfl, List.replicate_succ,
        List.flatten_cons, ← FreeGroup.mul_mk]
  rw [FreeGroup.wordLength_stdGenFinset, hpow n, FreeGroup.toWord_mk]
  dsimp only [L]
  rw [reduce_schreierWitness_pow n]
  clear hpow
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]; simp; omega

private lemma mem_symmUnit_pow_mul {G : Type*} [Group G] {S : Set G} {k : ℕ} {v : G}
    (hv : v ∈ symmUnit S ^ k) (n : ℕ) : v ^ n ∈ symmUnit S ^ (k * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_succ, pow_add]; exact Set.mul_mem_mul ih hv

private lemma wordLength_image_schreierWitness_pow (n : ℕ) :
    let u : FreeGroup (Fin 4) :=
      FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 2
    wordLength schreierUnionGenSet (schreierF4ToF2 (u ^ n)) ≤ 2 * n + 2 := by
  intro u
  let a : FreeGroup (Fin 2) := FreeGroup.of 0
  let v : FreeGroup (Fin 2) :=
    schreierF4ToF2 (FreeGroup.of 3) * schreierF4ToF2 (FreeGroup.of 1)
  have hstep : schreierF4ToF2 u = a * v * a⁻¹ := by
    simp only [u, v, a, map_mul, map_inv, schreierF4ToF2_of_zero, schreierF4ToF2_of_one,
      schreierF4ToF2_of_two, schreierF4ToF2_of_three]; group
  have hpow : schreierF4ToF2 (u ^ n) = a * v ^ n * a⁻¹ := by
    rw [map_pow, hstep]; clear hstep
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, ih]; group
  have ha_mem : a ∈ symmUnit schreierUnionGenSet :=
    subset_symmUnit _ (Or.inl (Finset.mem_coe.mpr (FreeGroup.mem_stdGenFinset_iff.mpr ⟨0, rfl⟩)))
  have hv3 : schreierF4ToF2 (FreeGroup.of 3) ∈ symmUnit schreierUnionGenSet :=
    subset_symmUnit _ (Or.inr ⟨FreeGroup.of 3,
      Finset.mem_coe.mpr (FreeGroup.mem_stdGenFinset_iff.mpr ⟨3, rfl⟩), rfl⟩)
  have hv1 : schreierF4ToF2 (FreeGroup.of 1) ∈ symmUnit schreierUnionGenSet :=
    subset_symmUnit _ (Or.inr ⟨FreeGroup.of 1,
      Finset.mem_coe.mpr (FreeGroup.mem_stdGenFinset_iff.mpr ⟨1, rfl⟩), rfl⟩)
  have hv_mem : v ∈ symmUnit schreierUnionGenSet ^ 2 := by
    rw [pow_two]; exact Set.mul_mem_mul hv3 hv1
  have hmem : a * v ^ n * a⁻¹ ∈ symmUnit schreierUnionGenSet ^ (2 * n + 2) := by
    rw [show 2 * n + 2 = 1 + 2 * n + 1 by omega, pow_add, pow_add, pow_one]
    exact Set.mul_mem_mul (Set.mul_mem_mul ha_mem (mem_symmUnit_pow_mul hv_mem n))
      (inv_mem_symmUnit_of_mem ha_mem)
  exact hpow ▸ wordLength_le_of_mem_symmUnit_pow hmem

/-- Counterexample to Example 10: `schreierF4ToF2` is not an
`ε`-rough isometry from `Cay(F₄, S₄)` to `Cay(F₂, S₂ ∪ π(S₄))` for any `ε : ℝ`. -/
theorem not_isRoughIsometry_schreierF4ToF2 :
    ¬ ∃ ε : ℝ,
      @IsRoughIsometry
        (WithWordDist (FreeGroup.stdGenFinset (Fin 4) : Set (FreeGroup (Fin 4))))
        (WithWordDist schreierUnionGenSet)
        (metricSpaceWithWordDist
          (FreeGroup.closure_stdGenFinset_eq_top (Fin 4))).toPseudoMetricSpace
        (metricSpaceWithWordDist closure_schreierUnionGenSet_eq_top).toPseudoMetricSpace
        ε (fun x ↦ .ofGroup (schreierF4ToF2 x.toGroup)) := by
  rintro ⟨ε, hε⟩
  have : Fact (Subgroup.closure (FreeGroup.stdGenFinset (Fin 4) : Set (FreeGroup (Fin 4))) = ⊤) :=
    ⟨FreeGroup.closure_stdGenFinset_eq_top (Fin 4)⟩
  have : Fact (Subgroup.closure schreierUnionGenSet = ⊤) := ⟨closure_schreierUnionGenSet_eq_top⟩
  let u : FreeGroup (Fin 4) :=
    FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 2
  let n : ℕ := Nat.ceil ε + 3
  have hlo := hε.isRoughIsometricEmbedding.le_dist (.ofGroup 1) (.ofGroup (u ^ n))
  simp only [dist_withWordDist, wordDist_def, inv_one, one_mul, map_one] at hlo
  have h2R : (wordLength schreierUnionGenSet (schreierF4ToF2 (u ^ n)) : ℝ) ≤
      2 * (n : ℝ) + 2 := by
    exact_mod_cast wordLength_image_schreierWitness_pow n
  have h4R : (wordLength (FreeGroup.stdGenFinset (Fin 4) : Set (FreeGroup (Fin 4))) (u ^ n) : ℝ) =
      4 * (n : ℝ) := by
    exact_mod_cast wordLength_schreierWitness_pow n
  have hceil : ε ≤ (Nat.ceil ε : ℝ) := Nat.le_ceil ε
  have hnR : (n : ℝ) = (Nat.ceil ε : ℝ) + 3 := by push_cast [n]; rfl
  linarith

end Erratum1

/-! ### Inverting Semidirect Products `G₀ ⋊ H` (Example 18) -/

section Erratum2

private lemma invMulAut_zmodTwo_eq_one (a : Multiplicative (ZMod 2)) :
    invMulAut (Multiplicative (ZMod 2)) a = 1 := by
  ext x
  rcases zmodTwo_cases a with rfl | rfl
  · simp
  · rw [invMulAut_apply_ofAdd_one]
    rcases zmodTwo_cases x with rfl | rfl <;> decide

/-- Nontrivial parity homomorphism `Multiplicative ℤ →* Multiplicative (ZMod 2)`. -/
def ex18CounterAlpha : Multiplicative ℤ →* Multiplicative (ZMod 2) where
  toFun n := Multiplicative.ofAdd ((Multiplicative.toAdd n : ℤ) : ZMod 2)
  map_one' := by simp
  map_mul' a b := by simp [toAdd_mul]

lemma ex18CounterAlpha_def :
    ex18CounterAlpha =
      { toFun := fun n ↦ Multiplicative.ofAdd ((Multiplicative.toAdd n : ℤ) : ZMod 2)
        map_one' := by simp
        map_mul' := fun a b ↦ by simp [toAdd_mul] } := by
  rfl

@[simp] lemma ex18CounterAlpha_apply (n : Multiplicative ℤ) :
    ex18CounterAlpha n = Multiplicative.ofAdd ((Multiplicative.toAdd n : ℤ) : ZMod 2) := by
  rfl

/-- `ex18CounterAlpha` is nontrivial. -/
theorem ex18CounterAlpha_ne_one : ex18CounterAlpha ≠ 1 := by
  intro h
  have h1 := congrArg (fun f : Multiplicative ℤ →* Multiplicative (ZMod 2) ↦
    f (Multiplicative.ofAdd 1)) h
  revert h1; decide

/-- Counterexample group `C₂ ⋊ ℤ` for the general claim in Example 18. -/
abbrev Ex18CounterGroup : Type :=
  SemidirectProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)
    ((invMulAut (Multiplicative (ZMod 2))).comp ex18CounterAlpha)

/-- Canonical isomorphism `Ex18CounterGroup ≃* (Multiplicative ℤ × Multiplicative (ZMod 2))`. -/
def ex18CounterGroupMulEquiv :
    Ex18CounterGroup ≃* (Multiplicative ℤ × Multiplicative (ZMod 2)) where
  toFun p := (p.right, p.left)
  invFun q := ⟨q.2, q.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' p q := by
    ext
    · simp [SemidirectProduct.mul_right]
    · simp [SemidirectProduct.mul_left, invMulAut_zmodTwo_eq_one]

/-- `Ex18CounterGroup` is abelian. -/
theorem isMulCommutative_ex18CounterGroup : IsMulCommutative Ex18CounterGroup :=
  ⟨⟨fun a b ↦ ex18CounterGroupMulEquiv.injective (by simp [mul_comm])⟩⟩

/-- Verification that `(G₀ = C₂, H = ℤ, α = ex18CounterAlpha)` satisfies all hypotheses of the
semidirect construction in Example 18. -/
theorem ex18Counter_hypotheses :
    Subgroup.closure ({Multiplicative.ofAdd (1 : ZMod 2)} : Set (Multiplicative (ZMod 2))) = ⊤ ∧
      intSymmetricGenSet ∈ symmGenFamilies (Multiplicative ℤ) ∧
      (∀ s ∈ intSymmetricGenSet, ∀ t ∈ intSymmetricGenSet, s ≠ t → s ≠ t⁻¹ →
        t⁻¹ * s * t ≠ s ∧ t⁻¹ * s * t ≠ s⁻¹ ∧ s ^ 2 * t ^ 2 ≠ 1) ∧
      (Multiplicative.ofAdd (1 : ℤ) ∈ intSymmetricGenSet ∧
        (Multiplicative.ofAdd (1 : ℤ)) ^ 4 ≠ 1) ∧
      ex18CounterAlpha ≠ 1 := by
  refine ⟨?_, ?_, ?_, ⟨mem_intSymmetricGenSet.mpr (Or.inl rfl), ?_⟩, ex18CounterAlpha_ne_one⟩
  · rw [eq_top_iff]; rintro x -
    rcases zmodTwo_cases x with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Set.mem_singleton _)
  · exact mem_symmGenFamilies_iff.mpr
      ⟨isSymmetricGeneratingSet_intSymmetricGenSet.closure_eq_top, intSymmetricGenSet_finite,
        isSymmetricGeneratingSet_intSymmetricGenSet.inv_eq⟩
  · intro s hs t ht hst hsti
    rw [mem_intSymmetricGenSet] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact absurd rfl hst
    · exfalso; apply hsti; ext; simp
    · exfalso; apply hsti; ext; simp
    · exact absurd rfl hst
  · intro h; have h4 := congrArg Multiplicative.toAdd h; simp [toAdd_pow] at h4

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

private lemma image_mem_symmGenFamilies_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {S : Set G} (hS : S ∈ symmGenFamilies G) :
    e '' S ∈ symmGenFamilies H := by
  obtain ⟨hS_cl, hS_fin, hS_symm⟩ := mem_symmGenFamilies_iff.mp hS
  refine mem_symmGenFamilies_iff.mpr ⟨?_, hS_fin.image e, ?_⟩
  · change Subgroup.closure (e.toMonoidHom '' S) = ⊤
    rw [← MonoidHom.map_closure, hS_cl, Subgroup.map_top_of_surjective _ e.surjective]
  · ext u; simp only [Set.mem_inv, Set.mem_image]
    refine ⟨fun ⟨x, hx, hxu⟩ ↦ ⟨x⁻¹, ?_, by rw [map_inv, hxu, inv_inv]⟩,
      fun ⟨x, hx, hxu⟩ ↦ ⟨x⁻¹, ?_, by rw [map_inv, hxu]⟩⟩ <;>
      · rw [← hS_symm]; simpa using hx

private def sharedIsomSubgroupMulEquivOfMulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    SharedIsomSubgroup G (symmGenFamilies G) ≃* SharedIsomSubgroup H (symmGenFamilies H) :=
  sharedIsomSubgroup_mulEquiv_of_isometry_family e.toEquiv
    (fun S hS ↦ ⟨e '' S, image_mem_symmGenFamilies_of_mulEquiv e hS, fun x y ↦ by
      rw [wordDist_def, wordDist_def]
      congr 1
      simpa using wordLength_image_mulEquiv e (mem_symmGenFamilies_iff.mp hS).1 (x⁻¹ * y)⟩)
    (fun S hS ↦ ⟨e.symm '' S, image_mem_symmGenFamilies_of_mulEquiv e.symm hS, fun x y ↦ by
      rw [wordDist_def, wordDist_def]
      congr 1
      simpa using wordLength_image_mulEquiv e.symm (mem_symmGenFamilies_iff.mp hS).1 (x⁻¹ * y)⟩)

/-- The shared isometry group of `Ex18CounterGroup` is isomorphic to
`InvAction (Multiplicative ℤ) × Multiplicative (ZMod 2)`. -/
noncomputable def ex18Counter_sharedIsomMulEquiv :
    SharedIsomSubgroup Ex18CounterGroup (symmGenFamilies Ex18CounterGroup) ≃*
      (InvAction (Multiplicative ℤ) × Multiplicative (ZMod 2)) :=
  (sharedIsomSubgroupMulEquivOfMulEquiv ex18CounterGroupMulEquiv).trans
    ex20_G3_sharedIsomMulEquiv

/-- Counterexample to Example 18 (general semidirect claim):
`SharedIsomSubgroup Ex18CounterGroup (symmGenFamilies Ex18CounterGroup)` is non-abelian while
`Ex18CounterGroup` is abelian. -/
theorem ex18Counter_sharedIsomSubgroup_not_mulEquiv :
    ¬ Nonempty (SharedIsomSubgroup Ex18CounterGroup (symmGenFamilies Ex18CounterGroup) ≃*
      Ex18CounterGroup) := by
  rintro ⟨ψ⟩
  let φ : (InvAction (Multiplicative ℤ) × Multiplicative (ZMod 2)) ≃* Ex18CounterGroup :=
    ex18Counter_sharedIsomMulEquiv.symm.trans ψ
  let a : InvAction (Multiplicative ℤ) × Multiplicative (ZMod 2) :=
    (⟨Multiplicative.ofAdd 1, 1⟩, 1)
  let b : InvAction (Multiplicative ℤ) × Multiplicative (ZMod 2) :=
    (⟨1, Multiplicative.ofAdd 1⟩, 1)
  have hcomm : a * b = b * a := by
    apply φ.injective
    rw [map_mul, map_mul]
    have : IsMulCommutative Ex18CounterGroup := isMulCommutative_ex18CounterGroup
    exact mul_comm' (φ a) (φ b)
  have hl := congrArg (fun p : InvAction (Multiplicative ℤ) × Multiplicative (ZMod 2) ↦
    Multiplicative.toAdd p.1.left) hcomm
  simp [a, b, SemidirectProduct.mul_left] at hl

/-- Parity-controlled inversion action `Multiplicative ℤ →* MulAut (Multiplicative ℤ)` for the
`ℤ ⋊ ℤ` counterexample to Example 18. -/
def evenOddInvAutErr : Multiplicative ℤ →* MulAut (Multiplicative ℤ) :=
  (invMulAut (Multiplicative ℤ)).comp ex18CounterAlpha

lemma evenOddInvAutErr_def :
    evenOddInvAutErr = (invMulAut (Multiplicative ℤ)).comp ex18CounterAlpha := by
  rfl

@[simp] lemma evenOddInvAutErr_apply (n x : Multiplicative ℤ) :
    evenOddInvAutErr n x = invMulAut (Multiplicative ℤ) (ex18CounterAlpha n) x := by
  rfl

/-- Semidirect product `ℤ ⋊ ℤ = ⟨x, y | x^y = x⁻¹⟩` witnessing the failure of the literal
generating set in Example 18. -/
abbrev ZSemiZErr : Type :=
  SemidirectProduct (Multiplicative ℤ) (Multiplicative ℤ) evenOddInvAutErr

/-- Left-factor generator `x` in `ZSemiZErr`. -/
def zSemiZXErr : ZSemiZErr := SemidirectProduct.inl (Multiplicative.ofAdd 1)

/-- Right-factor generator `y` in `ZSemiZErr`. -/
def zSemiZYErr : ZSemiZErr := SemidirectProduct.inr (Multiplicative.ofAdd 1)

lemma zSemiZXErr_def : zSemiZXErr = SemidirectProduct.inl (Multiplicative.ofAdd 1) := by rfl
lemma zSemiZYErr_def : zSemiZYErr = SemidirectProduct.inr (Multiplicative.ofAdd 1) := by rfl

/-- The literal symmetric generating set `{y^{±1}, (x y)^{±1}}` on `ZSemiZErr`. -/
def zSemiZLiteralGenSet : Set ZSemiZErr :=
  {zSemiZYErr, zSemiZYErr⁻¹, zSemiZXErr * zSemiZYErr, (zSemiZXErr * zSemiZYErr)⁻¹}

lemma zSemiZLiteralGenSet_def :
    zSemiZLiteralGenSet =
      {zSemiZYErr, zSemiZYErr⁻¹, zSemiZXErr * zSemiZYErr, (zSemiZXErr * zSemiZYErr)⁻¹} := by
  rfl

@[simp, grind =] lemma mem_zSemiZLiteralGenSet_iff {p : ZSemiZErr} :
    p ∈ zSemiZLiteralGenSet ↔
      p = zSemiZYErr ∨ p = zSemiZYErr⁻¹ ∨
        p = zSemiZXErr * zSemiZYErr ∨ p = (zSemiZXErr * zSemiZYErr)⁻¹ := by
  simp [zSemiZLiteralGenSet_def]

/-- `zSemiZLiteralGenSet` is a finite symmetric generating set of `ZSemiZErr`. -/
theorem zSemiZLiteralGenSet_mem_symmGenFamilies :
    zSemiZLiteralGenSet ∈ symmGenFamilies ZSemiZErr := by
  refine mem_symmGenFamilies_iff.mpr ⟨?_, (((Set.finite_singleton _).insert _).insert _).insert _,
    ?_⟩
  · rw [eq_top_iff]
    rintro ⟨x, b⟩ -
    have hy : zSemiZYErr ∈ Subgroup.closure zSemiZLiteralGenSet :=
      Subgroup.subset_closure (mem_zSemiZLiteralGenSet_iff.mpr (Or.inl rfl))
    have hxy : zSemiZXErr * zSemiZYErr ∈ Subgroup.closure zSemiZLiteralGenSet :=
      Subgroup.subset_closure (mem_zSemiZLiteralGenSet_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))
    have hx1 : zSemiZXErr ∈ Subgroup.closure zSemiZLiteralGenSet := by
      have heq : (zSemiZXErr * zSemiZYErr) * zSemiZYErr⁻¹ = zSemiZXErr := by simp
      exact heq ▸ Subgroup.mul_mem _ hxy (Subgroup.inv_mem _ hy)
    have hinl : SemidirectProduct.inl x ∈ Subgroup.closure zSemiZLiteralGenSet := by
      have hpow' : zSemiZXErr ^ Multiplicative.toAdd x = SemidirectProduct.inl x := by
        rw [zSemiZXErr_def, ← map_zpow, ofAdd_one_zpow_eq x]
      exact hpow' ▸ Subgroup.zpow_mem _ hx1 (Multiplicative.toAdd x)
    have hinr : SemidirectProduct.inr b ∈ Subgroup.closure zSemiZLiteralGenSet := by
      have hpow' : zSemiZYErr ^ Multiplicative.toAdd b = SemidirectProduct.inr b := by
        rw [zSemiZYErr_def, ← map_zpow, ofAdd_one_zpow_eq b]
      exact hpow' ▸ Subgroup.zpow_mem _ hy (Multiplicative.toAdd b)
    exact (SemidirectProduct.mk_eq_inl_mul_inr b x).symm ▸ Subgroup.mul_mem _ hinl hinr
  · ext u; simp only [Set.mem_inv, mem_zSemiZLiteralGenSet_iff]
    constructor
    · rintro (h | h | h | h) <;>
        (have hi := congrArg Inv.inv h; simp only [inv_inv] at hi; simp [hi])
    · rintro (rfl | rfl | rfl | rfl) <;> simp

private lemma intCast_zmod2_evenOddInvAutErr (n x : Multiplicative ℤ) :
    ((Multiplicative.toAdd (evenOddInvAutErr n x) : ℤ) : ZMod 2) =
      ((Multiplicative.toAdd x : ℤ) : ZMod 2) := by
  rw [evenOddInvAutErr_apply]
  rcases zmodTwo_cases (ex18CounterAlpha n) with h | h
  · rw [h, invMulAut_apply_one]
  · rw [h, invMulAut_apply_ofAdd_one, toAdd_inv, Int.cast_neg]; exact CharTwo.neg_eq _

private def zSemiZLeftMod2 : ZSemiZErr →* Multiplicative (ZMod 2) where
  toFun p := Multiplicative.ofAdd ((Multiplicative.toAdd p.left : ℤ) : ZMod 2)
  map_one' := by simp
  map_mul' p q := by
    rw [SemidirectProduct.mul_left, toAdd_mul, Int.cast_add, intCast_zmod2_evenOddInvAutErr,
      ← ofAdd_add]

private def zSemiZDiagMod2 : ZSemiZErr →* Multiplicative (ZMod 2) where
  toFun p := Multiplicative.ofAdd (((Multiplicative.toAdd p.left : ℤ) : ZMod 2) +
    ((Multiplicative.toAdd p.right : ℤ) : ZMod 2))
  map_one' := by simp
  map_mul' p q := by
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul, toAdd_mul, Int.cast_add,
      Int.cast_add, intCast_zmod2_evenOddInvAutErr, ← ofAdd_add]
    congr 1; ring

/-- `zSemiZLiteralGenSet` is symmetrically minimal: no proper symmetric subset generates
`ZSemiZErr`. -/
theorem zSemiZLiteralGenSet_symm_minimal :
    ∀ T ⊆ zSemiZLiteralGenSet, T⁻¹ = T → Subgroup.closure T = ⊤ → T = zSemiZLiteralGenSet := by
  intro T hTsub hTsymm hTcl
  have hdiag_xy : zSemiZDiagMod2 (zSemiZXErr * zSemiZYErr) = 1 := by
    rw [map_mul]
    simp only [zSemiZDiagMod2, zSemiZXErr_def, zSemiZYErr_def, MonoidHom.coe_mk, OneHom.coe_mk,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, toAdd_one, toAdd_ofAdd, Int.cast_zero, Int.cast_one, add_zero,
      zero_add, ← ofAdd_add]
    decide
  have hleft_y : zSemiZLeftMod2 zSemiZYErr = 1 := by
    simp [zSemiZLeftMod2, zSemiZYErr_def]
  have hy_mem : zSemiZYErr ∈ T := by
    by_contra hy_nmem
    have hyi_nmem : zSemiZYErr⁻¹ ∉ T := fun h ↦
      hy_nmem (hTsymm ▸ Set.mem_inv.mpr (by simpa using h))
    have hle : Subgroup.closure T ≤ zSemiZDiagMod2.ker := by
      rw [Subgroup.closure_le]
      intro u hu
      rcases mem_zSemiZLiteralGenSet_iff.mp (hTsub hu) with rfl | rfl | rfl | rfl
      · exact absurd hu hy_nmem
      · exact absurd hu hyi_nmem
      · exact hdiag_xy
      · exact zSemiZDiagMod2.ker.inv_mem hdiag_xy
    have hmem_y : zSemiZYErr ∈ zSemiZDiagMod2.ker := hle (hTcl ▸ Subgroup.mem_top _)
    simp only [MonoidHom.mem_ker, zSemiZDiagMod2, zSemiZYErr_def, MonoidHom.coe_mk, OneHom.coe_mk,
      SemidirectProduct.right_inr, SemidirectProduct.left_inr, toAdd_one, Int.cast_zero,
      toAdd_ofAdd, Int.cast_one, zero_add] at hmem_y
    revert hmem_y; decide
  have hxy_mem : zSemiZXErr * zSemiZYErr ∈ T := by
    by_contra hxy_nmem
    have hxyi_nmem : (zSemiZXErr * zSemiZYErr)⁻¹ ∉ T := fun h ↦
      hxy_nmem (hTsymm ▸ Set.mem_inv.mpr (by simpa using h))
    have hle : Subgroup.closure T ≤ zSemiZLeftMod2.ker := by
      rw [Subgroup.closure_le]
      intro u hu
      rcases mem_zSemiZLiteralGenSet_iff.mp (hTsub hu) with rfl | rfl | rfl | rfl
      · exact hleft_y
      · exact zSemiZLeftMod2.ker.inv_mem hleft_y
      · exact absurd hu hxy_nmem
      · exact absurd hu hxyi_nmem
    have hmem_x : zSemiZXErr ∈ zSemiZLeftMod2.ker := hle (hTcl ▸ Subgroup.mem_top _)
    simp only [MonoidHom.mem_ker, zSemiZLeftMod2, zSemiZXErr_def, MonoidHom.coe_mk, OneHom.coe_mk,
      SemidirectProduct.left_inl, toAdd_ofAdd, Int.cast_one] at hmem_x
    revert hmem_x; decide
  apply Set.Subset.antisymm hTsub
  intro u hu
  rcases mem_zSemiZLiteralGenSet_iff.mp hu with rfl | rfl | rfl | rfl
  · exact hy_mem
  · rw [← hTsymm]; exact Set.mem_inv.mpr (by simpa using hy_mem)
  · exact hxy_mem
  · rw [← hTsymm]; exact Set.mem_inv.mpr (by simpa using hxy_mem)

/-- Explicit relation `y^2 * ((x y)⁻¹)^2 = 1` in `ZSemiZErr`. -/
theorem zSemiZ_literal_sq_mul_sq_eq_one :
    zSemiZYErr ^ 2 * ((zSemiZXErr * zSemiZYErr)⁻¹) ^ 2 = 1 := by
  have hxy_sq : (zSemiZXErr * zSemiZYErr) ^ 2 = zSemiZYErr ^ 2 := by
    ext
    · have heven : evenOddInvAutErr (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
          Multiplicative.ofAdd (-1) := by
        have h1 : ex18CounterAlpha (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 := rfl
        rw [evenOddInvAutErr_apply, h1, invMulAut_apply_ofAdd_one, ← ofAdd_neg]
      simp [zSemiZXErr_def, zSemiZYErr_def, pow_two, SemidirectProduct.mul_left, heven]
    · simp [zSemiZXErr_def, zSemiZYErr_def, pow_two, SemidirectProduct.mul_right]
  rw [inv_pow, hxy_sq, mul_inv_cancel]

/-- Counterexample to Example 18 on `ℤ ⋊ ℤ`: `zSemiZLiteralGenSet`
belongs to `symmGenFamilies ZSemiZErr` and is symmetrically minimal, yet fails
`IsBartholdiGenSet` via `y^2 * ((x y)⁻¹)^2 = 1`. -/
theorem not_isBartholdiGenSet_zSemiZLiteralGenSet :
    ¬ IsBartholdiGenSet zSemiZLiteralGenSet := by
  intro hB
  have h2 := (isBartholdiGenSet_iff.mp hB).2.2.1
  let s₁ : ZSemiZErr := zSemiZYErr
  let s₂ : ZSemiZErr := (zSemiZXErr * zSemiZYErr)⁻¹
  have hs₁ : s₁ ∈ zSemiZLiteralGenSet := mem_zSemiZLiteralGenSet_iff.mpr (Or.inl rfl)
  have hs₂ : s₂ ∈ zSemiZLiteralGenSet :=
    mem_zSemiZLiteralGenSet_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hne : s₁ ≠ s₂ := by
    intro h
    have h0 := congrArg (fun p : ZSemiZErr ↦ Multiplicative.toAdd p.right) h
    simp [s₁, s₂, zSemiZYErr_def, zSemiZXErr_def] at h0
  have hne_inv : s₁ ≠ s₂⁻¹ := by
    intro h
    have h0 := congrArg (fun p : ZSemiZErr ↦ Multiplicative.toAdd p.left) h
    simp [s₁, s₂, zSemiZYErr_def, zSemiZXErr_def] at h0
  exact h2 s₁ hs₁ s₂ hs₂ hne hne_inv zSemiZ_literal_sq_mul_sq_eq_one

end Erratum2

/-! ### One-Sided Delayed Generation in Free Groups (Example 24) -/

section Erratum3

/-- Witness element `g = a` in `FreeGroup (Fin 2)` for the first counterexample to
Example 24. -/
def freeGroupErrA_g : FreeGroup (Fin 2) := FreeGroup.of 0

/-- Witness element `h = a ^ 8 * b` in `FreeGroup (Fin 2)` for the first counterexample to
Example 24. -/
def freeGroupErrA_h : FreeGroup (Fin 2) := FreeGroup.of 0 ^ 8 * FreeGroup.of 1

/-- Literal separating set `{a, a ^ 10 * b}` produced by `P = max 5 ‖h‖ = 9`. -/
def freeGroupErrA_S : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0, FreeGroup.of 0 ^ 10 * FreeGroup.of 1}

lemma freeGroupErrA_g_def : freeGroupErrA_g = FreeGroup.of 0 := by rfl
lemma freeGroupErrA_h_def : freeGroupErrA_h = FreeGroup.of 0 ^ 8 * FreeGroup.of 1 := by rfl
lemma freeGroupErrA_S_def :
    freeGroupErrA_S = {FreeGroup.of 0, FreeGroup.of 0 ^ 10 * FreeGroup.of 1} := by rfl

private def projFin2One : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun i : Fin 2 ↦ if i = 1 then Multiplicative.ofAdd 1 else 1

@[simp] private lemma projFin2One_of_zero : projFin2One (FreeGroup.of 0) = 1 := by
  simp [projFin2One]

@[simp] private lemma projFin2One_of_one :
    projFin2One (FreeGroup.of 1) = Multiplicative.ofAdd 1 := by
  simp [projFin2One]

/-- `freeGroupErrA_g ≠ freeGroupErrA_h` and `freeGroupErrA_g ≠ freeGroupErrA_h⁻¹`. -/
theorem freeGroupErrA_ne :
    freeGroupErrA_g ≠ freeGroupErrA_h ∧ freeGroupErrA_g ≠ freeGroupErrA_h⁻¹ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hp := congrArg (fun x ↦ Multiplicative.toAdd (projFin2One x)) h
    simp [freeGroupErrA_g_def, freeGroupErrA_h_def] at hp
  · have hp := congrArg (fun x ↦ Multiplicative.toAdd (projFin2One x)) h
    simp [freeGroupErrA_g_def, freeGroupErrA_h_def, toAdd_inv] at hp

/-- `freeGroupErrA_h ≠ 1` and `freeGroupErrA_h` is not a power of `freeGroupErrA_g`. -/
theorem freeGroupErrA_not_zpow :
    freeGroupErrA_h ≠ 1 ∧ ∀ k : ℤ, freeGroupErrA_h ≠ freeGroupErrA_g ^ k := by
  refine ⟨fun h ↦ ?_, fun k h ↦ ?_⟩
  · have hp := congrArg (fun x ↦ Multiplicative.toAdd (projFin2One x)) h
    simp [freeGroupErrA_h_def] at hp
  · have hp := congrArg (fun x ↦ Multiplicative.toAdd (projFin2One x)) h
    simp [freeGroupErrA_g_def, freeGroupErrA_h_def] at hp

/-- The standard word length of `freeGroupErrA_h = a^8 * b` is `9`. -/
theorem freeGroupErrA_wordLength_std :
    wordLength (FreeGroup.stdGenFinset (Fin 2) : Set (FreeGroup (Fin 2))) freeGroupErrA_h = 9 := by
  let L : List (Fin 2 × Bool) := List.replicate 8 (0, true) ++ [(1, true)]
  have hmk : freeGroupErrA_h = FreeGroup.mk L := by
    have hpow : ∀ m : ℕ, (FreeGroup.of (0 : Fin 2)) ^ m =
        FreeGroup.mk (List.replicate m ((0 : Fin 2), true)) := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', ih, List.replicate_succ]
        change FreeGroup.mk [((0 : Fin 2), true)] *
            FreeGroup.mk (List.replicate m ((0 : Fin 2), true)) =
          FreeGroup.mk (((0 : Fin 2), true) :: List.replicate m ((0 : Fin 2), true))
        rw [FreeGroup.mul_mk]; rfl
    rw [freeGroupErrA_h_def, hpow 8]
    change FreeGroup.mk (List.replicate 8 ((0 : Fin 2), true)) *
        FreeGroup.mk [((1 : Fin 2), true)] = FreeGroup.mk L
    rw [FreeGroup.mul_mk]
  have hred : FreeGroup.reduce L = L := by decide
  rw [FreeGroup.wordLength_stdGenFinset, hmk, FreeGroup.toWord_mk, hred]
  decide

/-- The literal set `freeGroupErrA_S` equals `{g, g ^ (max 5 ‖h‖ + 1) * b}`. -/
theorem freeGroupErrA_S_eq_literal :
    ({freeGroupErrA_g,
      freeGroupErrA_g ^
        (max 5 (wordLength (FreeGroup.stdGenFinset (Fin 2) : Set (FreeGroup (Fin 2)))
          freeGroupErrA_h) + 1) * FreeGroup.of 1} : Set (FreeGroup (Fin 2))) =
      freeGroupErrA_S := by
  rw [freeGroupErrA_wordLength_std]; simp [freeGroupErrA_g_def, freeGroupErrA_S_def]

/-- `freeGroupErrA_S` generates `FreeGroup (Fin 2)` and is finite. -/
theorem freeGroupErrA_S_mem_gen :
    Subgroup.closure freeGroupErrA_S = ⊤ ∧ freeGroupErrA_S.Finite := by
  refine ⟨?_, (Set.finite_singleton _).insert _⟩
  rw [eq_top_iff, ← FreeGroup.closure_stdGenFinset_eq_top (Fin 2), Subgroup.closure_le]
  intro x hx
  obtain ⟨i, rfl⟩ := FreeGroup.mem_stdGenFinset_iff.mp (Finset.mem_coe.mp hx)
  have ha : FreeGroup.of (0 : Fin 2) ∈ Subgroup.closure freeGroupErrA_S :=
    Subgroup.subset_closure (by simp [freeGroupErrA_S_def])
  rcases fin2_cases i with rfl | rfl
  · exact ha
  · have hab : FreeGroup.of (0 : Fin 2) ^ 10 * FreeGroup.of 1 ∈ Subgroup.closure freeGroupErrA_S :=
      Subgroup.subset_closure (by simp [freeGroupErrA_S_def])
    have hb : (FreeGroup.of (0 : Fin 2) ^ 10)⁻¹ * (FreeGroup.of 0 ^ 10 * FreeGroup.of 1) =
        FreeGroup.of 1 := by group
    exact hb ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ ha 10)) hab

/-- Counterexample to Example 24 (literal `P = max R ‖h‖` case): with `g = a`,
`h = a^8 b`, `R = 5`, `freeGroupErrA_S` gives `wordLength freeGroupErrA_S h < 5`. -/
theorem freeGroupErrA_wordLength_lt :
    wordLength freeGroupErrA_S freeGroupErrA_h < 5 := by
  have ha_inv : (FreeGroup.of (0 : Fin 2))⁻¹ ∈ symmUnit freeGroupErrA_S :=
    inv_mem_symmUnit_of_mem (subset_symmUnit _ (by simp [freeGroupErrA_S_def]))
  have h10 : FreeGroup.of (0 : Fin 2) ^ 10 * FreeGroup.of 1 ∈ symmUnit freeGroupErrA_S :=
    subset_symmUnit _ (by simp [freeGroupErrA_S_def])
  have heq : (FreeGroup.of (0 : Fin 2))⁻¹ * (FreeGroup.of 0)⁻¹ *
      (FreeGroup.of 0 ^ 10 * FreeGroup.of 1) = freeGroupErrA_h := by
    rw [freeGroupErrA_h_def, show (10 : ℕ) = 2 + 8 by rfl, pow_add, pow_two]; group
  have hmem : freeGroupErrA_h ∈ symmUnit freeGroupErrA_S ^ 3 := by
    rw [← heq, show (3 : ℕ) = 1 + 1 + 1 by rfl, pow_add, pow_add, pow_one]
    exact Set.mul_mem_mul (Set.mul_mem_mul ha_inv ha_inv) h10
  have hle : wordLength freeGroupErrA_S freeGroupErrA_h ≤ 3 :=
    wordLength_le_of_mem_symmUnit_pow hmem
  omega

/-- Witness element `g = a * b * a⁻¹` in `FreeGroup (Fin 2)` for the universal one-sided
counterexample to Example 24. -/
def freeGroupErrB_g : FreeGroup (Fin 2) := FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹

/-- Witness element `h = b` in `FreeGroup (Fin 2)` for the universal one-sided counterexample to
Example 24. -/
def freeGroupErrB_h : FreeGroup (Fin 2) := FreeGroup.of 1

/-- One-sided delayed generating set `{g, g ^ N_a * a, g ^ N_b * b}` for arbitrary `N_a, N_b`. -/
def freeGroupErrB_S (N_a N_b : ℕ) : Set (FreeGroup (Fin 2)) :=
  {freeGroupErrB_g, freeGroupErrB_g ^ N_a * FreeGroup.of 0, freeGroupErrB_g ^ N_b * FreeGroup.of 1}

lemma freeGroupErrB_g_def :
    freeGroupErrB_g = FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ := by rfl
lemma freeGroupErrB_h_def : freeGroupErrB_h = FreeGroup.of 1 := by rfl
lemma freeGroupErrB_S_def (N_a N_b : ℕ) :
    freeGroupErrB_S N_a N_b =
      {freeGroupErrB_g, freeGroupErrB_g ^ N_a * FreeGroup.of 0,
        freeGroupErrB_g ^ N_b * FreeGroup.of 1} := by rfl

private def fin2ToPerm3 : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
  FreeGroup.lift fun i : Fin 2 ↦ match i with
    | 0 => Equiv.swap 0 1
    | 1 => Equiv.swap 1 2

@[simp] private lemma fin2ToPerm3_of_zero :
    fin2ToPerm3 (FreeGroup.of 0) = Equiv.swap 0 1 := by simp [fin2ToPerm3]

@[simp] private lemma fin2ToPerm3_of_one :
    fin2ToPerm3 (FreeGroup.of 1) = Equiv.swap 1 2 := by simp [fin2ToPerm3]

private lemma fin2ToPerm3_g : fin2ToPerm3 freeGroupErrB_g = Equiv.swap 0 2 := by
  rw [freeGroupErrB_g_def, map_mul, map_mul, map_inv, fin2ToPerm3_of_zero, fin2ToPerm3_of_one]
  decide

/-- `freeGroupErrB_g ≠ freeGroupErrB_h`, `freeGroupErrB_g ≠ freeGroupErrB_h⁻¹`,
`freeGroupErrB_h ≠ 1`, and `freeGroupErrB_h` is not a power of `freeGroupErrB_g`. -/
theorem freeGroupErrB_hypotheses :
    freeGroupErrB_g ≠ freeGroupErrB_h ∧ freeGroupErrB_g ≠ freeGroupErrB_h⁻¹ ∧
      freeGroupErrB_h ≠ 1 ∧ ∀ k : ℤ, freeGroupErrB_h ≠ freeGroupErrB_g ^ k := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun k hk ↦ ?_⟩
  · have hp := congrArg fin2ToPerm3 h
    rw [fin2ToPerm3_g, freeGroupErrB_h_def, fin2ToPerm3_of_one] at hp; revert hp; decide
  · have hp := congrArg fin2ToPerm3 h
    rw [fin2ToPerm3_g, freeGroupErrB_h_def, map_inv, fin2ToPerm3_of_one] at hp; revert hp; decide
  · have hp := congrArg fin2ToPerm3 h
    rw [freeGroupErrB_h_def, fin2ToPerm3_of_one, map_one] at hp; revert hp; decide
  · have hp := congrArg fin2ToPerm3 hk
    rw [freeGroupErrB_h_def, fin2ToPerm3_of_one, map_zpow, fin2ToPerm3_g] at hp
    have hsq : Equiv.swap (0 : Fin 3) 2 ^ (2 : ℤ) = 1 := by decide
    have hzpow : Equiv.swap (0 : Fin 3) 2 ^ k = 1 ∨
        Equiv.swap (0 : Fin 3) 2 ^ k = Equiv.swap (0 : Fin 3) 2 := by
      have hdiv : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
      have hrem : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rw [hdiv, zpow_add, zpow_mul, hsq, one_zpow, one_mul]
      rcases hrem with hr | hr <;> rw [hr]
      · exact Or.inl (zpow_zero _)
      · exact Or.inr (zpow_one _)
    rcases hzpow with h | h <;> (rw [h] at hp; revert hp; decide)

/-- `freeGroupErrB_S N_a N_b` generates `FreeGroup (Fin 2)` and is finite for all `N_a, N_b`. -/
theorem freeGroupErrB_S_mem_gen (N_a N_b : ℕ) :
    Subgroup.closure (freeGroupErrB_S N_a N_b) = ⊤ ∧ (freeGroupErrB_S N_a N_b).Finite := by
  refine ⟨?_, ((Set.finite_singleton _).insert _).insert _⟩
  rw [eq_top_iff, ← FreeGroup.closure_stdGenFinset_eq_top (Fin 2), Subgroup.closure_le]
  intro x hx
  obtain ⟨i, rfl⟩ := FreeGroup.mem_stdGenFinset_iff.mp (Finset.mem_coe.mp hx)
  have hg : freeGroupErrB_g ∈ Subgroup.closure (freeGroupErrB_S N_a N_b) :=
    Subgroup.subset_closure (by simp [freeGroupErrB_S_def])
  rcases fin2_cases i with rfl | rfl
  · have ha : freeGroupErrB_g ^ N_a * FreeGroup.of 0 ∈ Subgroup.closure (freeGroupErrB_S N_a N_b) :=
      Subgroup.subset_closure (by simp [freeGroupErrB_S_def])
    have heq : (freeGroupErrB_g ^ N_a)⁻¹ * (freeGroupErrB_g ^ N_a * FreeGroup.of 0) =
        FreeGroup.of 0 := by group
    exact heq ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ hg N_a)) ha
  · have hb : freeGroupErrB_g ^ N_b * FreeGroup.of 1 ∈ Subgroup.closure (freeGroupErrB_S N_a N_b) :=
      Subgroup.subset_closure (by simp [freeGroupErrB_S_def])
    have heq : (freeGroupErrB_g ^ N_b)⁻¹ * (freeGroupErrB_g ^ N_b * FreeGroup.of 1) =
        FreeGroup.of 1 := by group
    exact heq ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ hg N_b)) hb

/-- Counterexample to Example 24 (all positive one-sided exponents): for
`g = a * b * a⁻¹`, `h = b`, and all `N_a, N_b : ℕ`, `wordLength (freeGroupErrB_S N_a N_b) h ≤ 3`
and `< 4`. -/
theorem freeGroupErrB_wordLength_lt (N_a N_b : ℕ) :
    wordLength (freeGroupErrB_S N_a N_b) freeGroupErrB_h ≤ 3 ∧
      wordLength (freeGroupErrB_S N_a N_b) freeGroupErrB_h < 4 := by
  let u : FreeGroup (Fin 2) := freeGroupErrB_g ^ N_a * FreeGroup.of 0
  have hu : u ∈ symmUnit (freeGroupErrB_S N_a N_b) :=
    subset_symmUnit _ (by simp [freeGroupErrB_S_def, u])
  have hg : freeGroupErrB_g ∈ symmUnit (freeGroupErrB_S N_a N_b) :=
    subset_symmUnit _ (by simp [freeGroupErrB_S_def])
  have hc : (freeGroupErrB_g ^ N_a)⁻¹ * freeGroupErrB_g * freeGroupErrB_g ^ N_a =
      freeGroupErrB_g := by
    rw [mul_assoc, (Commute.self_pow freeGroupErrB_g N_a).eq, inv_mul_cancel_left]
  have heq : u⁻¹ * freeGroupErrB_g * u = freeGroupErrB_h := by
    dsimp only [u]
    calc (freeGroupErrB_g ^ N_a * FreeGroup.of 0)⁻¹ * freeGroupErrB_g *
            (freeGroupErrB_g ^ N_a * FreeGroup.of 0)
        = (FreeGroup.of 0)⁻¹ * ((freeGroupErrB_g ^ N_a)⁻¹ * freeGroupErrB_g *
            freeGroupErrB_g ^ N_a) * FreeGroup.of 0 := by
          rw [mul_inv_rev]; simp only [mul_assoc]
      _ = (FreeGroup.of 0)⁻¹ * freeGroupErrB_g * FreeGroup.of 0 := by rw [hc]
      _ = freeGroupErrB_h := by rw [freeGroupErrB_g_def, freeGroupErrB_h_def]; group
  have hmem : freeGroupErrB_h ∈ symmUnit (freeGroupErrB_S N_a N_b) ^ 3 := by
    rw [← heq, show (3 : ℕ) = 1 + 1 + 1 by rfl, pow_add, pow_add, pow_one]
    exact Set.mul_mem_mul (Set.mul_mem_mul (inv_mem_symmUnit_of_mem hu) hg) hu
  have hle : wordLength (freeGroupErrB_S N_a N_b) freeGroupErrB_h ≤ 3 :=
    wordLength_le_of_mem_symmUnit_pow hmem
  exact ⟨hle, by omega⟩

end Erratum3

/-! ### Non-Invertible Uniform Quasi-Isometry on `ℤ × ℤ` -/

section Erratum5

/-- Sheared symmetric generating set `{±(1, 0), ±(2k, 1)}` of `Multiplicative (ℤ × ℤ)`. -/
def zzErrGenSet (k : ℕ) : Set (Multiplicative (ℤ × ℤ)) :=
  {Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (-1, 0),
    Multiplicative.ofAdd (2 * (k : ℤ), 1), Multiplicative.ofAdd (-(2 * (k : ℤ)), -1)}

lemma zzErrGenSet_def (k : ℕ) :
    zzErrGenSet k =
      {Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (-1, 0),
        Multiplicative.ofAdd (2 * (k : ℤ), 1), Multiplicative.ofAdd (-(2 * (k : ℤ)), -1)} := by
  rfl

/-- Infinite family `{zzErrGenSet k | k : ℕ}` of finite symmetric generating sets of `ℤ × ℤ`. -/
def zzErrFamily : GeneratingFamily (Multiplicative (ℤ × ℤ)) := Set.range zzErrGenSet

lemma zzErrFamily_def : zzErrFamily = Set.range zzErrGenSet := by rfl

private def zzStdGenSet : Set (Multiplicative (ℤ × ℤ)) :=
  {Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (-1, 0),
    Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (0, -1)}

private def zzShearEquiv (k : ℕ) : Multiplicative (ℤ × ℤ) ≃* Multiplicative (ℤ × ℤ) where
  toFun p :=
    Multiplicative.ofAdd
      ((Multiplicative.toAdd p).1 - 2 * (k : ℤ) * (Multiplicative.toAdd p).2,
        (Multiplicative.toAdd p).2)
  invFun p :=
    Multiplicative.ofAdd
      ((Multiplicative.toAdd p).1 + 2 * (k : ℤ) * (Multiplicative.toAdd p).2,
        (Multiplicative.toAdd p).2)
  left_inv p := by
    apply Multiplicative.toAdd.injective
    ext
    · dsimp; ring
    · rfl
  right_inv p := by
    apply Multiplicative.toAdd.injective
    ext
    · dsimp; ring
    · rfl
  map_mul' p q := by
    apply Multiplicative.toAdd.injective
    ext
    · dsimp [toAdd_mul]; ring
    · rfl

private lemma zzShearEquiv_ofAdd (k : ℕ) (x y : ℤ) :
    zzShearEquiv k (Multiplicative.ofAdd (x, y)) =
      Multiplicative.ofAdd (x - 2 * (k : ℤ) * y, y) := rfl

private lemma zzShearEquiv_image_zzErrGenSet (k : ℕ) :
    zzShearEquiv k '' zzErrGenSet k = zzStdGenSet := by
  ext p
  simp only [Set.mem_image, zzErrGenSet_def, zzStdGenSet, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, rfl | rfl | rfl | rfl, rfl⟩
    · left; simp [zzShearEquiv_ofAdd]
    · right; left; simp [zzShearEquiv_ofAdd]
    · right; right; left; rw [zzShearEquiv_ofAdd]; congr 1; exact Prod.ext (by ring) rfl
    · right; right; right; rw [zzShearEquiv_ofAdd]; congr 1; exact Prod.ext (by ring) rfl
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨Multiplicative.ofAdd (1, 0), Or.inl rfl, ?_⟩
      simp [zzShearEquiv_ofAdd]
    · refine ⟨Multiplicative.ofAdd (-1, 0), Or.inr (Or.inl rfl), ?_⟩
      simp [zzShearEquiv_ofAdd]
    · refine ⟨Multiplicative.ofAdd (2 * (k : ℤ), 1), Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      rw [zzShearEquiv_ofAdd]; congr 1; exact Prod.ext (by ring) rfl
    · refine ⟨Multiplicative.ofAdd (-(2 * (k : ℤ)), -1), Or.inr (Or.inr (Or.inr rfl)), ?_⟩
      rw [zzShearEquiv_ofAdd]; congr 1; exact Prod.ext (by ring) rfl

/-- Each `zzErrGenSet k` is finite. -/
theorem zzErrGenSet_finite (k : ℕ) : (zzErrGenSet k).Finite := by
  rw [zzErrGenSet_def]
  exact (((Set.finite_singleton _).insert _).insert _).insert _

/-- Each `zzErrGenSet k` is symmetric (`(zzErrGenSet k)⁻¹ = zzErrGenSet k`). -/
theorem zzErrGenSet_symm (k : ℕ) : (zzErrGenSet k)⁻¹ = zzErrGenSet k := by
  ext p
  simp only [Set.mem_inv, zzErrGenSet_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h | h)
    · right; left; rwa [inv_eq_iff_eq_inv, ← ofAdd_neg, Prod.neg_mk, neg_zero] at h
    · left; rwa [inv_eq_iff_eq_inv, ← ofAdd_neg, Prod.neg_mk, neg_neg, neg_zero] at h
    · right; right; right; rwa [inv_eq_iff_eq_inv, ← ofAdd_neg, Prod.neg_mk] at h
    · right; right; left; rwa [inv_eq_iff_eq_inv, ← ofAdd_neg, Prod.neg_mk, neg_neg, neg_neg] at h
  · rintro (rfl | rfl | rfl | rfl)
    · right; left; rw [← ofAdd_neg, Prod.neg_mk, neg_zero]
    · left; rw [← ofAdd_neg, Prod.neg_mk, neg_neg, neg_zero]
    · right; right; right; rw [← ofAdd_neg, Prod.neg_mk]
    · right; right; left; rw [← ofAdd_neg, Prod.neg_mk, neg_neg, neg_neg]

/-- Each `zzErrGenSet k` generates `Multiplicative (ℤ × ℤ)`. -/
theorem zzErrGenSet_closure_eq_top (k : ℕ) : Subgroup.closure (zzErrGenSet k) = ⊤ := by
  rw [eq_top_iff]
  intro p _
  rcases p_eq : Multiplicative.toAdd p with ⟨x, y⟩
  have hp : p = Multiplicative.ofAdd (1, 0) ^ (x - 2 * (k : ℤ) * y) *
      Multiplicative.ofAdd (2 * (k : ℤ), 1) ^ y := by
    apply Multiplicative.toAdd.injective
    rw [p_eq, toAdd_mul, toAdd_zpow, toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd]
    ext <;> dsimp [zsmul_eq_mul] <;> ring
  have h1 : Multiplicative.ofAdd (1, 0) ∈ Subgroup.closure (zzErrGenSet k) :=
    Subgroup.subset_closure (by simp [zzErrGenSet_def])
  have h2 : Multiplicative.ofAdd (2 * (k : ℤ), 1) ∈ Subgroup.closure (zzErrGenSet k) :=
    Subgroup.subset_closure (by simp [zzErrGenSet_def])
  exact hp ▸ Subgroup.mul_mem _ (Subgroup.zpow_mem _ h1 _) (Subgroup.zpow_mem _ h2 _)

/-- Every generating set in `zzErrFamily` generates `Multiplicative (ℤ × ℤ)`. -/
theorem zzErrFamily_closure_eq_top : ∀ S ∈ zzErrFamily, Subgroup.closure S = ⊤ := by
  rintro S ⟨k, rfl⟩
  exact zzErrGenSet_closure_eq_top k

/-- `zzErrFamily` consists entirely of finite symmetric generating sets. -/
theorem zzErrFamily_subset_symmGenFamilies :
    zzErrFamily ⊆ symmGenFamilies (Multiplicative (ℤ × ℤ)) := by
  rintro S ⟨k, rfl⟩
  exact mem_symmGenFamilies_iff.mpr
    ⟨zzErrGenSet_closure_eq_top k, zzErrGenSet_finite k, zzErrGenSet_symm k⟩

private lemma symmUnit_image_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (A : Set G) : symmUnit (e '' A) = e '' symmUnit A := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [mem_symmUnit_iff, Set.mem_image, ← map_inv, e.injective.eq_iff,
    MulEquiv.map_eq_one_iff]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, h⟩ | rfl)
    · exact ⟨a, Or.inl ha, rfl⟩
    · exact ⟨x, Or.inr (Or.inl (h ▸ ha)), rfl⟩
    · exact ⟨1, Or.inr (Or.inr rfl), rfl⟩
  · rintro ⟨a, ha | ha | rfl, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr (Or.inl ⟨a⁻¹, ha, rfl⟩)
    · exact Or.inr (Or.inr rfl)

private lemma wordLength_map_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (A : Set G) (g : G) :
    wordLength (e '' A) (e g) = wordLength A g := by
  rw [wordLength_def, wordLength_def, symmUnit_image_mulEquiv,
    Monoid.setWordLength_def, Monoid.setWordLength_def]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, Monoid.isWordOver_iff]
  constructor
  · rintro ⟨w, ⟨hw, hprod⟩, rfl⟩
    refine ⟨w.map e.symm, ⟨fun a ha ↦ ?_, ?_⟩, List.length_map _⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      obtain ⟨c, hc, rfl⟩ := hw b hb
      simpa using hc
    · rw [← map_list_prod, hprod, MulEquiv.symm_apply_apply]
  · rintro ⟨w, ⟨hw, hprod⟩, rfl⟩
    refine ⟨w.map e, ⟨fun b hb ↦ ?_, ?_⟩, List.length_map _⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact ⟨a, hw a ha, rfl⟩
    · rw [← map_list_prod, hprod]

private lemma zzStdGenSet_l1_le_length :
    ∀ w : List (Multiplicative (ℤ × ℤ)),
      (∀ a ∈ w, a ∈ symmUnit zzStdGenSet) →
      (Multiplicative.toAdd w.prod).1.natAbs + (Multiplicative.toAdd w.prod).2.natAbs ≤ w.length
  | [], _ => by simp
  | a :: t, hw => by
    have ha : a ∈ symmUnit zzStdGenSet := hw a List.mem_cons_self
    have ht := zzStdGenSet_l1_le_length t (fun b hb ↦ hw b (List.mem_cons_of_mem a hb))
    have ha_le : (Multiplicative.toAdd a).1.natAbs + (Multiplicative.toAdd a).2.natAbs ≤ 1 := by
      simp only [mem_symmUnit_iff, zzStdGenSet, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with (rfl | rfl | rfl | rfl) | (h | h | h | h) | rfl
      · simp
      · simp
      · simp
      · simp
      · rw [inv_eq_iff_eq_inv, ← ofAdd_neg] at h; rw [h]; simp
      · rw [inv_eq_iff_eq_inv, ← ofAdd_neg] at h; rw [h]; simp
      · rw [inv_eq_iff_eq_inv, ← ofAdd_neg] at h; rw [h]; simp
      · rw [inv_eq_iff_eq_inv, ← ofAdd_neg] at h; rw [h]; simp
      · simp
    rw [List.prod_cons, toAdd_mul, Prod.fst_add, Prod.snd_add, List.length_cons]
    have h1 := Int.natAbs_add_le (Multiplicative.toAdd a).1 (Multiplicative.toAdd t.prod).1
    have h2 := Int.natAbs_add_le (Multiplicative.toAdd a).2 (Multiplicative.toAdd t.prod).2
    omega

private lemma zzStdGenSet_closure_eq_top : Subgroup.closure zzStdGenSet = ⊤ := by
  have h0 := zzErrGenSet_closure_eq_top 0
  have heq : zzErrGenSet 0 = zzStdGenSet := by
    simp [zzErrGenSet_def, zzStdGenSet]
  rwa [heq] at h0

private lemma wordLength_zzStdGenSet (u v : ℤ) :
    wordLength zzStdGenSet (Multiplicative.ofAdd (u, v)) = u.natAbs + v.natAbs := by
  apply le_antisymm
  · let s₁ : Multiplicative (ℤ × ℤ) :=
      if 0 ≤ u then Multiplicative.ofAdd (1, 0) else Multiplicative.ofAdd (-1, 0)
    let s₂ : Multiplicative (ℤ × ℤ) :=
      if 0 ≤ v then Multiplicative.ofAdd (0, 1) else Multiplicative.ofAdd (0, -1)
    let w : List (Multiplicative (ℤ × ℤ)) :=
      List.replicate u.natAbs s₁ ++ List.replicate v.natAbs s₂
    have hw : Monoid.IsWordOver (symmUnit zzStdGenSet) w (Multiplicative.ofAdd (u, v)) := by
      refine Monoid.isWordOver_iff.mpr ⟨fun a ha ↦ ?_, ?_⟩
      · simp only [w, List.mem_append, List.mem_replicate] at ha
        rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · dsimp only [s₁]; split_ifs <;> exact subset_symmUnit _ (by simp [zzStdGenSet])
        · dsimp only [s₂]; split_ifs <;> exact subset_symmUnit _ (by simp [zzStdGenSet])
      · simp only [w, List.prod_append, List.prod_replicate]
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, toAdd_pow, toAdd_pow, toAdd_ofAdd]
        dsimp only [s₁, s₂]
        split_ifs <;> (
          simp only [toAdd_ofAdd, Prod.smul_mk, Prod.mk_add_mk, nsmul_eq_mul]
          exact Prod.ext (by omega) (by omega))
    have hle := Monoid.setWordLength_le_length hw
    rw [wordLength_def]
    simpa [w] using hle
  · have hmem : Multiplicative.ofAdd (u, v) ∈ Submonoid.closure (symmUnit zzStdGenSet) := by
      rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure,
        zzStdGenSet_closure_eq_top]
      exact Subgroup.mem_top _
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hmem
    obtain ⟨hmem_w, hprod⟩ := Monoid.isWordOver_iff.mp hw
    have hl1 := zzStdGenSet_l1_le_length w hmem_w
    rw [hprod, toAdd_ofAdd, hlen, ← wordLength_def] at hl1
    exact hl1

/-- Exact word-length formula for `zzErrGenSet k` on `Multiplicative (ℤ × ℤ)`. -/
theorem wordLength_zzErrGenSet (k : ℕ) (x y : ℤ) :
    wordLength (zzErrGenSet k) (Multiplicative.ofAdd (x, y)) =
      (x - 2 * (k : ℤ) * y).natAbs + y.natAbs := by
  rw [← wordLength_map_mulEquiv (zzShearEquiv k), zzShearEquiv_image_zzErrGenSet,
    zzShearEquiv_ofAdd, wordLength_zzStdGenSet]

/-- Doubling self-map `p ↦ p ^ 2` on `Multiplicative (ℤ × ℤ)`. -/
def zzErrDouble (p : Multiplicative (ℤ × ℤ)) : Multiplicative (ℤ × ℤ) := p ^ 2

lemma zzErrDouble_def : zzErrDouble = fun p ↦ p ^ 2 := by rfl

@[simp, grind =] lemma zzErrDouble_apply (p : Multiplicative (ℤ × ℤ)) :
    zzErrDouble p = p ^ 2 := by rfl

private lemma toAdd_zzErrDouble (p : Multiplicative (ℤ × ℤ)) :
    Multiplicative.toAdd (zzErrDouble p) =
      (2 * (Multiplicative.toAdd p).1, 2 * (Multiplicative.toAdd p).2) := by
  rw [zzErrDouble_apply, pow_two, toAdd_mul]
  ext <;> dsimp <;> ring

/-- Per-`k` Euclidean-halving quasi-inverse of `zzErrDouble` aligned with `zzErrGenSet k`. -/
def zzErrHalf (k : ℕ) (p : Multiplicative (ℤ × ℤ)) : Multiplicative (ℤ × ℤ) :=
  let xy := Multiplicative.toAdd p
  let u := xy.1 - 2 * (k : ℤ) * xy.2
  Multiplicative.ofAdd (u / 2 + 2 * (k : ℤ) * (xy.2 / 2), xy.2 / 2)

lemma zzErrHalf_def (k : ℕ) :
    zzErrHalf k = fun p ↦
      let xy := Multiplicative.toAdd p
      let u := xy.1 - 2 * (k : ℤ) * xy.2
      Multiplicative.ofAdd (u / 2 + 2 * (k : ℤ) * (xy.2 / 2), xy.2 / 2) := by rfl

@[simp, grind =] lemma zzErrHalf_apply (k : ℕ) (p : Multiplicative (ℤ × ℤ)) :
    zzErrHalf k p =
      Multiplicative.ofAdd
        (((Multiplicative.toAdd p).1 - 2 * (k : ℤ) * (Multiplicative.toAdd p).2) / 2 +
            2 * (k : ℤ) * ((Multiplicative.toAdd p).2 / 2),
          (Multiplicative.toAdd p).2 / 2) := by rfl

private lemma wordLength_zzErrGenSet_diff (k : ℕ) (p q : Multiplicative (ℤ × ℤ)) :
    wordLength (zzErrGenSet k) (p⁻¹ * q) =
      (((Multiplicative.toAdd q).1 - 2 * (k : ℤ) * (Multiplicative.toAdd q).2) -
          ((Multiplicative.toAdd p).1 - 2 * (k : ℤ) * (Multiplicative.toAdd p).2)).natAbs +
        ((Multiplicative.toAdd q).2 - (Multiplicative.toAdd p).2).natAbs := by
  have heq : p⁻¹ * q =
      Multiplicative.ofAdd
        ((Multiplicative.toAdd q).1 - (Multiplicative.toAdd p).1,
          (Multiplicative.toAdd q).2 - (Multiplicative.toAdd p).2) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_inv, toAdd_ofAdd]
    ext <;> dsimp <;> ring
  rw [heq, wordLength_zzErrGenSet]
  congr 2
  ring

private lemma wordDist_zzErrDouble (k : ℕ) (p q : Multiplicative (ℤ × ℤ)) :
    wordDist (zzErrGenSet k) (zzErrDouble p) (zzErrDouble q) =
      2 * wordDist (zzErrGenSet k) p q := by
  simp only [wordDist_def, wordLength_zzErrGenSet_diff, toAdd_zzErrDouble]
  have h1 :
      ((2 * (Multiplicative.toAdd q).1 - 2 * (k : ℤ) * (2 * (Multiplicative.toAdd q).2)) -
          (2 * (Multiplicative.toAdd p).1 - 2 * (k : ℤ) * (2 * (Multiplicative.toAdd p).2))) =
        2 * (((Multiplicative.toAdd q).1 - 2 * (k : ℤ) * (Multiplicative.toAdd q).2) -
          ((Multiplicative.toAdd p).1 - 2 * (k : ℤ) * (Multiplicative.toAdd p).2)) := by ring
  have h2 :
      2 * (Multiplicative.toAdd q).2 - 2 * (Multiplicative.toAdd p).2 =
        2 * ((Multiplicative.toAdd q).2 - (Multiplicative.toAdd p).2) := by ring
  rw [h1, h2, Int.natAbs_mul, Int.natAbs_mul]
  push_cast
  ring

private lemma zzErrHalf_sheared_coords (k : ℕ) (p : Multiplicative (ℤ × ℤ)) :
    (Multiplicative.toAdd (zzErrHalf k p)).1 -
        2 * (k : ℤ) * (Multiplicative.toAdd (zzErrHalf k p)).2 =
      ((Multiplicative.toAdd p).1 - 2 * (k : ℤ) * (Multiplicative.toAdd p).2) / 2 ∧
    (Multiplicative.toAdd (zzErrHalf k p)).2 = (Multiplicative.toAdd p).2 / 2 := by
  simp only [zzErrHalf_apply, toAdd_ofAdd]
  exact ⟨by ring, trivial⟩

/-- For every `k : ℕ`, `(zzErrDouble, zzErrHalf k)` is a `(2, 2)`-quasi-isometry pair for
`zzErrGenSet k`. -/
theorem zzErrDouble_isQuasiIsometricPair (k : ℕ) :
    @IsQuasiIsometricPair (WithWordDist (zzErrGenSet k)) (WithWordDist (zzErrGenSet k))
      (metricSpaceWithWordDist (zzErrGenSet_closure_eq_top k)).toPseudoMetricSpace
      (metricSpaceWithWordDist (zzErrGenSet_closure_eq_top k)).toPseudoMetricSpace 2 2
      (fun x ↦ WithWordDist.ofGroup (zzErrDouble x.toGroup))
      (fun y ↦ WithWordDist.ofGroup (zzErrHalf k y.toGroup)) := by
  have : Fact (Subgroup.closure (zzErrGenSet k) = ⊤) := ⟨zzErrGenSet_closure_eq_top k⟩
  refine isQuasiIsometricPair_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · refine isQuasiIsometricEmbedding_iff.mpr ⟨by norm_num, by norm_num, fun x x' ↦ ?_⟩
    simp only [dist_withWordDist, wordDist_zzErrDouble]
    have hd := wordDist_nonneg (zzErrGenSet k) x.toGroup x'.toGroup
    exact ⟨by linarith, by linarith⟩
  · refine isQuasiIsometricEmbedding_iff.mpr ⟨by norm_num, by norm_num, fun y y' ↦ ?_⟩
    simp only [dist_withWordDist, wordDist_def, wordLength_zzErrGenSet_diff]
    rcases zzErrHalf_sheared_coords k y.toGroup with ⟨hu₁, hv₁⟩
    rcases zzErrHalf_sheared_coords k y'.toGroup with ⟨hu₂, hv₂⟩
    rw [hu₁, hv₁, hu₂, hv₂]
    set u₁ := (Multiplicative.toAdd y.toGroup).1 - 2 * (k : ℤ) * (Multiplicative.toAdd y.toGroup).2
    set u₂ :=
      (Multiplicative.toAdd y'.toGroup).1 - 2 * (k : ℤ) * (Multiplicative.toAdd y'.toGroup).2
    set v₁ := (Multiplicative.toAdd y.toGroup).2
    set v₂ := (Multiplicative.toAdd y'.toGroup).2
    have hlo_u : (u₂ - u₁).natAbs ≤ 2 * (u₂ / 2 - u₁ / 2).natAbs + 1 := by omega
    have hlo_v : (v₂ - v₁).natAbs ≤ 2 * (v₂ / 2 - v₁ / 2).natAbs + 1 := by omega
    have hhi_u : (u₂ / 2 - u₁ / 2).natAbs ≤ (u₂ - u₁).natAbs + 1 := by omega
    have hhi_v : (v₂ / 2 - v₁ / 2).natAbs ≤ (v₂ - v₁).natAbs + 1 := by omega
    have hlo : (((u₂ - u₁).natAbs + (v₂ - v₁).natAbs : ℕ) : ℝ) ≤
        2 * (((u₂ / 2 - u₁ / 2).natAbs + (v₂ / 2 - v₁ / 2).natAbs : ℕ) : ℝ) + 2 := by
      exact_mod_cast (by omega :
        (u₂ - u₁).natAbs + (v₂ - v₁).natAbs ≤
          2 * ((u₂ / 2 - u₁ / 2).natAbs + (v₂ / 2 - v₁ / 2).natAbs) + 2)
    have hhi : (((u₂ / 2 - u₁ / 2).natAbs + (v₂ / 2 - v₁ / 2).natAbs : ℕ) : ℝ) ≤
        (((u₂ - u₁).natAbs + (v₂ - v₁).natAbs : ℕ) : ℝ) + 2 := by
      exact_mod_cast (by omega :
        (u₂ / 2 - u₁ / 2).natAbs + (v₂ / 2 - v₁ / 2).natAbs ≤
          (u₂ - u₁).natAbs + (v₂ - v₁).natAbs + 2)
    have hnn : (0 : ℝ) ≤ (((u₂ - u₁).natAbs + (v₂ - v₁).natAbs : ℕ) : ℝ) := by positivity
    exact ⟨by linarith, by linarith⟩
  · refine areNear_iff.mpr ⟨by norm_num, fun y ↦ ?_⟩
    simp only [Function.comp_apply, id_eq, dist_withWordDist, wordDist_def,
      wordLength_zzErrGenSet_diff]
    set u := (Multiplicative.toAdd y.toGroup).1 - 2 * (k : ℤ) * (Multiplicative.toAdd y.toGroup).2
    set v := (Multiplicative.toAdd y.toGroup).2
    have h1 :
        (Multiplicative.toAdd (zzErrDouble (zzErrHalf k y.toGroup))).1 -
            2 * (k : ℤ) * (Multiplicative.toAdd (zzErrDouble (zzErrHalf k y.toGroup))).2 =
          2 * (u / 2) := by
      rw [toAdd_zzErrDouble]
      simp only [zzErrHalf_apply, toAdd_ofAdd]
      dsimp only [u]
      ring
    have h2 : (Multiplicative.toAdd (zzErrDouble (zzErrHalf k y.toGroup))).2 = 2 * (v / 2) := by
      rw [toAdd_zzErrDouble]
      simp only [zzErrHalf_apply, toAdd_ofAdd]
      rfl
    rw [h1, h2]
    exact_mod_cast (by omega : (u - 2 * (u / 2)).natAbs + (v - 2 * (v / 2)).natAbs ≤ 2)
  · refine areNear_iff.mpr ⟨by norm_num, fun x ↦ ?_⟩
    simp only [Function.comp_apply, id_eq, dist_withWordDist]
    have hinv : zzErrHalf k (zzErrDouble x.toGroup) = x.toGroup := by
      apply Multiplicative.toAdd.injective
      simp only [zzErrHalf_apply, toAdd_ofAdd, toAdd_zzErrDouble]
      have hdiv1 :
          (2 * (Multiplicative.toAdd x.toGroup).1 -
              2 * (k : ℤ) * (2 * (Multiplicative.toAdd x.toGroup).2)) / 2 =
            (Multiplicative.toAdd x.toGroup).1 -
              2 * (k : ℤ) * (Multiplicative.toAdd x.toGroup).2 := by
        have hfac :
            2 * (Multiplicative.toAdd x.toGroup).1 -
                2 * (k : ℤ) * (2 * (Multiplicative.toAdd x.toGroup).2) =
              2 * ((Multiplicative.toAdd x.toGroup).1 -
                2 * (k : ℤ) * (Multiplicative.toAdd x.toGroup).2) := by ring
        rw [hfac, Int.mul_ediv_cancel_left _ (by decide)]
      have hdiv2 : (2 * (Multiplicative.toAdd x.toGroup).2) / 2 =
          (Multiplicative.toAdd x.toGroup).2 := Int.mul_ediv_cancel_left _ (by decide)
      ext
      · dsimp; rw [hdiv1, hdiv2]; ring
      · exact hdiv2
    rw [hinv, wordDist_self]
    norm_num

/-- `zzErrDouble` belongs to `UniformQuasiIsomSet (Multiplicative (ℤ × ℤ)) zzErrFamily 2 2`. -/
theorem zzErrDouble_mem_uniformQuasiIsomSet :
    zzErrDouble ∈ UniformQuasiIsomSet (Multiplicative (ℤ × ℤ)) zzErrFamily 2 2 := by
  refine mem_uniformQuasiIsomSet_iff.mpr ?_
  rintro S ⟨k, rfl⟩
  exact ⟨zzErrGenSet_closure_eq_top k, zzErrHalf k, zzErrDouble_isQuasiIsometricPair k⟩

/-- `zzErrDouble` belongs to `UQIsom (Multiplicative (ℤ × ℤ)) zzErrFamily`. -/
theorem zzErrDouble_mem_uQIsom :
    zzErrDouble ∈ UQIsom (Multiplicative (ℤ × ℤ)) zzErrFamily :=
  mem_uQIsom_iff.mpr ⟨2, by norm_num, 2, by norm_num, zzErrDouble_mem_uniformQuasiIsomSet⟩

/-- No self-map `ψ` satisfies `zzErrDouble ∘ ψ ∈ Iden (Multiplicative (ℤ × ℤ)) zzErrFamily`. -/
theorem zzErrDouble_no_right_inverse_iden
    (ψ : Multiplicative (ℤ × ℤ) → Multiplicative (ℤ × ℤ)) :
    (zzErrDouble ∘ ψ) ∉ Iden (Multiplicative (ℤ × ℤ)) zzErrFamily := by
  intro hmem
  obtain ⟨ε, _, hε⟩ := mem_iden_iff.mp hmem
  let p₀ : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (0, 1)
  rcases hψ : Multiplicative.toAdd (ψ p₀) with ⟨a, b⟩
  let k : ℕ := a.natAbs + Nat.ceil ε + 1
  have hd := hε (zzErrGenSet k) ⟨k, rfl⟩ p₀
  have hdiff : (zzErrDouble (ψ p₀))⁻¹ * p₀ = Multiplicative.ofAdd (-(2 * a), 1 - 2 * b) := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_inv, toAdd_zzErrDouble, hψ, toAdd_ofAdd, toAdd_ofAdd]
    ext <;> dsimp <;> ring
  have hlen : wordLength (zzErrGenSet k) ((zzErrDouble (ψ p₀))⁻¹ * p₀) =
      (-(2 * a) - 2 * (k : ℤ) * (1 - 2 * b)).natAbs + (1 - 2 * b).natAbs := by
    rw [hdiff, wordLength_zzErrGenSet]
  have hbig : Nat.ceil ε + 1 ≤ (-(2 * a) - 2 * (k : ℤ) * (1 - 2 * b)).natAbs := by
    have hodd : 1 - 2 * b ≥ 1 ∨ 1 - 2 * b ≤ -1 := by omega
    have hk_ge : (a.natAbs : ℤ) + (Nat.ceil ε : ℤ) + 1 ≤ (k : ℤ) := by
      dsimp only [k]; push_cast; omega
    have ha_le : -(a.natAbs : ℤ) ≤ a ∧ a ≤ (a.natAbs : ℤ) := by omega
    rcases hodd with hm | hm
    · have hmul : 2 * (k : ℤ) ≤ 2 * (k : ℤ) * (1 - 2 * b) := by nlinarith
      omega
    · have hmul : 2 * (k : ℤ) * (1 - 2 * b) ≤ -(2 * (k : ℤ)) := by nlinarith
      omega
  have hd_cast : ((Nat.ceil ε + 1 : ℕ) : ℝ) ≤ wordDist (zzErrGenSet k) (zzErrDouble (ψ p₀)) p₀ := by
    rw [wordDist_def, hlen]
    exact_mod_cast (by omega : Nat.ceil ε + 1 ≤
      (-(2 * a) - 2 * (k : ℤ) * (1 - 2 * b)).natAbs + (1 - 2 * b).natAbs)
  have hceil : ε ≤ (Nat.ceil ε : ℝ) := Nat.le_ceil ε
  have : ((Nat.ceil ε + 1 : ℕ) : ℝ) ≤ ε := hd_cast.trans hd
  push_cast at this
  linarith

/-- The quotient class of `zzErrDouble` in `UQIsomQuotient (Multiplicative (ℤ × ℤ)) zzErrFamily _`
has no right inverse. -/
theorem zzErrDouble_no_right_inverse_uQIsomQuotient :
    ¬ ∃ q : UQIsomQuotient (Multiplicative (ℤ × ℤ)) zzErrFamily zzErrFamily_closure_eq_top,
      (⟦⟨zzErrDouble, mem_uQIsomSubmonoid_iff.mpr zzErrDouble_mem_uQIsom⟩⟧ :
        UQIsomQuotient (Multiplicative (ℤ × ℤ)) zzErrFamily
          zzErrFamily_closure_eq_top) * q = 1 := by
  rintro ⟨q, hq⟩
  refine Quotient.inductionOn q (fun ψ hψ ↦ ?_) hq
  rw [uQIsomQuotient_mul_mk, uQIsomQuotient_one_def] at hψ
  have heq : (⟨zzErrDouble, mem_uQIsomSubmonoid_iff.mpr zzErrDouble_mem_uQIsom⟩ :
      UQIsomSubmonoid (Multiplicative (ℤ × ℤ)) zzErrFamily zzErrFamily_closure_eq_top) * ψ ≈ 1 :=
    Quotient.exact hψ
  have hiden := (uQIsomSubmonoid_equiv_one_iff _).mp heq
  rw [coe_mul_uQIsomSubmonoid] at hiden
  exact zzErrDouble_no_right_inverse_iden ψ.1 hiden

/-- The image of `zzErrDouble` under `uQIsomQuotientMk` has no right inverse in the image of
`uQIsomQuotientMk`. -/
theorem zzErrDouble_no_right_inverse_uQIsomQuotientMk :
    ¬ ∃ ψ : UQIsomSubmonoid (Multiplicative (ℤ × ℤ)) zzErrFamily zzErrFamily_closure_eq_top,
      uQIsomQuotientMk (Multiplicative (ℤ × ℤ)) zzErrFamily zzErrFamily_closure_eq_top
        ⟨zzErrDouble, mem_uQIsomSubmonoid_iff.mpr zzErrDouble_mem_uQIsom⟩ *
      uQIsomQuotientMk (Multiplicative (ℤ × ℤ)) zzErrFamily zzErrFamily_closure_eq_top ψ = 1 := by
  rintro ⟨ψ, hψ⟩
  rw [← map_mul, uQIsomQuotientMk_eq_one_iff, coe_mul_uQIsomSubmonoid] at hψ
  exact zzErrDouble_no_right_inverse_iden ψ.1 hψ

/-- The quotient class of `zzErrDouble` in `UQIsomQuotient (Multiplicative (ℤ × ℤ)) zzErrFamily _`
is not a unit. -/
theorem zzErrDouble_not_isUnit_uQIsomQuotient :
    ¬ IsUnit (⟦⟨zzErrDouble, mem_uQIsomSubmonoid_iff.mpr zzErrDouble_mem_uQIsom⟩⟧ :
      UQIsomQuotient (Multiplicative (ℤ × ℤ)) zzErrFamily zzErrFamily_closure_eq_top) :=
  fun h ↦ zzErrDouble_no_right_inverse_uQIsomQuotient h.exists_right_inv

/-- For a general infinite family of finite symmetric generating sets, the composition monoid
`UQIsomQuotient G 𝔖 hgen` fails to have right inverses and hence is not a group. -/
theorem uQIsomQuotient_not_group_general :
    ¬ ∀ x : UQIsomQuotient (Multiplicative (ℤ × ℤ)) zzErrFamily zzErrFamily_closure_eq_top,
      ∃ y, x * y = 1 :=
  fun h ↦ zzErrDouble_no_right_inverse_uQIsomQuotient (h _)

end Erratum5

end Papers.arxiv_1005_5569

end
