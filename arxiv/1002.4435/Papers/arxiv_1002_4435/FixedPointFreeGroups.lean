module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. De Loera, C. Hillar, P. N. Malkin, M.
   Omar, "Recognizing Graph Theoretic Properties with Polynomial Ideals", arXiv:1002.4435,
   https://arxiv.org/abs/1002.4435. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_1002_4435.PermutationAlternating
public import Papers.arxiv_1002_4435.PermutationGroups

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.Perm.Cycle.Power
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Direct Products, Strongly Fixed-Point Free Subgroups & Dihedral Erratum (Section 4.2, Part 3)

This module formalizes the remaining Section 4.2 results of J. A. De Loera, C. Hillar, P. N. Malkin,
and M. Omar, *"Recognizing Graph Theoretic Properties with Polynomial Ideals"*
(`arXiv:1002.4435v3`, `ejc.tex:1015-1030`):

1. **Binary & finite-indexed direct products (`ejc.tex:1015-1016`)**:
   - Binary: `prodPermSubgroup`, `mem_prodPermSubgroup_iff`, `isPermutationSummableOn_prod`, and
     `isExactPermGroup_prod`.
   - Finite-indexed (`H₁ × ⋯ × H_m` and `S_{n₁} × ⋯ × S_{n_m}`): `sigmaPermSubgroup`,
     `sigmaPermSubgroup_def`, `mem_sigmaPermSubgroup_iff`, `isPermutationSummableOn_sigma`,
     `isPermutationSummableOn_sigma_top`, `isExactPermGroupOn_sigma`, `isExactPermGroup_sigma`,
     and `isExactPermGroup_sigma_top`.
2. **Strongly fixed-point free subgroups & `n`-cycles (`ejc.tex:1017-1030`)**:
   - `IsStronglyFixedPointFreeOn` / `IsStronglyFixedPointFree`,
     `isPermutationSummableOn_of_isStronglyFixedPointFreeOn`,
     `isExactPermGroup_of_isStronglyFixedPointFree`, `isStronglyFixedPointFree_zpowers_cycle`, and
     `isExactPermGroup_zpowers_cycle`.
3. **Dihedral erratum & regular-action repair (`ejc.tex:1030`)**:
   - `not_isStronglyFixedPointFree_of_card_eq_four_mul` &
     `dihedralFourSubgroupInS4_isomorphic_and_not_sfp`: disproves the paper's remark that dihedral
     groups of order `4n` inside `S_{2n}` are strongly fixed-point free.
   - `dihedralRegularSubgroup`, `dihedralRegularSubgroup_iso_and_sfp`,
     `dihedralRegularSubgroup_isomorphic_and_sfp`, and `dihedralRegularSubgroup_exact`: sharp repair
     embedding `DihedralGroup (2 * n)` via its regular action in `S_{4n}`.

All declarations live in `namespace Papers.arxiv_1002_4435` and use only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1002_4435

/-! ### Direct Products, Strongly Fixed-Point Free Subgroups & Dihedral (`ejc.tex:1015-1030`) -/

section ProductsAndFixedPointFree

/-- Direct product subgroup of `A₁ ≤ Equiv.Perm α₁` and `A₂ ≤ Equiv.Perm α₂` acting on
`α₁ ⊕ α₂`. -/
def prodPermSubgroup {α₁ α₂ : Type*} (A₁ : Subgroup (Equiv.Perm α₁))
    (A₂ : Subgroup (Equiv.Perm α₂)) : Subgroup (Equiv.Perm (α₁ ⊕ α₂)) :=
  (A₁.prod A₂).map (Equiv.Perm.sumCongrHom α₁ α₂)

/-- Definitional unfolding of `prodPermSubgroup`. -/
lemma prodPermSubgroup_def {α₁ α₂ : Type*} (A₁ : Subgroup (Equiv.Perm α₁))
    (A₂ : Subgroup (Equiv.Perm α₂)) :
    prodPermSubgroup A₁ A₂ = (A₁.prod A₂).map (Equiv.Perm.sumCongrHom α₁ α₂) := by
  delta prodPermSubgroup; rfl

/-- Membership characterization for `prodPermSubgroup A₁ A₂`. -/
@[simp]
theorem mem_prodPermSubgroup_iff {α₁ α₂ : Type*} {A₁ : Subgroup (Equiv.Perm α₁)}
    {A₂ : Subgroup (Equiv.Perm α₂)} {σ : Equiv.Perm (α₁ ⊕ α₂)} :
    σ ∈ prodPermSubgroup A₁ A₂ ↔
      ∃ σ₁ ∈ A₁, ∃ σ₂ ∈ A₂, Equiv.Perm.sumCongrHom α₁ α₂ (σ₁, σ₂) = σ := by
  rw [prodPermSubgroup_def, Subgroup.mem_map]
  simp only [Subgroup.mem_prod, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

private lemma pad_perm_sum {α : Type*} [Fintype α] [DecidableEq α]
    (A : Subgroup (Equiv.Perm α)) {m : ℕ} (s : Fin m → A) {k : ℕ} (τ : Fin k → A)
    (hτ : ∀ i j : α, ∑ r : Fin m, permConfigOn (s r).1 (i, j) =
      (if i = j then 1 else 0) + ∑ u : Fin k, permConfigOn (τ u).1 (i, j)) :
    ∃ τ' : Fin (m - 1) → A, ∀ i j : α, ∑ r : Fin m, permConfigOn (s r).1 (i, j) =
      (if i = j then 1 else 0) + ∑ u : Fin (m - 1), permConfigOn (τ' u).1 (i, j) := by
  rcases isEmpty_or_nonempty α with hEmpty | hne
  · exact ⟨fun _ ↦ 1, fun a ↦ hEmpty.elim a⟩
  · obtain ⟨a₀⟩ := hne
    have hm_pos : 0 < m := by
      have h := hτ a₀ a₀
      by_contra hm0
      have hm_eq : m = 0 := by omega
      subst hm_eq
      simp only [Finset.univ_eq_empty, Finset.sum_empty, ↓reduceIte] at h
      omega
    have hcard_eq : m = 1 + k := by
      have hsum_lhs : ∑ p : α × α, ∑ r : Fin m, permConfigOn (s r).1 p = m * Fintype.card α := by
        rw [Finset.sum_comm]
        simp [permConfigOn_sum]
      have hsum_rhs : ∑ p : α × α,
          ((if p.1 = p.2 then (1 : ℕ) else 0) + ∑ u : Fin k, permConfigOn (τ u).1 p) =
          Fintype.card α + k * Fintype.card α := by
        rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        congr 1
        · rw [Fintype.sum_prod_type]
          simp
        · simp [permConfigOn_sum]
      have heq_sum : ∑ p : α × α, ∑ r : Fin m, permConfigOn (s r).1 p =
          ∑ p : α × α, ((if p.1 = p.2 then 1 else 0) + ∑ u : Fin k, permConfigOn (τ u).1 p) :=
        Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ hτ i j
      rw [hsum_lhs, hsum_rhs] at heq_sum
      have : m * Fintype.card α = (1 + k) * Fintype.card α := by linarith
      exact Nat.eq_of_mul_eq_mul_right (@Fintype.card_pos α _ ⟨a₀⟩) this
    have hk_eq : k = m - 1 := by omega
    subst hk_eq
    exact ⟨τ, hτ⟩

/-- Direct products preserve permutation summability (`ejc.tex:1015-1016`). -/
theorem isPermutationSummableOn_prod {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂]
    {A₁ : Subgroup (Equiv.Perm α₁)} {A₂ : Subgroup (Equiv.Perm α₂)}
    (h₁ : IsPermutationSummableOn A₁) (h₂ : IsPermutationSummableOn A₂) :
    IsPermutationSummableOn (prodPermSubgroup A₁ A₂) := by
  rw [isPermutationSummableOn_def] at h₁ h₂ ⊢
  dsimp only at h₁ h₂ ⊢
  classical
  intro m σ hdom
  have hmem : ∀ r : Fin m,
      ∃ σ₁ ∈ A₁, ∃ σ₂ ∈ A₂, Equiv.Perm.sumCongrHom α₁ α₂ (σ₁, σ₂) = (σ r).1 :=
    fun r ↦ mem_prodPermSubgroup_iff.mp (σ r).2
  let s₁ : Fin m → A₁ := fun r ↦ ⟨(hmem r).choose, (hmem r).choose_spec.1⟩
  let s₂ : Fin m → A₂ := fun r ↦ ⟨(hmem r).choose_spec.2.choose,
    (hmem r).choose_spec.2.choose_spec.1⟩
  have hσ_eq : ∀ r : Fin m,
      (σ r).1 = Equiv.Perm.sumCongrHom α₁ α₂ ((s₁ r).1, (s₂ r).1) := fun r ↦
    ((hmem r).choose_spec.2.choose_spec.2).symm
  have hdom₁ : ∀ i j : α₁, (if i = j then 1 else 0) ≤
      ∑ r : Fin m, permConfigOn (s₁ r).1 (i, j) := fun i j ↦ by
    have h := hdom (Sum.inl i) (Sum.inl j)
    refine le_trans (by split_ifs <;> simp_all) (h.trans_eq ?_)
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hσ_eq r]
    simp only [permConfigOn_apply, Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sumCongr_apply,
      Sum.map_inl, Sum.inl.injEq]
  have hdom₂ : ∀ i j : α₂, (if i = j then 1 else 0) ≤
      ∑ r : Fin m, permConfigOn (s₂ r).1 (i, j) := fun i j ↦ by
    have h := hdom (Sum.inr i) (Sum.inr j)
    refine le_trans (by split_ifs <;> simp_all) (h.trans_eq ?_)
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hσ_eq r]
    simp only [permConfigOn_apply, Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sumCongr_apply,
      Sum.map_inr, Sum.inr.injEq]
  obtain ⟨k₁, τ₁, hτ₁⟩ := h₁ m s₁ (fun i j ↦ by convert hdom₁ i j)
  obtain ⟨k₂, τ₂, hτ₂⟩ := h₂ m s₂ (fun i j ↦ by convert hdom₂ i j)
  obtain ⟨τ₁', hτ₁'⟩ := pad_perm_sum A₁ s₁ τ₁ (fun i j ↦ by convert hτ₁ i j)
  obtain ⟨τ₂', hτ₂'⟩ := pad_perm_sum A₂ s₂ τ₂ (fun i j ↦ by convert hτ₂ i j)
  refine ⟨m - 1, fun u ↦ ⟨Equiv.Perm.sumCongrHom α₁ α₂ ((τ₁' u).1, (τ₂' u).1),
    mem_prodPermSubgroup_iff.mpr ⟨(τ₁' u).1, (τ₁' u).2, (τ₂' u).1, (τ₂' u).2, rfl⟩⟩, ?_⟩
  rintro (i₁ | i₂) (j₁ | j₂)
  · have h := hτ₁' i₁ j₁
    simp only [hσ_eq, permConfigOn_apply, Equiv.Perm.sumCongrHom_apply,
      Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at h ⊢
    convert h
  · simp [hσ_eq, permConfigOn_apply, Equiv.Perm.sumCongrHom_apply]
  · simp [hσ_eq, permConfigOn_apply, Equiv.Perm.sumCongrHom_apply]
  · have h := hτ₂' i₂ j₂
    simp only [hσ_eq, permConfigOn_apply, Equiv.Perm.sumCongrHom_apply,
      Equiv.Perm.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at h ⊢
    convert h

private lemma isPermutationSummableOn_map_permCongr {α β : Type*} [Fintype α] [Fintype β]
    {A : Subgroup (Equiv.Perm α)} (e : α ≃ β) (hA : IsPermutationSummableOn A) :
    IsPermutationSummableOn (A.map (Equiv.permCongrHom e).toMonoidHom) := by
  rw [isPermutationSummableOn_def] at hA ⊢
  dsimp only at hA ⊢
  classical
  intro m σ hdom
  let ePerm := Equiv.permCongrHom e
  have hmem : ∀ r : Fin m, ∃ τ ∈ A, ePerm τ = (σ r).1 := fun r ↦ by
    obtain ⟨τ, hτ, hEq⟩ := Subgroup.mem_map.mp (σ r).2
    exact ⟨τ, hτ, hEq⟩
  let s : Fin m → A := fun r ↦ ⟨(hmem r).choose, (hmem r).choose_spec.1⟩
  have hdom' : ∀ a b : α,
      (if a = b then 1 else 0) ≤ ∑ r : Fin m, permConfigOn (s r).1 (a, b) := fun a b ↦ by
    have h := hdom (e a) (e b)
    refine le_trans (by split_ifs <;> simp_all [e.apply_eq_iff_eq]) (h.trans_eq ?_)
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsr : ePerm (s r).1 = (σ r).1 := (hmem r).choose_spec.2
    rw [← hsr]
    simp only [permConfigOn_apply, ePerm, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, e.apply_eq_iff_eq]
  obtain ⟨k, τ, hτ⟩ := hA m s (fun a b ↦ by convert hdom' a b)
  refine ⟨k, fun u ↦ ⟨ePerm (τ u).1, Subgroup.mem_map.mpr ⟨(τ u).1, (τ u).2, rfl⟩⟩,
    fun i j ↦ ?_⟩
  have h := hτ (e.symm i) (e.symm j)
  refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans (h.trans ?_)
  · have hsr : ePerm (s r).1 = (σ r).1 := (hmem r).choose_spec.2
    rw [← hsr]
    simp only [permConfigOn_apply, ePerm, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
      Equiv.eq_symm_apply]
    split_ifs <;> simp_all
  · congr 1
    · split_ifs <;> simp_all [e.symm.injective.eq_iff]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [permConfigOn_apply, ePerm, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
        Equiv.eq_symm_apply]
      split_ifs <;> simp_all

private lemma isExactPermGroupOn_of_isPermutationSummableOn {α : Type*} [Fintype α]
    {A : Subgroup (Equiv.Perm α)} (hA : IsPermutationSummableOn A) :
    IsExactPermGroupOn A := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have hsum : IsPermutationSummable (A.map (Equiv.permCongrHom e).toMonoidHom) := by
    rw [isPermutationSummable_def]
    exact isPermutationSummableOn_map_permCongr e hA
  have hex : IsExactPermGroupOn (A.map (Equiv.permCongrHom e).toMonoidHom) :=
    Eq.mp (isExactPermGroup_def _) (groebner_one _ hsum)
  have hback := hex.map_permCongr e.symm
  have heq : (A.map (Equiv.permCongrHom e).toMonoidHom).map
      (Equiv.permCongrHom e.symm).toMonoidHom = A := by
    ext σ
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe]
    constructor
    · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
      have hτ' : e.symm.permCongr (e.permCongr τ) = τ := by
        ext x
        simp
      rwa [hτ']
    · intro hσ
      exact ⟨e.permCongr σ, ⟨σ, hσ, rfl⟩, by ext x; simp⟩
  rwa [heq] at hback

/-- Direct products of permutation summable subgroups are exact (`ejc.tex:1015-1016`). -/
theorem isExactPermGroup_prod {n₁ n₂ : ℕ} {A₁ : Subgroup (Equiv.Perm (Fin n₁))}
    {A₂ : Subgroup (Equiv.Perm (Fin n₂))}
    (h₁ : IsPermutationSummable A₁) (h₂ : IsPermutationSummable A₂) :
    IsExactPermGroup
      ((prodPermSubgroup A₁ A₂).map (Equiv.permCongrHom finSumFinEquiv).toMonoidHom) :=
  groebner_one _ <| by
    rw [isPermutationSummable_def]
    exact isPermutationSummableOn_map_permCongr finSumFinEquiv <|
      isPermutationSummableOn_prod
        (Eq.mp (isPermutationSummable_def A₁) h₁) (Eq.mp (isPermutationSummable_def A₂) h₂)

/-- Finite-indexed direct product subgroup of `H i ≤ Equiv.Perm (α i)` acting blockwise on the
disjoint union `Σ i, α i` via `Equiv.Perm.sigmaCongrRightHom` (`ejc.tex:1015-1016`). -/
def sigmaPermSubgroup {ι : Type*} {α : ι → Type*}
    (H : ∀ i, Subgroup (Equiv.Perm (α i))) : Subgroup (Equiv.Perm (Σ i, α i)) :=
  (Subgroup.pi Set.univ H).map (Equiv.Perm.sigmaCongrRightHom α)

/-- Definitional unfolding of `sigmaPermSubgroup`. -/
lemma sigmaPermSubgroup_def {ι : Type*} {α : ι → Type*}
    (H : ∀ i, Subgroup (Equiv.Perm (α i))) :
    sigmaPermSubgroup H = (Subgroup.pi Set.univ H).map (Equiv.Perm.sigmaCongrRightHom α) := by
  delta sigmaPermSubgroup; rfl

/-- Membership characterization for `sigmaPermSubgroup H`. -/
@[simp]
theorem mem_sigmaPermSubgroup_iff {ι : Type*} {α : ι → Type*}
    {H : ∀ i, Subgroup (Equiv.Perm (α i))} {σ : Equiv.Perm (Σ i, α i)} :
    σ ∈ sigmaPermSubgroup H ↔
      ∃ f : ∀ i, Equiv.Perm (α i), (∀ i, f i ∈ H i) ∧ Equiv.Perm.sigmaCongrRightHom α f = σ := by
  rw [sigmaPermSubgroup_def, Subgroup.mem_map]
  simp only [Subgroup.mem_pi, Set.mem_univ, forall_true_left]

/-- Finite-indexed direct products `H₁ × ⋯ × H_m` preserve permutation summability
(`ejc.tex:1015-1016`). -/
theorem isPermutationSummableOn_sigma {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] {H : ∀ i, Subgroup (Equiv.Perm (α i))}
    (hH : ∀ i, IsPermutationSummableOn (H i)) :
    IsPermutationSummableOn (sigmaPermSubgroup H) := by
  rw [isPermutationSummableOn_def]
  dsimp only
  classical
  intro m σ hdom
  have hmem : ∀ r : Fin m, ∃ f : ∀ i, Equiv.Perm (α i),
      (∀ i, f i ∈ H i) ∧ Equiv.Perm.sigmaCongrRightHom α f = (σ r).1 :=
    fun r ↦ mem_sigmaPermSubgroup_iff.mp (σ r).2
  let s : ∀ i, Fin m → H i := fun i r ↦ ⟨(hmem r).choose i, (hmem r).choose_spec.1 i⟩
  have hσ_eq : ∀ r : Fin m,
      (σ r).1 = Equiv.Perm.sigmaCongrRightHom α (fun i ↦ (s i r).1) := fun r ↦
    ((hmem r).choose_spec.2).symm
  have hdom_i : ∀ (i : ι) (a b : α i), (if a = b then 1 else 0) ≤
      ∑ r : Fin m, permConfigOn (s i r).1 (a, b) := fun i a b ↦ by
    have h := hdom ⟨i, a⟩ ⟨i, b⟩
    refine le_trans (by split_ifs with hab hsig <;> simp_all) (h.trans_eq ?_)
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hσ_eq r]
    simp only [permConfigOn_apply, Equiv.Perm.sigmaCongrRightHom, MonoidHom.coe_mk, OneHom.coe_mk,
      Equiv.Perm.sigmaCongrRight, Equiv.sigmaCongrRight_apply, Sigma.mk.injEq, heq_eq_eq, true_and]
  have hpad : ∀ i : ι, ∃ τ' : Fin (m - 1) → H i, ∀ a b : α i,
      ∑ r : Fin m, permConfigOn (s i r).1 (a, b) =
        (if a = b then 1 else 0) + ∑ u : Fin (m - 1), permConfigOn (τ' u).1 (a, b) := fun i ↦ by
    have hHi := Eq.mp (isPermutationSummableOn_def (H i)) (hH i)
    obtain ⟨k, τ, hτ⟩ := hHi m (s i) (fun a b ↦ by convert hdom_i i a b)
    exact pad_perm_sum (H i) (s i) τ (fun a b ↦ by convert hτ a b)
  let τ' : ∀ i, Fin (m - 1) → H i := fun i ↦ (hpad i).choose
  have hτ' : ∀ (i : ι) (a b : α i),
      ∑ r : Fin m, permConfigOn (s i r).1 (a, b) =
        (if a = b then 1 else 0) + ∑ u : Fin (m - 1), permConfigOn (τ' i u).1 (a, b) :=
    fun i ↦ (hpad i).choose_spec
  refine ⟨m - 1, fun u ↦ ⟨Equiv.Perm.sigmaCongrRightHom α (fun i ↦ (τ' i u).1),
    mem_sigmaPermSubgroup_iff.mpr ⟨fun i ↦ (τ' i u).1, fun i ↦ (τ' i u).2, rfl⟩⟩, ?_⟩
  rintro ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    have h := hτ' i a b
    simp only [hσ_eq, permConfigOn_apply, Equiv.Perm.sigmaCongrRightHom, MonoidHom.coe_mk,
      OneHom.coe_mk, Equiv.Perm.sigmaCongrRight, Equiv.sigmaCongrRight_apply, Sigma.mk.injEq,
      heq_eq_eq, true_and] at h ⊢
    convert h
  · have hne : (⟨i, a⟩ : Σ k, α k) ≠ ⟨j, b⟩ := fun h ↦ hij (congrArg Sigma.fst h)
    have hne_apply : ∀ (f : ∀ k, Equiv.Perm (α k)),
        Equiv.Perm.sigmaCongrRightHom α f ⟨i, a⟩ ≠ ⟨j, b⟩ := fun f h ↦
      hij (congrArg Sigma.fst h)
    simp only [hσ_eq, permConfigOn_apply, hne, ↓reduceIte, hne_apply, Finset.sum_const_zero,
      add_zero]

/-- Finite-indexed products of full symmetric groups `S_{n₁} × ⋯ × S_{n_m}` are permutation
summable (`ejc.tex:1015-1016`). -/
theorem isPermutationSummableOn_sigma_top {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] :
    IsPermutationSummableOn
      (sigmaPermSubgroup (fun i ↦ (⊤ : Subgroup (Equiv.Perm (α i))))) :=
  isPermutationSummableOn_sigma (fun i ↦ isPermutationSummableOn_top (α i))

/-- Finite-indexed direct products of permutation summable subgroups are exact on `Σ i, α i`
(`ejc.tex:1015-1016`). -/
theorem isExactPermGroupOn_sigma {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    {H : ∀ i, Subgroup (Equiv.Perm (α i))} (hH : ∀ i, IsPermutationSummableOn (H i)) :
    IsExactPermGroupOn (sigmaPermSubgroup H) :=
  isExactPermGroupOn_of_isPermutationSummableOn (isPermutationSummableOn_sigma hH)

/-- Finite-indexed direct products `H₁ × ⋯ × H_m` of permutation summable subgroups, embedded in
`Equiv.Perm (Fin (∑ i, n i))` via `finSigmaFinEquiv`, are exact (`ejc.tex:1015-1016`). -/
theorem isExactPermGroup_sigma {m : ℕ} {n : Fin m → ℕ}
    {H : ∀ i : Fin m, Subgroup (Equiv.Perm (Fin (n i)))}
    (hH : ∀ i, IsPermutationSummable (H i)) :
    IsExactPermGroup
      ((sigmaPermSubgroup H).map (Equiv.permCongrHom finSigmaFinEquiv).toMonoidHom) :=
  groebner_one _ <| by
    rw [isPermutationSummable_def]
    exact isPermutationSummableOn_map_permCongr finSigmaFinEquiv <|
      isPermutationSummableOn_sigma (fun i ↦ Eq.mp (isPermutationSummable_def (H i)) (hH i))

/-- Finite-indexed products `S_{n₁} × ⋯ × S_{n_m}` of full symmetric groups, embedded in
`Equiv.Perm (Fin (∑ i, n i))` via `finSigmaFinEquiv`, are exact (`ejc.tex:1015-1016`). -/
theorem isExactPermGroup_sigma_top {m : ℕ} (n : Fin m → ℕ) :
    IsExactPermGroup
      ((sigmaPermSubgroup (fun i : Fin m ↦ (⊤ : Subgroup (Equiv.Perm (Fin (n i)))))).map
        (Equiv.permCongrHom finSigmaFinEquiv).toMonoidHom) :=
  isExactPermGroup_sigma (fun i ↦ isPermutationSummable_top (n i))

/-- A subgroup `A ≤ Equiv.Perm α` is *strongly fixed-point free* if every non-identity
permutation `σ ∈ A \ {1}` moves every point `i : α` (`ejc.tex:1017-1019`). -/
def IsStronglyFixedPointFreeOn {α : Type*} (A : Subgroup (Equiv.Perm α)) : Prop :=
  ∀ σ ∈ A, σ ≠ 1 → ∀ i : α, σ i ≠ i

/-- Definitional unfolding of `IsStronglyFixedPointFreeOn`. -/
lemma isStronglyFixedPointFreeOn_def {α : Type*} (A : Subgroup (Equiv.Perm α)) :
    IsStronglyFixedPointFreeOn A = (∀ σ ∈ A, σ ≠ 1 → ∀ i : α, σ i ≠ i) := by
  delta IsStronglyFixedPointFreeOn; rfl

/-- Strongly fixed-point free subgroups of `Equiv.Perm (Fin n)`. -/
def IsStronglyFixedPointFree {n : ℕ} (A : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  IsStronglyFixedPointFreeOn A

/-- Definitional unfolding of `IsStronglyFixedPointFree`. -/
lemma isStronglyFixedPointFree_def {n : ℕ} (A : Subgroup (Equiv.Perm (Fin n))) :
    IsStronglyFixedPointFree A = IsStronglyFixedPointFreeOn A := by
  delta IsStronglyFixedPointFree; rfl

/-- Every strongly fixed-point free subgroup is permutation summable (`ejc.tex:1025-1028`). -/
theorem isPermutationSummableOn_of_isStronglyFixedPointFreeOn {α : Type*} [Fintype α]
    {A : Subgroup (Equiv.Perm α)} (hsfp : IsStronglyFixedPointFreeOn A) :
    IsPermutationSummableOn A := by
  rw [isPermutationSummableOn_def]
  dsimp only
  classical
  intro m σ hdom
  rcases isEmpty_or_nonempty α with hEmpty | hne
  · exact ⟨0, Fin.elim0, fun i ↦ hEmpty.elim i⟩
  · obtain ⟨i₀⟩ := hne
    have hpos : 0 < ∑ r : Fin m, permConfigOn (σ r).1 (i₀, i₀) :=
      lt_of_lt_of_le Nat.zero_lt_one (by simpa using hdom i₀ i₀)
    obtain ⟨r₀, -, hr₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hfix : (σ r₀).1 i₀ = i₀ := by
      rw [permConfigOn_apply] at hr₀
      split_ifs at hr₀ with h
      · exact h
      · exact absurd rfl hr₀
    have hr₀_one : (σ r₀).1 = 1 := by
      by_contra hne
      exact hsfp (σ r₀).1 (σ r₀).2 hne i₀ hfix
    have hm_pos : 0 < m := Fin.pos r₀
    let eFin : Fin m ≃ Option (Fin (m - 1)) :=
      (Equiv.swap r₀ ⟨0, hm_pos⟩).trans
        ⟨fun i ↦ if h : i.val = 0 then none else some ⟨i.val - 1, by omega⟩,
          fun o ↦ match o with
            | none => ⟨0, hm_pos⟩
            | some j => ⟨j.val + 1, by omega⟩,
          fun i ↦ by by_cases h : i.val = 0 <;> simp [h, Fin.ext_iff]; omega,
          fun o ↦ by cases o <;> simp⟩
    refine ⟨m - 1, fun s ↦ σ (eFin.symm (some s)), fun i j ↦ ?_⟩
    have hsum_split : ∑ r : Fin m, permConfigOn (σ r).1 (i, j) =
        permConfigOn (σ r₀).1 (i, j) +
          ∑ s : Fin (m - 1), permConfigOn (σ (eFin.symm (some s))).1 (i, j) := by
      rw [← Fintype.sum_equiv eFin.symm _
        (fun r ↦ permConfigOn (σ r).1 (i, j)) (fun _ ↦ rfl)]
      rw [Fintype.sum_option]
      congr 1
      have he0 : eFin.symm none = r₀ := by
        simp [eFin, Equiv.swap_apply_right]
      rw [he0]
    rw [hsum_split, hr₀_one]
    simp only [permConfigOn_apply, Equiv.Perm.one_apply]
    congr 1

/-- **Corollary (`ejc.tex:1021-1028`)**: every strongly fixed-point free subgroup
`A ≤ Equiv.Perm (Fin n)` is exact. -/
theorem isExactPermGroup_of_isStronglyFixedPointFree {n : ℕ} {A : Subgroup (Equiv.Perm (Fin n))}
    (hsfp : IsStronglyFixedPointFree A) :
    IsExactPermGroup A := by
  rw [isStronglyFixedPointFree_def] at hsfp
  refine groebner_one A ?_
  rw [isPermutationSummable_def]
  exact isPermutationSummableOn_of_isStronglyFixedPointFreeOn hsfp

/-- The cyclic subgroup generated by an `n`-cycle `c : Equiv.Perm (Fin n)` is strongly fixed-point
free and therefore exact (`ejc.tex:1030`). -/
theorem isStronglyFixedPointFree_zpowers_cycle {n : ℕ} {c : Equiv.Perm (Fin n)}
    (hc : c.IsCycle) (hsupp : c.support = Finset.univ) :
    IsStronglyFixedPointFree (Subgroup.zpowers c) := by
  rw [isStronglyFixedPointFree_def, isStronglyFixedPointFreeOn_def]
  intro σ hσ hne i hfix
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
  have hcmov : c i ≠ i := by
    rw [← Equiv.Perm.mem_support, hsupp]
    exact Finset.mem_univ i
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast] at hfix hne
    have hdvd : orderOf c ∣ m := (hc.pow_apply_eq_self_iff hcmov).mp hfix
    exact hne (orderOf_dvd_iff_pow_eq_one.mp hdvd)
  · rw [zpow_neg, zpow_natCast] at hfix hne
    have hfix' : (c ^ m) i = i := by
      change (c ^ m).symm i = i at hfix
      exact ((Equiv.symm_apply_eq (c ^ m)).mp hfix).symm
    have hdvd : orderOf c ∣ m := (hc.pow_apply_eq_self_iff hcmov).mp hfix'
    have hm1 : c ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
    exact hne (by simp [hm1])

/-- Corollary (`ejc.tex:1030`): the subgroup generated by any `n`-cycle is exact. -/
theorem isExactPermGroup_zpowers_cycle {n : ℕ} {c : Equiv.Perm (Fin n)}
    (hc : c.IsCycle) (hsupp : c.support = Finset.univ) :
    IsExactPermGroup (Subgroup.zpowers c) :=
  isExactPermGroup_of_isStronglyFixedPointFree (isStronglyFixedPointFree_zpowers_cycle hc hsupp)

/-- **Erratum (`ejc.tex:1030`)**: for every `n ≥ 1`, no subgroup `A ≤ Equiv.Perm (Fin (2 * n))`
of order `4 * n` (in particular, no copy of `DihedralGroup (2 * n)` inside `S_{2n}`) can be
strongly fixed-point free, since evaluating at `0 : Fin (2 * n)` forces a collision by
pigeonhole (`2 * n < 4 * n`). -/
theorem not_isStronglyFixedPointFree_of_card_eq_four_mul {n : ℕ} (hn : 1 ≤ n)
    (A : Subgroup (Equiv.Perm (Fin (2 * n)))) (hcard : Nat.card A = 4 * n) :
    ¬ IsStronglyFixedPointFree A := by
  classical
  intro hsfp
  rw [isStronglyFixedPointFree_def, isStronglyFixedPointFreeOn_def] at hsfp
  let f : A → Fin (2 * n) := fun σ ↦ σ.1 ⟨0, by omega⟩
  have hlt : Fintype.card (Fin (2 * n)) < Fintype.card A := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
    omega
  obtain ⟨σ₁, σ₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hτ_ne : (σ₁⁻¹ * σ₂ : Equiv.Perm (Fin (2 * n))) ≠ 1 := by
    intro h1
    apply hne
    apply Subtype.ext
    calc
      (σ₁ : Equiv.Perm (Fin (2 * n))) = σ₁.1 * 1 := (mul_one _).symm
      _ = σ₁.1 * (σ₁.1⁻¹ * σ₂.1) := by rw [← h1, Subgroup.coe_inv]
      _ = σ₂.1 := mul_inv_cancel_left _ _
  have hτ_fix : (σ₁⁻¹ * σ₂ : Equiv.Perm (Fin (2 * n))) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    change σ₁.1.symm (σ₂.1 ⟨0, by omega⟩) = ⟨0, by omega⟩
    rw [Equiv.symm_apply_eq]
    exact hfeq.symm
  exact hsfp _ (A.mul_mem (A.inv_mem σ₁.2) σ₂.2) hτ_ne ⟨0, by omega⟩ hτ_fix

/-- Concrete witness for the `ejc.tex:1030` erratum (`n = 2`): the natural dihedral symmetry
group `D_4` of the square inside `Equiv.Perm (Fin 4)` has order `8 = 4 * 2`, is isomorphic to
`DihedralGroup 4`, and fails to be strongly fixed-point free. -/
noncomputable def dihedralFourSubgroupInS4 : Subgroup (Equiv.Perm (Fin 4)) :=
  Subgroup.closure
    {⟨fun i ↦ -i, fun i ↦ -i, neg_neg, neg_neg⟩,
      ⟨fun i ↦ 1 - i, fun i ↦ 1 - i, sub_sub_cancel 1, sub_sub_cancel 1⟩}

/-- The dihedral subgroup `dihedralFourSubgroupInS4 ≤ S_4` is isomorphic to `DihedralGroup 4`
and fails to be strongly fixed-point free. -/
theorem dihedralFourSubgroupInS4_isomorphic_and_not_sfp :
    Nonempty (DihedralGroup 4 ≃* dihedralFourSubgroupInS4) ∧
    Nat.card dihedralFourSubgroupInS4 = 4 * 2 ∧
    ¬ IsStronglyFixedPointFree dihedralFourSubgroupInS4 := by
  let s : Equiv.Perm (Fin 4) := ⟨fun i ↦ -i, fun i ↦ -i, neg_neg, neg_neg⟩
  let t : Equiv.Perm (Fin 4) :=
    ⟨fun i ↦ 1 - i, fun i ↦ 1 - i, sub_sub_cancel 1, sub_sub_cancel 1⟩
  have hs2 : s * s = 1 := by ext i; fin_cases i <;> decide
  have ht2 : t * t = 1 := by ext i; fin_cases i <;> decide
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg (fun p : Equiv.Perm (Fin 4) ↦ p 1) h
    revert this; decide
  have ht1 : t ≠ 1 := by
    intro h
    have := congrArg (fun p : Equiv.Perm (Fin 4) ↦ p 0) h
    revert this; decide
  have hord : orderOf (s * t) = 4 := by
    have hpow4 : (s * t) ^ 4 = 1 := by ext i; fin_cases i <;> decide
    have hpow2 : (s * t) ^ 2 ≠ 1 := by
      intro h
      have := congrArg (fun p : Equiv.Perm (Fin 4) ↦ p 0) h
      revert this; decide
    have hdvd : orderOf (s * t) ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hpow4
    have hndvd : ¬ orderOf (s * t) ∣ 2 := fun h ↦ hpow2 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hpos : 0 < orderOf (s * t) := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨4, by decide, hpow4⟩)
    have hle : orderOf (s * t) ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    interval_cases h : orderOf (s * t) <;> simp_all
  let e := TauCeti.dihedralGroupMulEquiv (G := dihedralFourSubgroupInS4)
    (s := ⟨s, Subgroup.subset_closure (Or.inl rfl)⟩)
    (t := ⟨t, Subgroup.subset_closure (Or.inr rfl)⟩)
    (Subtype.ext hs2) (Subtype.ext ht2) (fun h ↦ hs1 (congrArg Subtype.val h))
    (fun h ↦ ht1 (congrArg Subtype.val h)) (by
      change orderOf (⟨s * t, _⟩ : dihedralFourSubgroupInS4) = 4
      simpa using hord) (by
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ -
      change x ∈ dihedralFourSubgroupInS4 at hx
      refine Subgroup.closure_induction (p := fun y hy ↦ (⟨y, hy⟩ : dihedralFourSubgroupInS4) ∈
        Subgroup.closure _) ?_ ?_ ?_ ?_ hx
      · rintro y (rfl | rfl)
        · exact Subgroup.subset_closure (Or.inl rfl)
        · exact Subgroup.subset_closure (Or.inr rfl)
      · exact one_mem _
      · intro a b _ _ ha hb; exact mul_mem ha hb
      · intro a _ ha; exact inv_mem ha)
  have hcard : Nat.card dihedralFourSubgroupInS4 = 4 * 2 := by
    rw [Nat.card_congr e.toEquiv.symm, Nat.card_eq_fintype_card, DihedralGroup.card]
  refine ⟨⟨e⟩, hcard, not_isStronglyFixedPointFree_of_card_eq_four_mul (n := 2) (by decide) _ hcard⟩

/-- **Sharp repair (`ejc.tex:1030`)**: for `n ≥ 1`, the regular left-multiplication action of
`DihedralGroup (2 * n)` of order `4 * n` embeds into `Equiv.Perm (Fin (4 * n))`, yielding a
subgroup `dihedralRegularSubgroup n ≤ S_{4n}` isomorphic to `DihedralGroup (2 * n)` that is
strongly fixed-point free and hence exact. -/
noncomputable def dihedralRegularSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin (4 * n))) :=
  if hn : 1 ≤ n then
    let _ : NeZero (2 * n) := ⟨by omega⟩
    let eFin : DihedralGroup (2 * n) ≃ Fin (4 * n) :=
      (Fintype.equivFin (DihedralGroup (2 * n))).trans
        (finCongr (by rw [DihedralGroup.card]; omega))
    ((Equiv.permCongrHom eFin).toMonoidHom.comp
      (MulAction.toPermHom (DihedralGroup (2 * n)) (DihedralGroup (2 * n)))).range
  else ⊥

/-- For `n ≥ 1`, `dihedralRegularSubgroup n ≤ Equiv.Perm (Fin (4 * n))` is isomorphic to
`DihedralGroup (2 * n)` and is strongly fixed-point free (standard Lean axioms only). -/
theorem dihedralRegularSubgroup_iso_and_sfp {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (DihedralGroup (2 * n) ≃* dihedralRegularSubgroup n) ∧
    IsStronglyFixedPointFree (dihedralRegularSubgroup n) := by
  have hnz : NeZero (2 * n) := ⟨by omega⟩
  let eFin : DihedralGroup (2 * n) ≃ Fin (4 * n) :=
    (Fintype.equivFin (DihedralGroup (2 * n))).trans
      (finCongr (by rw [DihedralGroup.card]; omega))
  let φ : DihedralGroup (2 * n) →* Equiv.Perm (Fin (4 * n)) :=
    (Equiv.permCongrHom eFin).toMonoidHom.comp
      (MulAction.toPermHom (DihedralGroup (2 * n)) (DihedralGroup (2 * n)))
  have hsub : dihedralRegularSubgroup n = φ.range := by
    simp only [dihedralRegularSubgroup, dite_eq_left hn]
    rfl
  have hinj : Function.Injective φ := by
    intro g₁ g₂ heq
    have h1 := congrArg (fun σ : Equiv.Perm (Fin (4 * n)) ↦ σ (eFin 1)) heq
    simp only [φ, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      Equiv.permCongrHom_coe, Equiv.permCongr_apply, MulAction.toPermHom_apply,
      MulAction.toPerm_apply, smul_eq_mul, Equiv.symm_apply_apply, mul_one] at h1
    exact eFin.injective h1
  have hsfp : IsStronglyFixedPointFree (dihedralRegularSubgroup n) := by
    rw [isStronglyFixedPointFree_def, isStronglyFixedPointFreeOn_def, hsub]
    rintro σ ⟨g, rfl⟩ hne i hfix
    apply hne
    have hmul : g * eFin.symm i = eFin.symm i := by
      have := congrArg eFin.symm hfix
      simpa [φ, Equiv.permCongrHom_coe, Equiv.permCongr_apply, MulAction.toPermHom_apply,
        MulAction.toPerm_apply, smul_eq_mul] using this
    have hg1 : g = 1 := mul_eq_right.mp hmul
    simp [hg1]
  exact ⟨⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hsub.symm)⟩, hsfp⟩

/-- For `n > 0`, there exists a subgroup `A ≤ Equiv.Perm (Fin (4 * n))` isomorphic to
`DihedralGroup (2 * n)` that is strongly fixed-point free (standard Lean axioms only). -/
theorem dihedralRegularSubgroup_isomorphic_and_sfp {n : ℕ} (hn : 0 < n) :
    ∃ A : Subgroup (Equiv.Perm (Fin (4 * n))),
      Nonempty (DihedralGroup (2 * n) ≃* A) ∧ IsStronglyFixedPointFree A :=
  ⟨dihedralRegularSubgroup n, dihedralRegularSubgroup_iso_and_sfp hn⟩

/-- For `n ≥ 1`, `dihedralRegularSubgroup n ≤ Equiv.Perm (Fin (4 * n))` is isomorphic to
`DihedralGroup (2 * n)`, is strongly fixed-point free, and is exact. -/
theorem dihedralRegularSubgroup_exact {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (DihedralGroup (2 * n) ≃* dihedralRegularSubgroup n) ∧
    IsStronglyFixedPointFree (dihedralRegularSubgroup n) ∧
    IsExactPermGroup (dihedralRegularSubgroup n) := by
  obtain ⟨hiso, hsfp⟩ := dihedralRegularSubgroup_iso_and_sfp hn
  exact ⟨hiso, hsfp, isExactPermGroup_of_isStronglyFixedPointFree hsfp⟩

end ProductsAndFixedPointFree

end Papers.arxiv_1002_4435
