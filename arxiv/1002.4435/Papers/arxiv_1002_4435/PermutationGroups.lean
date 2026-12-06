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

public import PaperLib.RingTheory.Groebner.MatrixOrder.Basic
public import Papers.arxiv_1002_4435.PermutationAlternating
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex
public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic

import PaperLib.Combinatorics.Hall.Permutation
import PaperLib.RingTheory.Groebner.BinomialIdeal
import PaperLib.RingTheory.Groebner.InitialIdealDim
import PaperLib.RingTheory.Groebner.ToricTwoLevel
import PaperLib.RingTheory.StanleyReisner.Defs
import Mathlib.Tactic.Linarith
import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced

/-!
# Permutation Summability and Theorem `groebner` (Section 4.2, Part 2)

This module formalizes permutation summability, Birkhoff's integral decomposition for the full
symmetric group, and Theorem `groebner` (1) & (2) in Section 4.2 of J. A. De Loera, C. Hillar,
P. N. Malkin, and M. Omar, *"Recognizing Graph Theoretic Properties with Polynomial Ideals"*
(`arXiv:1002.4435v1`, `ejc.tex:983-1013`):

1. **Permutation summability & Birkhoff's theorem (`ejc.tex:983-986`)**:
   - `IsPermutationSummableOn` / `IsPermutationSummable`.
   - `isPermutationSummableOn_top` / `isPermutationSummable_top` (via Hall's marriage theorem).
2. **Theorem `groebner` (`ejc.tex:987-1013`)**:
   - `groebner_one`: any permutation summable subgroup `A ≤ S_n` has squarefree reverse-lex
     initial ideals and is therefore exact (via `ToricTwoLevel`).
   - `permMatrix_add_sub_mem`: for any `P₁, P₂, Q ∈ A` with `P₁ + P₂ - Q ≥ 0`, the permutation
     `P₂ * Q⁻¹ * P₁ ∈ A` satisfies `P₁ + P₂ = Q + R`.
   - `groebner_two`: if `permGroupToricIdeal n A` has a quadratic Gröbner basis for every reverse
     lexicographic ordering, then `A` is exact.
   - `isExactPermGroup_top`: the full symmetric group `S_n = ⊤` is exact.

All declarations live in `namespace Papers.arxiv_1002_4435` and rely solely on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), invoking the Sturmfels–Sullivant theorem
from `PaperLib.RingTheory.Groebner.ToricTwoLevel`.
-/

public section

namespace Papers.arxiv_1002_4435

open MvPolynomial
open scoped MonomialOrder

/-! ### Permutation Summability and Theorem `groebner` (`ejc.tex:983-1013`) -/

section GroebnerTheorem

/-- A subgroup `A ≤ Equiv.Perm α` is *permutation summable* if whenever a nonnegative sum of
permutation matrices `∑ r, P_{σ r}` dominates the identity `I` entrywise, `∑ r, P_{σ r} - I`
is again a finite sum of permutation matrices in `A`. -/
def IsPermutationSummableOn {α : Type*} [Fintype α] (A : Subgroup (Equiv.Perm α)) : Prop :=
  let _ := Classical.decEq α
  ∀ (m : ℕ) (σ : Fin m → A),
    (∀ i j : α, (if i = j then (1 : ℕ) else 0) ≤ ∑ r : Fin m, permConfigOn (σ r).1 (i, j)) →
    ∃ (k : ℕ) (τ : Fin k → A), ∀ i j : α,
      ∑ r : Fin m, permConfigOn (σ r).1 (i, j) =
        (if i = j then 1 else 0) + ∑ s : Fin k, permConfigOn (τ s).1 (i, j)

/-- Definitional unfolding of `IsPermutationSummableOn`. -/
lemma isPermutationSummableOn_def {α : Type*} [Fintype α] (A : Subgroup (Equiv.Perm α)) :
    IsPermutationSummableOn A =
      (let _ := Classical.decEq α
      ∀ (m : ℕ) (σ : Fin m → A),
        (∀ i j : α,
          (if i = j then (1 : ℕ) else 0) ≤ ∑ r : Fin m, permConfigOn (σ r).1 (i, j)) →
        ∃ (k : ℕ) (τ : Fin k → A), ∀ i j : α,
          ∑ r : Fin m, permConfigOn (σ r).1 (i, j) =
            (if i = j then 1 else 0) + ∑ s : Fin k, permConfigOn (τ s).1 (i, j)) := by
  delta IsPermutationSummableOn; rfl

/-- Permutation summability for subgroups of `Equiv.Perm (Fin n)`. -/
def IsPermutationSummable {n : ℕ} (A : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  IsPermutationSummableOn A

/-- Definitional unfolding of `IsPermutationSummable`. -/
lemma isPermutationSummable_def {n : ℕ} (A : Subgroup (Equiv.Perm (Fin n))) :
    IsPermutationSummable A = IsPermutationSummableOn A := by
  delta IsPermutationSummable; rfl

private lemma decomp_doublyStochasticNat {α : Type*} [Fintype α] :
    ∀ (k : ℕ) (M : α × α → ℕ),
      (∀ i : α, ∑ j : α, M (i, j) = k) →
      (∀ j : α, ∑ i : α, M (i, j) = k) →
      ∃ τ : Fin k → Equiv.Perm α, ∀ i j : α, M (i, j) = ∑ s : Fin k, permConfigOn (τ s) (i, j) := by
  classical
  intro k
  induction k with
  | zero =>
    intro M hrow _
    refine ⟨Fin.elim0, fun i j ↦ ?_⟩
    have h0 : ∑ j' : α, M (i, j') = 0 := hrow i
    have hij : M (i, j) = 0 :=
      Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_univ j)
    simp [hij]
  | succ k ih =>
    intro M hrow hcol
    let P : α → α → Prop := fun i j ↦ 0 < M (i, j)
    have hhall : ∀ S : Finset α,
        S.card ≤ (Finset.univ.filter fun j ↦ ∃ i ∈ S, P i j).card := by
      intro S
      let T : Finset α := Finset.univ.filter fun j ↦ ∃ i ∈ S, P i j
      have hsum_lhs : (k + 1) * S.card = ∑ i ∈ S, ∑ j ∈ T, M (i, j) := by
        calc
          (k + 1) * S.card = ∑ _i ∈ S, (k + 1) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ i ∈ S, ∑ j : α, M (i, j) := Finset.sum_congr rfl fun i _ ↦ (hrow i).symm
          _ = ∑ i ∈ S, ∑ j ∈ T, M (i, j) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [← Finset.sum_subset (Finset.subset_univ T)]
            intro j _ hjT
            by_contra hpos
            exact hjT (Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hi, Nat.pos_of_ne_zero hpos⟩)
      have hsum_rhs : ∑ i ∈ S, ∑ j ∈ T, M (i, j) ≤ (k + 1) * T.card := by
        rw [Finset.sum_comm]
        calc
          ∑ j ∈ T, ∑ i ∈ S, M (i, j) ≤ ∑ j ∈ T, ∑ i : α, M (i, j) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset (Finset.subset_univ S)
          _ = ∑ _j ∈ T, (k + 1) := Finset.sum_congr rfl fun j _ ↦ hcol j
          _ = (k + 1) * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact Nat.le_of_mul_le_mul_left (hsum_lhs.trans_le hsum_rhs) (Nat.succ_pos k)
    obtain ⟨π, hπ⟩ := (Equiv.Perm.all_card_le_filter_card_iff_exists P).mp hhall
    let M' : α × α → ℕ := fun p ↦ M p - permConfigOn π p
    have hle : ∀ i j : α, permConfigOn π (i, j) ≤ M (i, j) := fun i j ↦ by
      rw [permConfigOn_apply]
      split_ifs with hij
      · subst hij; exact hπ i
      · exact Nat.zero_le _
    have hrow' : ∀ i : α, ∑ j : α, M' (i, j) = k := fun i ↦ by
      have hsum : ∑ j : α, (M' (i, j) + permConfigOn π (i, j)) = ∑ j : α, M (i, j) :=
        Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hle i j)
      rw [Finset.sum_add_distrib, hrow i] at hsum
      have hπrow : ∑ j : α, permConfigOn π (i, j) = 1 := by
        simp [permConfigOn_apply]
      omega
    have hcol' : ∀ j : α, ∑ i : α, M' (i, j) = k := fun j ↦ by
      have hsum : ∑ i : α, (M' (i, j) + permConfigOn π (i, j)) = ∑ i : α, M (i, j) :=
        Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i j)
      rw [Finset.sum_add_distrib, hcol j] at hsum
      have hπcol : ∑ i : α, permConfigOn π (i, j) = 1 := by
        simp only [permConfigOn_apply]
        have heq : ∑ i : α, (if π i = j then 1 else 0) =
            ∑ i : α, (if i = π.symm j then 1 else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            congr 1; exact propext ⟨fun h ↦ by rw [← h, Equiv.symm_apply_apply],
              fun h ↦ by rw [h, Equiv.apply_symm_apply]⟩
        rw [heq, Finset.sum_ite_eq' Finset.univ (π.symm j)]
        simp
      omega
    obtain ⟨τ, hτ⟩ := ih M' hrow' hcol'
    refine ⟨Fin.cons π τ, fun i j ↦ ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    have hsuc : M (i, j) = permConfigOn π (i, j) + M' (i, j) := by
      have := Nat.sub_add_cancel (hle i j)
      dsimp [M']
      omega
    rw [hsuc, hτ i j]
    rfl

/-- **Birkhoff's integral decomposition**: the full symmetric group `⊤ : Subgroup (Equiv.Perm α)`
is permutation summable (`ejc.tex:984-985`). -/
theorem isPermutationSummableOn_top (α : Type*) [Fintype α] :
    IsPermutationSummableOn (⊤ : Subgroup (Equiv.Perm α)) := by
  classical
  intro m σ hdom
  rcases isEmpty_or_nonempty α with hEmpty | hne
  · refine ⟨0, Fin.elim0, fun i ↦ hEmpty.elim i⟩
  · have hm_pos : 0 < m := by
      obtain ⟨i₀⟩ := hne
      have hi := hdom i₀ i₀
      simp only [↓reduceIte] at hi
      by_contra hm0
      have hm_eq : m = 0 := by omega
      subst hm_eq
      simp at hi
    let M : α × α → ℕ := fun p ↦ (∑ r : Fin m, permConfigOn (σ r).1 p) -
      (if p.1 = p.2 then 1 else 0)
    have hrow : ∀ i : α, ∑ j : α, M (i, j) = m - 1 := fun i ↦ by
      have hadd : ∑ j : α, (M (i, j) + (if i = j then 1 else 0)) =
          ∑ j : α, ∑ r : Fin m, permConfigOn (σ r).1 (i, j) :=
        Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hdom i j)
      rw [Finset.sum_add_distrib] at hadd
      have hid : ∑ j : α, (if i = j then 1 else 0) = 1 := by simp
      have hsumσ : ∑ j : α, ∑ r : Fin m, permConfigOn (σ r).1 (i, j) = m := by
        rw [Finset.sum_comm]
        simp [permConfigOn_apply]
      omega
    have hcol : ∀ j : α, ∑ i : α, M (i, j) = m - 1 := fun j ↦ by
      have hadd : ∑ i : α, (M (i, j) + (if i = j then 1 else 0)) =
          ∑ i : α, ∑ r : Fin m, permConfigOn (σ r).1 (i, j) :=
        Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hdom i j)
      rw [Finset.sum_add_distrib] at hadd
      have hid : ∑ i : α, (if i = j then 1 else 0) = 1 := by simp
      have hsumσ : ∑ i : α, ∑ r : Fin m, permConfigOn (σ r).1 (i, j) = m := by
        rw [Finset.sum_comm]
        have h1 : ∀ r : Fin m, ∑ i : α, permConfigOn (σ r).1 (i, j) = 1 := fun r ↦ by
          simp only [permConfigOn_apply]
          have heq : ∑ i : α, (if (σ r).1 i = j then 1 else 0) =
              ∑ i : α, (if i = (σ r).1.symm j then 1 else 0) :=
            Finset.sum_congr rfl fun i _ ↦ by
              congr 1; exact propext ⟨fun h ↦ by rw [← h, Equiv.symm_apply_apply],
                fun h ↦ by rw [h, Equiv.apply_symm_apply]⟩
          rw [heq, Finset.sum_ite_eq' Finset.univ ((σ r).1.symm j)]
          simp
        simp_rw [h1]
        simp
      omega
    obtain ⟨τ, hτ⟩ := decomp_doublyStochasticNat (m - 1) M hrow hcol
    refine ⟨m - 1, fun s ↦ ⟨τ s, Subgroup.mem_top _⟩, fun i j ↦ ?_⟩
    have hsub : ∑ r : Fin m, permConfigOn (σ r).1 (i, j) =
        (if i = j then 1 else 0) + M (i, j) := by
      have := Nat.sub_add_cancel (hdom i j)
      dsimp [M]
      omega
    rw [hsub, hτ i j]

/-- Birkhoff permutation summability specialized to `⊤ : Subgroup (Equiv.Perm (Fin n))`. -/
theorem isPermutationSummable_top (n : ℕ) :
    IsPermutationSummable (⊤ : Subgroup (Equiv.Perm (Fin n))) :=
  isPermutationSummableOn_top (Fin n)

private lemma isExactPermGroup_fin_zero (A : Subgroup (Equiv.Perm (Fin 0))) :
    IsExactPermGroup A := by
  rw [isExactPermGroup_def, isExactPermGroupOn_def, Optimization.SumOfSquares.isTwoLevel_iff]
  refine ⟨0, Fin.elim0, fun j ↦ j.elim0, ?_, fun j ↦ j.elim0⟩
  have hsub : Subsingleton ((Fin 0 × Fin 0) → ℝ) := inferInstance
  have hne : (permGroupPointSetOn A).Nonempty := by
    rw [permGroupPointSetOn_def]
    exact ⟨_, ⟨1, rfl⟩⟩
  rw [hne.eq_univ, convexHull_univ]
  ext x
  simp

private lemma permGroupToricIdeal_degree_eq {α : Type*} [Fintype α] (hpos : 0 < Fintype.card α)
    (A : Subgroup (Equiv.Perm α)) {u v : A →₀ ℕ}
    (hlin : Finsupp.linearCombination ℕ (fun σ : A ↦ permConfigOn σ.1) u =
      Finsupp.linearCombination ℕ (fun σ : A ↦ permConfigOn σ.1) v) :
    u.degree = v.degree := by
  have hsum_lin : ∀ w : A →₀ ℕ,
      ∑ p : α × α, (Finsupp.linearCombination ℕ (fun σ : A ↦ permConfigOn σ.1) w) p =
        w.degree * Fintype.card α := fun w ↦ by
    rw [Finsupp.linearCombination_apply]
    simp_rw [Finsupp.sum, Finset.sum_apply', Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, permConfigOn_sum]
    rw [← Finset.sum_mul, Finsupp.degree_eq_weight_one]
    simp [Finsupp.weight_apply, Finsupp.sum]
  have h1 := hsum_lin u
  have h2 := hsum_lin v
  rw [hlin] at h1
  exact Nat.eq_of_mul_eq_mul_right hpos (h1.symm.trans h2)

private lemma reduced_toric_disjoint_support {α : Type*} [Fintype α]
    (A : Subgroup (Equiv.Perm α)) {m : MonomialOrder A} {G : Set (MvPolynomial A ℂ)}
    (hG : m.IsReducedGroebnerBasis G (permGroupToricIdealOn A)) {g : MvPolynomial A ℂ}
    (hg : g ∈ G) {u v : A →₀ ℕ} (hg_eq : g = monomial u (1 : ℂ) - monomial v 1)
    (hdeg_u : m.degree g = u) (hvu : v ≺[m] u) :
    Disjoint u.support v.support := by
  classical
  rw [Finset.disjoint_left]
  intro σ hσu hσv
  have hu1 : 1 ≤ u σ := Finsupp.mem_support_iff.mp hσu |> Nat.pos_of_ne_zero
  have hv1 : 1 ≤ v σ := Finsupp.mem_support_iff.mp hσv |> Nat.pos_of_ne_zero
  let u' : A →₀ ℕ := u - Finsupp.single σ 1
  let v' : A →₀ ℕ := v - Finsupp.single σ 1
  have hu_add : u' + Finsupp.single σ 1 = u := tsub_add_cancel_of_le (by
    intro τ; by_cases hτ : τ = σ <;> simp [hτ, hu1])
  have hv_add : v' + Finsupp.single σ 1 = v := tsub_add_cancel_of_le (by
    intro τ; by_cases hτ : τ = σ <;> simp [hτ, hv1])
  have hgI : g ∈ permGroupToricIdealOn A := hG.isGroebnerBasis.subset hg
  rw [permGroupToricIdealOn_def, hg_eq, TauCeti.monomial_sub_monomial_mem_toricIdeal_iff] at hgI
  have hlin' : Finsupp.linearCombination ℕ (fun ρ : A ↦ permConfigOn ρ.1) u' =
      Finsupp.linearCombination ℕ (fun ρ : A ↦ permConfigOn ρ.1) v' := by
    apply add_right_cancel (b := permConfigOn σ.1)
    have hstep : ∀ w : A →₀ ℕ,
        Finsupp.linearCombination ℕ (fun ρ : A ↦ permConfigOn ρ.1) (w + Finsupp.single σ 1) =
          Finsupp.linearCombination ℕ (fun ρ : A ↦ permConfigOn ρ.1) w + permConfigOn σ.1 :=
      fun w ↦ by rw [map_add, Finsupp.linearCombination_single, one_smul]
    rw [← hstep u', ← hstep v', hu_add, hv_add]
    exact hgI
  have hvu' : v' ≺[m] u' := by
    apply lt_of_add_lt_add_right (a := m.toSyn (Finsupp.single σ 1))
    rw [← map_add, ← map_add, hv_add, hu_add]
    exact hvu
  let f : MvPolynomial A ℂ := monomial u' 1 - monomial v' 1
  have hfI : f ∈ permGroupToricIdealOn A := by
    dsimp [f]
    rw [permGroupToricIdealOn_def, TauCeti.monomial_sub_monomial_mem_toricIdeal_iff]
    exact hlin'
  have hne' : u' ≠ v' := fun heq ↦ absurd (heq ▸ hvu') (lt_irrefl _)
  have hf0 : f ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial A ℂ ↦ p.coeff u') h0
    simp [f, hne'.symm] at hc
  have hfdeg : m.degree f = u' := by
    refine m.toSyn.injective (le_antisymm (m.degree_le_iff.2 fun α hα ↦ ?_) (m.le_degree ?_))
    · rcases Finset.mem_union.1 (support_sub _ _ _ hα) with h1 | h2
      · rw [Finset.mem_singleton.1 (support_monomial_subset h1)]
      · rw [Finset.mem_singleton.1 (support_monomial_subset h2)]
        exact hvu'.le
    · rw [mem_support_iff]
      simp [f, hne'.symm]
  obtain ⟨h, hhG, hh0, hhdeg⟩ := hG.isGroebnerBasis.exists_degree_le_degree hfI hf0
  rw [hfdeg] at hhdeg
  have hhle : m.degree h ≤ m.degree g := by
    rw [hdeg_u]
    exact hhdeg.trans (hu_add ▸ le_self_add)
  have hheq := hG.eq_of_degree_le hg hhG hhle
  subst hheq
  have hle_lt : m.toSyn u ≤ m.toSyn u' := by
    rw [← hdeg_u]
    exact m.toSyn_monotone hhdeg
  have hstrict : m.toSyn u' < m.toSyn u := by
    have h0 : (0 : m.syn) < m.toSyn (Finsupp.single σ 1) :=
      m.toSyn_lt_iff_ne_zero.2 ((m.toSyn_eq_zero_iff _).not.2
        (Finsupp.single_ne_zero.2 one_ne_zero))
    calc
      m.toSyn u' < m.toSyn u' + m.toSyn (Finsupp.single σ 1) := lt_add_of_pos_right _ h0
      _ = m.toSyn u := by rw [← map_add, hu_add]
  exact not_lt_of_ge hle_lt hstrict

private lemma isSquarefreeInitialIdeal_of_reducedGroebnerBasis {α : Type*} [Fintype α]
    (A : Subgroup (Equiv.Perm α)) {m : MonomialOrder A} {G : Set (MvPolynomial A ℂ)}
    (hG : m.IsReducedGroebnerBasis G (permGroupToricIdealOn A))
    (hsf : ∀ g ∈ G, ∃ s : Finset A,
      squarefreeMonomial ℂ s ∈ m.initialIdeal (permGroupToricIdealOn A) ∧
      (∑ ρ ∈ s, Finsupp.single ρ 1) ≤ m.degree g) :
    IsSquarefreeMonomialIdeal (m.initialIdeal (permGroupToricIdealOn A)) := by
  classical
  let S : Set (Finset A) :=
    {s : Finset A | squarefreeMonomial ℂ s ∈ m.initialIdeal (permGroupToricIdealOn A)}
  have hEq : m.initialIdeal (permGroupToricIdealOn A) = Ideal.span (squarefreeMonomial ℂ '' S) := by
    refine le_antisymm ?_ (Ideal.span_le.mpr (by rintro _ ⟨s, hs, rfl⟩; exact hs))
    rw [MonomialOrder.initialIdeal_def, hG.isGroebnerBasis.span_leadingTerm_image, Ideal.span_le]
    rintro _ ⟨g, hgG, rfl⟩
    obtain ⟨s, hs_mem, hs_le⟩ := hsf g hgG
    obtain ⟨d, hd⟩ := le_iff_exists_add.mp hs_le
    rw [MonomialOrder.leadingTerm, hd, ← mul_one (m.leadingCoeff g), ← C_mul_monomial,
      add_comm, ← mul_one (1 : ℂ), ← monomial_mul_monomial, ← squarefreeMonomial_eq_monomial]
    rw [← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨s, hs_mem, rfl⟩)
  rw [hEq]
  exact isSquarefreeMonomialIdeal_span_image S

private lemma exists_finset_toric_pureBinomial {α : Type*} [Fintype α]
    (A : Subgroup (Equiv.Perm α)) :
    ∃ P : Set ((A →₀ ℕ) × (A →₀ ℕ)),
      permGroupToricIdealOn A = MvPolynomial.pureBinomialIdeal ℂ P := by
  obtain ⟨P, -, hspan⟩ := TauCeti.exists_finset_toricIdeal_eq_span (fun σ : A ↦ permConfigOn σ.1)
  refine ⟨(P : Set ((A →₀ ℕ) × (A →₀ ℕ))), ?_⟩
  rw [permGroupToricIdealOn_def, hspan ℂ, MvPolynomial.pureBinomialIdeal_def]

private lemma degRevLex_comap_lt_of_max_elem {A : Type*} {k : ℕ} (e : A ≃ Fin k)
    {u' w : A →₀ ℕ} (hdeg : u'.degree = w.degree) (τ : A) (hwτ : 0 < w τ)
    (hlt_u' : ∀ ρ ∈ u'.support, e ρ < e τ) :
    w ≺[TauCeti.MonomialOrder.degRevLex.comapEquiv e] u' := by
  classical
  rw [MonomialOrder.comapEquiv_lt_iff, TauCeti.MonomialOrder.degRevLex_lt_iff,
    TauCeti.DegRevLex.lt_iff_exists]
  right
  have hdeg_map :
      (TauCeti.ofDegRevLex (TauCeti.toDegRevLex (w.mapDomain e))).degree =
        (TauCeti.ofDegRevLex (TauCeti.toDegRevLex (u'.mapDomain e))).degree := by
    simp only [TauCeti.ofDegRevLex_toDegRevLex, Finsupp.degree_mapDomain, hdeg]
  refine ⟨hdeg_map, ?_⟩
  have hwsupp : w.support.Nonempty := ⟨τ, Finsupp.mem_support_iff.mpr hwτ.ne'⟩
  obtain ⟨σ₀, hσ₀_mem, hσ₀_max⟩ := Finset.exists_max_image w.support e hwsupp
  have hτ_le : e τ ≤ e σ₀ := hσ₀_max τ (Finsupp.mem_support_iff.mpr hwτ.ne')
  refine ⟨e σ₀, fun j hj ↦ ?_, ?_⟩
  · have hwj : (w.mapDomain e) j = 0 := by
      rw [Finsupp.mapDomain_equiv_apply]
      by_contra hnz
      have hle := hσ₀_max (e.symm j) (Finsupp.mem_support_iff.mpr hnz)
      simp only [Equiv.apply_symm_apply] at hle
      exact absurd hle (not_le_of_gt hj)
    have huj : (u'.mapDomain e) j = 0 := by
      rw [Finsupp.mapDomain_equiv_apply]
      by_contra hnz
      have hlt := hlt_u' (e.symm j) (Finsupp.mem_support_iff.mpr hnz)
      simp only [Equiv.apply_symm_apply] at hlt
      exact absurd (hlt.le.trans hτ_le) (not_le_of_gt hj)
    simp only [TauCeti.ofDegRevLex_toDegRevLex, hwj, huj]
  · simp only [TauCeti.ofDegRevLex_toDegRevLex, Finsupp.mapDomain_equiv_apply,
      Equiv.symm_apply_apply]
    have hu0 : u' σ₀ = 0 := by
      by_contra hnz
      have hlt := hlt_u' σ₀ (Finsupp.mem_support_iff.mpr hnz)
      exact absurd (lt_of_lt_of_le hlt hτ_le) (lt_irrefl _)
    rw [hu0]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hσ₀_mem)

/-- **Theorem `groebner` (1) (`ejc.tex:990`)**: any permutation summable subgroup
`A ≤ Equiv.Perm (Fin n)` is exact (`IsTwoLevel`). -/
theorem groebner_one {n : ℕ} (A : Subgroup (Equiv.Perm (Fin n)))
    (hsum : IsPermutationSummable A) :
    IsExactPermGroup A := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isExactPermGroup_fin_zero A
  · rw [isExactPermGroup_def, isExactPermGroupOn_def, permGroupPointSetOn_def]
    refine MvPolynomial.sullivant_sturmfels_isTwoLevel_of_sum_eq_const
      (fun σ₁ σ₂ h ↦ Subtype.ext (permConfigOn_injective h))
      (Nat.cast_ne_zero.mpr hn.ne') (fun σ ↦ by
        have hs := permConfigOn_sum σ.1
        simp [← Nat.cast_sum, hs]) (fun e ↦ ?_)
    let m := TauCeti.MonomialOrder.degRevLex.comapEquiv e
    rw [← permGroupToricIdealOn_def A]
    change IsSquarefreeMonomialIdeal (m.initialIdeal (permGroupToricIdealOn A))
    obtain ⟨G, hG⟩ := m.exists_isReducedGroebnerBasis (permGroupToricIdealOn A)
    obtain ⟨P, hP_eq⟩ := exists_finset_toric_pureBinomial A
    have hG_pure : m.IsReducedGroebnerBasis G (MvPolynomial.pureBinomialIdeal ℂ P) := hP_eq ▸ hG
    refine isSquarefreeInitialIdeal_of_reducedGroebnerBasis A hG fun g hg ↦ ?_
    obtain ⟨v, hg_eq, hvu, -, -⟩ := hG_pure.exists_eq_monomial_sub_monomial_of_pureBinomialIdeal hg
    set u := m.degree g
    have hdisj := reduced_toric_disjoint_support A hG hg hg_eq rfl hvu
    have hgI : g ∈ permGroupToricIdealOn A := hG.isGroebnerBasis.subset hg
    rw [permGroupToricIdealOn_def, hg_eq, TauCeti.monomial_sub_monomial_mem_toricIdeal_iff] at hgI
    have hdeg_uv : u.degree = v.degree := permGroupToricIdeal_degree_eq (by simpa using hn) A hgI
    have hu_pos : 0 < u.degree := by
      have hu0 : u ≠ 0 := fun hu0 ↦ by
        have hlt : m.toSyn v < m.toSyn 0 := hu0 ▸ hvu
        rw [map_zero] at hlt
        exact not_lt_of_ge (m.zero_le (m.toSyn v)) hlt
      exact Nat.pos_of_ne_zero ((Finsupp.degree_eq_zero_iff u).not.mpr hu0)
    have hv_ne : v.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro hv0
      rw [hv0, map_zero] at hdeg_uv
      omega
    obtain ⟨τ, hτ_mem, hτ_max⟩ := Finset.exists_max_image v.support e hv_ne
    have hlt_u : ∀ ρ ∈ u.support, e ρ < e τ := by
      have hvu_lt : TauCeti.MonomialOrder.degRevLex.toSyn (v.mapDomain e) <
          TauCeti.MonomialOrder.degRevLex.toSyn (u.mapDomain e) :=
        (MonomialOrder.comapEquiv_lt_iff TauCeti.MonomialOrder.degRevLex e).mp hvu
      rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff_exists] at hvu_lt
      rcases hvu_lt with hlt_deg | ⟨_, j₀, hj₀_eq, hj₀_lt⟩
      · simp only [TauCeti.ofDegRevLex_toDegRevLex, Finsupp.degree_mapDomain] at hlt_deg
        rw [hdeg_uv] at hlt_deg
        exact absurd hlt_deg (lt_irrefl _)
      · simp only [TauCeti.ofDegRevLex_toDegRevLex,
          Finsupp.mapDomain_equiv_apply] at hj₀_eq hj₀_lt
        have hj₀_supp : e.symm j₀ ∈ v.support :=
          Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hj₀_lt))
        have hj₀_le : j₀ ≤ e τ := by
          simpa using hτ_max (e.symm j₀) hj₀_supp
        intro ρ hρ
        by_contra hge
        rw [not_lt] at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · have hρτ : ρ = τ := e.injective heq.symm
          exact Finset.disjoint_left.mp hdisj hρ (hρτ ▸ hτ_mem)
        · have heq' := hj₀_eq (e ρ) (lt_of_le_of_lt hj₀_le hgt)
          rw [Equiv.symm_apply_apply] at heq'
          have hnot : e.symm (e ρ) ∉ v.support := fun hmem ↦
            absurd (hτ_max _ hmem) (not_le_of_gt (by simpa using hgt))
          rw [Equiv.symm_apply_apply, Finsupp.notMem_support_iff] at hnot
          rw [hnot] at heq'
          exact absurd heq'.symm (Finsupp.mem_support_iff.mp hρ)
    have hcover : ∀ i : Fin n, ∃ ρ ∈ u.support, ρ.1 i = τ.1 i := fun i ↦ by
      have hcoord := congrArg (fun f : (Fin n × Fin n) →₀ ℕ ↦ f (i, τ.1 i)) hgI
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply',
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hcoord
      have hv_pos : 0 < ∑ x ∈ v.support, v x * permConfigOn x.1 (i, τ.1 i) := by
        have hterm : 1 ≤ v τ * permConfigOn τ.1 (i, τ.1 i) := by
          have h1 : 1 ≤ v τ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hτ_mem)
          simp [permConfigOn_apply, h1]
        exact lt_of_lt_of_le Nat.zero_lt_one (hterm.trans (Finset.single_le_sum
          (f := fun x ↦ v x * permConfigOn x.1 (i, τ.1 i)) (fun _ _ ↦ Nat.zero_le _) hτ_mem))
      rw [← hcoord] at hv_pos
      obtain ⟨ρ, hρ_mem, hρ_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv_pos.ne'
      have hpc : permConfigOn ρ.1 (i, τ.1 i) ≠ 0 := fun h0 ↦ by simp [h0] at hρ_pos
      rw [permConfigOn_apply] at hpc
      split_ifs at hpc with heq
      · exact ⟨ρ, hρ_mem, heq⟩
      · exact absurd rfl hpc
    let R : Finset A := Finset.univ.image fun i : Fin n ↦ (hcover i).choose
    have hR_sub : R ⊆ u.support := fun ρ hρ ↦ by
      rw [Finset.mem_image] at hρ
      obtain ⟨i, -, rfl⟩ := hρ
      exact (hcover i).choose_spec.1
    let u' : A →₀ ℕ := ∑ ρ ∈ R, Finsupp.single ρ 1
    have hu'_supp : ∀ ρ : A, u' ρ = if ρ ∈ R then 1 else 0 := fun ρ ↦ by
      rw [Finset.sum_apply']
      simp_rw [Finsupp.single_apply]
      by_cases hρ : ρ ∈ R
      · rw [Finset.sum_eq_single ρ]
        · simp [hρ]
        · intro x _ hx; simp [hx]
        · intro hx; exact absurd hρ hx
      · rw [Finset.sum_eq_zero fun x hx ↦ by simp [show x ≠ ρ from fun h ↦ hρ (h ▸ hx)]]
        simp [hρ]
    have hu'_le : u' ≤ u := fun ρ ↦ by
      rw [hu'_supp]
      split_ifs with hρ
      · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hR_sub hρ))
      · exact Nat.zero_le _
    let σList := R.toList
    have hdom : ∀ i j : Fin n, (if i = j then (1 : ℕ) else 0) ≤
        ∑ r : Fin σList.length,
          permConfigOn
            (⟨τ.1⁻¹ * (σList.get r).1, A.mul_mem (A.inv_mem τ.2) (σList.get r).2⟩ : A).1
            (i, j) := fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, permConfigOn_inv_mul_apply]
        have hmemR : (hcover i).choose ∈ R := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        obtain ⟨r, hr⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hmemR)
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))
        simp only [permConfigOn_apply]
        rw [hr, (hcover i).choose_spec.2]
        simp
      · simp [hij]
    obtain ⟨k, η, hη⟩ := hsum σList.length (fun r ↦ ⟨τ.1⁻¹ * (σList.get r).1,
      A.mul_mem (A.inv_mem τ.2) (σList.get r).2⟩) (fun i j ↦ by convert hdom i j)
    let v' : A →₀ ℕ := ∑ s : Fin k, Finsupp.single ⟨τ.1 * (η s).1, A.mul_mem τ.2 (η s).2⟩ 1
    let w : A →₀ ℕ := Finsupp.single τ 1 + v'
    have hlin_u' : Finsupp.linearCombination ℕ (fun ρ : A ↦ permConfigOn ρ.1) u' =
        Finsupp.linearCombination ℕ (fun ρ : A ↦ permConfigOn ρ.1) w := by
      ext ⟨i, j⟩
      have h1 : (Finsupp.linearCombination ℕ (fun ρ : A ↦ permConfigOn ρ.1) u') (i, j) =
          ∑ r : Fin σList.length, permConfigOn (σList.get r).1 (i, j) := by
        have hu'_eq : u' = ∑ r : Fin σList.length, Finsupp.single (σList.get r) 1 := by
          refine (Finset.sum_bij (fun r _ ↦ σList.get r)
            (fun r _ ↦ Finset.mem_toList.mp (List.get_mem σList r))
            (fun r₁ _ r₂ _ h ↦ (Finset.nodup_toList R).get_inj_iff.mp h)
            (fun ρ hρ ↦ by
              obtain ⟨r, hr⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hρ)
              exact ⟨r, Finset.mem_univ r, hr⟩)
            (fun _ _ ↦ rfl)).symm
        rw [hu'_eq, map_sum]
        simp [Finsupp.linearCombination_single, Finset.sum_apply']
      have h2 := hη i (τ.1⁻¹ j)
      simp only [permConfigOn_inv_mul_apply] at h2
      have hinv : τ.1 (τ.1⁻¹ j) = j := Equiv.apply_symm_apply τ.1 j
      rw [hinv] at h2
      have hτeq {inst : Decidable (i = τ.1⁻¹ j)} :
          @ite ℕ (i = τ.1⁻¹ j) inst 1 0 = permConfigOn τ.1 (i, j) := by
        simp only [permConfigOn_apply]
        by_cases hA : i = τ.1⁻¹ j
        · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hA)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h ((Equiv.eq_symm_apply τ.1).mp hA)))]
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hA h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hA ((Equiv.eq_symm_apply τ.1).mpr h)))]
      rw [h1, h2, hτeq]
      simp only [w, v', map_add, map_sum, Finsupp.linearCombination_single, one_smul,
        Finsupp.coe_add, Pi.add_apply, Finset.sum_apply']
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hback : permConfigOn (η s).1 (i, τ.1⁻¹ j) = permConfigOn (τ.1 * (η s).1) (i, j) := by
        have h := (permConfigOn_mul_apply_right τ.1 (η s).1 i (τ.1⁻¹ j)).symm
        rwa [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
      exact hback
    have hw_deg : u'.degree = w.degree :=
      permGroupToricIdeal_degree_eq (by simpa using hn) A hlin_u'
    have hwτ : 0 < w τ := by simp [w]
    have hlt_u' : ∀ ρ ∈ u'.support, e ρ < e τ := fun ρ hρ ↦ by
      have hρR : ρ ∈ R := by
        by_contra hnot
        have hz : u' ρ = 0 := by simp [hu'_supp, hnot]
        exact (Finsupp.mem_support_iff.mp hρ) hz
      exact hlt_u ρ (hR_sub hρR)
    have hlt_w : w ≺[m] u' := degRevLex_comap_lt_of_max_elem e hw_deg τ hwτ hlt_u'
    have hbin_mem : (monomial u' (1 : ℂ) - monomial w 1) ∈ permGroupToricIdealOn A := by
      rw [permGroupToricIdealOn_def, TauCeti.monomial_sub_monomial_mem_toricIdeal_iff]
      exact hlin_u'
    have hlt_mon : m.leadingTerm (monomial u' (1 : ℂ) - monomial w 1) = monomial u' 1 := by
      have hne : u' ≠ w := fun h ↦ absurd (h ▸ hlt_w) (lt_irrefl _)
      have hdeg_f : m.degree (monomial u' (1 : ℂ) - monomial w 1) = u' := by
        refine m.toSyn.injective (le_antisymm (m.degree_le_iff.2 fun α hα ↦ ?_) (m.le_degree ?_))
        · rcases Finset.mem_union.1 (support_sub _ _ _ hα) with h1 | h2
          · rw [Finset.mem_singleton.1 (support_monomial_subset h1)]
          · rw [Finset.mem_singleton.1 (support_monomial_subset h2)]
            exact hlt_w.le
        · rw [mem_support_iff]
          simp [hne.symm]
      rw [MonomialOrder.leadingTerm, MonomialOrder.leadingCoeff, hdeg_f]
      simp [hne.symm]
    have hmon_init : monomial u' (1 : ℂ) ∈ m.initialIdeal (permGroupToricIdealOn A) :=
      hlt_mon ▸ MonomialOrder.leadingTerm_mem_initialIdeal hbin_mem
    have hsf_eq : squarefreeMonomial ℂ R = monomial u' (1 : ℂ) := squarefreeMonomial_eq_monomial ℂ R
    have hu'_sum : ∑ ρ ∈ R, Finsupp.single ρ 1 = u' := rfl
    exact ⟨R, hsf_eq ▸ hmon_init, hu'_sum ▸ hu'_le⟩

/-- **Degree-2 permutation-summability identity (`ejc.tex:1011`)**: if `σ₁, σ₂, τ ∈ A` satisfy
`P_{σ₁} + P_{σ₂} - P_τ ≥ 0` entrywise, then `ρ := σ₂ * τ⁻¹ * σ₁ ∈ A` satisfies
`P_{σ₁} + P_{σ₂} = P_τ + P_ρ`. -/
theorem permMatrix_add_sub_mem {n : ℕ} {A : Subgroup (Equiv.Perm (Fin n))}
    {σ₁ σ₂ τ : Equiv.Perm (Fin n)} (h₁ : σ₁ ∈ A) (h₂ : σ₂ ∈ A) (hτ : τ ∈ A)
    (hnn : permConfig n τ ≤ permConfig n σ₁ + permConfig n σ₂) :
    ∃ ρ ∈ A, permConfig n σ₁ + permConfig n σ₂ = permConfig n τ + permConfig n ρ := by
  let ρ : Equiv.Perm (Fin n) := σ₂ * τ⁻¹ * σ₁
  refine ⟨ρ, A.mul_mem (A.mul_mem h₂ (A.inv_mem hτ)) h₁, ?_⟩
  ext ⟨i, j⟩
  have hcol : ∀ k : Fin n, τ k = σ₁ k ∨ τ k = σ₂ k := fun k ↦ by
    have hk := hnn (k, τ k)
    simp only [Finsupp.coe_add, Pi.add_apply, permConfig_apply, ↓reduceIte] at hk
    by_contra hneither
    rw [not_or] at hneither
    have h1 : σ₁ k ≠ τ k := fun h ↦ hneither.1 h.symm
    have h2 : σ₂ k ≠ τ k := fun h ↦ hneither.2 h.symm
    simp [h1, h2] at hk
  have hρi : (σ₁ i = τ i ∧ ρ i = σ₂ i) ∨ (σ₁ i ≠ τ i ∧ τ i = σ₂ i ∧ ρ i = σ₁ i) := by
    by_cases heq : σ₁ i = τ i
    · left
      refine ⟨heq, ?_⟩
      simp [ρ, Equiv.Perm.mul_apply, heq]
    · right
      have hτ2 : τ i = σ₂ i := (hcol i).resolve_left (fun h ↦ heq h.symm)
      refine ⟨heq, hτ2, ?_⟩
      let k : Fin n := τ⁻¹ (σ₁ i)
      have hτk : τ k = σ₁ i := Equiv.apply_symm_apply _ _
      have hki : k ≠ i := fun h ↦ heq (h ▸ hτk).symm
      have h1_ne : τ k ≠ σ₁ k := fun h ↦ hki (σ₁.injective (hτk.symm.trans h).symm)
      have h2_eq : τ k = σ₂ k := (hcol k).resolve_left h1_ne
      have hk_eq : σ₂ k = σ₁ i := h2_eq.symm.trans hτk
      change σ₂ (τ⁻¹ (σ₁ i)) = σ₁ i
      exact hk_eq
  simp only [Finsupp.coe_add, Pi.add_apply, permConfig_apply]
  rcases hρi with ⟨h1, h2⟩ | ⟨_, h2, h1⟩ <;> rw [h1, h2]
  simp [add_comm]

/-- **Theorem `groebner` (2) (`ejc.tex:992-993`)**: if `permGroupToricIdeal n A` admits a
quadratically generated Gröbner basis with respect to every reverse lexicographic ordering, then
`A` is exact. -/
theorem groebner_two {n : ℕ} (A : Subgroup (Equiv.Perm (Fin n)))
    (hquad : ∀ [Fintype A] (e : A ≃ Fin (Fintype.card A)),
      ∃ G : Set (MvPolynomial A ℂ),
        (TauCeti.MonomialOrder.degRevLex.comapEquiv e).IsGroebnerBasis G
          (permGroupToricIdeal n A) ∧
        ∀ g ∈ G, g.totalDegree ≤ 2) :
    IsExactPermGroup A := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isExactPermGroup_fin_zero A
  · rw [isExactPermGroup_def, isExactPermGroupOn_def, permGroupPointSetOn_def]
    refine MvPolynomial.sullivant_sturmfels_isTwoLevel_of_sum_eq_const
      (fun σ₁ σ₂ h ↦ Subtype.ext (permConfigOn_injective h))
      (Nat.cast_ne_zero.mpr hn.ne') (fun σ ↦ by
        have hs := permConfigOn_sum σ.1
        simp [← Nat.cast_sum, hs]) (fun e ↦ ?_)
    let m := TauCeti.MonomialOrder.degRevLex.comapEquiv e
    rw [← permGroupToricIdealOn_def A]
    change IsSquarefreeMonomialIdeal (m.initialIdeal (permGroupToricIdealOn A))
    obtain ⟨G, hG, hG_deg⟩ := hquad e
    rw [permGroupToricIdeal_def] at hG
    obtain ⟨G₀, hG₀⟩ := m.exists_isReducedGroebnerBasis (permGroupToricIdealOn A)
    obtain ⟨P, hP_eq⟩ := exists_finset_toric_pureBinomial A
    have hG₀_pure : m.IsReducedGroebnerBasis G₀ (MvPolynomial.pureBinomialIdeal ℂ P) := hP_eq ▸ hG₀
    refine isSquarefreeInitialIdeal_of_reducedGroebnerBasis A hG₀ fun g hg ↦ ?_
    obtain ⟨v, hg_eq, hvu, -, -⟩ := hG₀_pure.exists_eq_monomial_sub_monomial_of_pureBinomialIdeal hg
    set u := m.degree g
    have hdisj := reduced_toric_disjoint_support A hG₀ hg hg_eq rfl hvu
    have hg0 : g ≠ 0 := hG₀.ne_zero g hg
    obtain ⟨h, hhG, hh0, hhdeg⟩ := hG.exists_degree_le_degree (hG₀.isGroebnerBasis.subset hg) hg0
    obtain ⟨g', hg'G₀, -, hg'deg⟩ :=
      hG₀.isGroebnerBasis.exists_degree_le_degree (hG.subset hhG) hh0
    change m.degree h ≤ m.degree g at hhdeg
    have heq_g : g' = g := hG₀.eq_of_degree_le hg hg'G₀ (hg'deg.trans hhdeg)
    rw [heq_g] at hg'deg
    have hdeg_eq : u = m.degree h := le_antisymm hg'deg hhdeg
    have hdeg_le_two : u.degree ≤ 2 := by
      rw [hdeg_eq]
      exact (MvPolynomial.le_totalDegree (m.degree_mem_support hh0)).trans (hG_deg h hhG)
    have hgI : g ∈ permGroupToricIdealOn A := hG₀.isGroebnerBasis.subset hg
    rw [permGroupToricIdealOn_def, hg_eq, TauCeti.monomial_sub_monomial_mem_toricIdeal_iff] at hgI
    have hdeg_uv : u.degree = v.degree := permGroupToricIdeal_degree_eq (by simpa using hn) A hgI
    have hu_sf : ∀ ρ : A, u ρ ≤ 1 := fun ρ ↦ by
      by_contra hge
      have h2 : 2 ≤ u ρ := by omega
      have hle2 : u.degree ≤ 2 := hdeg_le_two
      have hsingle : u ρ ≤ u.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ρ)
      have huρ2 : u ρ = 2 := by omega
      have hu_eq : u = 2 • Finsupp.single ρ 1 := by
        ext σ
        by_cases hσ : σ = ρ
        · subst hσ; simp [huρ2]
        · by_contra hne
          have hσ0 : u σ ≠ 0 := fun h0 ↦ hne (by simp [h0, Ne.symm hσ])
          have hσ_mem : σ ∈ u.support := Finsupp.mem_support_iff.mpr hσ0
          have hρ_mem : ρ ∈ u.support := Finsupp.mem_support_iff.mpr (by omega)
          have hsum_ge : u ρ + u σ ≤ u.degree := by
            rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum]
            simp only [smul_eq_mul, mul_one]
            have := Finset.sum_le_sum_of_subset (f := fun x ↦ u x)
              (Finset.insert_subset_iff.mpr ⟨hρ_mem, Finset.singleton_subset_iff.mpr hσ_mem⟩)
            rw [Finset.sum_pair (Ne.symm hσ)] at this
            exact this
          have hpos : 1 ≤ u σ := Nat.pos_of_ne_zero hσ0
          omega
      have hv_deg2 : v.degree = 2 := by omega
      have hlin_diag : ∀ i : Fin n,
          (Finsupp.linearCombination ℕ (fun σ : A ↦ permConfigOn σ.1) u) (i, ρ.1 i) = 2 :=
        fun i ↦ by
          rw [hu_eq, map_nsmul, Finsupp.linearCombination_single, one_smul]
          simp [permConfigOn_apply]
      rw [hgI] at hlin_diag
      have hi0 : Fin n := ⟨0, hn⟩
      have hsum_v : ∑ σ ∈ v.support, v σ * permConfigOn σ.1 (hi0, ρ.1 hi0) = 2 := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply'] using hlin_diag hi0
      have hle_sum : ∀ σ ∈ v.support, permConfigOn σ.1 (hi0, ρ.1 hi0) ≤ 1 := fun σ _ ↦ by
        simp only [permConfigOn_apply]; split_ifs <;> omega
      have hex_eq : ∃ σ ∈ v.support, σ.1 hi0 = ρ.1 hi0 := by
        by_contra hno
        push Not at hno
        have hz : ∑ σ ∈ v.support, v σ * permConfigOn σ.1 (hi0, ρ.1 hi0) = 0 :=
          Finset.sum_eq_zero fun σ hσ ↦ by simp [permConfigOn_apply, hno σ hσ]
        omega
      obtain ⟨σ₁, hσ₁_mem, hσ₁_eq⟩ := hex_eq
      have hσ₁_ne : σ₁ ≠ ρ := fun h ↦ Finset.disjoint_left.mp hdisj (by
        rw [hu_eq, Finsupp.mem_support_iff]; simp) (h ▸ hσ₁_mem)
      have hv_sum_le : ∑ σ ∈ v.support, v σ = 2 := by
        simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum] using hv_deg2
      have hvσ₁_le : v σ₁ ≤ 2 :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hσ₁_mem).trans_eq hv_sum_le
      have h1_le : 1 ≤ v σ₁ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hσ₁_mem)
      rcases eq_or_lt_of_le hvσ₁_le with hv2 | hvlt2
      · have hv_eq : v = 2 • Finsupp.single σ₁ 1 := by
          ext τ
          by_cases hτ : τ = σ₁
          · subst hτ; simp [hv2]
          · by_contra hne
            have hτ0 : v τ ≠ 0 := fun h0 ↦ hne (by simp [h0, Ne.symm hτ])
            have hτ_mem : τ ∈ v.support := Finsupp.mem_support_iff.mpr hτ0
            have hge3 := Finset.sum_le_sum_of_subset (f := fun x ↦ v x)
              (Finset.insert_subset_iff.mpr ⟨hσ₁_mem, Finset.singleton_subset_iff.mpr hτ_mem⟩)
            rw [Finset.sum_pair (Ne.symm hτ), hv2] at hge3
            have hpos : 1 ≤ v τ := Nat.pos_of_ne_zero hτ0
            omega
        have hlin_s : ∀ i : Fin n,
            (Finsupp.linearCombination ℕ (fun τ : A ↦ permConfigOn τ.1) v) (i, ρ.1 i) = 2 := by
          intro i
          rw [← hgI, hu_eq, map_nsmul, Finsupp.linearCombination_single, one_smul]
          simp [permConfigOn_apply]
        have hperm_eq : permConfigOn σ₁.1 = permConfigOn ρ.1 := by
          ext ⟨i, j⟩
          have hi_val := hlin_s i
          rw [hv_eq, map_nsmul, Finsupp.linearCombination_single, one_smul] at hi_val
          have hmatch : permConfigOn σ₁.1 (i, ρ.1 i) = 1 := by
            simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hi_val
            omega
          simp only [permConfigOn_apply] at hmatch ⊢
          split_ifs at hmatch with hEq
          by_cases hij : σ₁.1 i = j
          · have : ρ.1 i = j := hEq.symm.trans hij; simp [hij, this]
          · have : ρ.1 i ≠ j := fun h ↦ hij (hEq.trans h); simp [hij, this]
        exact hσ₁_ne (Subtype.ext (permConfigOn_injective hperm_eq))
      · have hvσ₁ : v σ₁ = 1 := by omega
        have hrem : ∑ σ ∈ v.support.erase σ₁, v σ = 1 := by
          rw [← Finset.sum_erase_add v.support (fun x ↦ v x) hσ₁_mem, hvσ₁] at hv_sum_le
          omega
        obtain ⟨σ₂, hσ₂_er, hσ₂_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
          ∑ σ ∈ v.support.erase σ₁, v σ ≠ 0)
        have hσ₂_mem : σ₂ ∈ v.support := (Finset.mem_erase.mp hσ₂_er).2
        have hσ₁σ₂ : σ₁ ≠ σ₂ := (Finset.mem_erase.mp hσ₂_er).1.symm
        have hvσ₂ : v σ₂ = 1 := by
          have h1 : 1 ≤ v σ₂ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hσ₂_mem)
          have h2 : v σ₂ ≤ 1 := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hσ₂_er).trans_eq
            hrem
          omega
        have hv_eq : v = Finsupp.single σ₁ 1 + Finsupp.single σ₂ 1 := by
          ext τ
          by_cases hτ1 : τ = σ₁
          · subst hτ1; simp [hvσ₁, hσ₁σ₂.symm]
          · by_cases hτ2 : τ = σ₂
            · subst hτ2; simp [hvσ₂, hσ₁σ₂]
            · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
                Ne.symm hτ1, Ne.symm hτ2, ↓reduceIte, add_zero]
              by_contra hne
              have hτ_er : τ ∈ v.support.erase σ₁ :=
                Finset.mem_erase.mpr ⟨hτ1, Finsupp.mem_support_iff.mpr hne⟩
              have hle := Finset.sum_le_sum_of_subset (f := fun x ↦ v x)
                (Finset.insert_subset_iff.mpr ⟨hσ₂_er, Finset.singleton_subset_iff.mpr hτ_er⟩)
              rw [Finset.sum_pair (Ne.symm hτ2), hvσ₂, hrem] at hle
              have hpos : 1 ≤ v τ := Nat.pos_of_ne_zero hne
              omega
        have hσ_eq : ∀ i : Fin n, σ₁.1 i = ρ.1 i ∧ σ₂.1 i = ρ.1 i := fun i ↦ by
          have hi := congrArg (fun f : (Fin n × Fin n) →₀ ℕ ↦ f (i, ρ.1 i)) hgI
          rw [hu_eq, hv_eq, map_nsmul, map_add, Finsupp.linearCombination_single,
            Finsupp.linearCombination_single, Finsupp.linearCombination_single] at hi
          simp only [one_smul, Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
            smul_eq_mul, permConfigOn_apply, ↓reduceIte, mul_one] at hi
          split_ifs at hi with hA1 hA2 hA2 <;> simp_all
        exact hσ₁_ne (Subtype.ext (Equiv.ext fun i ↦ (hσ_eq i).1))
    refine ⟨u.support, ?_, ?_⟩
    · have hu_eq : u = ∑ ρ ∈ u.support, Finsupp.single ρ 1 := by
        ext ρ
        rw [Finset.sum_apply']
        simp_rw [Finsupp.single_apply]
        by_cases hρ : ρ ∈ u.support
        · rw [Finset.sum_eq_single ρ (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd hρ h)]
          simp only [↓reduceIte]
          have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hρ)
          have hle := hu_sf ρ
          omega
        · rw [Finset.sum_eq_zero (fun x hx ↦ by simp [show x ≠ ρ from fun h ↦ hρ (h ▸ hx)])]
          exact Finsupp.notMem_support_iff.mp hρ
      have hlt_eq : m.leadingTerm g = monomial u 1 := by
        rw [MonomialOrder.leadingTerm, (hG₀.monic g hg).leadingCoeff_eq_one]
      rw [squarefreeMonomial_eq_monomial, ← hu_eq, ← hlt_eq]
      exact MonomialOrder.leadingTerm_mem_initialIdeal (hG₀.isGroebnerBasis.subset hg)
    · intro ρ
      by_cases hρ : ρ ∈ u.support
      · rw [Finset.sum_apply']
        simp_rw [Finsupp.single_apply]
        rw [Finset.sum_eq_single ρ (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd hρ h)]
        simp only [↓reduceIte]
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hρ)
      · rw [Finset.sum_apply']
        simp_rw [Finsupp.single_apply]
        rw [Finset.sum_eq_zero (fun x hx ↦ by simp [show x ≠ ρ from fun h ↦ hρ (h ▸ hx)])]
        exact Nat.zero_le _

/-- Exactness of the full symmetric group `⊤ : Subgroup (Equiv.Perm (Fin n))` (`ejc.tex:985`). -/
theorem isExactPermGroup_top (n : ℕ) :
    IsExactPermGroup (⊤ : Subgroup (Equiv.Perm (Fin n))) :=
  groebner_one ⊤ (isPermutationSummable_top n)

private lemma isGroebnerBasis_singleton_span {σ R : Type*} [CommRing R] [NoZeroDivisors R]
    (m : MonomialOrder σ) (g : MvPolynomial σ R) :
    m.IsGroebnerBasis {g} (Ideal.span {g}) := by
  rw [MonomialOrder.isGroebnerBasis_iff]
  refine ⟨Set.singleton_subset_iff.mpr (Ideal.subset_span rfl),
    le_antisymm ?_ (Ideal.span_mono (Set.image_mono
      (Set.singleton_subset_iff.mpr (Ideal.subset_span rfl))))⟩
  rw [Ideal.span_le]
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
  rw [m.leadingTerm_mul g q, mul_comm]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨g, rfl, rfl⟩)

private lemma monomial_add_nsmul_sub_mem_span {σ R : Type*} [CommRing R]
    (w u₀ v₀ : σ →₀ ℕ) (k : ℕ) :
    monomial (w + k • u₀) (1 : R) - monomial (w + k • v₀) 1 ∈
      Ideal.span {monomial u₀ (1 : R) - monomial v₀ 1} := by
  have h1 : monomial (w + k • u₀) (1 : R) = monomial w 1 * (monomial u₀ 1) ^ k := by
    rw [monomial_pow, one_pow, monomial_mul_monomial, mul_one]
  have h2 : monomial (w + k • v₀) (1 : R) = monomial w 1 * (monomial v₀ 1) ^ k := by
    rw [monomial_pow, one_pow, monomial_mul_monomial, mul_one]
  rw [h1, h2, ← mul_sub]
  exact Ideal.mul_mem_left _ _
    (Ideal.mem_span_singleton.mpr (sub_dvd_pow_sub_pow (monomial u₀ (1 : R)) (monomial v₀ 1) k))

private abbrev s2ProdS2Subgroup : Subgroup (Equiv.Perm (Fin 4)) :=
  Subgroup.closure {Equiv.swap (0 : Fin 4) 1, Equiv.swap (2 : Fin 4) 3}

private lemma mem_s2ProdS2Subgroup_iff (σ : Equiv.Perm (Fin 4)) :
    σ ∈ s2ProdS2Subgroup ↔
      σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 2 3 ∨
        σ = Equiv.swap 0 1 * Equiv.swap 2 3 := by
  constructor
  · intro hσ
    induction hσ using Subgroup.closure_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    | one => exact Or.inl rfl
    | mul x y _ _ hx hy =>
      rcases hx with rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl <;>
        decide
    | inv x _ hx =>
      rcases hx with rfl | rfl | rfl | rfl <;>
        decide
  · rintro (rfl | rfl | rfl | rfl)
    · exact s2ProdS2Subgroup.one_mem
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · exact s2ProdS2Subgroup.mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))

private lemma exists_single_quadratic_generator_s2ProdS2 :
    ∃ g₀ : MvPolynomial s2ProdS2Subgroup ℂ,
      permGroupToricIdeal 4 s2ProdS2Subgroup = Ideal.span {g₀} ∧
        g₀ ≠ 0 ∧ g₀.totalDegree ≤ 2 := by
  let A := s2ProdS2Subgroup
  have ha₁ : Equiv.swap (0 : Fin 4) 1 ∈ A := Subgroup.subset_closure (by simp)
  have ha₂ : Equiv.swap (2 : Fin 4) 3 ∈ A := Subgroup.subset_closure (by simp)
  have ha₃ : Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3 ∈ A := A.mul_mem ha₁ ha₂
  let a₀ : A := 1
  let a₁ : A := ⟨Equiv.swap 0 1, ha₁⟩
  let a₂ : A := ⟨Equiv.swap 2 3, ha₂⟩
  let a₃ : A := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, ha₃⟩
  have h01 : a₀ ≠ a₁ := fun h ↦ by
    have h' : (1 : Equiv.Perm (Fin 4)) 0 = Equiv.swap (0 : Fin 4) 1 0 :=
      congrArg (fun x : A ↦ x.1 0) h
    exact absurd h' (by decide)
  have h02 : a₀ ≠ a₂ := fun h ↦ by
    have h' : (1 : Equiv.Perm (Fin 4)) 2 = Equiv.swap (2 : Fin 4) 3 2 :=
      congrArg (fun x : A ↦ x.1 2) h
    exact absurd h' (by decide)
  have h03 : a₀ ≠ a₃ := fun h ↦ by
    have h' : (1 : Equiv.Perm (Fin 4)) 0 =
        (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3) 0 :=
      congrArg (fun x : A ↦ x.1 0) h
    exact absurd h' (by decide)
  have h12 : a₁ ≠ a₂ := fun h ↦ by
    have h' : Equiv.swap (0 : Fin 4) 1 0 = Equiv.swap (2 : Fin 4) 3 0 :=
      congrArg (fun x : A ↦ x.1 0) h
    exact absurd h' (by decide)
  have h13 : a₁ ≠ a₃ := fun h ↦ by
    have h' : Equiv.swap (0 : Fin 4) 1 2 =
        (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3) 2 :=
      congrArg (fun x : A ↦ x.1 2) h
    exact absurd h' (by decide)
  have h23 : a₂ ≠ a₃ := fun h ↦ by
    have h' : Equiv.swap (2 : Fin 4) 3 0 =
        (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3) 0 :=
      congrArg (fun x : A ↦ x.1 0) h
    exact absurd h' (by decide)
  have hA_cases : ∀ σ : A, σ = a₀ ∨ σ = a₁ ∨ σ = a₂ ∨ σ = a₃ := fun σ ↦ by
    rcases (mem_s2ProdS2Subgroup_iff σ.1).mp σ.2 with h | h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
  let u₀ : A →₀ ℕ := Finsupp.single a₀ 1 + Finsupp.single a₃ 1
  let v₀ : A →₀ ℕ := Finsupp.single a₁ 1 + Finsupp.single a₂ 1
  let g₀ : MvPolynomial A ℂ := monomial u₀ 1 - monomial v₀ 1
  have hlin_u0v0 :
      Finsupp.linearCombination ℕ (fun σ : A ↦ permConfigOn σ.1) u₀ =
        Finsupp.linearCombination ℕ (fun σ : A ↦ permConfigOn σ.1) v₀ := by
    ext ⟨i, j⟩
    simp only [u₀, v₀, a₀, a₁, a₂, a₃, map_add, Finsupp.linearCombination_single, one_smul,
      Finsupp.coe_add, Pi.add_apply, permConfigOn_apply, Subgroup.coe_one]
    fin_cases i <;> fin_cases j <;> decide
  have hg₀_mem : g₀ ∈ permGroupToricIdeal 4 A := by
    rw [permGroupToricIdeal_def, permGroupToricIdealOn_def]
    exact TauCeti.monomial_sub_monomial_mem_toricIdeal hlin_u0v0
  have hu₀_ne_v₀ : u₀ ≠ v₀ := fun h ↦ by
    have hc := congrArg (fun f : A →₀ ℕ ↦ f a₀) h
    simp [u₀, v₀, h01, h02] at hc
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : MvPolynomial A ℂ ↦ p.coeff u₀) h0
    simp [g₀, hu₀_ne_v₀.symm] at hc
  have hg₀_deg : g₀.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_add_index' (by simp)
        (fun _ _ _ ↦ rfl), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp)]
    · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_add_index' (by simp)
        (fun _ _ _ ↦ rfl), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp)]
  refine ⟨g₀, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hg₀_mem), hg₀_ne, hg₀_deg⟩
  rw [permGroupToricIdeal_def, permGroupToricIdealOn_def, TauCeti.toricIdeal_eq_span, Ideal.span_le]
  rintro _ ⟨u, v, hlin, rfl⟩
  have heval_entry : ∀ (w : A →₀ ℕ) (i j : Fin 4),
      (Finsupp.linearCombination ℕ (fun σ : A ↦ permConfigOn σ.1) w) (i, j) =
        w a₀ * permConfigOn a₀.1 (i, j) + w a₁ * permConfigOn a₁.1 (i, j) +
          w a₂ * permConfigOn a₂.1 (i, j) + w a₃ * permConfigOn a₃.1 (i, j) := by
    intro w i j
    have hw_eq : w = w a₀ • Finsupp.single a₀ 1 + w a₁ • Finsupp.single a₁ 1 +
        w a₂ • Finsupp.single a₂ 1 + w a₃ • Finsupp.single a₃ 1 := by
      ext σ
      rcases hA_cases σ with rfl | rfl | rfl | rfl <;>
        simp [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm,
          h23.symm]
    conv_lhs => rw [hw_eq]
    simp only [map_add, map_nsmul, Finsupp.linearCombination_single, one_smul, Finsupp.coe_add,
      Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hp_00_0 : permConfigOn a₀.1 (0, 0) = 1 := by
    simp only [a₀, permConfigOn_apply, Subgroup.coe_one]; decide
  have hp_00_1 : permConfigOn a₁.1 (0, 0) = 0 := by simp only [a₁, permConfigOn_apply]; decide
  have hp_00_2 : permConfigOn a₂.1 (0, 0) = 1 := by simp only [a₂, permConfigOn_apply]; decide
  have hp_00_3 : permConfigOn a₃.1 (0, 0) = 0 := by simp only [a₃, permConfigOn_apply]; decide
  have hp_01_0 : permConfigOn a₀.1 (0, 1) = 0 := by
    simp only [a₀, permConfigOn_apply, Subgroup.coe_one]; decide
  have hp_01_1 : permConfigOn a₁.1 (0, 1) = 1 := by simp only [a₁, permConfigOn_apply]; decide
  have hp_01_2 : permConfigOn a₂.1 (0, 1) = 0 := by simp only [a₂, permConfigOn_apply]; decide
  have hp_01_3 : permConfigOn a₃.1 (0, 1) = 1 := by simp only [a₃, permConfigOn_apply]; decide
  have hp_22_0 : permConfigOn a₀.1 (2, 2) = 1 := by
    simp only [a₀, permConfigOn_apply, Subgroup.coe_one]; decide
  have hp_22_1 : permConfigOn a₁.1 (2, 2) = 1 := by simp only [a₁, permConfigOn_apply]; decide
  have hp_22_2 : permConfigOn a₂.1 (2, 2) = 0 := by simp only [a₂, permConfigOn_apply]; decide
  have hp_22_3 : permConfigOn a₃.1 (2, 2) = 0 := by simp only [a₃, permConfigOn_apply]; decide
  have h00 : u a₀ + u a₂ = v a₀ + v a₂ := by
    have h := congrArg (fun f : (Fin 4 × Fin 4) →₀ ℕ ↦ f (0, 0)) hlin
    rw [heval_entry u 0 0, heval_entry v 0 0, hp_00_0, hp_00_1, hp_00_2, hp_00_3] at h
    omega
  have h01_eq : u a₁ + u a₃ = v a₁ + v a₃ := by
    have h := congrArg (fun f : (Fin 4 × Fin 4) →₀ ℕ ↦ f (0, 1)) hlin
    rw [heval_entry u 0 1, heval_entry v 0 1, hp_01_0, hp_01_1, hp_01_2, hp_01_3] at h
    omega
  have h22 : u a₀ + u a₁ = v a₀ + v a₁ := by
    have h := congrArg (fun f : (Fin 4 × Fin 4) →₀ ℕ ↦ f (2, 2)) hlin
    rw [heval_entry u 2 2, heval_entry v 2 2, hp_22_0, hp_22_1, hp_22_2, hp_22_3] at h
    omega
  rcases le_total (v a₀) (u a₀) with hle | hle
  · let k : ℕ := u a₀ - v a₀
    let w : A →₀ ℕ := v a₀ • Finsupp.single a₀ 1 + u a₁ • Finsupp.single a₁ 1 +
      u a₂ • Finsupp.single a₂ 1 + v a₃ • Finsupp.single a₃ 1
    have hu_eq : u = w + k • u₀ := by
      ext σ
      rcases hA_cases σ with rfl | rfl | rfl | rfl <;>
        simp only [w, u₀, k, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
          Finsupp.single_apply, smul_eq_mul, ↓reduceIte, h01, h02, h03, h12, h13, h23, h01.symm,
          h02.symm, h03.symm, h12.symm, h13.symm, h23.symm, mul_one, mul_zero, add_zero,
          zero_add] <;> omega
    have hv_eq : v = w + k • v₀ := by
      ext σ
      rcases hA_cases σ with rfl | rfl | rfl | rfl <;>
        simp only [w, v₀, k, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
          Finsupp.single_apply, smul_eq_mul, ↓reduceIte, h01, h02, h03, h12, h13, h23, h01.symm,
          h02.symm, h03.symm, h12.symm, h13.symm, h23.symm, mul_one, mul_zero, add_zero,
          zero_add] <;> omega
    rw [hu_eq, hv_eq]
    exact monomial_add_nsmul_sub_mem_span w u₀ v₀ k
  · let k : ℕ := v a₀ - u a₀
    let w : A →₀ ℕ := u a₀ • Finsupp.single a₀ 1 + v a₁ • Finsupp.single a₁ 1 +
      v a₂ • Finsupp.single a₂ 1 + u a₃ • Finsupp.single a₃ 1
    have hu_eq : u = w + k • v₀ := by
      ext σ
      rcases hA_cases σ with rfl | rfl | rfl | rfl <;>
        simp only [w, v₀, k, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
          Finsupp.single_apply, smul_eq_mul, ↓reduceIte, h01, h02, h03, h12, h13, h23, h01.symm,
          h02.symm, h03.symm, h12.symm, h13.symm, h23.symm, mul_one, mul_zero, add_zero,
          zero_add] <;> omega
    have hv_eq : v = w + k • u₀ := by
      ext σ
      rcases hA_cases σ with rfl | rfl | rfl | rfl <;>
        simp only [w, u₀, k, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
          Finsupp.single_apply, smul_eq_mul, ↓reduceIte, h01, h02, h03, h12, h13, h23, h01.symm,
          h02.symm, h03.symm, h12.symm, h13.symm, h23.symm, mul_one, mul_zero, add_zero,
          zero_add] <;> omega
    rw [hu_eq, hv_eq]
    have hmem := monomial_add_nsmul_sub_mem_span (R := ℂ) w u₀ v₀ k
    simpa [g₀] using neg_mem hmem

/-- Non-trivial witness for `groebner_two` (`ejc.tex:992-993`): for the `4`-element subgroup
`A = ⟨(0 1), (2 3)⟩ ≤ Equiv.Perm (Fin 4)` isomorphic to `S_2 × S_2`, the toric ideal
`permGroupToricIdeal 4 A` is nonzero, admits a quadratic Gröbner basis for every reverse
lexicographic variable ordering, and therefore `A` is exact via `groebner_two`. -/
theorem groebner_two_witness_s2_prod_s2 :
    let A : Subgroup (Equiv.Perm (Fin 4)) :=
      Subgroup.closure {Equiv.swap (0 : Fin 4) 1, Equiv.swap (2 : Fin 4) 3}
    permGroupToricIdeal 4 A ≠ ⊥ ∧
      (∀ [Fintype A] (e : A ≃ Fin (Fintype.card A)),
        ∃ G : Set (MvPolynomial A ℂ),
          (TauCeti.MonomialOrder.degRevLex.comapEquiv e).IsGroebnerBasis G
            (permGroupToricIdeal 4 A) ∧
          ∀ g ∈ G, g.totalDegree ≤ 2) ∧
      IsExactPermGroup A := by
  dsimp only
  change permGroupToricIdeal 4 s2ProdS2Subgroup ≠ ⊥ ∧
    (∀ [Fintype s2ProdS2Subgroup]
      (e : s2ProdS2Subgroup ≃ Fin (Fintype.card s2ProdS2Subgroup)),
      ∃ G : Set (MvPolynomial s2ProdS2Subgroup ℂ),
        (TauCeti.MonomialOrder.degRevLex.comapEquiv e).IsGroebnerBasis G
          (permGroupToricIdeal 4 s2ProdS2Subgroup) ∧
        ∀ g ∈ G, g.totalDegree ≤ 2) ∧
    IsExactPermGroup s2ProdS2Subgroup
  obtain ⟨g₀, hspan, hg₀_ne, hg₀_deg⟩ := exists_single_quadratic_generator_s2ProdS2
  have hne_bot : permGroupToricIdeal 4 s2ProdS2Subgroup ≠ ⊥ := by
    intro hbot
    rw [hspan, Ideal.span_singleton_eq_bot] at hbot
    exact hg₀_ne hbot
  have hquad : ∀ [Fintype s2ProdS2Subgroup]
      (e : s2ProdS2Subgroup ≃ Fin (Fintype.card s2ProdS2Subgroup)),
      ∃ G : Set (MvPolynomial s2ProdS2Subgroup ℂ),
        (TauCeti.MonomialOrder.degRevLex.comapEquiv e).IsGroebnerBasis G
          (permGroupToricIdeal 4 s2ProdS2Subgroup) ∧
        ∀ g ∈ G, g.totalDegree ≤ 2 := by
    intro _ e
    refine ⟨{g₀}, ?_, ?_⟩
    · rw [hspan]
      exact isGroebnerBasis_singleton_span (TauCeti.MonomialOrder.degRevLex.comapEquiv e) g₀
    · rintro g rfl
      exact hg₀_deg
  exact ⟨hne_bot, hquad, groebner_two s2ProdS2Subgroup hquad⟩

end GroebnerTheorem

end Papers.arxiv_1002_4435
