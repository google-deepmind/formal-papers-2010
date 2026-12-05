module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Pritchard, "An LP with Integrality
   Gap 1+epsilon for Multidimensional Knapsack", arXiv:1005.3324,
   https://arxiv.org/abs/1005.3324. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_1005_3324.Disjunctive

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 2): Theorem 1 (`theorem:maint`) for Packing and Covering Knapsack

This module formalizes Theorem 1 (`theorem:maint`, `main.tex:73-78, 148-169`) of David Pritchard,
*An LP with Integrality Gap $1+\epsilon$ for Multidimensional Knapsack* (`arXiv:1005.3324`):

- **Theorem 1 (`theorem:maint`), packing version (`main.tex:73-78, 160-166`)**:
  `theorem_maint_packing`, `theorem_maint_packing_opt`, and `theorem_maint_packing_ennreal`.
- **Theorem 1 (`theorem:maint`), covering version (`main.tex:73-75, 168`)**:
  `theorem_maint_covering`, `theorem_maint_covering_opt`, and `theorem_maint_covering_ennreal`.
- **Formalization note witness (`main.tex:152`)**:
  `literal_eq_convun_excludes_optimal_integral_solution` documents why the literal constraint
  $A y^g \le \lambda^g b^g$ in `\eqref{eq:convun}` (`main.tex:152`) should read
  $A x^g \le \lambda^g b^g$.
-/

public section

namespace Papers.arxiv_1005_3324

open Matrix Set

section Theorem1Packing

variable {k n : ℕ}

/-- The finite set $\mathcal{G}$ of valid packing guesses `g : Fin n → ℕ` with `0 ≤ g ≤ d`,
`A g ≤ b`, and `‖g‖₁ ≤ γ` (`main.tex:121, 151`). -/
noncomputable def packingGuessFinset (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) (γ : ℕ) : Finset (Fin n → Fin (γ + 1)) := by
  classical
  exact (boundedL1Finset n γ).filter fun g ↦
    NatWithinUpperBound d (boundedL1ToNat g) ∧ A *ᵥ natVecToReal (boundedL1ToNat g) ≤ b

theorem card_packingGuessFinset_le (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) (γ : ℕ) :
    (packingGuessFinset A b d γ).card ≤ (n + 1) ^ γ := by
  classical
  exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (card_boundedL1Finset_le n γ)

/-- Canonical enumeration of `packingGuessFinset A b d γ` indexed by
`Fin (packingGuessFinset A b d γ).card`. -/
noncomputable def packingGuessAt (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) (γ : ℕ) :
    Fin (packingGuessFinset A b d γ).card → Fin n → ℕ :=
  fun t ↦ boundedL1ToNat (((Fintype.equivFin {g // g ∈ packingGuessFinset A b d γ}).symm
    (t.cast (Fintype.card_coe _).symm)).1)

private theorem packingGuessAt_spec (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) (γ : ℕ) (t : Fin (packingGuessFinset A b d γ).card) :
    NatWithinUpperBound d (packingGuessAt A b d γ t) ∧
      A *ᵥ natVecToReal (packingGuessAt A b d γ t) ≤ b ∧
      l1NormNat (packingGuessAt A b d γ t) ≤ γ := by
  classical
  set sub := (Fintype.equivFin {g // g ∈ packingGuessFinset A b d γ}).symm
    (t.cast (Fintype.card_coe _).symm)
  have hmem := sub.2
  simp only [packingGuessFinset, Finset.mem_filter] at hmem
  exact ⟨hmem.2.1, hmem.2.2, l1NormNat_boundedL1ToNat_le hmem.1⟩

private theorem exists_packingGuessAt_eq (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) (γ : ℕ) {g : Fin n → ℕ}
    (hub : NatWithinUpperBound d g) (hfeas : A *ᵥ natVecToReal g ≤ b) (hnorm : l1NormNat g ≤ γ) :
    ∃ t : Fin (packingGuessFinset A b d γ).card, packingGuessAt A b d γ t = g := by
  classical
  obtain ⟨gFin, hgFin, rfl⟩ := exists_boundedL1_eq hnorm
  have hmem : gFin ∈ packingGuessFinset A b d γ := by
    simp only [packingGuessFinset, Finset.mem_filter]
    exact ⟨hgFin, hub, hfeas⟩
  let idx := (Fintype.equivFin {g // g ∈ packingGuessFinset A b d γ}) ⟨gFin, hmem⟩
  refine ⟨idx.cast (Fintype.card_coe _), ?_⟩
  simp [packingGuessAt, idx]

/-- The lifted disjunctive LP $\mathcal{L}$ (`main.tex:152`, corrected to $A x^g \le \lambda^g b^g$)
for $k$-dimensional packing knapsack with filtering parameter `γ`. -/
noncomputable def packingExtendedLifted (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (c : Fin n → ℝ) (d : Fin n → WithTop ℕ) (γ : ℕ) :
    Set ((Fin n → ℝ) × (Fin (packingGuessFinset A b d γ).card → ℝ) ×
      (Fin (packingGuessFinset A b d γ).card → Fin n → ℝ)) :=
  DisjunctiveLifted A
    (fun t ↦ natVecToReal (packingGuessAt A b d γ t))
    (fun t ↦ residualBound c d γ (packingGuessAt A b d γ t))
    (fun t ↦ residualRhsPacking A b γ (packingGuessAt A b d γ t))

/-- The projection $\mathcal{L}'$ onto `Fin n → ℝ` of `packingExtendedLifted`. -/
noncomputable def packingExtendedProj (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (c : Fin n → ℝ) (d : Fin n → WithTop ℕ) (γ : ℕ) : Set (Fin n → ℝ) :=
  DisjunctiveProj A
    (fun t ↦ natVecToReal (packingGuessAt A b d γ t))
    (fun t ↦ residualBound c d γ (packingGuessAt A b d γ t))
    (fun t ↦ residualRhsPacking A b γ (packingGuessAt A b d γ t))

/-- Every point of `packingExtendedProj` lies in the naïve packing LP relaxation
`PackingLP A b d`. -/
theorem packingExtendedProj_subset_packingLP (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (c : Fin n → ℝ) (d : Fin n → WithTop ℕ) (γ : ℕ) :
    packingExtendedProj A b c d γ ⊆ PackingLP A b d := by
  classical
  intro y hy
  obtain ⟨lam, x, hmem⟩ := mem_disjunctiveProj_iff.1 hy
  obtain ⟨hyEq, hlam1, hlam0, hx0, hub, hAx⟩ := mem_disjunctiveLifted_iff.1 hmem
  dsimp only at hyEq hlam1 hlam0 hx0 hub hAx
  rw [mem_packingLP_iff]
  refine ⟨fun i ↦ ?_, withinUpperBound_iff.2 fun i m hm ↦ ?_, fun r ↦ ?_⟩
  · rw [hyEq]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun t _ ↦
      add_nonneg (hx0 t i) (mul_nonneg (hlam0 t) (natVecToReal_nonneg _ i))
  · rw [hyEq]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ t, (x t i + lam t * natVecToReal (packingGuessAt A b d γ t) i)
        ≤ ∑ t, lam t * (m : ℝ) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hspec := packingGuessAt_spec A b d γ t
          set g := packingGuessAt A b d γ t
          have hgi_le : g i ≤ m := by
            have := (natWithinUpperBound_iff.1 hspec.1) i
            rw [hm] at this
            exact WithTop.coe_le_coe.1 this
          by_cases hfull : l1NormNat g = γ ∧ 0 < γ
          · let hgpos : ∃ j, 0 < g j := exists_pos_of_l1NormNat_pos (hfull.1.symm ▸ hfull.2)
            by_cases hle : rankLe c i (minSupp c g hgpos)
            · have hrb : residualBound c d γ g i = ((m - g i : ℕ) : WithTop ℕ) := by
                rw [residualBound_full_le hfull hle, hm, subWithTop_coe]
              have hxle := hub t i (m - g i) hrb
              have hcast : ((m - g i : ℕ) : ℝ) = (m : ℝ) - (g i : ℝ) := Nat.cast_sub hgi_le
              rw [hcast] at hxle
              simp only [natVecToReal_apply]
              linarith
            · have hrb : residualBound c d γ g i = (0 : ℕ) :=
                residualBound_full_not_le hfull hle
              have hxle : x t i ≤ 0 := by simpa using hub t i 0 hrb
              have hgm : (g i : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hgi_le
              simp only [natVecToReal_apply]
              nlinarith [hlam0 t]
          · have hrb : residualBound c d γ g i = (0 : ℕ) :=
              residualBound_not_full c d hfull i
            have hxle : x t i ≤ 0 := by simpa using hub t i 0 hrb
            have hgm : (g i : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hgi_le
            simp only [natVecToReal_apply]
            nlinarith [hlam0 t]
      _ = (∑ t, lam t) * (m : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (m : ℝ) := by rw [hlam1, one_mul]
  · rw [hyEq, mulVec_sum]
    simp only [Finset.sum_apply, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ t, ((A *ᵥ x t) r + lam t * (A *ᵥ natVecToReal (packingGuessAt A b d γ t)) r)
        ≤ ∑ t, lam t * b r := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hspec := packingGuessAt_spec A b d γ t
          set g := packingGuessAt A b d γ t
          have hAxt := hAx t r
          simp only [Pi.smul_apply, smul_eq_mul] at hAxt
          by_cases hfull : l1NormNat g = γ ∧ 0 < γ
          · rw [residualRhsPacking_full A b hfull] at hAxt
            simp only [Pi.sub_apply] at hAxt
            linarith
          · rw [residualRhsPacking_not_full A b hfull] at hAxt
            simp only [Pi.zero_apply, mul_zero] at hAxt
            have hAg : (A *ᵥ natVecToReal g) r ≤ b r := hspec.2.1 r
            nlinarith [hlam0 t]
      _ = (∑ t, lam t) * b r := (Finset.sum_mul _ _ _).symm
      _ = b r := by rw [hlam1, one_mul]

/-- Every feasible integral packing solution belongs to `packingExtendedProj` (for `γ > 0`). -/
theorem packingIP_subset_packingExtendedProj {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    (c : Fin n → ℝ) {d : Fin n → WithTop ℕ} {γ : ℕ}
    (hA : ∀ r i, 0 ≤ A r i) (hγ : 0 < γ) :
    PackingIP A b d ⊆ packingExtendedProj A b c d γ := by
  classical
  intro y hy
  have hyIP := mem_packingIP_iff.1 hy
  have hyLP := mem_packingLP_iff.1 hyIP.2
  obtain ⟨yNat, rfl⟩ := exists_natVecToReal_eq_of_isIntegralVec_nonneg hyIP.1 hyLP.1
  set g := topItems c γ yNat
  have hgle : natVecToReal g ≤ natVecToReal yNat := natVecToReal_mono (topItems_le c γ yNat)
  have hg_ub : NatWithinUpperBound d g := by
    rw [natWithinUpperBound_iff_withinUpperBound, withinUpperBound_iff]
    intro i m hm
    exact le_trans (hgle i) ((withinUpperBound_iff.1 hyLP.2.1) i m hm)
  have hg_feas : A *ᵥ natVecToReal g ≤ b :=
    le_trans (mulVec_mono_of_nonneg hA hgle) hyLP.2.2
  have hg_norm : l1NormNat g ≤ γ := by
    rw [l1NormNat_topItems]
    exact Nat.min_le_left _ _
  obtain ⟨tStar, htStar⟩ := exists_packingGuessAt_eq A b d γ hg_ub hg_feas hg_norm
  have hsub := mem_packingLP_iff.1 (sub_topItems_mem_residualPackingLP c hγ hy)
  rw [packingExtendedProj, mem_disjunctiveProj_iff]
  refine ⟨fun t ↦ if t = tStar then 1 else 0,
    fun t ↦ if t = tStar then natVecToReal yNat - natVecToReal g else 0,
    mem_disjunctiveLifted_iff.2 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [Finset.sum_eq_single tStar]
    · simp [htStar]
    · intro t _ ht; simp [ht]
    · simp
  · simp
  · intro t; by_cases ht : t = tStar <;> simp [ht]
  · intro t i
    by_cases ht : t = tStar
    · subst ht; simpa using hsub.1 i
    · simp [ht]
  · intro t i m hm
    by_cases ht : t = tStar
    · subst ht
      rw [htStar] at hm
      simpa using (withinUpperBound_iff.1 hsub.2.1) i m hm
    · simp [ht]
  · intro t
    by_cases ht : t = tStar
    · subst ht
      simpa [htStar] using hsub.2.2
    · simp [ht]

/-- The projection `packingExtendedProj` contains the exact same integral solutions as
`PackingIP A b d` (`main.tex:76`). -/
theorem packingExtendedProj_integral_iff {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    (c : Fin n → ℝ) {d : Fin n → WithTop ℕ} {γ : ℕ}
    (hA : ∀ r i, 0 ≤ A r i) (hγ : 0 < γ) {y : Fin n → ℝ} (hint : IsIntegralVec y) :
    y ∈ packingExtendedProj A b c d γ ↔ y ∈ PackingIP A b d :=
  ⟨fun hy ↦ mem_packingIP_iff.2 ⟨hint, packingExtendedProj_subset_packingLP A b c d γ hy⟩,
   fun hy ↦ packingIP_subset_packingExtendedProj c hA hγ hy⟩

/-- Every extreme point of `packingExtendedLifted` rounds down to a feasible integral packing
solution losing at most a `k / γ` fraction of its objective value (`main.tex:161-165`). -/
theorem packingExtendedLifted_extremePoint_round {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {c : Fin n → ℝ} {d : Fin n → WithTop ℕ} {γ : ℕ}
    (hA : ∀ r i, 0 ≤ A r i) (hc : ∀ i, 0 ≤ c i) (hγ : 0 < γ)
    {p : (Fin n → ℝ) × (Fin (packingGuessFinset A b d γ).card → ℝ) ×
      (Fin (packingGuessFinset A b d γ).card → Fin n → ℝ)}
    (hp : p ∈ (packingExtendedLifted A b c d γ).extremePoints ℝ) :
    floorVec p.1 ∈ PackingIP A b d ∧
      (1 - (k : ℝ) / (γ : ℝ)) * (c ⬝ᵥ p.1) ≤ c ⬝ᵥ floorVec p.1 := by
  obtain ⟨tStar, _, _, hyeq, hxStar_ext⟩ := disjunctiveLifted_extremePoint_branch hp
  set g := packingGuessAt A b d γ tStar
  have hspec := packingGuessAt_spec A b d γ tStar
  obtain ⟨hfeas, hgap⟩ :=
    residual_packing_extremePoint_round hA hc hγ hspec.1 hspec.2.1 hspec.2.2 hxStar_ext
  have hfl : floorVec p.1 = natVecToReal g + floorVec (p.2.2 tStar) := by
    ext i
    rw [hyeq]
    simp only [floorVec_apply, Pi.add_apply, natVecToReal_apply]
    have hadd : ⌊p.2.2 tStar i + (g i : ℝ)⌋ = ⌊p.2.2 tStar i⌋ + (g i : ℤ) :=
      Int.floor_add_intCast (p.2.2 tStar i) (g i : ℤ)
    rw [hadd]
    push_cast
    ring
  rw [hfl]
  refine ⟨hfeas, ?_⟩
  rw [hyeq, add_comm]
  exact hgap

/-- Choosing filtering size `γ := max 1 ⌈k / ε⌉₊` ensures `0 < γ` and `k / γ ≤ ε`. -/
noncomputable def filterParamPacking (k : ℕ) (ε : ℝ) : ℕ :=
  max 1 ⌈(k : ℝ) / ε⌉₊

theorem filterParamPacking_pos (k : ℕ) (ε : ℝ) : 0 < filterParamPacking k ε :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)

theorem div_filterParamPacking_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (k : ℝ) / (filterParamPacking k ε : ℝ) ≤ ε := by
  have hγpos : (0 : ℝ) < (filterParamPacking k ε : ℝ) :=
    Nat.cast_pos.2 (filterParamPacking_pos k ε)
  rw [div_le_iff₀ hγpos]
  have hceil : (k : ℝ) / ε ≤ (⌈(k : ℝ) / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hle : (⌈(k : ℝ) / ε⌉₊ : ℝ) ≤ (filterParamPacking k ε : ℝ) :=
    Nat.cast_le.2 (Nat.le_max_right _ _)
  have := (div_le_iff₀ hε).1 (le_trans hceil hle)
  linarith

/-- **Theorem 1 (`theorem:maint`, `main.tex:73-78, 160-166`), packing version**:
For fixed `k : ℕ` and `ε > 0`, and any $k$-dimensional packing knapsack instance `(A, b, c, d)`
with nonnegative `A, b, c` and arbitrary upper bounds `d : Fin n → WithTop ℕ` (bounded, 0-1, or
unbounded), `packingExtendedProj A b c d γ` (with `γ = max 1 ⌈k / ε⌉₊`) is a polynomial-sized
extended LP relaxation of `PackingIP A b d` (`IsExtendedFormulation` with at most
`(n + 1) ^ (γ + 1)` extra variables, `(k + 2 * n + 1) * (n + 1) ^ γ` inequalities, and `n + 1`
equations) having the exact same integral solutions, extreme-point floor rounding within factor
`1 - ε`, and universal LP-relative integrality gap `1 - ε`:
`∀ y ∈ L', ∃ z ∈ PackingIP A b d, (1 - ε) * (c ⬝ᵥ y) ≤ c ⬝ᵥ z`. -/
theorem theorem_maint_packing {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {c : Fin n → ℝ} {d : Fin n → WithTop ℕ} {ε : ℝ}
    (hA : ∀ r i, 0 ≤ A r i) (hb : ∀ r, 0 ≤ b r) (hc : ∀ i, 0 ≤ c i) (hε : 0 < ε) :
    let γ := filterParamPacking k ε
    let M := (packingGuessFinset A b d γ).card
    let L' := packingExtendedProj A b c d γ
    -- (1) Explicit polynomial-sized extended formulation (CslibFrontier)
    IsExtendedFormulation L'
      (disjMatE M k n)
      (disjMatF A (fun t ↦ residualBound c d γ (packingGuessAt A b d γ t))
        (fun t ↦ residualRhsPacking A b γ (packingGuessAt A b d γ t)))
      (disjRhsG M k n)
      (disjMatE' n)
      (disjMatF' (fun t ↦ natVecToReal (packingGuessAt A b d γ t)))
      (disjRhsG' n) ∧
    M * (n + 1) ≤ (n + 1) ^ (γ + 1) ∧
    M * (k + 2 * n + 1) ≤ (k + 2 * n + 1) * (n + 1) ^ γ ∧
    extensionComplexity L' ≤ ((k + 2 * n + 1) * (n + 1) ^ γ : ℕ∞) ∧
    -- (2) Same integral solutions as `PackingIP A b d`
    (∀ y : Fin n → ℝ, IsIntegralVec y → (y ∈ L' ↔ y ∈ PackingIP A b d)) ∧
    -- (3) Extreme points round down to `(1 - ε)`-optimal integral solutions
    (∀ p ∈ (packingExtendedLifted A b c d γ).extremePoints ℝ,
      floorVec p.1 ∈ PackingIP A b d ∧ (1 - ε) * (c ⬝ᵥ p.1) ≤ c ⬝ᵥ floorVec p.1) ∧
    -- (4) Universal integrality gap bound (covers bounded and unbounded instances uniformly)
    (∀ y ∈ L', ∃ z ∈ PackingIP A b d, (1 - ε) * (c ⬝ᵥ y) ≤ c ⬝ᵥ z) := by
  intro γ M L'
  have hγ : 0 < γ := filterParamPacking_pos k ε
  have hratio : (k : ℝ) / (γ : ℝ) ≤ ε := div_filterParamPacking_le k hε
  have hM : M ≤ (n + 1) ^ γ := card_packingGuessFinset_le A b d γ
  have hEF := isExtendedFormulation_disjunctiveProj A
    (fun t ↦ natVecToReal (packingGuessAt A b d γ t))
    (fun t ↦ residualBound c d γ (packingGuessAt A b d γ t))
    (fun t ↦ residualRhsPacking A b γ (packingGuessAt A b d γ t))
  have hxc : extensionComplexity L' ≤ ((k + 2 * n + 1) * (n + 1) ^ γ : ℕ∞) := by
    calc extensionComplexity L'
        ≤ (M * (k + 2 * n + 1) : ℕ∞) :=
          extensionComplexity_disjunctiveProj_le A _ _ _
      _ ≤ ((k + 2 * n + 1) * (n + 1) ^ γ : ℕ∞) := by
          exact_mod_cast (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hM)
  have hext_round : ∀ p ∈ (packingExtendedLifted A b c d γ).extremePoints ℝ,
      floorVec p.1 ∈ PackingIP A b d ∧ (1 - ε) * (c ⬝ᵥ p.1) ≤ c ⬝ᵥ floorVec p.1 := by
    intro p hp
    obtain ⟨hfeas, hgap⟩ := packingExtendedLifted_extremePoint_round hA hc hγ hp
    have hp_lp := mem_packingLP_iff.1 (packingExtendedProj_subset_packingLP A b c d γ
      (mem_disjunctiveProj_iff.2 ⟨p.2.1, p.2.2, extremePoints_subset hp⟩))
    have hcp_nn : 0 ≤ c ⬝ᵥ p.1 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hp_lp.1 i)
    refine ⟨hfeas, le_trans ?_ hgap⟩
    exact mul_le_mul_of_nonneg_right (by linarith) hcp_nn
  refine ⟨hEF, ?_, ?_, hxc, fun y hint ↦ packingExtendedProj_integral_iff c hA hγ hint,
    hext_round, ?_⟩
  · calc M * (n + 1) ≤ (n + 1) ^ γ * (n + 1) := Nat.mul_le_mul_right _ hM
      _ = (n + 1) ^ (γ + 1) := (pow_succ _ _).symm
  · rw [mul_comm]
    exact Nat.mul_le_mul_left _ hM
  · intro y hy
    have hyLP := mem_packingLP_iff.1 (packingExtendedProj_subset_packingLP A b c d γ hy)
    by_cases hε1 : 1 ≤ ε
    · refine ⟨0, zero_mem_packingIP hb d, ?_⟩
      have hcy : 0 ≤ c ⬝ᵥ y :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hyLP.1 i)
      have hle : (1 - ε) * (c ⬝ᵥ y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hcy
      simpa using hle
    · push Not at hε1
      by_cases hbdd : BddAbove ((c ⬝ᵥ ·) '' L')
      · obtain ⟨pStar, hpStar_ext, hpStar_max⟩ :=
          exists_isGreatest_extremePoint_disjunctiveLifted A
            (fun t ↦ natVecToReal (packingGuessAt A b d γ t))
            (fun t ↦ residualBound c d γ (packingGuessAt A b d γ t))
            (fun t ↦ residualRhsPacking A b γ (packingGuessAt A b d γ t))
            c (fun t i ↦ natVecToReal_nonneg _ i) ⟨y, hy⟩ hbdd
        obtain ⟨hfeas, hgap⟩ := hext_round pStar hpStar_ext
        have hle : c ⬝ᵥ y ≤ c ⬝ᵥ pStar.1 := hpStar_max.2 ⟨y, hy, rfl⟩
        exact ⟨floorVec pStar.1, hfeas,
          le_trans (mul_le_mul_of_nonneg_left hle (by linarith)) hgap⟩
      · have hnotbdd : ¬BddAbove ((c ⬝ᵥ ·) '' PackingLP A b d) := fun hb' ↦
          hbdd (hb'.mono (Set.image_mono (packingExtendedProj_subset_packingLP A b c d γ)))
        rw [not_bddAbove_iff] at hnotbdd
        obtain ⟨v, ⟨w, hw, rfl⟩, hvgt⟩ := hnotbdd (c ⬝ᵥ y + ∑ i : Fin n, c i)
        refine ⟨floorVec w, floorVec_mem_packingIP hA hw, ?_⟩
        have hloss : c ⬝ᵥ w - c ⬝ᵥ floorVec w ≤ ∑ i : Fin n, c i := by
          rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hfrac : w i - (⌊w i⌋ : ℝ) ≤ 1 :=
            le_of_lt (by linarith [Int.lt_floor_add_one (w i)])
          have := mul_le_mul_of_nonneg_left hfrac (hc i)
          simp only [floorVec_apply]
          linarith
        have hcy : 0 ≤ c ⬝ᵥ y :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hyLP.1 i)
        nlinarith

/-- **Theorem 1 (`theorem:maint`), packing optimum form (`OPT(P) ≥ (1 - ε) OPT(L)`)**:
Whenever the LP objective is bounded above (in particular for any finite upper bounds
`∀ i, d i ≠ ⊤`), both the integral optimum `vP` and extended LP optimum `vL` are attained and
satisfy `(1 - ε) * vL ≤ vP ≤ vL`. -/
theorem theorem_maint_packing_opt {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {c : Fin n → ℝ} {d : Fin n → WithTop ℕ} {ε : ℝ}
    (hA : ∀ r i, 0 ≤ A r i) (hb : ∀ r, 0 ≤ b r) (hc : ∀ i, 0 ≤ c i) (hε : 0 < ε)
    (hbdd : BddAbove ((c ⬝ᵥ ·) '' PackingLP A b d)) :
    let L' := packingExtendedProj A b c d (filterParamPacking k ε)
    ∃ vP vL : ℝ,
      IsGreatest ((c ⬝ᵥ ·) '' PackingIP A b d) vP ∧
      IsGreatest ((c ⬝ᵥ ·) '' L') vL ∧
      (1 - ε) * vL ≤ vP ∧ vP ≤ vL := by
  intro L'
  have hmain := theorem_maint_packing (d := d) hA hb hc hε
  obtain ⟨vP, hvP⟩ := exists_isGreatest_packingIP_of_bddAbove hA hb hc hbdd
  have hneL : L'.Nonempty :=
    ⟨0, packingIP_subset_packingExtendedProj c hA (filterParamPacking_pos k ε)
      (zero_mem_packingIP hb d)⟩
  have hbddL : BddAbove ((c ⬝ᵥ ·) '' L') :=
    hbdd.mono (Set.image_mono (packingExtendedProj_subset_packingLP A b c d _))
  obtain ⟨pStar, hpStar_ext, hpStar_max⟩ :=
    exists_isGreatest_extremePoint_disjunctiveLifted A _ _ _ c
      (fun t i ↦ natVecToReal_nonneg _ i) hneL hbddL
  obtain ⟨z, hz, hgap⟩ := hmain.2.2.2.2.2.2 pStar.1
    (mem_disjunctiveProj_iff.2 ⟨pStar.2.1, pStar.2.2, extremePoints_subset hpStar_ext⟩)
  refine ⟨vP, c ⬝ᵥ pStar.1, hvP, hpStar_max, le_trans hgap (hvP.2 ⟨z, hz, rfl⟩), ?_⟩
  obtain ⟨xP, hxP, rfl⟩ := hvP.1
  exact hpStar_max.2 ⟨xP, packingIP_subset_packingExtendedProj c hA
    (filterParamPacking_pos k ε) hxP, rfl⟩

/-- **Theorem 1 (`theorem:maint`), unconditional `ENNReal` packing optimum form** (handles both
bounded and unbounded instances without any boundedness hypothesis). -/
theorem theorem_maint_packing_ennreal {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {c : Fin n → ℝ} {d : Fin n → WithTop ℕ} {ε : ℝ}
    (hA : ∀ r i, 0 ≤ A r i) (hb : ∀ r, 0 ≤ b r) (hc : ∀ i, 0 ≤ c i) (hε : 0 < ε) :
    let L' := packingExtendedProj A b c d (filterParamPacking k ε)
    ENNReal.ofReal (1 - ε) * (⨆ y ∈ L', ENNReal.ofReal (c ⬝ᵥ y)) ≤
      ⨆ z ∈ PackingIP A b d, ENNReal.ofReal (c ⬝ᵥ z) := by
  intro L'
  have hgap := (theorem_maint_packing (d := d) hA hb hc hε).2.2.2.2.2.2
  rw [ENNReal.mul_iSup]
  refine iSup_le fun y ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hy ↦ ?_
  obtain ⟨z, hz, hzy⟩ := hgap y hy
  have h1 : ENNReal.ofReal (1 - ε) * ENNReal.ofReal (c ⬝ᵥ y) ≤ ENNReal.ofReal (c ⬝ᵥ z) := by
    by_cases hε1 : 1 ≤ ε
    · have h0 : ENNReal.ofReal (1 - ε) = 0 := ENNReal.ofReal_eq_zero.2 (by linarith)
      simp [h0]
    · push Not at hε1
      rw [← ENNReal.ofReal_mul (by linarith)]
      exact ENNReal.ofReal_le_ofReal hzy
  exact le_trans h1 (le_iSup₂_of_le z hz le_rfl)

end Theorem1Packing

section Theorem1Covering

variable {k n : ℕ}

/-- Admissibility of a covering guess `g` (`main.tex:168`): `0 ≤ g ≤ d` and the residual covering
problem is feasible (for `‖g‖₁ < γ`, `d^g = 0` so this reduces to `b ≤ A g`; for finite `d`, this
is equivalent to `b ≤ A (g + d^g)`). -/
def IsAdmissibleCoveringGuess (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (c : Fin n → ℝ) (d : Fin n → WithTop ℕ) (γ : ℕ) (g : Fin n → ℕ) : Prop :=
  NatWithinUpperBound d g ∧
    if l1NormNat g = γ ∧ 0 < γ then
      (CoveringLP A (residualRhsCovering A b γ g) (residualBound c d γ g)).Nonempty
    else
      b ≤ A *ᵥ natVecToReal g

/-- For finite upper bounds `d`, admissibility of a covering guess `g` (`‖g‖₁ ≤ γ`, `γ > 0`) is
equivalent to `A (g + d^g) ≥ b` (`main.tex:168`). -/
theorem isAdmissibleCoveringGuess_iff_mulVec_ge {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {c : Fin n → ℝ} {d : Fin n → WithTop ℕ} {γ : ℕ} {g : Fin n → ℕ}
    (hA : ∀ r i, 0 ≤ A r i) (hd : ∀ i, d i ≠ ⊤) :
    let dRes : Fin n → ℝ := fun i ↦
      match residualBound c d γ g i with
      | ⊤ => 0
      | (m : ℕ) => (m : ℝ)
    IsAdmissibleCoveringGuess A b c d γ g ↔
      NatWithinUpperBound d g ∧ b ≤ A *ᵥ (natVecToReal g + dRes) := by
  intro dRes
  have hdRes_ne_top : ∀ i, residualBound c d γ g i ≠ ⊤ :=
    residualBound_ne_top_of_ne_top c hd γ g
  have hdRes_nn : ∀ i, 0 ≤ dRes i := by
    intro i
    cases h : residualBound c d γ g i with
    | top => simp [dRes, h]
    | coe m => simp [dRes, h]
  have hdRes_ub : WithinUpperBound (residualBound c d γ g) dRes := by
    rw [withinUpperBound_iff]
    intro j m hm
    simp [dRes, hm]
  constructor
  · rintro ⟨hub, hadm⟩
    refine ⟨hub, ?_⟩
    by_cases hfull : l1NormNat g = γ ∧ 0 < γ
    · rw [ite_eq_left hfull] at hadm
      obtain ⟨x, hx⟩ := hadm
      have hx' := mem_coveringLP_iff.1 hx
      have hxle : x ≤ dRes := by
        intro i
        cases h : residualBound c d γ g i with
        | top => exact absurd h (hdRes_ne_top i)
        | coe m =>
          simpa [dRes, h] using (withinUpperBound_iff.1 hx'.2.1) i m h
      have hAx := mulVec_mono_of_nonneg hA hxle
      rw [mulVec_add]
      intro r
      have h2 := hx'.2.2 r
      rw [residualRhsCovering_full A b hfull r] at h2
      have hmax : b r - (A *ᵥ natVecToReal g) r ≤ (A *ᵥ dRes) r :=
        le_trans (le_max_right _ _) (le_trans h2 (hAx r))
      simp only [Pi.add_apply]
      linarith
    · rw [ite_eq_right hfull] at hadm
      have hdRes0 : dRes = 0 := by
        ext i
        have h0 : residualBound c d γ g i = (0 : ℕ) := residualBound_not_full c d hfull i
        simp [dRes, h0]
      simpa [hdRes0] using hadm
  · rintro ⟨hub, hge⟩
    refine ⟨hub, ?_⟩
    by_cases hfull : l1NormNat g = γ ∧ 0 < γ
    · rw [ite_eq_left hfull]
      refine ⟨dRes, mem_coveringLP_iff.2 ⟨hdRes_nn, hdRes_ub, ?_⟩⟩
      intro r
      rw [residualRhsCovering_full A b hfull r, max_le_iff]
      refine ⟨?_, ?_⟩
      · have h0 := mulVec_mono_of_nonneg hA (show (0 : Fin n → ℝ) ≤ dRes from hdRes_nn) r
        simpa using h0
      · have hr := hge r
        rw [mulVec_add] at hr
        simp only [Pi.add_apply] at hr
        linarith
    · rw [ite_eq_right hfull]
      have hdRes0 : dRes = 0 := by
        ext i
        have h0 : residualBound c d γ g i = (0 : ℕ) := residualBound_not_full c d hfull i
        simp [dRes, h0]
      simpa [hdRes0] using hge

/-- The finite set of admissible covering guesses with `‖g‖₁ ≤ γ` (`main.tex:168`). -/
noncomputable def coveringGuessFinset (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (c : Fin n → ℝ) (d : Fin n → WithTop ℕ) (γ : ℕ) : Finset (Fin n → Fin (γ + 1)) := by
  classical
  exact (boundedL1Finset n γ).filter fun g ↦
    IsAdmissibleCoveringGuess A b c d γ (boundedL1ToNat g)

theorem card_coveringGuessFinset_le (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (c : Fin n → ℝ) (d : Fin n → WithTop ℕ) (γ : ℕ) :
    (coveringGuessFinset A b c d γ).card ≤ (n + 1) ^ γ := by
  classical
  exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (card_boundedL1Finset_le n γ)

/-- Canonical enumeration of `coveringGuessFinset A b c d γ`. -/
noncomputable def coveringGuessAt (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (c : Fin n → ℝ) (d : Fin n → WithTop ℕ) (γ : ℕ) :
    Fin (coveringGuessFinset A b c d γ).card → Fin n → ℕ :=
  fun t ↦ boundedL1ToNat (((Fintype.equivFin {g // g ∈ coveringGuessFinset A b c d γ}).symm
    (t.cast (Fintype.card_coe _).symm)).1)

private theorem coveringGuessAt_spec (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (c : Fin n → ℝ) (d : Fin n → WithTop ℕ) (γ : ℕ)
    (t : Fin (coveringGuessFinset A b c d γ).card) :
    IsAdmissibleCoveringGuess A b c d γ (coveringGuessAt A b c d γ t) ∧
      l1NormNat (coveringGuessAt A b c d γ t) ≤ γ := by
  classical
  set sub := (Fintype.equivFin {g // g ∈ coveringGuessFinset A b c d γ}).symm
    (t.cast (Fintype.card_coe _).symm)
  have hmem := sub.2
  simp only [coveringGuessFinset, Finset.mem_filter] at hmem
  exact ⟨hmem.2, l1NormNat_boundedL1ToNat_le hmem.1⟩

private theorem exists_coveringGuessAt_eq (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (c : Fin n → ℝ) (d : Fin n → WithTop ℕ) (γ : ℕ) {g : Fin n → ℕ}
    (hadm : IsAdmissibleCoveringGuess A b c d γ g) (hnorm : l1NormNat g ≤ γ) :
    ∃ t : Fin (coveringGuessFinset A b c d γ).card, coveringGuessAt A b c d γ t = g := by
  classical
  obtain ⟨gFin, hgFin, rfl⟩ := exists_boundedL1_eq hnorm
  have hmem : gFin ∈ coveringGuessFinset A b c d γ := by
    simp only [coveringGuessFinset, Finset.mem_filter]
    exact ⟨hgFin, hadm⟩
  let idx := (Fintype.equivFin {g // g ∈ coveringGuessFinset A b c d γ}) ⟨gFin, hmem⟩
  refine ⟨idx.cast (Fintype.card_coe _), ?_⟩
  simp [coveringGuessAt, idx]

/-- The lifted disjunctive LP for $k$-dimensional covering knapsack (`main.tex:168`), encoded via
`DisjunctiveLifted (-A) ... (-b^g)` so `A *ᵥ x^g ≥ λ^g b^g`. -/
noncomputable def coveringExtendedLifted (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (c : Fin n → ℝ) (d : Fin n → WithTop ℕ) (γ : ℕ) :
    Set ((Fin n → ℝ) × (Fin (coveringGuessFinset A b c d γ).card → ℝ) ×
      (Fin (coveringGuessFinset A b c d γ).card → Fin n → ℝ)) :=
  DisjunctiveLifted (-A)
    (fun t ↦ natVecToReal (coveringGuessAt A b c d γ t))
    (fun t ↦ residualBound c d γ (coveringGuessAt A b c d γ t))
    (fun t ↦ -(residualRhsCovering A b γ (coveringGuessAt A b c d γ t)))

/-- Projection onto `Fin n → ℝ` of `coveringExtendedLifted`. -/
noncomputable def coveringExtendedProj (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (c : Fin n → ℝ) (d : Fin n → WithTop ℕ) (γ : ℕ) : Set (Fin n → ℝ) :=
  DisjunctiveProj (-A)
    (fun t ↦ natVecToReal (coveringGuessAt A b c d γ t))
    (fun t ↦ residualBound c d γ (coveringGuessAt A b c d γ t))
    (fun t ↦ -(residualRhsCovering A b γ (coveringGuessAt A b c d γ t)))

/-- Every point of `coveringExtendedProj` lies in `CoveringLP A b d`. -/
theorem coveringExtendedProj_subset_coveringLP {A : Matrix (Fin k) (Fin n) ℝ} (b : Fin k → ℝ)
    (c : Fin n → ℝ) (d : Fin n → WithTop ℕ) (γ : ℕ) (hA : ∀ r i, 0 ≤ A r i) :
    coveringExtendedProj A b c d γ ⊆ CoveringLP A b d := by
  classical
  intro y hy
  obtain ⟨lam, x, hmem⟩ := mem_disjunctiveProj_iff.1 hy
  obtain ⟨hyEq, hlam1, hlam0, hx0, hub, hAx⟩ := mem_disjunctiveLifted_iff.1 hmem
  dsimp only at hyEq hlam1 hlam0 hx0 hub hAx
  rw [mem_coveringLP_iff]
  refine ⟨fun i ↦ ?_, withinUpperBound_iff.2 fun i m hm ↦ ?_, fun r ↦ ?_⟩
  · rw [hyEq]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun t _ ↦
      add_nonneg (hx0 t i) (mul_nonneg (hlam0 t) (natVecToReal_nonneg _ i))
  · rw [hyEq]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ t, (x t i + lam t * natVecToReal (coveringGuessAt A b c d γ t) i)
        ≤ ∑ t, lam t * (m : ℝ) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hspec := coveringGuessAt_spec A b c d γ t
          set g := coveringGuessAt A b c d γ t
          have hgi_le : g i ≤ m := by
            have := (natWithinUpperBound_iff.1 hspec.1.1) i
            rw [hm] at this
            exact WithTop.coe_le_coe.1 this
          by_cases hfull : l1NormNat g = γ ∧ 0 < γ
          · let hgpos : ∃ j, 0 < g j := exists_pos_of_l1NormNat_pos (hfull.1.symm ▸ hfull.2)
            by_cases hle : rankLe c i (minSupp c g hgpos)
            · have hrb : residualBound c d γ g i = ((m - g i : ℕ) : WithTop ℕ) := by
                rw [residualBound_full_le hfull hle, hm, subWithTop_coe]
              have hxle := hub t i (m - g i) hrb
              have hcast : ((m - g i : ℕ) : ℝ) = (m : ℝ) - (g i : ℝ) := Nat.cast_sub hgi_le
              rw [hcast] at hxle
              simp only [natVecToReal_apply]
              linarith
            · have hrb : residualBound c d γ g i = (0 : ℕ) :=
                residualBound_full_not_le hfull hle
              have hxle : x t i ≤ 0 := by simpa using hub t i 0 hrb
              have hgm : (g i : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hgi_le
              simp only [natVecToReal_apply]
              nlinarith [hlam0 t]
          · have hrb : residualBound c d γ g i = (0 : ℕ) :=
              residualBound_not_full c d hfull i
            have hxle : x t i ≤ 0 := by simpa using hub t i 0 hrb
            have hgm : (g i : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hgi_le
            simp only [natVecToReal_apply]
            nlinarith [hlam0 t]
      _ = (∑ t, lam t) * (m : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (m : ℝ) := by rw [hlam1, one_mul]
  · rw [hyEq, mulVec_sum]
    simp only [Finset.sum_apply, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc b r = (∑ t, lam t) * b r := by rw [hlam1, one_mul]
      _ = ∑ t, lam t * b r := Finset.sum_mul _ _ _
      _ ≤ ∑ t, ((A *ᵥ x t) r +
            lam t * (A *ᵥ natVecToReal (coveringGuessAt A b c d γ t)) r) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hspec := coveringGuessAt_spec A b c d γ t
          set g := coveringGuessAt A b c d γ t
          have hAxt : lam t * residualRhsCovering A b γ g r ≤ (A *ᵥ x t) r := by
            have := hAx t r
            simp only [neg_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
              mul_neg, neg_le_neg_iff] at this
            exact this
          by_cases hfull : l1NormNat g = γ ∧ 0 < γ
          · rw [residualRhsCovering_full A b hfull r] at hAxt
            have hle : b r - (A *ᵥ natVecToReal g) r ≤
                max 0 (b r - (A *ᵥ natVecToReal g) r) := le_max_right _ _
            have hmul := mul_le_mul_of_nonneg_left hle (hlam0 t)
            linarith
          · have hAg : b r ≤ (A *ᵥ natVecToReal g) r := by
              have hadm := hspec.1.2
              simp only [hfull, ↓reduceIte] at hadm
              exact hadm r
            have hAx0 : 0 ≤ (A *ᵥ x t) r := by
              have h0 := mulVec_mono_of_nonneg hA (show (0 : Fin n → ℝ) ≤ x t from hx0 t) r
              simpa using h0
            nlinarith [hlam0 t]

/-- Every feasible integral covering solution belongs to `coveringExtendedProj` (for `γ > 0`). -/
theorem coveringIP_subset_coveringExtendedProj {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    (c : Fin n → ℝ) {d : Fin n → WithTop ℕ} {γ : ℕ}
    (hA : ∀ r i, 0 ≤ A r i) (hγ : 0 < γ) :
    CoveringIP A b d ⊆ coveringExtendedProj A b c d γ := by
  classical
  intro y hy
  have hyIP := mem_coveringIP_iff.1 hy
  have hyLP := mem_coveringLP_iff.1 hyIP.2
  obtain ⟨yNat, rfl⟩ := exists_natVecToReal_eq_of_isIntegralVec_nonneg hyIP.1 hyLP.1
  set g := topItems c γ yNat
  have hgle : natVecToReal g ≤ natVecToReal yNat := natVecToReal_mono (topItems_le c γ yNat)
  have hg_ub : NatWithinUpperBound d g := by
    rw [natWithinUpperBound_iff_withinUpperBound, withinUpperBound_iff]
    intro i m hm
    exact le_trans (hgle i) ((withinUpperBound_iff.1 hyLP.2.1) i m hm)
  have hsub_mem := sub_topItems_mem_residualCoveringLP hA c hγ hy
  have hsub := mem_coveringLP_iff.1 hsub_mem
  have hg_adm : IsAdmissibleCoveringGuess A b c d γ g := by
    refine ⟨hg_ub, ?_⟩
    by_cases hfull : l1NormNat g = γ ∧ 0 < γ
    · rw [ite_eq_left hfull]
      exact ⟨natVecToReal yNat - natVecToReal g, hsub_mem⟩
    · rw [ite_eq_right hfull]
      have hlt : l1NormNat yNat < γ := by
        have hg_l1 : l1NormNat g = min γ (l1NormNat yNat) := l1NormNat_topItems c γ yNat
        omega
      have hgeq : g = yNat := topItems_eq_self_of_l1NormNat_le c (le_of_lt hlt)
      simpa [hgeq] using hyLP.2.2
  have hg_norm : l1NormNat g ≤ γ := by
    rw [l1NormNat_topItems]
    exact Nat.min_le_left _ _
  obtain ⟨tStar, htStar⟩ := exists_coveringGuessAt_eq A b c d γ hg_adm hg_norm
  rw [coveringExtendedProj, mem_disjunctiveProj_iff]
  refine ⟨fun t ↦ if t = tStar then 1 else 0,
    fun t ↦ if t = tStar then natVecToReal yNat - natVecToReal g else 0,
    mem_disjunctiveLifted_iff.2 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [Finset.sum_eq_single tStar]
    · simp [htStar]
    · intro t _ ht; simp [ht]
    · simp
  · simp
  · intro t; by_cases ht : t = tStar <;> simp [ht]
  · intro t i
    by_cases ht : t = tStar
    · subst ht; simpa using hsub.1 i
    · simp [ht]
  · intro t i m hm
    by_cases ht : t = tStar
    · subst ht
      rw [htStar] at hm
      simpa using (withinUpperBound_iff.1 hsub.2.1) i m hm
    · simp [ht]
  · intro t r
    by_cases ht : t = tStar
    · subst ht
      simp only [↓reduceIte, htStar, neg_mulVec, Pi.neg_apply, one_smul, neg_le_neg_iff]
      exact hsub.2.2 r
    · simp [ht]

/-- The projection `coveringExtendedProj` contains the exact same integral solutions as
`CoveringIP A b d` (`main.tex:76`). -/
theorem coveringExtendedProj_integral_iff {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    (c : Fin n → ℝ) {d : Fin n → WithTop ℕ} {γ : ℕ}
    (hA : ∀ r i, 0 ≤ A r i) (hγ : 0 < γ) {y : Fin n → ℝ} (hint : IsIntegralVec y) :
    y ∈ coveringExtendedProj A b c d γ ↔ y ∈ CoveringIP A b d :=
  ⟨fun hy ↦ mem_coveringIP_iff.2 ⟨hint, coveringExtendedProj_subset_coveringLP b c d γ hA hy⟩,
   fun hy ↦ coveringIP_subset_coveringExtendedProj c hA hγ hy⟩

/-- Feasibility equivalence: `coveringExtendedProj` is nonempty iff `CoveringIP A b d` is
nonempty. -/
theorem coveringExtendedProj_nonempty_iff {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    (c : Fin n → ℝ) {d : Fin n → WithTop ℕ} {γ : ℕ}
    (hA : ∀ r i, 0 ≤ A r i) (hγ : 0 < γ) :
    (coveringExtendedProj A b c d γ).Nonempty ↔ (CoveringIP A b d).Nonempty :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨ceilVec y, ceilVec_mem_coveringIP hA
      (coveringExtendedProj_subset_coveringLP b c d γ hA hy)⟩,
   fun ⟨y, hy⟩ ↦ ⟨y, coveringIP_subset_coveringExtendedProj c hA hγ hy⟩⟩

/-- Every extreme point of `coveringExtendedLifted` rounds up to a feasible integral covering
solution increasing its objective by at most a factor `1 + k / γ` (`main.tex:168`). -/
theorem coveringExtendedLifted_extremePoint_round {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {c : Fin n → ℝ} {d : Fin n → WithTop ℕ} {γ : ℕ}
    (hA : ∀ r i, 0 ≤ A r i) (hc : ∀ i, 0 ≤ c i) (hγ : 0 < γ)
    {p : (Fin n → ℝ) × (Fin (coveringGuessFinset A b c d γ).card → ℝ) ×
      (Fin (coveringGuessFinset A b c d γ).card → Fin n → ℝ)}
    (hp : p ∈ (coveringExtendedLifted A b c d γ).extremePoints ℝ) :
    ceilVec p.1 ∈ CoveringIP A b d ∧
      c ⬝ᵥ ceilVec p.1 ≤ (1 + (k : ℝ) / (γ : ℝ)) * (c ⬝ᵥ p.1) := by
  obtain ⟨tStar, _, _, hyeq, hxStar_ext⟩ := disjunctiveLifted_extremePoint_branch hp
  set g := coveringGuessAt A b c d γ tStar
  have hspec := coveringGuessAt_spec A b c d γ tStar
  have hxStar_cov : p.2.2 tStar ∈ (CoveringLP A (residualRhsCovering A b γ g)
      (residualBound c d γ g)).extremePoints ℝ := by
    rwa [coveringLP_eq_packingLP_neg]
  have hsmall : l1NormNat g < γ → b ≤ A *ᵥ natVecToReal g := by
    intro hlt
    have hadm : (if l1NormNat g = γ ∧ 0 < γ then
        (CoveringLP A (residualRhsCovering A b γ g) (residualBound c d γ g)).Nonempty
      else b ≤ A *ᵥ natVecToReal g) := hspec.1.2
    have hne : ¬(l1NormNat g = γ ∧ 0 < γ) := fun h ↦ absurd h.1 (Nat.ne_of_lt hlt)
    rwa [ite_eq_right hne] at hadm
  obtain ⟨hfeas, hgap⟩ :=
    residual_covering_extremePoint_round hA hc hγ hspec.1.1 hsmall hspec.2 hxStar_cov
  have hcl : ceilVec p.1 = natVecToReal g + ceilVec (p.2.2 tStar) := by
    ext i
    rw [hyeq]
    simp only [ceilVec_apply, Pi.add_apply, natVecToReal_apply]
    have hadd : ⌈p.2.2 tStar i + (g i : ℝ)⌉ = ⌈p.2.2 tStar i⌉ + (g i : ℤ) :=
      Int.ceil_add_intCast (p.2.2 tStar i) (g i : ℤ)
    rw [hadd]
    push_cast
    ring
  rw [hcl]
  refine ⟨hfeas, ?_⟩
  rw [hyeq, add_comm (p.2.2 tStar)]
  exact hgap

/-- Every nonempty covering IP with nonnegative `c` attains a least objective value (even with
unbounded `d = ⊤`). -/
theorem exists_isLeast_coveringIP_of_nonempty {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {c : Fin n → ℝ} {d : Fin n → WithTop ℕ}
    (hc : ∀ i, 0 ≤ c i) (hne : (CoveringIP A b d).Nonempty) :
    ∃ v : ℝ, IsLeast ((c ⬝ᵥ ·) '' CoveringIP A b d) v := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  let v₀ : ℝ := c ⬝ᵥ x₀
  let S : Set ℝ := {v ∈ (c ⬝ᵥ ·) '' CoveringIP A b d | v ≤ v₀}
  have hSne : S.Nonempty := ⟨v₀, ⟨x₀, hx₀, rfl⟩, le_rfl⟩
  let B : Fin n → ℕ := fun i ↦ if c i = 0 then 0 else ⌈v₀ / c i⌉₊
  let box : Set (Fin n → ℕ) := Set.pi Set.univ fun i ↦ Set.Iic (B i)
  have hbox_fin : box.Finite := Set.Finite.pi fun i ↦ Set.finite_Iic (B i)
  have hSfin : S.Finite := by
    refine (hbox_fin.image (fun g ↦ c ⬝ᵥ natVecToReal g)).subset ?_
    rintro _ ⟨⟨x, hx, rfl⟩, hle⟩
    have hxIP := mem_coveringIP_iff.1 hx
    have hxLP := mem_coveringLP_iff.1 hxIP.2
    obtain ⟨g, rfl⟩ := exists_natVecToReal_eq_of_isIntegralVec_nonneg hxIP.1 hxLP.1
    let g' : Fin n → ℕ := fun i ↦ if c i = 0 then 0 else g i
    refine ⟨g', fun i _ ↦ ?_, ?_⟩
    · by_cases hci : c i = 0
      · simp [g', hci]
      · have hcpos : 0 < c i := lt_of_le_of_ne (hc i) (Ne.symm hci)
        simp only [g', hci, ↓reduceIte, Set.mem_Iic, B]
        have hterm : c i * (g i : ℝ) ≤ c ⬝ᵥ natVecToReal g := by
          simpa [dotProduct, natVecToReal_apply] using
            Finset.single_le_sum (fun j _ ↦ mul_nonneg (hc j) (natVecToReal_nonneg g j))
              (Finset.mem_univ i)
        have hgi : (g i : ℝ) ≤ v₀ / c i := by
          rw [le_div_iff₀ hcpos, mul_comm]
          exact le_trans hterm hle
        exact_mod_cast le_trans hgi (Nat.le_ceil _)
    · simp only [dotProduct, natVecToReal_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hci : c i = 0 <;> simp [g', hci]
  obtain ⟨v, hvS, hvmin⟩ := hSfin.toFinset.exists_min_image id (by simpa using hSne)
  have hvS' : v ∈ S := hSfin.mem_toFinset.1 hvS
  refine ⟨v, hvS'.1, fun u hu ↦ ?_⟩
  by_cases huv : u ≤ v₀
  · exact hvmin u (hSfin.mem_toFinset.2 ⟨hu, huv⟩)
  · push Not at huv
    exact le_trans hvS'.2 huv.le

/-- **Theorem 1 (`theorem:maint`, `main.tex:73-75, 168`), covering version**:
For fixed `k : ℕ` and `ε > 0`, and any $k$-dimensional covering knapsack instance `(A, b, c, d)`
with nonnegative `A, c` and arbitrary upper bounds `d : Fin n → WithTop ℕ`,
`coveringExtendedProj A b c d γ` (with `γ = max 1 ⌈k / ε⌉₊`) is a polynomial-sized extended LP
relaxation of `CoveringIP A b d` with the exact same integral solutions, identical feasibility,
extreme-point ceiling rounding within factor `1 + ε`, and universal integrality gap `1 + ε`:
`∀ y ∈ L', ∃ z ∈ CoveringIP A b d, c ⬝ᵥ z ≤ (1 + ε) * (c ⬝ᵥ y)`. -/
theorem theorem_maint_covering {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {c : Fin n → ℝ} {d : Fin n → WithTop ℕ} {ε : ℝ}
    (hA : ∀ r i, 0 ≤ A r i) (hc : ∀ i, 0 ≤ c i) (hε : 0 < ε) :
    let γ := filterParamPacking k ε
    let M := (coveringGuessFinset A b c d γ).card
    let L' := coveringExtendedProj A b c d γ
    -- (1) Explicit polynomial-sized extended formulation (CslibFrontier)
    IsExtendedFormulation L'
      (disjMatE M k n)
      (disjMatF (-A) (fun t ↦ residualBound c d γ (coveringGuessAt A b c d γ t))
        (fun t ↦ -(residualRhsCovering A b γ (coveringGuessAt A b c d γ t))))
      (disjRhsG M k n)
      (disjMatE' n)
      (disjMatF' (fun t ↦ natVecToReal (coveringGuessAt A b c d γ t)))
      (disjRhsG' n) ∧
    M * (n + 1) ≤ (n + 1) ^ (γ + 1) ∧
    M * (k + 2 * n + 1) ≤ (k + 2 * n + 1) * (n + 1) ^ γ ∧
    extensionComplexity L' ≤ ((k + 2 * n + 1) * (n + 1) ^ γ : ℕ∞) ∧
    -- (2) Same integral solutions and feasibility as `CoveringIP A b d`
    (∀ y : Fin n → ℝ, IsIntegralVec y → (y ∈ L' ↔ y ∈ CoveringIP A b d)) ∧
    (L'.Nonempty ↔ (CoveringIP A b d).Nonempty) ∧
    -- (3) Extreme points round up to `(1 + ε)`-optimal integral solutions
    (∀ p ∈ (coveringExtendedLifted A b c d γ).extremePoints ℝ,
      ceilVec p.1 ∈ CoveringIP A b d ∧ c ⬝ᵥ ceilVec p.1 ≤ (1 + ε) * (c ⬝ᵥ p.1)) ∧
    -- (4) Universal integrality gap bound
    (∀ y ∈ L', ∃ z ∈ CoveringIP A b d, c ⬝ᵥ z ≤ (1 + ε) * (c ⬝ᵥ y)) := by
  intro γ M L'
  have hγ : 0 < γ := filterParamPacking_pos k ε
  have hratio : (k : ℝ) / (γ : ℝ) ≤ ε := div_filterParamPacking_le k hε
  have hM : M ≤ (n + 1) ^ γ := card_coveringGuessFinset_le A b c d γ
  have hEF := isExtendedFormulation_disjunctiveProj (-A)
    (fun t ↦ natVecToReal (coveringGuessAt A b c d γ t))
    (fun t ↦ residualBound c d γ (coveringGuessAt A b c d γ t))
    (fun t ↦ -(residualRhsCovering A b γ (coveringGuessAt A b c d γ t)))
  have hxc : extensionComplexity L' ≤ ((k + 2 * n + 1) * (n + 1) ^ γ : ℕ∞) := by
    calc extensionComplexity L'
        ≤ (M * (k + 2 * n + 1) : ℕ∞) :=
          extensionComplexity_disjunctiveProj_le (-A) _ _ _
      _ ≤ ((k + 2 * n + 1) * (n + 1) ^ γ : ℕ∞) := by
          exact_mod_cast (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hM)
  have hext_round : ∀ p ∈ (coveringExtendedLifted A b c d γ).extremePoints ℝ,
      ceilVec p.1 ∈ CoveringIP A b d ∧ c ⬝ᵥ ceilVec p.1 ≤ (1 + ε) * (c ⬝ᵥ p.1) := by
    intro p hp
    obtain ⟨hfeas, hgap⟩ := coveringExtendedLifted_extremePoint_round hA hc hγ hp
    have hp_lp := mem_coveringLP_iff.1 (coveringExtendedProj_subset_coveringLP b c d γ hA
      (mem_disjunctiveProj_iff.2 ⟨p.2.1, p.2.2, extremePoints_subset hp⟩))
    have hcp_nn : 0 ≤ c ⬝ᵥ p.1 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hp_lp.1 i)
    refine ⟨hfeas, le_trans hgap ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith) hcp_nn
  refine ⟨hEF, ?_, ?_, hxc, fun y hint ↦ coveringExtendedProj_integral_iff c hA hγ hint,
    coveringExtendedProj_nonempty_iff c hA hγ, hext_round, ?_⟩
  · calc M * (n + 1) ≤ (n + 1) ^ γ * (n + 1) := Nat.mul_le_mul_right _ hM
      _ = (n + 1) ^ (γ + 1) := (pow_succ _ _).symm
  · rw [mul_comm]
    exact Nat.mul_le_mul_left _ hM
  · intro y hy
    obtain ⟨pStar, hpStar_ext, hpStar_min⟩ :=
      exists_isLeast_extremePoint_disjunctiveLifted (-A)
        (fun t ↦ natVecToReal (coveringGuessAt A b c d γ t))
        (fun t ↦ residualBound c d γ (coveringGuessAt A b c d γ t))
        (fun t ↦ -(residualRhsCovering A b γ (coveringGuessAt A b c d γ t)))
        c (fun t i ↦ natVecToReal_nonneg _ i) hc ⟨y, hy⟩
    obtain ⟨hfeas, hgap⟩ := hext_round pStar hpStar_ext
    have hle : c ⬝ᵥ pStar.1 ≤ c ⬝ᵥ y := hpStar_min.2 ⟨y, hy, rfl⟩
    exact ⟨ceilVec pStar.1, hfeas,
      le_trans hgap (mul_le_mul_of_nonneg_left hle (by linarith))⟩

/-- **Theorem 1 (`theorem:maint`), covering optimum form (`OPT(P) ≤ (1 + ε) OPT(L)`)**:
Whenever the covering problem is feasible, both the integral minimum `vP` and extended LP minimum
`vL` are attained and satisfy `vL ≤ vP ≤ (1 + ε) * vL`. -/
theorem theorem_maint_covering_opt {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {c : Fin n → ℝ} {d : Fin n → WithTop ℕ} {ε : ℝ}
    (hA : ∀ r i, 0 ≤ A r i) (hc : ∀ i, 0 ≤ c i) (hε : 0 < ε)
    (hne : (CoveringIP A b d).Nonempty) :
    let L' := coveringExtendedProj A b c d (filterParamPacking k ε)
    ∃ vP vL : ℝ,
      IsLeast ((c ⬝ᵥ ·) '' CoveringIP A b d) vP ∧
      IsLeast ((c ⬝ᵥ ·) '' L') vL ∧
      vL ≤ vP ∧ vP ≤ (1 + ε) * vL := by
  intro L'
  have hmain := theorem_maint_covering (A := A) (b := b) (c := c) (d := d) hA hc hε
  obtain ⟨vP, hvP⟩ := exists_isLeast_coveringIP_of_nonempty hc hne
  have hneL : L'.Nonempty := hmain.2.2.2.2.2.1.2 hne
  obtain ⟨pStar, hpStar_ext, hpStar_min⟩ :=
    exists_isLeast_extremePoint_disjunctiveLifted (-A) _ _ _ c
      (fun t i ↦ natVecToReal_nonneg _ i) hc hneL
  obtain ⟨z, hz, hgap⟩ := hmain.2.2.2.2.2.2.2 pStar.1
    (mem_disjunctiveProj_iff.2 ⟨pStar.2.1, pStar.2.2, extremePoints_subset hpStar_ext⟩)
  refine ⟨vP, c ⬝ᵥ pStar.1, hvP, hpStar_min, ?_, le_trans (hvP.2 ⟨z, hz, rfl⟩) hgap⟩
  obtain ⟨xP, hxP, rfl⟩ := hvP.1
  exact hpStar_min.2 ⟨xP, coveringIP_subset_coveringExtendedProj c hA
    (filterParamPacking_pos k ε) hxP, rfl⟩

/-- **Theorem 1 (`theorem:maint`), unconditional `ENNReal` covering optimum form** (covers
infeasible instances via `⊤ ≤ (1 + ε) * ⊤`). -/
theorem theorem_maint_covering_ennreal {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {c : Fin n → ℝ} {d : Fin n → WithTop ℕ} {ε : ℝ}
    (hA : ∀ r i, 0 ≤ A r i) (hc : ∀ i, 0 ≤ c i) (hε : 0 < ε) :
    let L' := coveringExtendedProj A b c d (filterParamPacking k ε)
    (⨅ z ∈ CoveringIP A b d, ENNReal.ofReal (c ⬝ᵥ z)) ≤
      ENNReal.ofReal (1 + ε) * (⨅ y ∈ L', ENNReal.ofReal (c ⬝ᵥ y)) := by
  intro L'
  have hmain := theorem_maint_covering (A := A) (b := b) (c := c) (d := d) hA hc hε
  by_cases hne : L'.Nonempty
  · have hpos : ENNReal.ofReal (1 + ε) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      linarith
    rw [ENNReal.mul_iInf_of_ne hpos ENNReal.ofReal_ne_top]
    refine le_iInf fun y ↦ ?_
    by_cases hy : y ∈ L'
    · simp only [hy, iInf_pos]
      obtain ⟨z, hz, hzy⟩ := hmain.2.2.2.2.2.2.2 y hy
      have h1 : ENNReal.ofReal (c ⬝ᵥ z) ≤
          ENNReal.ofReal (1 + ε) * ENNReal.ofReal (c ⬝ᵥ y) := by
        rw [← ENNReal.ofReal_mul (by linarith)]
        exact ENNReal.ofReal_le_ofReal hzy
      exact le_trans (iInf₂_le z hz) h1
    · simp [hy, ENNReal.mul_top hpos]
  · have hempty : L' = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    have hpos : ENNReal.ofReal (1 + ε) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      linarith
    simp [hempty, ENNReal.mul_top hpos]

end Theorem1Covering

section LiteralEqConvunNote

/-- Literal version of equation `\eqref{eq:convun}` from `main.tex:152` with the constraint written
literally as `A *ᵥ (x^g + λ^g • g) ≤ λ^g • b^g` (instead of `A *ᵥ x^g ≤ λ^g • b^g`). -/
noncomputable def LiteralEqConvun {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (c : Fin n → ℝ) (d : Fin n → WithTop ℕ) (γ : ℕ) : Set (Fin n → ℝ) :=
  {y | ∃ (lam : Fin (packingGuessFinset A b d γ).card → ℝ)
      (x : Fin (packingGuessFinset A b d γ).card → Fin n → ℝ),
    y = (∑ t, (x t + lam t • natVecToReal (packingGuessAt A b d γ t))) ∧
    (∑ t, lam t = 1) ∧
    (∀ t, 0 ≤ lam t) ∧
    (∀ t i, 0 ≤ x t i) ∧
    (∀ t i (m : ℕ), residualBound c d γ (packingGuessAt A b d γ t) i = (m : WithTop ℕ) →
      x t i ≤ lam t * (m : ℝ)) ∧
    (∀ t, A *ᵥ (x t + lam t • natVecToReal (packingGuessAt A b d γ t)) ≤
      lam t • residualRhsPacking A b γ (packingGuessAt A b d γ t))}

/-- **Formalization note counterexample (`main.tex:152`)**: on the 1-dimensional 0-1 knapsack
instance `A = (1)`, `b = (1)`, `c = (1)`, `d = (1)`, `γ = 1`, the unique optimal integral solution
`y = (1)` belongs to `PackingIP` and to the corrected disjunctive LP `packingExtendedProj`
(with `A x^g ≤ λ^g b^g`), yet is excluded from the literal `A y^g ≤ λ^g b^g` constraint printed in
`\eqref{eq:convun}` (`main.tex:152`). -/
theorem literal_eq_convun_excludes_optimal_integral_solution :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let c : Fin 1 → ℝ := fun _ ↦ 1
    let d : Fin 1 → WithTop ℕ := fun _ ↦ (1 : ℕ)
    let yOpt : Fin 1 → ℝ := fun _ ↦ 1
    yOpt ∈ PackingIP A b d ∧
    yOpt ∈ packingExtendedProj A b c d 1 ∧
    yOpt ∉ LiteralEqConvun A b c d 1 := by
  intro A b c d yOpt
  have hyIP : yOpt ∈ PackingIP A b d := by
    rw [mem_packingIP_iff, mem_packingLP_iff]
    refine ⟨isIntegralVec_iff.2 fun _ ↦ ⟨1, by simp [yOpt]⟩,
      fun _ ↦ by simp [yOpt],
      withinUpperBound_iff.2 fun i m hm ↦ ?_, fun r ↦ ?_⟩
    · have hm1 : 1 = m := WithTop.coe_injective hm
      simp [yOpt, ← hm1]
    · simp [A, b, yOpt, mulVec, dotProduct]
  have hyCorr : yOpt ∈ packingExtendedProj A b c d 1 :=
    packingIP_subset_packingExtendedProj c (fun _ _ ↦ by simp [A]) Nat.zero_lt_one hyIP
  refine ⟨hyIP, hyCorr, ?_⟩
  rintro ⟨lam, x, hy, hlam1, hlam0, hx0, _, hAyg⟩
  have h1 : (1 : ℝ) = ∑ t, (x t 0 + lam t * (packingGuessAt A b d 1 t 0 : ℝ)) := by
    have := congr_fun hy 0
    simpa [yOpt, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      natVecToReal_apply] using this
  have hterm0 : ∀ t, x t 0 + lam t * (packingGuessAt A b d 1 t 0 : ℝ) = 0 := by
    intro t
    set g := packingGuessAt A b d 1 t
    have hle := hAyg t 0
    simp only [mulVec, dotProduct, Fin.sum_univ_one, A, Matrix.of_apply, one_mul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, natVecToReal_apply] at hle
    have hbg0 : residualRhsPacking A b 1 g 0 = 0 := by
      classical
      by_cases hfull : l1NormNat g = 1 ∧ 0 < 1
      · have hg0 : g 0 = 1 := by
          have := hfull.1
          rw [l1NormNat_eq_sum] at this
          simpa using this
        rw [residualRhsPacking_full A b hfull]
        simp [A, b, mulVec, dotProduct, natVecToReal_apply, hg0]
      · rw [residualRhsPacking_not_full A b hfull]
        simp
    rw [hbg0, mul_zero] at hle
    have hnn : 0 ≤ x t 0 + lam t * (g 0 : ℝ) :=
      add_nonneg (hx0 t 0) (mul_nonneg (hlam0 t) (Nat.cast_nonneg (g 0)))
    linarith
  have hsum0 : (∑ t, (x t 0 + lam t * (packingGuessAt A b d 1 t 0 : ℝ))) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ hterm0 t
  linarith

end LiteralEqConvunNote

end Papers.arxiv_1005_3324
