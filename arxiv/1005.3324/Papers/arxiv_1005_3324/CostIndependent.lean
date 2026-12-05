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
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1005_3324.Chebyshev

/-!
# Section 4: Cost-Independent Extended LP for Packing (`theorem:maintwo`)

This module formalizes Section 4 (`sec:indep`) and Theorem 2 (`theorem:maintwo`,
`main.tex:82-87, 170-174`) of David Pritchard,
*An LP with Integrality Gap $1+\epsilon$ for Multidimensional Knapsack* (`arXiv:1005.3324`),
together with the polyhedral approximation consequence (`main.tex:82`) and non-degenerate joint
witnesses for all main results of the paper.

## Main definitions

- `Papers.arxiv_1005_3324.costIndepExtendedLifted`,
  `Papers.arxiv_1005_3324.costIndepExtendedProj`: the disjunctive extended LP for $k$-dimensional
  packing knapsack built from $k$-tuples of largest-coefficient guesses $(g^1, \dots, g^k)$
  — syntactically independent of the objective vector `c`.
- `Papers.arxiv_1005_3324.filterParamIndep`: filtering parameter
  `max 1 ⌈12 * k / min 1 ε⌉₊`, yielding LP size `(k + 2 * n + 1) * (n + 1) ^ (k * γ)` with
  exponent `O(k^2 / ε)` matching `main.tex:87`.
- `Papers.arxiv_1005_3324.filterParamIndepDet`: deterministic filtering parameter
  `max k (max 1 ⌈k^2 / ε⌉₊)` matching Section 4 (`main.tex:173`).

## Main results

- `Papers.arxiv_1005_3324.indep_deterministic_extremePoint_round`: Pritchard's Section 4
  deterministic ceiling-and-deletion rounding argument (`main.tex:173`) achieving relative
  guarantee `1 - k^2 / γ`.
- `Papers.arxiv_1005_3324.theorem_maintwo_deterministic`: Theorem 2 via the deterministic
  Section 4 argument (`γ = max k (max 1 ⌈k^2 / ε⌉₊)`).
- `Papers.arxiv_1005_3324.theorem_maintwo`,
  `Papers.arxiv_1005_3324.theorem_maintwo_opt`,
  `Papers.arxiv_1005_3324.theorem_maintwo_ennreal`: **Theorem 2 (`theorem:maintwo`)**,
  simultaneously achieving cost-independence, explicit polynomial-sized `IsExtendedFormulation`
  with `O(k^2 / ε)` exponent matching `main.tex:87`, exact integral-solution agreement, and
  integrality gap `≤ 1 / (1 - ε)` for every nonnegative cost vector `c`.
- `Papers.arxiv_1005_3324.polyhedral_approximation_of_cost_independent`: polyhedral
  approximation `convexHull ℝ (PackingIP A b d) ⊆ L'` and
  `(1 - ε) • L' ⊆ convexHull ℝ (PackingIP A b d)` (`main.tex:82`).
-/

public section

namespace Papers.arxiv_1005_3324

open Matrix Set

section CostIndepConstruction

variable {k n : ℕ}

/-- Componentwise maximum `gMax G i = max_r (G r i)` of a `k`-tuple of guesses
`G : Fin k → Fin n → ℕ`. -/
def gMax (G : Fin k → Fin n → ℕ) : Fin n → ℕ :=
  fun i ↦ Finset.univ.sup fun r : Fin k ↦ G r i

theorem le_gMax (G : Fin k → Fin n → ℕ) (r : Fin k) (i : Fin n) :
    G r i ≤ gMax G i :=
  Finset.le_sup (f := fun r : Fin k ↦ G r i) (Finset.mem_univ r)

theorem gMax_le_iff {G : Fin k → Fin n → ℕ} {x : Fin n → ℕ} {i : Fin n} :
    gMax G i ≤ x i ↔ ∀ r : Fin k, G r i ≤ x i := by
  simp [gMax]

theorem gMax_const_of_pos (hk : 0 < k) (g : Fin n → ℕ) :
    gMax (fun _ : Fin k ↦ g) = g := by
  ext i
  refine le_antisymm (gMax_le_iff.2 fun _ ↦ le_rfl) (le_gMax (fun _ : Fin k ↦ g) ⟨0, hk⟩ i)

/-- Validity predicate for a cost-independent `k`-tuple of guesses `G : Fin k → Fin n → ℕ`
(defined solely from `A, b, d, γ`, with zero dependence on `c`). -/
def IsValidIndepGuess (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) (γ : ℕ) (G : Fin k → Fin n → ℕ) : Prop :=
  NatWithinUpperBound d (gMax G) ∧
  A *ᵥ natVecToReal (gMax G) ≤ b ∧
  (((∀ r : Fin k, l1NormNat (G r) < γ) ∧ (∀ r₁ r₂ : Fin k, G r₁ = G r₂)) ∨
    (0 < γ ∧ (∀ r : Fin k, l1NormNat (G r) = γ) ∧
      ∀ (r : Fin k) (hr : ∃ i, 0 < G r i) (j : Fin n),
        rankLt (A r) (minSupp (A r) (G r) hr) j → gMax G j = G r j))

/-- Cost-independent residual upper bound `d^G` for a `k`-tuple `G`:
when `k = 0`, returns `d`; when `k > 0` and every `‖G r‖₁ = γ > 0`, allows `d i - gMax G i` on
items `i` with `i ≤_{A_r} μ_r(G r)` for all `r : Fin k`, and `0` otherwise; in the small case
(`‖G r‖₁ < γ`), returns `0`. -/
noncomputable def indepResidualBound (A : Matrix (Fin k) (Fin n) ℝ)
    (d : Fin n → WithTop ℕ) (γ : ℕ) (G : Fin k → Fin n → ℕ) : Fin n → WithTop ℕ := by
  classical
  exact if hk : k = 0 then d
  else if hfull : 0 < γ ∧ ∀ r : Fin k, l1NormNat (G r) = γ then
    fun i ↦
      if ∀ r : Fin k,
          rankLe (A r) i (minSupp (A r) (G r)
            (exists_pos_of_l1NormNat_pos (by rw [hfull.2 r]; exact hfull.1)))
      then subWithTop (d i) (gMax G i)
      else (0 : ℕ)
  else
    fun _ ↦ (0 : ℕ)

/-- Cost-independent residual right-hand side `b^G`: `b` if `k = 0`, `b - A *ᵥ gMax G` in the full
case `∀ r, ‖G r‖₁ = γ > 0`, and `0` in the small case. -/
noncomputable def indepResidualRhs (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (γ : ℕ) (G : Fin k → Fin n → ℕ) : Fin k → ℝ := by
  classical
  exact if k = 0 then b
  else if 0 < γ ∧ ∀ r : Fin k, l1NormNat (G r) = γ then b - A *ᵥ natVecToReal (gMax G)
  else 0

private theorem indepResidualBound_full_cond {A : Matrix (Fin k) (Fin n) ℝ}
    {d : Fin n → WithTop ℕ} {γ : ℕ} {G : Fin k → Fin n → ℕ}
    (hk : k ≠ 0) (hfull : 0 < γ ∧ ∀ r : Fin k, l1NormNat (G r) = γ) {i : Fin n}
    (hcond : ∀ r : Fin k, rankLe (A r) i
      (minSupp (A r) (G r) (exists_pos_of_l1NormNat_pos (by rw [hfull.2 r]; exact hfull.1)))) :
    indepResidualBound A d γ G i = subWithTop (d i) (gMax G i) := by
  classical
  rw [indepResidualBound, dite_eq_right hk, dite_eq_left hfull, ite_eq_left hcond]

private theorem indepResidualBound_full_not_cond {A : Matrix (Fin k) (Fin n) ℝ}
    {d : Fin n → WithTop ℕ} {γ : ℕ} {G : Fin k → Fin n → ℕ}
    (hk : k ≠ 0) (hfull : 0 < γ ∧ ∀ r : Fin k, l1NormNat (G r) = γ) {i : Fin n}
    (hcond : ¬∀ r : Fin k, rankLe (A r) i
      (minSupp (A r) (G r) (exists_pos_of_l1NormNat_pos (by rw [hfull.2 r]; exact hfull.1)))) :
    indepResidualBound A d γ G i = (0 : ℕ) := by
  classical
  rw [indepResidualBound, dite_eq_right hk, dite_eq_left hfull, ite_eq_right hcond]

private theorem indepResidualBound_not_full {A : Matrix (Fin k) (Fin n) ℝ}
    {d : Fin n → WithTop ℕ} {γ : ℕ} {G : Fin k → Fin n → ℕ}
    (hk : k ≠ 0) (hnot : ¬(0 < γ ∧ ∀ r : Fin k, l1NormNat (G r) = γ)) (i : Fin n) :
    indepResidualBound A d γ G i = (0 : ℕ) := by
  classical
  rw [indepResidualBound, dite_eq_right hk, dite_eq_right hnot]

private theorem indepResidualRhs_full (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    {γ : ℕ} {G : Fin k → Fin n → ℕ}
    (hk : k ≠ 0) (hfull : 0 < γ ∧ ∀ r : Fin k, l1NormNat (G r) = γ) :
    indepResidualRhs A b γ G = b - A *ᵥ natVecToReal (gMax G) := by
  classical
  rw [indepResidualRhs, ite_eq_right hk, ite_eq_left hfull]

private theorem indepResidualRhs_not_full (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    {γ : ℕ} {G : Fin k → Fin n → ℕ}
    (hk : k ≠ 0) (hnot : ¬(0 < γ ∧ ∀ r : Fin k, l1NormNat (G r) = γ)) :
    indepResidualRhs A b γ G = 0 := by
  classical
  rw [indepResidualRhs, ite_eq_right hk, ite_eq_right hnot]

/-- The finite set of valid cost-independent `k`-tuple guesses (depends solely on `A, b, d, γ`). -/
noncomputable def indepGuessFinset (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) (γ : ℕ) : Finset (Fin k → Fin n → Fin (γ + 1)) := by
  classical
  exact (Fintype.piFinset fun _ : Fin k ↦ boundedL1Finset n γ).filter fun G ↦
    IsValidIndepGuess A b d γ (fun r ↦ boundedL1ToNat (G r))

theorem card_indepGuessFinset_le (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) (γ : ℕ) :
    (indepGuessFinset A b d γ).card ≤ (n + 1) ^ (k * γ) := by
  classical
  calc (indepGuessFinset A b d γ).card
      ≤ (Fintype.piFinset fun _ : Fin k ↦ boundedL1Finset n γ).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = ∏ _r : Fin k, (boundedL1Finset n γ).card := Fintype.card_piFinset _
    _ = (boundedL1Finset n γ).card ^ k := by simp
    _ ≤ ((n + 1) ^ γ) ^ k := Nat.pow_le_pow_left (card_boundedL1Finset_le n γ) k
    _ = (n + 1) ^ (k * γ) := by rw [← pow_mul, mul_comm]

/-- Canonical enumeration of `indepGuessFinset A b d γ`. -/
noncomputable def indepGuessAt (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) (γ : ℕ) :
    Fin (indepGuessFinset A b d γ).card → Fin k → Fin n → ℕ :=
  fun t r ↦ boundedL1ToNat (((Fintype.equivFin {G // G ∈ indepGuessFinset A b d γ}).symm
    (t.cast (Fintype.card_coe _).symm)).1 r)

private theorem indepGuessAt_spec (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) (γ : ℕ) (t : Fin (indepGuessFinset A b d γ).card) :
    IsValidIndepGuess A b d γ (indepGuessAt A b d γ t) ∧
      ∀ r : Fin k, l1NormNat (indepGuessAt A b d γ t r) ≤ γ := by
  classical
  set sub := (Fintype.equivFin {G // G ∈ indepGuessFinset A b d γ}).symm
    (t.cast (Fintype.card_coe _).symm)
  have hmem := sub.2
  simp only [indepGuessFinset, Finset.mem_filter, Fintype.mem_piFinset] at hmem
  exact ⟨hmem.2, fun r ↦ l1NormNat_boundedL1ToNat_le (hmem.1 r)⟩

private theorem exists_indepGuessAt_eq (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) (γ : ℕ) {G : Fin k → Fin n → ℕ}
    (hvalid : IsValidIndepGuess A b d γ G) (hnorm : ∀ r, l1NormNat (G r) ≤ γ) :
    ∃ t : Fin (indepGuessFinset A b d γ).card, indepGuessAt A b d γ t = G := by
  classical
  choose GFin hGFin hGeq using fun r ↦ exists_boundedL1_eq (hnorm r)
  have hmem : GFin ∈ indepGuessFinset A b d γ := by
    simp only [indepGuessFinset, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨hGFin, ?_⟩
    have hfun : (fun r ↦ boundedL1ToNat (GFin r)) = G := funext hGeq
    rwa [hfun]
  let idx := (Fintype.equivFin {G // G ∈ indepGuessFinset A b d γ}) ⟨GFin, hmem⟩
  refine ⟨idx.cast (Fintype.card_coe _), ?_⟩
  ext r i
  simp [indepGuessAt, idx, hGeq r]

/-- The lifted cost-independent extended LP for packing knapsack (depends ONLY on `A, b, d, γ`,
with zero dependence on the cost function `c`). -/
noncomputable def costIndepExtendedLifted (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) (γ : ℕ) :
    Set ((Fin n → ℝ) × (Fin (indepGuessFinset A b d γ).card → ℝ) ×
      (Fin (indepGuessFinset A b d γ).card → Fin n → ℝ)) :=
  DisjunctiveLifted A
    (fun t ↦ natVecToReal (gMax (indepGuessAt A b d γ t)))
    (fun t ↦ indepResidualBound A d γ (indepGuessAt A b d γ t))
    (fun t ↦ indepResidualRhs A b γ (indepGuessAt A b d γ t))

/-- The projection onto `Fin n → ℝ` of `costIndepExtendedLifted`
(syntactically independent of `c`). -/
noncomputable def costIndepExtendedProj (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) (γ : ℕ) : Set (Fin n → ℝ) :=
  DisjunctiveProj A
    (fun t ↦ natVecToReal (gMax (indepGuessAt A b d γ t)))
    (fun t ↦ indepResidualBound A d γ (indepGuessAt A b d γ t))
    (fun t ↦ indepResidualRhs A b γ (indepGuessAt A b d γ t))

/-- `costIndepExtendedProj A b d γ` is contained in the naïve packing LP `PackingLP A b d`. -/
theorem costIndepExtendedProj_subset_packingLP (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) (γ : ℕ) :
    costIndepExtendedProj A b d γ ⊆ PackingLP A b d := by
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
    calc ∑ t, (x t i + lam t * natVecToReal (gMax (indepGuessAt A b d γ t)) i)
        ≤ ∑ t, lam t * (m : ℝ) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hspec := indepGuessAt_spec A b d γ t
          set G := indepGuessAt A b d γ t
          have hgi_le : gMax G i ≤ m := by
            have := (natWithinUpperBound_iff.1 hspec.1.1) i
            rw [hm] at this
            exact WithTop.coe_le_coe.1 this
          by_cases hk : k = 0
          · subst hk
            have hg0 : gMax G i = 0 := by simp [gMax]
            have hrb : indepResidualBound A d γ G i = (m : WithTop ℕ) := by
              simp [indepResidualBound, hm]
            have hxle := hub t i m hrb
            simp only [natVecToReal_apply, hg0, Nat.cast_zero, mul_zero, add_zero]
            exact hxle
          · by_cases hfull : 0 < γ ∧ ∀ r : Fin k, l1NormNat (G r) = γ
            · by_cases hcond : ∀ r : Fin k, rankLe (A r) i
                  (minSupp (A r) (G r)
                    (exists_pos_of_l1NormNat_pos (by rw [hfull.2 r]; exact hfull.1)))
              · have hrb : indepResidualBound A d γ G i = ((m - gMax G i : ℕ) : WithTop ℕ) := by
                  rw [indepResidualBound_full_cond hk hfull hcond, hm, subWithTop_coe]
                have hxle := hub t i (m - gMax G i) hrb
                have hcast : ((m - gMax G i : ℕ) : ℝ) = (m : ℝ) - (gMax G i : ℝ) :=
                  Nat.cast_sub hgi_le
                rw [hcast] at hxle
                simp only [natVecToReal_apply]
                linarith
              · have hrb : indepResidualBound A d γ G i = (0 : ℕ) :=
                  indepResidualBound_full_not_cond hk hfull hcond
                have hxle : x t i ≤ 0 := by simpa using hub t i 0 hrb
                have hgm : (gMax G i : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hgi_le
                simp only [natVecToReal_apply]
                nlinarith [hlam0 t]
            · have hrb : indepResidualBound A d γ G i = (0 : ℕ) :=
                indepResidualBound_not_full hk hfull i
              have hxle : x t i ≤ 0 := by simpa using hub t i 0 hrb
              have hgm : (gMax G i : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hgi_le
              simp only [natVecToReal_apply]
              nlinarith [hlam0 t]
      _ = (∑ t, lam t) * (m : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (m : ℝ) := by rw [hlam1, one_mul]
  · rw [hyEq, mulVec_sum]
    simp only [Finset.sum_apply, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ t, ((A *ᵥ x t) r + lam t * (A *ᵥ natVecToReal (gMax (indepGuessAt A b d γ t))) r)
        ≤ ∑ t, lam t * b r := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hspec := indepGuessAt_spec A b d γ t
          set G := indepGuessAt A b d γ t
          have hAxt := hAx t r
          simp only [Pi.smul_apply, smul_eq_mul] at hAxt
          have hk : k ≠ 0 := by rintro rfl; exact Fin.elim0 r
          by_cases hfull : 0 < γ ∧ ∀ r' : Fin k, l1NormNat (G r') = γ
          · rw [indepResidualRhs_full A b hk hfull] at hAxt
            simp only [Pi.sub_apply] at hAxt
            linarith
          · rw [indepResidualRhs_not_full A b hk hfull] at hAxt
            simp only [Pi.zero_apply, mul_zero] at hAxt
            have hAg : (A *ᵥ natVecToReal (gMax G)) r ≤ b r := hspec.1.2.1 r
            nlinarith [hlam0 t]
      _ = (∑ t, lam t) * b r := (Finset.sum_mul _ _ _).symm
      _ = b r := by rw [hlam1, one_mul]

/-- Every feasible integral packing solution belongs to `costIndepExtendedProj A b d γ`
(for `γ > 0`). -/
theorem packingIP_subset_costIndepExtendedProj {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {d : Fin n → WithTop ℕ} {γ : ℕ}
    (hA : ∀ r i, 0 ≤ A r i) (hγ : 0 < γ) :
    PackingIP A b d ⊆ costIndepExtendedProj A b d γ := by
  classical
  intro y hy
  have hyIP := mem_packingIP_iff.1 hy
  have hyLP := mem_packingLP_iff.1 hyIP.2
  obtain ⟨yNat, rfl⟩ := exists_natVecToReal_eq_of_isIntegralVec_nonneg hyIP.1 hyLP.1
  by_cases hk : k = 0
  · subst hk
    let G0 : Fin 0 → Fin n → ℕ := Fin.elim0
    have hvalid0 : IsValidIndepGuess A b d γ G0 := by
      refine ⟨natWithinUpperBound_iff.2 fun i ↦ ?_, fun r ↦ Fin.elim0 r,
        Or.inl ⟨fun r ↦ Fin.elim0 r, fun r _ ↦ Fin.elim0 r⟩⟩
      have : gMax G0 i = 0 := by simp [gMax]
      simp [this]
    obtain ⟨tStar, htStar⟩ := exists_indepGuessAt_eq A b d γ hvalid0 (fun r ↦ Fin.elim0 r)
    have hg0 : gMax (indepGuessAt A b d γ tStar) = 0 := by ext i; simp [gMax]
    rw [costIndepExtendedProj, mem_disjunctiveProj_iff]
    refine ⟨fun t ↦ if t = tStar then 1 else 0,
      fun t ↦ if t = tStar then natVecToReal yNat else 0,
      mem_disjunctiveLifted_iff.2 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [Finset.sum_eq_single tStar]
      · simp [hg0, natVecToReal_zero]
      · intro t _ ht; simp [ht]
      · simp
    · simp
    · intro t; by_cases ht : t = tStar <;> simp [ht]
    · intro t i
      by_cases ht : t = tStar
      · subst ht; simp
      · simp [ht]
    · intro t i m hm
      by_cases ht : t = tStar
      · subst ht
        simp only [indepResidualBound, ↓reduceDIte] at hm
        simpa using (withinUpperBound_iff.1 hyLP.2.1) i m hm
      · simp [ht]
    · intro t r; exact Fin.elim0 r
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    let G : Fin k → Fin n → ℕ := fun r ↦ topItems (A r) γ yNat
    have hgMax_le : ∀ i, gMax G i ≤ yNat i :=
      fun i ↦ gMax_le_iff.2 fun r ↦ topItems_le (A r) γ yNat i
    have hgMax_real : natVecToReal (gMax G) ≤ natVecToReal yNat := natVecToReal_mono hgMax_le
    have hG_norm : ∀ r, l1NormNat (G r) ≤ γ := fun r ↦ by
      simp only [G, l1NormNat_topItems]
      exact Nat.min_le_left _ _
    have hvalid : IsValidIndepGuess A b d γ G := by
      refine ⟨?_, le_trans (mulVec_mono_of_nonneg hA hgMax_real) hyLP.2.2, ?_⟩
      · rw [natWithinUpperBound_iff_withinUpperBound, withinUpperBound_iff]
        intro i m hm
        exact le_trans (hgMax_real i) ((withinUpperBound_iff.1 hyLP.2.1) i m hm)
      · by_cases hlt : l1NormNat yNat < γ
        · refine Or.inl ⟨fun r ↦ ?_, fun r₁ r₂ ↦ ?_⟩
          · simp only [G, l1NormNat_topItems]; omega
          · simp only [G, topItems_eq_self_of_l1NormNat_le _ (le_of_lt hlt)]
        · push Not at hlt
          refine Or.inr ⟨hγ, fun r ↦ by simp only [G, l1NormNat_topItems]; omega, ?_⟩
          intro r hr j hj
          have hGj : G r j = yNat j := topItems_eq_of_rankLt_minSupp (A r) hr hj
          exact le_antisymm (hGj.symm ▸ hgMax_le j) (le_gMax G r j)
    obtain ⟨tStar, htStar⟩ := exists_indepGuessAt_eq A b d γ hvalid hG_norm
    have hsub_mem : natVecToReal yNat - natVecToReal (gMax G) ∈
        PackingLP A (indepResidualRhs A b γ G) (indepResidualBound A d γ G) := by
      rw [mem_packingLP_iff]
      refine ⟨fun i ↦ ?_, withinUpperBound_iff.2 fun i m hm ↦ ?_, fun r ↦ ?_⟩
      · simp only [Pi.sub_apply, natVecToReal_apply, sub_nonneg]
        exact Nat.cast_le.2 (hgMax_le i)
      · simp only [Pi.sub_apply, natVecToReal_apply]
        by_cases hlt : l1NormNat yNat < γ
        · have hGeq : G = fun _ ↦ yNat := funext fun r ↦
            topItems_eq_self_of_l1NormNat_le (A r) (le_of_lt hlt)
          have hgm : gMax G = yNat := hGeq ▸ gMax_const_of_pos hkpos yNat
          simp [hgm, Nat.cast_nonneg]
        · push Not at hlt
          have hfull : 0 < γ ∧ ∀ r : Fin k, l1NormNat (G r) = γ :=
            ⟨hγ, fun r ↦ by simp only [G, l1NormNat_topItems]; omega⟩
          by_cases hcond : ∀ r : Fin k, rankLe (A r) i
              (minSupp (A r) (G r)
                (exists_pos_of_l1NormNat_pos (by rw [hfull.2 r]; exact hfull.1)))
          · rw [indepResidualBound_full_cond hk hfull hcond] at hm
            cases hdi : d i with
            | top => simp [hdi, subWithTop_top] at hm
            | coe u =>
              rw [hdi, subWithTop_some] at hm
              have hmu : u - gMax G i = m := WithTop.coe_injective hm
              have hyi : (yNat i : ℝ) ≤ (u : ℝ) := by
                simpa [natVecToReal_apply] using (withinUpperBound_iff.1 hyLP.2.1) i u hdi
              have hgi_le : gMax G i ≤ u := by
                have : (gMax G i : ℝ) ≤ (u : ℝ) :=
                  le_trans (Nat.cast_le.2 (hgMax_le i)) hyi
                exact_mod_cast this
              have hcast : (m : ℝ) = (u : ℝ) - (gMax G i : ℝ) := by
                rw [← hmu, Nat.cast_sub hgi_le]
              linarith
          · rw [indepResidualBound_full_not_cond hk hfull hcond] at hm
            have hm0 : 0 = m := WithTop.coe_injective hm
            push Not at hcond
            obtain ⟨r, hrnot⟩ := hcond
            have hrlt := not_rankLe_iff_rankLt.1 hrnot
            have hGr : G r i = yNat i :=
              topItems_eq_of_rankLt_minSupp (A r) _ hrlt
            have hgm : gMax G i = yNat i :=
              le_antisymm (hgMax_le i) (hGr ▸ le_gMax G r i)
            simp [← hm0, hgm]
      · by_cases hlt : l1NormNat yNat < γ
        · have hGeq : G = fun _ ↦ yNat := funext fun r ↦
            topItems_eq_self_of_l1NormNat_le (A r) (le_of_lt hlt)
          have hgm : gMax G = yNat := hGeq ▸ gMax_const_of_pos hkpos yNat
          have hnotfull : ¬(0 < γ ∧ ∀ r : Fin k, l1NormNat (G r) = γ) := by
            intro h
            have := h.2 ⟨0, hkpos⟩
            simp only [G, l1NormNat_topItems] at this
            omega
          rw [indepResidualRhs_not_full A b hk hnotfull, hgm]
          simp
        · push Not at hlt
          have hfull : 0 < γ ∧ ∀ r : Fin k, l1NormNat (G r) = γ :=
            ⟨hγ, fun r ↦ by simp only [G, l1NormNat_topItems]; omega⟩
          rw [indepResidualRhs_full A b hk hfull, mulVec_sub]
          simp only [Pi.sub_apply, sub_le_sub_iff_right]
          exact hyLP.2.2 r
    have hsub := mem_packingLP_iff.1 hsub_mem
    rw [costIndepExtendedProj, mem_disjunctiveProj_iff]
    refine ⟨fun t ↦ if t = tStar then 1 else 0,
      fun t ↦ if t = tStar then natVecToReal yNat - natVecToReal (gMax G) else 0,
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
      · subst ht; simpa [htStar] using hsub.2.2
      · simp [ht]

/-- `costIndepExtendedProj A b d γ` contains the exact same integral solutions as `PackingIP A b d`
(independent of any cost vector `c`). -/
theorem costIndepExtendedProj_integral_iff {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {d : Fin n → WithTop ℕ} {γ : ℕ}
    (hA : ∀ r i, 0 ≤ A r i) (hγ : 0 < γ) {y : Fin n → ℝ} (hint : IsIntegralVec y) :
    y ∈ costIndepExtendedProj A b d γ ↔ y ∈ PackingIP A b d :=
  ⟨fun hy ↦ mem_packingIP_iff.2 ⟨hint, costIndepExtendedProj_subset_packingLP A b d γ hy⟩,
   fun hy ↦ packingIP_subset_costIndepExtendedProj hA hγ hy⟩

end CostIndepConstruction

section DeterministicSection4

variable {k n : ℕ}

/-- Cheapest-`m` sub-multiset averaging lemma: for any multiset `g : Fin n → ℕ`,
cost `c : Fin n → ℝ`, and `m ≤ ‖g‖₁`, the `m` cheapest items `s = topItems (-c) m g` satisfy
`s ≤ g`, `‖s‖₁ = m`, and `‖g‖₁ * (c ⬝ᵥ s) ≤ m * (c ⬝ᵥ g)`. -/
theorem exists_cheapest_submultiset (g : Fin n → ℕ) (c : Fin n → ℝ) {m : ℕ}
    (hm : m ≤ l1NormNat g) :
    ∃ s : Fin n → ℕ,
      (∀ i, s i ≤ g i) ∧
      l1NormNat s = m ∧
      (l1NormNat g : ℝ) * (c ⬝ᵥ natVecToReal s) ≤ (m : ℝ) * (c ⬝ᵥ natVecToReal g) := by
  let s : Fin n → ℕ := topItems (-c) m g
  have hsle : ∀ i, s i ≤ g i := topItems_le (-c) m g
  have hsnorm : l1NormNat s = m := by
    simp only [s, l1NormNat_topItems]
    exact Nat.min_eq_left hm
  refine ⟨s, hsle, hsnorm, ?_⟩
  by_cases hm0 : m = 0
  · have hs0 : s = 0 := by
      ext i
      have hle : s i ≤ l1NormNat s := by
        rw [l1NormNat_eq_sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      change s i = 0
      omega
    simp [hm0, hs0, natVecToReal_zero]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hspos : ∃ i, 0 < s i := exists_pos_of_l1NormNat_pos (hsnorm.symm ▸ hmpos)
    set μ := minSupp (-c) s hspos
    -- Every item in `s` has `c i ≤ c μ` (since `(-c) μ ≤ (-c) i`).
    have hs_ub : c ⬝ᵥ natVecToReal s ≤ (m : ℝ) * c μ := by
      have h1 := mul_w_minSupp_le_dotProduct (-c) s hspos
      rw [hsnorm] at h1
      simp only [Pi.neg_apply, neg_dotProduct, mul_neg, neg_le_neg_iff] at h1
      exact h1
    -- Every leftover item in `g - s` has `c μ ≤ c i`.
    have hrem_lb : ((l1NormNat g - m : ℕ) : ℝ) * c μ ≤
        c ⬝ᵥ natVecToReal g - c ⬝ᵥ natVecToReal s := by
      have hsum_rem : ∑ i : Fin n, ((g i - s i : ℕ) : ℝ) = ((l1NormNat g - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub hm, ← hsnorm]
        simp only [l1NormNat_eq_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Nat.cast_sub (hsle i)
      rw [← hsum_rem, Finset.sum_mul, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [natVecToReal_apply]
      by_cases hgt : s i < g i
      · have hnotlt : ¬rankLt (-c) μ i := fun hlt ↦ by
          have heq : s i = g i := topItems_eq_of_rankLt_minSupp (-c) hspos hlt
          omega
        have hle : rankLe (-c) i μ := by
          by_contra h
          exact hnotlt (not_rankLe_iff_rankLt.1 h)
        have hci : c μ ≤ c i := by
          have := le_of_rankLe hle
          simp only [Pi.neg_apply, neg_le_neg_iff] at this
          exact this
        have hsub : ((g i - s i : ℕ) : ℝ) = (g i : ℝ) - (s i : ℝ) := Nat.cast_sub (hsle i)
        rw [hsub]
        have hnn : 0 ≤ (g i : ℝ) - (s i : ℝ) := by
          rw [sub_nonneg]; exact Nat.cast_le.2 (hsle i)
        nlinarith
      · have heq : s i = g i := le_antisymm (hsle i) (Nat.le_of_not_lt hgt)
        simp [heq]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hrem_nn : (0 : ℝ) ≤ ((l1NormNat g - m : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsplit : (l1NormNat g : ℝ) = (m : ℝ) + ((l1NormNat g - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm]; ring
    have h1 : (m : ℝ) * (((l1NormNat g - m : ℕ) : ℝ) * c μ) ≤
        (m : ℝ) * (c ⬝ᵥ natVecToReal g - c ⬝ᵥ natVecToReal s) :=
      mul_le_mul_of_nonneg_left hrem_lb hm_nn
    have h2 : ((l1NormNat g - m : ℕ) : ℝ) * (c ⬝ᵥ natVecToReal s) ≤
        ((l1NormNat g - m : ℕ) : ℝ) * ((m : ℝ) * c μ) :=
      mul_le_mul_of_nonneg_left hs_ub hrem_nn
    have h3 : ((l1NormNat g - m : ℕ) : ℝ) * (c ⬝ᵥ natVecToReal s) ≤
        (m : ℝ) * (c ⬝ᵥ natVecToReal g - c ⬝ᵥ natVecToReal s) := by linarith
    rw [hsplit]
    linarith

/-- Common feasibility verification for ceiling-and-deletion rounding of an extreme point `x*` of a
full cost-independent branch `G` (`∀ r, ‖G r‖₁ = γ > 0`): if `uVec ≤ gMax G` and for every
constraint `r`, `(A *ᵥ uVec) r ≥ k * A r (μ_r)`, then `z = ⌈gMax G + x*⌉ - uVec` is in
`PackingIP A b d`. -/
private theorem ceil_sub_mem_packingIP_of_delete {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {d : Fin n → WithTop ℕ} {γ : ℕ} {G : Fin k → Fin n → ℕ} {xStar : Fin n → ℝ}
    {uVec : Fin n → ℕ}
    (hA : ∀ r i, 0 ≤ A r i) (hk : k ≠ 0) (hγ : 0 < γ)
    (hGvalid : IsValidIndepGuess A b d γ G)
    (hGfull : ∀ r : Fin k, l1NormNat (G r) = γ)
    (hxStar : xStar ∈ (PackingLP A (indepResidualRhs A b γ G)
      (indepResidualBound A d γ G)).extremePoints ℝ)
    (hu_le : ∀ i, uVec i ≤ gMax G i)
    (hu_cover : ∀ r : Fin k,
      (k : ℝ) * A r (minSupp (A r) (G r)
        (exists_pos_of_l1NormNat_pos (by rw [hGfull r]; exact hγ))) ≤
        (A *ᵥ natVecToReal uVec) r) :
    natVecToReal (gMax G) + ceilVec xStar - natVecToReal uVec ∈ PackingIP A b d := by
  classical
  have hxMem := mem_packingLP_iff.1 (extremePoints_subset hxStar)
  have hfull : 0 < γ ∧ ∀ r : Fin k, l1NormNat (G r) = γ := ⟨hγ, hGfull⟩
  have hy_ub : WithinUpperBound d (natVecToReal (gMax G) + ceilVec xStar) := by
    rw [withinUpperBound_iff]
    intro i m hm
    have hgi_le : gMax G i ≤ m := by
      have := (natWithinUpperBound_iff.1 hGvalid.1) i
      rw [hm] at this
      exact WithTop.coe_le_coe.1 this
    simp only [Pi.add_apply, natVecToReal_apply, ceilVec_apply]
    by_cases hcond : ∀ r : Fin k, rankLe (A r) i
        (minSupp (A r) (G r) (exists_pos_of_l1NormNat_pos (by rw [hGfull r]; exact hγ)))
    · have hrb : indepResidualBound A d γ G i = ((m - gMax G i : ℕ) : WithTop ℕ) := by
        rw [indepResidualBound_full_cond hk hfull hcond, hm, subWithTop_coe]
      have hcl : (⌈xStar i⌉ : ℝ) ≤ ((m - gMax G i : ℕ) : ℝ) := by
        simpa [ceilVec_apply] using
          (withinUpperBound_iff.1 (withinUpperBound_ceilVec hxMem.2.1)) i (m - gMax G i) hrb
      have hcast : ((m - gMax G i : ℕ) : ℝ) = (m : ℝ) - (gMax G i : ℝ) := Nat.cast_sub hgi_le
      linarith
    · have hrb : indepResidualBound A d γ G i = (0 : ℕ) :=
        indepResidualBound_full_not_cond hk hfull hcond
      have hcl : (⌈xStar i⌉ : ℝ) ≤ 0 := by
        simpa [ceilVec_apply] using
          (withinUpperBound_iff.1 (withinUpperBound_ceilVec hxMem.2.1)) i 0 hrb
      have hgm : (gMax G i : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hgi_le
      linarith
  rw [mem_packingIP_iff, mem_packingLP_iff]
  refine ⟨isIntegralVec_iff.2 fun i ↦ ⟨(gMax G i : ℤ) + ⌈xStar i⌉ - (uVec i : ℤ), by
      simp [natVecToReal_apply, ceilVec_apply]⟩,
    fun i ↦ ?_, withinUpperBound_iff.2 fun i m hm ↦ ?_, fun r ↦ ?_⟩
  · simp only [Pi.sub_apply, Pi.add_apply, natVecToReal_apply]
    have h1 : (uVec i : ℝ) ≤ (gMax G i : ℝ) := Nat.cast_le.2 (hu_le i)
    have h2 : 0 ≤ ceilVec xStar i := ceilVec_nonneg hxMem.1 i
    linarith
  · simp only [Pi.sub_apply, natVecToReal_apply]
    linarith [(withinUpperBound_iff.1 hy_ub) i m hm, Nat.cast_nonneg (α := ℝ) (uVec i)]
  · -- Check `(A *ᵥ (gMax G + ⌈x*⌉ - uVec)) r ≤ b r`.
    have hcard : ((fracCoords xStar).card : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.2 (lemma_knapstruct_packing hxStar)
    set μr := minSupp (A r) (G r) (exists_pos_of_l1NormNat_pos (by rw [hGfull r]; exact hγ))
    have hfrac_le : ∀ i ∈ fracCoords xStar, A r i ≤ A r μr := by
      intro i hi
      by_contra hgt
      push Not at hgt
      have hlt : rankLt (A r) μr i :=
        not_rankLe_iff_rankLt.1 fun h ↦ not_le_of_gt hgt (le_of_rankLe h)
      have hnotcond : ¬∀ r' : Fin k, rankLe (A r') i
          (minSupp (A r') (G r') (exists_pos_of_l1NormNat_pos (by rw [hGfull r']; exact hγ))) :=
        fun h ↦ not_rankLe_iff_rankLt.2 hlt (h r)
      have hrb : indepResidualBound A d γ G i = (0 : ℕ) :=
        indepResidualBound_full_not_cond hk hfull hnotcond
      have hx0 : xStar i = 0 :=
        le_antisymm (by simpa using (withinUpperBound_iff.1 hxMem.2.1) i 0 hrb) (hxMem.1 i)
      exact (mem_fracCoords_iff.1 hi) ⟨0, by simpa using hx0⟩
    have hceil_inc : (A *ᵥ ceilVec xStar) r ≤ (A *ᵥ xStar) r + (k : ℝ) * A r μr := by
      have h1 := dotProduct_ceilVec_le_dotProduct_add (fun i ↦ hA r i) hfrac_le
      have h2 : ((fracCoords xStar).card : ℝ) * A r μr ≤ (k : ℝ) * A r μr :=
        mul_le_mul_of_nonneg_right hcard (hA r μr)
      simpa [mulVec] using le_trans h1 (by linarith)
    have hAx_le : (A *ᵥ xStar) r ≤ b r - (A *ᵥ natVecToReal (gMax G)) r := by
      have := hxMem.2.2 r
      rw [indepResidualRhs_full A b hk hfull] at this
      exact this
    rw [mulVec_sub, mulVec_add]
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith [hceil_inc, hAx_le, hu_cover r]

/-- **Section 4 deterministic extreme-point rounding (`main.tex:173`)**:
For `γ ≥ max 1 k` and any extreme point `p` of `costIndepExtendedLifted A b d γ`, rounding up `p.1`
and deleting the multiset union of the `k` cheapest items from each `G r` produces a feasible
integral packing solution `z ∈ PackingIP A b d` with
`(1 - k^2 / γ) * (c ⬝ᵥ p.1) ≤ c ⬝ᵥ z` for ANY nonnegative cost vector `c`. -/
theorem indep_deterministic_extremePoint_round {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {c : Fin n → ℝ} {d : Fin n → WithTop ℕ} {γ : ℕ}
    (hA : ∀ r i, 0 ≤ A r i) (hc : ∀ i, 0 ≤ c i) (hγpos : 0 < γ) (hkγ : k ≤ γ)
    {p : (Fin n → ℝ) × (Fin (indepGuessFinset A b d γ).card → ℝ) ×
      (Fin (indepGuessFinset A b d γ).card → Fin n → ℝ)}
    (hp : p ∈ (costIndepExtendedLifted A b d γ).extremePoints ℝ) :
    ∃ z ∈ PackingIP A b d,
      (1 - (k : ℝ) ^ 2 / (γ : ℝ)) * (c ⬝ᵥ p.1) ≤ c ⬝ᵥ z := by
  classical
  obtain ⟨tStar, _, _, hyeq, hxStar_ext⟩ := disjunctiveLifted_extremePoint_branch hp
  set G := indepGuessAt A b d γ tStar
  have hspec := indepGuessAt_spec A b d γ tStar
  have hxMem := mem_packingLP_iff.1 (extremePoints_subset hxStar_ext)
  by_cases hk : k = 0
  · subst hk
    have hcard0 : (fracCoords (p.2.2 tStar)).card = 0 :=
      Nat.eq_zero_of_le_zero (lemma_knapstruct_packing hxStar_ext)
    have hint : IsIntegralVec (p.2.2 tStar) := by
      rw [isIntegralVec_iff]
      intro i
      by_contra hnot
      have hmem : i ∈ fracCoords (p.2.2 tStar) := mem_fracCoords_iff.2 hnot
      have hpos : 0 < (fracCoords (p.2.2 tStar)).card := Finset.card_pos.2 ⟨i, hmem⟩
      omega
    have hg0 : gMax G = 0 := by ext i; simp [gMax]
    have hp1 : p.1 = p.2.2 tStar := by simp [hyeq, hg0, natVecToReal_zero]
    have hp_lp : p.1 ∈ PackingLP A b d :=
      costIndepExtendedProj_subset_packingLP A b d γ
        (mem_disjunctiveProj_iff.2 ⟨p.2.1, p.2.2, extremePoints_subset hp⟩)
    refine ⟨p.1, mem_packingIP_iff.2 ⟨hp1 ▸ hint, hp_lp⟩, ?_⟩
    simp
  · rcases hspec.1.2.2 with ⟨hsmall, _⟩ | ⟨_, hGfull, _⟩
    · -- Small case: `xStar = 0`, so `p.1 = gMax G` is already integral and feasible!
      have hnotfull : ¬(0 < γ ∧ ∀ r : Fin k, l1NormNat (G r) = γ) := by
        intro h
        have hr : l1NormNat (G ⟨0, Nat.pos_of_ne_zero hk⟩) < γ :=
          hsmall ⟨0, Nat.pos_of_ne_zero hk⟩
        have heq := h.2 ⟨0, Nat.pos_of_ne_zero hk⟩
        omega
      have hx0 : p.2.2 tStar = 0 := by
        ext i
        have hrb : indepResidualBound A d γ G i = (0 : ℕ) :=
          indepResidualBound_not_full hk hnotfull i
        exact le_antisymm (by simpa using (withinUpperBound_iff.1 hxMem.2.1) i 0 hrb) (hxMem.1 i)
      have hp1 : p.1 = natVecToReal (gMax G) := by simp [hyeq, hx0]
      have hfeas : p.1 ∈ PackingIP A b d := by
        rw [hp1, mem_packingIP_iff, mem_packingLP_iff]
        exact ⟨isIntegralVec_natVecToReal _, natVecToReal_nonneg _,
          natWithinUpperBound_iff_withinUpperBound.1 hspec.1.1, hspec.1.2.1⟩
      have hcp_nn : 0 ≤ c ⬝ᵥ p.1 :=
        Finset.sum_nonneg fun i _ ↦
          mul_nonneg (hc i) ((mem_packingLP_iff.1 (mem_packingIP_iff.1 hfeas).2).1 i)
      have hratio_nn : 0 ≤ (k : ℝ) ^ 2 / (γ : ℝ) := by positivity
      exact ⟨p.1, hfeas, by nlinarith⟩
    · -- Full case: for each constraint `r`, pick the `k` cheapest items `S r ≤ G r`.
      choose S hSle hSnorm hScost using fun r : Fin k ↦
        exists_cheapest_submultiset (G r) c (m := k) (by
          have hr : l1NormNat (G r) = γ := hGfull r
          omega)
      let uVec : Fin n → ℕ := fun i ↦ Finset.univ.sup fun r : Fin k ↦ S r i
      have hu_le : ∀ i, uVec i ≤ gMax G i := fun i ↦
        Finset.sup_le fun r _ ↦ le_trans (hSle r i) (le_gMax G r i)
      have hu_cover : ∀ r : Fin k,
          (k : ℝ) * A r (minSupp (A r) (G r)
            (exists_pos_of_l1NormNat_pos (by rw [hGfull r]; exact hγpos))) ≤
            (A *ᵥ natVecToReal uVec) r := by
        intro r
        set μr := minSupp (A r) (G r)
          (exists_pos_of_l1NormNat_pos (by rw [hGfull r]; exact hγpos))
        calc (k : ℝ) * A r μr
            = (l1NormNat (S r) : ℝ) * A r μr := by rw [hSnorm r]
          _ = ∑ i : Fin n, (S r i : ℝ) * A r μr := by
              simp [l1NormNat_eq_sum, Nat.cast_sum, Finset.sum_mul]
          _ ≤ ∑ i : Fin n, A r i * (S r i : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              by_cases hsi : 0 < S r i
              · have hgi : 0 < G r i := lt_of_lt_of_le hsi (hSle r i)
                have hAle : A r μr ≤ A r i := le_of_rankLe (minSupp_le (A r) (G r) _ hgi)
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_right hAle (Nat.cast_nonneg _)
              · have hs0 : S r i = 0 := Nat.eq_zero_of_not_pos hsi
                simp [hs0]
          _ ≤ ∑ i : Fin n, A r i * (uVec i : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.le_sup (f := fun r ↦ S r i)
                  (Finset.mem_univ r))) (hA r i)
          _ = (A *ᵥ natVecToReal uVec) r := by simp [mulVec, dotProduct, natVecToReal_apply]
      let z := natVecToReal (gMax G) + ceilVec (p.2.2 tStar) - natVecToReal uVec
      have hz_feas : z ∈ PackingIP A b d :=
        ceil_sub_mem_packingIP_of_delete hA hk hγpos hspec.1 hGfull hxStar_ext hu_le hu_cover
      have hγreal : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.2 hγpos
      have hcu_le : c ⬝ᵥ natVecToReal uVec ≤ ((k : ℝ) ^ 2 / (γ : ℝ)) * (c ⬝ᵥ p.1) := by
        have hu_sum : ∀ i, (uVec i : ℝ) ≤ ∑ r : Fin k, (S r i : ℝ) := fun i ↦ by
          have hnat : uVec i ≤ ∑ r : Fin k, S r i :=
            Finset.sup_le fun r _ ↦
              Finset.single_le_sum (f := fun r ↦ S r i) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ r)
          exact_mod_cast hnat
        have hcg_le_cp : ∀ r : Fin k, c ⬝ᵥ natVecToReal (G r) ≤ c ⬝ᵥ p.1 := by
          intro r
          rw [hyeq, dotProduct_add]
          have h1 : c ⬝ᵥ natVecToReal (G r) ≤ c ⬝ᵥ natVecToReal (gMax G) :=
            Finset.sum_le_sum fun i _ ↦ by
              simp only [natVecToReal_apply]
              exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (le_gMax G r i)) (hc i)
          have h2 : 0 ≤ c ⬝ᵥ p.2.2 tStar :=
            Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hxMem.1 i)
          linarith
        calc c ⬝ᵥ natVecToReal uVec
            ≤ ∑ i : Fin n, c i * ∑ r : Fin k, (S r i : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ by
                simp only [natVecToReal_apply]
                exact mul_le_mul_of_nonneg_left (hu_sum i) (hc i)
          _ = ∑ r : Fin k, c ⬝ᵥ natVecToReal (S r) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              simp only [dotProduct, natVecToReal_apply]
          _ ≤ ∑ r : Fin k, ((k : ℝ) / (γ : ℝ)) * (c ⬝ᵥ natVecToReal (G r)) := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              have hsc := hScost r
              rw [hGfull r] at hsc
              rw [div_mul_eq_mul_div, le_div_iff₀ hγreal, mul_comm]
              exact hsc
          _ ≤ ∑ _r : Fin k, ((k : ℝ) / (γ : ℝ)) * (c ⬝ᵥ p.1) := by
              refine Finset.sum_le_sum fun r _ ↦
                mul_le_mul_of_nonneg_left (hcg_le_cp r) (div_nonneg (Nat.cast_nonneg k) hγreal.le)
          _ = ((k : ℝ) ^ 2 / (γ : ℝ)) * (c ⬝ᵥ p.1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      have hceil_ge : c ⬝ᵥ p.1 ≤ c ⬝ᵥ (natVecToReal (gMax G) + ceilVec (p.2.2 tStar)) := by
        rw [hyeq, dotProduct_add, dotProduct_add]
        have hle : c ⬝ᵥ p.2.2 tStar ≤ c ⬝ᵥ ceilVec (p.2.2 tStar) :=
          Finset.sum_le_sum fun i _ ↦ by
            simp only [ceilVec_apply]
            exact mul_le_mul_of_nonneg_left (Int.le_ceil _) (hc i)
        linarith
      refine ⟨z, hz_feas, ?_⟩
      simp only [z, dotProduct_sub]
      linarith

/-- Deterministic Section 4 filtering parameter `γ = max k (max 1 ⌈k^2 / ε⌉₊)` (`main.tex:173`). -/
noncomputable def filterParamIndepDet (k : ℕ) (ε : ℝ) : ℕ :=
  max k (max 1 ⌈(k : ℝ) ^ 2 / ε⌉₊)

/-- **Theorem 2 (`theorem:maintwo`), deterministic Section 4 proof (`main.tex:84-86, 173`)**:
Uses Pritchard's deterministic cheapest-`k` deletion argument with
`γ = max k (max 1 ⌈k^2 / ε⌉₊)`. -/
theorem theorem_maintwo_deterministic {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {d : Fin n → WithTop ℕ} {ε : ℝ}
    (hA : ∀ r i, 0 ≤ A r i) (hb : ∀ r, 0 ≤ b r) (hε : 0 < ε) :
    let γ := filterParamIndepDet k ε
    let M := (indepGuessFinset A b d γ).card
    let L' := costIndepExtendedProj A b d γ
    IsExtendedFormulation L'
      (disjMatE M k n)
      (disjMatF A (fun t ↦ indepResidualBound A d γ (indepGuessAt A b d γ t))
        (fun t ↦ indepResidualRhs A b γ (indepGuessAt A b d γ t)))
      (disjRhsG M k n)
      (disjMatE' n)
      (disjMatF' (fun t ↦ natVecToReal (gMax (indepGuessAt A b d γ t))))
      (disjRhsG' n) ∧
    M * (n + 1) ≤ (n + 1) ^ (k * γ + 1) ∧
    M * (k + 2 * n + 1) ≤ (k + 2 * n + 1) * (n + 1) ^ (k * γ) ∧
    (∀ y : Fin n → ℝ, IsIntegralVec y → (y ∈ L' ↔ y ∈ PackingIP A b d)) ∧
    (∀ c : Fin n → ℝ, (∀ i, 0 ≤ c i) →
      ∀ y ∈ L', ∃ z ∈ PackingIP A b d, (1 - ε) * (c ⬝ᵥ y) ≤ c ⬝ᵥ z) := by
  intro γ M L'
  have hγpos : 0 < γ :=
    lt_of_lt_of_le Nat.zero_lt_one (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hkγ : k ≤ γ := Nat.le_max_left _ _
  have hratio : (k : ℝ) ^ 2 / (γ : ℝ) ≤ ε := by
    have hγr : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.2 hγpos
    rw [div_le_iff₀ hγr]
    have h1 : (k : ℝ) ^ 2 / ε ≤ (⌈(k : ℝ) ^ 2 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(k : ℝ) ^ 2 / ε⌉₊ : ℝ) ≤ (γ : ℝ) :=
      Nat.cast_le.2 (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    have := (div_le_iff₀ hε).1 (le_trans h1 h2)
    linarith
  have hM : M ≤ (n + 1) ^ (k * γ) := card_indepGuessFinset_le A b d γ
  refine ⟨isExtendedFormulation_disjunctiveProj A _ _ _, ?_, ?_,
    fun y hint ↦ costIndepExtendedProj_integral_iff hA hγpos hint, ?_⟩
  · calc M * (n + 1) ≤ (n + 1) ^ (k * γ) * (n + 1) := Nat.mul_le_mul_right _ hM
      _ = (n + 1) ^ (k * γ + 1) := (pow_succ _ _).symm
  · rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  · intro c hc y hy
    have hyLP := mem_packingLP_iff.1 (costIndepExtendedProj_subset_packingLP A b d γ hy)
    by_cases hε1 : 1 ≤ ε
    · refine ⟨0, zero_mem_packingIP hb d, ?_⟩
      have hcy : 0 ≤ c ⬝ᵥ y :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hyLP.1 i)
      have hle : (1 - ε) * (c ⬝ᵥ y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hcy
      simpa using hle
    · push Not at hε1
      by_cases hbdd : BddAbove ((c ⬝ᵥ ·) '' L')
      · obtain ⟨pStar, hpStar_ext, hpStar_max⟩ :=
          exists_isGreatest_extremePoint_disjunctiveLifted A _ _ _ c
            (fun t i ↦ natVecToReal_nonneg _ i) ⟨y, hy⟩ hbdd
        obtain ⟨z, hz, hgap⟩ :=
          indep_deterministic_extremePoint_round hA hc hγpos hkγ hpStar_ext
        have hp_lp := mem_packingLP_iff.1 (costIndepExtendedProj_subset_packingLP A b d γ
          (mem_disjunctiveProj_iff.2 ⟨pStar.2.1, pStar.2.2, extremePoints_subset hpStar_ext⟩))
        have hcp_nn : 0 ≤ c ⬝ᵥ pStar.1 :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hp_lp.1 i)
        have hle : c ⬝ᵥ y ≤ c ⬝ᵥ pStar.1 := hpStar_max.2 ⟨y, hy, rfl⟩
        exact ⟨z, hz, by nlinarith⟩
      · have hnotbdd : ¬BddAbove ((c ⬝ᵥ ·) '' PackingLP A b d) := fun hb' ↦
          hbdd (hb'.mono (Set.image_mono (costIndepExtendedProj_subset_packingLP A b d γ)))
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

end DeterministicSection4

section ChebyshevSharpened

variable {k n : ℕ}

/-- Chebyshev-sharpened filtering parameter `γ = max 1 ⌈12 * k / min 1 ε⌉₊`, giving
`k * γ = O(k^2 / ε)` so the cost-independent extended LP has size `k * n^{O(k^2 / ε)}` matching
`main.tex:87`. -/
noncomputable def filterParamIndep (k : ℕ) (ε : ℝ) : ℕ :=
  max 1 ⌈12 * (k : ℝ) / min 1 ε⌉₊

theorem filterParamIndep_pos (k : ℕ) (ε : ℝ) : 0 < filterParamIndep k ε :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)

/-- **Sharpened extreme-point rounding for Theorem 2** (`γ = filterParamIndep k ε`, `0 < ε ≤ 1`):
every extreme point `p` of `costIndepExtendedLifted A b d γ` rounds to a feasible integral packing
solution `z ∈ PackingIP A b d` satisfying `(1 - ε) * (c ⬝ᵥ p.1) ≤ c ⬝ᵥ z`, simultaneously for
EVERY nonnegative cost vector `c`. -/
theorem indep_chebyshev_extremePoint_round {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {c : Fin n → ℝ} {d : Fin n → WithTop ℕ} {ε : ℝ}
    (hA : ∀ r i, 0 ≤ A r i) (hc : ∀ i, 0 ≤ c i) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {p : (Fin n → ℝ) × (Fin (indepGuessFinset A b d (filterParamIndep k ε)).card → ℝ) ×
      (Fin (indepGuessFinset A b d (filterParamIndep k ε)).card → Fin n → ℝ)}
    (hp : p ∈ (costIndepExtendedLifted A b d (filterParamIndep k ε)).extremePoints ℝ) :
    ∃ z ∈ PackingIP A b d, (1 - ε) * (c ⬝ᵥ p.1) ≤ c ⬝ᵥ z := by
  classical
  let γ := filterParamIndep k ε
  have hγpos : 0 < γ := filterParamIndep_pos k ε
  obtain ⟨tStar, _, _, hyeq, hxStar_ext⟩ := disjunctiveLifted_extremePoint_branch hp
  set G := indepGuessAt A b d γ tStar
  have hspec := indepGuessAt_spec A b d γ tStar
  have hxMem := mem_packingLP_iff.1 (extremePoints_subset hxStar_ext)
  by_cases hk : k = 0
  · subst hk
    have hcard0 : (fracCoords (p.2.2 tStar)).card = 0 :=
      Nat.eq_zero_of_le_zero (lemma_knapstruct_packing hxStar_ext)
    have hint : IsIntegralVec (p.2.2 tStar) := by
      rw [isIntegralVec_iff]
      intro i
      by_contra hnot
      have hpos : 0 < (fracCoords (p.2.2 tStar)).card :=
        Finset.card_pos.2 ⟨i, mem_fracCoords_iff.2 hnot⟩
      omega
    have hg0 : gMax G = 0 := by ext i; simp [gMax]
    have hp1 : p.1 = p.2.2 tStar := by simp [hyeq, hg0, natVecToReal_zero]
    have hp_lp : p.1 ∈ PackingLP A b d :=
      costIndepExtendedProj_subset_packingLP A b d γ
        (mem_disjunctiveProj_iff.2 ⟨p.2.1, p.2.2, extremePoints_subset hp⟩)
    have hcp_nn : 0 ≤ c ⬝ᵥ p.1 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) ((mem_packingLP_iff.1 hp_lp).1 i)
    exact ⟨p.1, mem_packingIP_iff.2 ⟨hp1 ▸ hint, hp_lp⟩, by nlinarith⟩
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    rcases hspec.1.2.2 with ⟨hsmall, _⟩ | ⟨_, hGfull, _⟩
    · have hnotfull : ¬(0 < γ ∧ ∀ r : Fin k, l1NormNat (G r) = γ) := by
        intro h
        have hr : l1NormNat (G ⟨0, hkpos⟩) < γ := hsmall ⟨0, hkpos⟩
        have heq := h.2 ⟨0, hkpos⟩
        omega
      have hx0 : p.2.2 tStar = 0 := by
        ext i
        have hrb : indepResidualBound A d γ G i = (0 : ℕ) :=
          indepResidualBound_not_full hk hnotfull i
        exact le_antisymm (by simpa using (withinUpperBound_iff.1 hxMem.2.1) i 0 hrb) (hxMem.1 i)
      have hp1 : p.1 = natVecToReal (gMax G) := by simp [hyeq, hx0]
      have hfeas : p.1 ∈ PackingIP A b d := by
        rw [hp1, mem_packingIP_iff, mem_packingLP_iff]
        exact ⟨isIntegralVec_natVecToReal _, natVecToReal_nonneg _,
          natWithinUpperBound_iff_withinUpperBound.1 hspec.1.1, hspec.1.2.1⟩
      have hcp_nn : 0 ≤ c ⬝ᵥ p.1 :=
        Finset.sum_nonneg fun i _ ↦
          mul_nonneg (hc i) ((mem_packingLP_iff.1 (mem_packingIP_iff.1 hfeas).2).1 i)
      exact ⟨p.1, hfeas, by nlinarith⟩
    · -- Full case: construct the labeled copy ground set `E` of `gMax G` and subsets `sets r`.
      let E : Finset (Fin n × ℕ) :=
        Finset.univ.biUnion fun i : Fin n ↦
          (Finset.range (gMax G i)).image fun t ↦ (i, t)
      let sets : Fin k → Finset (Fin n × ℕ) := fun r ↦
        Finset.univ.biUnion fun i : Fin n ↦
          (Finset.range (G r i)).image fun t ↦ (i, t)
      have hmemE : ∀ p' : Fin n × ℕ, p' ∈ E ↔ p'.2 < gMax G p'.1 := by
        intro ⟨i, t⟩
        simp only [E, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_range,
          Prod.mk.injEq, true_and]
        exact ⟨fun ⟨a, b', hb', ha, hb⟩ ↦ ha ▸ hb ▸ hb', fun h ↦ ⟨i, t, h, rfl, rfl⟩⟩
      have hmemSets : ∀ (r : Fin k) (p' : Fin n × ℕ), p' ∈ sets r ↔ p'.2 < G r p'.1 := by
        intro r ⟨i, t⟩
        simp only [sets, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_range,
          Prod.mk.injEq, true_and]
        exact ⟨fun ⟨a, b', hb', ha, hb⟩ ↦ ha ▸ hb ▸ hb', fun h ↦ ⟨i, t, h, rfl, rfl⟩⟩
      have hsets_spec : ∀ r : Fin k, sets r ⊆ E ∧ (sets r).card = γ := by
        intro r
        refine ⟨fun p' hp' ↦
          (hmemE p').2 (lt_of_lt_of_le ((hmemSets r p').1 hp') (le_gMax G r p'.1)), ?_⟩
        rw [Finset.card_biUnion]
        · have hcard : ∀ i : Fin n,
              ((Finset.range (G r i)).image fun t ↦ (i, t)).card = G r i := fun i ↦ by
            rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
              Finset.card_range]
          simp_rw [hcard]
          rw [← l1NormNat_eq_sum]
          exact hGfull r
        · intro i _ j _ hij
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p' hp1 hp2
          simp only [Finset.mem_image] at hp1 hp2
          obtain ⟨t1, _, rfl⟩ := hp1
          obtain ⟨t2, _, heq⟩ := hp2
          exact hij (Prod.mk.inj heq).1.symm
      have hγ_ge : 12 * (k : ℝ) / ε ≤ (γ : ℝ) := by
        have hmin : min (1 : ℝ) ε = ε := min_eq_right hε1
        have h1 : 12 * (k : ℝ) / ε ≤ (⌈12 * (k : ℝ) / min 1 ε⌉₊ : ℝ) := by
          rw [hmin]; exact Nat.le_ceil _
        have h2 : (⌈12 * (k : ℝ) / min 1 ε⌉₊ : ℝ) ≤ (γ : ℝ) :=
          Nat.cast_le.2 (Nat.le_max_right _ _)
        exact le_trans h1 h2
      obtain ⟨U, hUE, hUhit, hUcost⟩ :=
        exists_chebyshev_hitting_subset hkpos hε0 hε1 hγ_ge E sets hsets_spec
          (fun p' ↦ c p'.1) (fun p' _ ↦ hc p'.1)
      let uVec : Fin n → ℕ :=
        fun i ↦ ((Finset.range (gMax G i)).filter fun t ↦ (i, t) ∈ U).card
      have hu_le : ∀ i, uVec i ≤ gMax G i := fun i ↦ by
        calc uVec i ≤ (Finset.range (gMax G i)).card := Finset.card_filter_le _ _
          _ = gMax G i := Finset.card_range _
      have hU_eq : U = Finset.univ.biUnion fun i : Fin n ↦
          ((Finset.range (gMax G i)).filter fun t ↦ (i, t) ∈ U).image fun t ↦ (i, t) := by
        ext ⟨i, t⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
          Finset.mem_range, Prod.mk.injEq, true_and]
        constructor
        · intro h
          exact ⟨i, t, ⟨(hmemE (i, t)).1 (hUE h), h⟩, rfl, rfl⟩
        · rintro ⟨i', t', ⟨_, ht'⟩, rfl, rfl⟩
          exact ht'
      have hsumE : ∑ p' ∈ E, c p'.1 = c ⬝ᵥ natVecToReal (gMax G) := by
        rw [Finset.sum_biUnion]
        · simp only [dotProduct, natVecToReal_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
        · intro i _ j _ hij
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p' hp1 hp2
          simp only [Finset.mem_image] at hp1 hp2
          obtain ⟨t1, _, rfl⟩ := hp1
          obtain ⟨t2, _, heq⟩ := hp2
          exact hij (Prod.mk.inj heq).1.symm
      have hsumU : ∑ p' ∈ U, c p'.1 = c ⬝ᵥ natVecToReal uVec := by
        conv_lhs => rw [hU_eq]
        rw [Finset.sum_biUnion]
        · simp only [dotProduct, natVecToReal_apply, uVec]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
        · intro i _ j _ hij
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p' hp1 hp2
          simp only [Finset.mem_image] at hp1 hp2
          obtain ⟨t1, _, rfl⟩ := hp1
          obtain ⟨t2, _, heq⟩ := hp2
          exact hij (Prod.mk.inj heq).1.symm
      have hu_cover : ∀ r : Fin k,
          (k : ℝ) * A r (minSupp (A r) (G r)
            (exists_pos_of_l1NormNat_pos (by rw [hGfull r]; exact hγpos))) ≤
            (A *ᵥ natVecToReal uVec) r := by
        intro r
        set μr := minSupp (A r) (G r)
          (exists_pos_of_l1NormNat_pos (by rw [hGfull r]; exact hγpos))
        have hsumA_U : ∑ p' ∈ U, A r p'.1 = (A *ᵥ natVecToReal uVec) r := by
          conv_lhs => rw [hU_eq]
          rw [Finset.sum_biUnion]
          · simp only [mulVec, dotProduct, natVecToReal_apply, uVec]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
            simp only [Finset.sum_const, nsmul_eq_mul]
            ring
          · intro i _ j _ hij
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro p' hp1 hp2
            simp only [Finset.mem_image] at hp1 hp2
            obtain ⟨t1, _, rfl⟩ := hp1
            obtain ⟨t2, _, heq⟩ := hp2
            exact hij (Prod.mk.inj heq).1.symm
        calc (k : ℝ) * A r μr
            ≤ ((U ∩ sets r).card : ℝ) * A r μr :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hUhit r)) (hA r μr)
          _ = ∑ _p' ∈ U ∩ sets r, A r μr := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ p' ∈ U ∩ sets r, A r p'.1 := by
              refine Finset.sum_le_sum fun p' hp' ↦ ?_
              have hlt : p'.2 < G r p'.1 := (hmemSets r p').1 (Finset.mem_inter.1 hp').2
              have hpos : 0 < G r p'.1 := lt_of_le_of_lt (Nat.zero_le _) hlt
              exact le_of_rankLe (minSupp_le (A r) (G r) _ hpos)
          _ ≤ ∑ p' ∈ U, A r p'.1 :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
                (fun p' _ _ ↦ hA r p'.1)
          _ = (A *ᵥ natVecToReal uVec) r := hsumA_U
      let z := natVecToReal (gMax G) + ceilVec (p.2.2 tStar) - natVecToReal uVec
      have hz_feas : z ∈ PackingIP A b d :=
        ceil_sub_mem_packingIP_of_delete hA hk hγpos hspec.1 hGfull hxStar_ext hu_le hu_cover
      have hcu_le : c ⬝ᵥ natVecToReal uVec ≤ ε * (c ⬝ᵥ p.1) := by
        rw [hsumU, hsumE] at hUcost
        have hcg_le : c ⬝ᵥ natVecToReal (gMax G) ≤ c ⬝ᵥ p.1 := by
          rw [hyeq, dotProduct_add]
          have h2 : 0 ≤ c ⬝ᵥ p.2.2 tStar :=
            Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hxMem.1 i)
          linarith
        exact le_trans hUcost (mul_le_mul_of_nonneg_left hcg_le hε0.le)
      have hceil_ge : c ⬝ᵥ p.1 ≤ c ⬝ᵥ (natVecToReal (gMax G) + ceilVec (p.2.2 tStar)) := by
        rw [hyeq, dotProduct_add, dotProduct_add]
        have hle : c ⬝ᵥ p.2.2 tStar ≤ c ⬝ᵥ ceilVec (p.2.2 tStar) :=
          Finset.sum_le_sum fun i _ ↦ by
            simp only [ceilVec_apply]
            exact mul_le_mul_of_nonneg_left (Int.le_ceil _) (hc i)
        linarith
      refine ⟨z, hz_feas, ?_⟩
      simp only [z, dotProduct_sub]
      linarith

/-- **Theorem 2 (`theorem:maintwo`, `main.tex:84-87, 170-174`)**:
For fixed `k : ℕ` and `ε > 0`, and any $k$-dimensional packing knapsack constraint system
`(A, b, d)` with `0 ≤ A, 0 ≤ b` and arbitrary `d : Fin n → WithTop ℕ`, the extended LP
`costIndepExtendedProj A b d γ` (with `γ = filterParamIndep k ε = max 1 ⌈12 k / min 1 ε⌉₊`):
1. Does **not depend on the cost function `c`** (syntactically constructed from `A, b, d, ε` only);
2. Has an explicit polynomial-sized `IsExtendedFormulation` (via `CslibFrontier`) with
   at most `(n + 1) ^ (k * γ + 1)` extra variables, `(k + 2 * n + 1) * (n + 1) ^ (k * γ)`
   inequalities (exponent `k * γ = O(k^2 / ε)`, matching `main.tex:87`), and `n + 1` equations;
3. Contains the exact same integral solutions as `PackingIP A b d`;
4. Simultaneously for EVERY nonnegative cost vector `c : Fin n → ℝ`, satisfies
   `∀ y ∈ L', ∃ z ∈ PackingIP A b d, (1 - ε) * (c ⬝ᵥ y) ≤ c ⬝ᵥ z`. -/
theorem theorem_maintwo {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {d : Fin n → WithTop ℕ} {ε : ℝ}
    (hA : ∀ r i, 0 ≤ A r i) (hb : ∀ r, 0 ≤ b r) (hε : 0 < ε) :
    let γ := filterParamIndep k ε
    let M := (indepGuessFinset A b d γ).card
    let L' := costIndepExtendedProj A b d γ
    IsExtendedFormulation L'
      (disjMatE M k n)
      (disjMatF A (fun t ↦ indepResidualBound A d γ (indepGuessAt A b d γ t))
        (fun t ↦ indepResidualRhs A b γ (indepGuessAt A b d γ t)))
      (disjRhsG M k n)
      (disjMatE' n)
      (disjMatF' (fun t ↦ natVecToReal (gMax (indepGuessAt A b d γ t))))
      (disjRhsG' n) ∧
    M * (n + 1) ≤ (n + 1) ^ (k * γ + 1) ∧
    M * (k + 2 * n + 1) ≤ (k + 2 * n + 1) * (n + 1) ^ (k * γ) ∧
    extensionComplexity L' ≤ ((k + 2 * n + 1) * (n + 1) ^ (k * γ) : ℕ∞) ∧
    (∀ y : Fin n → ℝ, IsIntegralVec y → (y ∈ L' ↔ y ∈ PackingIP A b d)) ∧
    (∀ c : Fin n → ℝ, (∀ i, 0 ≤ c i) →
      ∀ y ∈ L', ∃ z ∈ PackingIP A b d, (1 - ε) * (c ⬝ᵥ y) ≤ c ⬝ᵥ z) := by
  intro γ M L'
  have hγpos : 0 < γ := filterParamIndep_pos k ε
  have hM : M ≤ (n + 1) ^ (k * γ) := card_indepGuessFinset_le A b d γ
  have hxc : extensionComplexity L' ≤ ((k + 2 * n + 1) * (n + 1) ^ (k * γ) : ℕ∞) := by
    calc extensionComplexity L'
        ≤ (M * (k + 2 * n + 1) : ℕ∞) := extensionComplexity_disjunctiveProj_le A _ _ _
      _ ≤ ((k + 2 * n + 1) * (n + 1) ^ (k * γ) : ℕ∞) := by
          exact_mod_cast (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hM)
  refine ⟨isExtendedFormulation_disjunctiveProj A _ _ _, ?_, ?_, hxc,
    fun y hint ↦ costIndepExtendedProj_integral_iff hA hγpos hint, ?_⟩
  · calc M * (n + 1) ≤ (n + 1) ^ (k * γ) * (n + 1) := Nat.mul_le_mul_right _ hM
      _ = (n + 1) ^ (k * γ + 1) := (pow_succ _ _).symm
  · rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  · intro c hc y hy
    have hyLP := mem_packingLP_iff.1 (costIndepExtendedProj_subset_packingLP A b d γ hy)
    by_cases hε1 : 1 ≤ ε
    · refine ⟨0, zero_mem_packingIP hb d, ?_⟩
      have hcy : 0 ≤ c ⬝ᵥ y :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hyLP.1 i)
      have hle : (1 - ε) * (c ⬝ᵥ y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hcy
      simpa using hle
    · push Not at hε1
      by_cases hbdd : BddAbove ((c ⬝ᵥ ·) '' L')
      · obtain ⟨pStar, hpStar_ext, hpStar_max⟩ :=
          exists_isGreatest_extremePoint_disjunctiveLifted A _ _ _ c
            (fun t i ↦ natVecToReal_nonneg _ i) ⟨y, hy⟩ hbdd
        obtain ⟨z, hz, hgap⟩ :=
          indep_chebyshev_extremePoint_round hA hc hε hε1.le hpStar_ext
        have hle : c ⬝ᵥ y ≤ c ⬝ᵥ pStar.1 := hpStar_max.2 ⟨y, hy, rfl⟩
        exact ⟨z, hz, le_trans (mul_le_mul_of_nonneg_left hle (by linarith)) hgap⟩
      · have hnotbdd : ¬BddAbove ((c ⬝ᵥ ·) '' PackingLP A b d) := fun hb' ↦
          hbdd (hb'.mono (Set.image_mono (costIndepExtendedProj_subset_packingLP A b d γ)))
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

/-- **Theorem 2 (`theorem:maintwo`), real optimum form (`OPT(P) ≥ (1 - ε) OPT(L)`)** for every
nonnegative `c` bounded above on `PackingLP A b d` (in particular for any finite `d`). -/
theorem theorem_maintwo_opt {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {d : Fin n → WithTop ℕ} {ε : ℝ}
    (hA : ∀ r i, 0 ≤ A r i) (hb : ∀ r, 0 ≤ b r) (hε : 0 < ε)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hbdd : BddAbove ((c ⬝ᵥ ·) '' PackingLP A b d)) :
    let L' := costIndepExtendedProj A b d (filterParamIndep k ε)
    ∃ vP vL : ℝ,
      IsGreatest ((c ⬝ᵥ ·) '' PackingIP A b d) vP ∧
      IsGreatest ((c ⬝ᵥ ·) '' L') vL ∧
      (1 - ε) * vL ≤ vP ∧ vP ≤ vL := by
  intro L'
  have hmain := theorem_maintwo (d := d) hA hb hε
  obtain ⟨vP, hvP⟩ := exists_isGreatest_packingIP_of_bddAbove hA hb hc hbdd
  have hneL : L'.Nonempty :=
    ⟨0, packingIP_subset_costIndepExtendedProj hA (filterParamIndep_pos k ε)
      (zero_mem_packingIP hb d)⟩
  have hbddL : BddAbove ((c ⬝ᵥ ·) '' L') :=
    hbdd.mono (Set.image_mono (costIndepExtendedProj_subset_packingLP A b d _))
  obtain ⟨pStar, hpStar_ext, hpStar_max⟩ :=
    exists_isGreatest_extremePoint_disjunctiveLifted A _ _ _ c
      (fun t i ↦ natVecToReal_nonneg _ i) hneL hbddL
  obtain ⟨z, hz, hgap⟩ := hmain.2.2.2.2.2 c hc pStar.1
    (mem_disjunctiveProj_iff.2 ⟨pStar.2.1, pStar.2.2, extremePoints_subset hpStar_ext⟩)
  refine ⟨vP, c ⬝ᵥ pStar.1, hvP, hpStar_max, le_trans hgap (hvP.2 ⟨z, hz, rfl⟩), ?_⟩
  obtain ⟨xP, hxP, rfl⟩ := hvP.1
  exact hpStar_max.2 ⟨xP, packingIP_subset_costIndepExtendedProj hA
    (filterParamIndep_pos k ε) hxP, rfl⟩

/-- **Theorem 2 (`theorem:maintwo`), unconditional `ENNReal` optimum form**. -/
theorem theorem_maintwo_ennreal {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {d : Fin n → WithTop ℕ} {ε : ℝ}
    (hA : ∀ r i, 0 ≤ A r i) (hb : ∀ r, 0 ≤ b r) (hε : 0 < ε)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) :
    let L' := costIndepExtendedProj A b d (filterParamIndep k ε)
    ENNReal.ofReal (1 - ε) * (⨆ y ∈ L', ENNReal.ofReal (c ⬝ᵥ y)) ≤
      ⨆ z ∈ PackingIP A b d, ENNReal.ofReal (c ⬝ᵥ z) := by
  intro L'
  have hgap := (theorem_maintwo (d := d) hA hb hε).2.2.2.2.2 c hc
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

end ChebyshevSharpened

section PolyhedralApproximation

variable {k n : ℕ}

/-- `DisjunctiveProj` is always convex. -/
private theorem convex_disjunctiveProj {M : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (shift : Fin M → Fin n → ℝ) (ub : Fin M → Fin n → WithTop ℕ)
    (rhs : Fin M → Fin k → ℝ) :
    Convex ℝ (DisjunctiveProj A shift ub rhs) := by
  intro y₁ hy₁' y₂ hy₂' a b' ha hb' hab
  obtain ⟨lam₁, x₁, hmem₁⟩ := mem_disjunctiveProj_iff.1 hy₁'
  obtain ⟨lam₂, x₂, hmem₂⟩ := mem_disjunctiveProj_iff.1 hy₂'
  obtain ⟨hy₁, hlam1₁, hlam0₁, hx0₁, hub₁, hAx₁⟩ := mem_disjunctiveLifted_iff.1 hmem₁
  obtain ⟨hy₂, hlam1₂, hlam0₂, hx0₂, hub₂, hAx₂⟩ := mem_disjunctiveLifted_iff.1 hmem₂
  dsimp only at hy₁ hlam1₁ hlam0₁ hx0₁ hub₁ hAx₁ hy₂ hlam1₂ hlam0₂ hx0₂ hub₂ hAx₂
  rw [mem_disjunctiveProj_iff]
  refine ⟨a • lam₁ + b' • lam₂, a • x₁ + b' • x₂,
    mem_disjunctiveLifted_iff.2 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · ext i
    dsimp only
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hy₁, hy₂]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hlam1₁, hlam1₂]
    linarith
  · intro t; exact add_nonneg (mul_nonneg ha (hlam0₁ t)) (mul_nonneg hb' (hlam0₂ t))
  · intro t i; exact add_nonneg (mul_nonneg ha (hx0₁ t i)) (mul_nonneg hb' (hx0₂ t i))
  · intro t i m hm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hub₁ t i m hm, hub₂ t i m hm]
  · intro t r
    have h1 := hAx₁ t r
    have h2 := hAx₂ t r
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    simp only [Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul, smul_eq_mul]
    nlinarith

/-- **Polyhedral approximation of the integer hull (`main.tex:82`)**:
For any bounded $k$-dimensional packing knapsack instance (`∀ i, d i ≠ ⊤`) and `0 < ε ≤ 1`,
the cost-independent extended LP projection
`L' = costIndepExtendedProj A b d (filterParamIndep k ε)`
sandwiches the integer hull `P = convexHull ℝ (PackingIP A b d)`:
`P ⊆ L'` and `(1 - ε) • L' ⊆ P` (written `L' ⊃ P ⊃ (1 - ε) L'` in `main.tex:82`). -/
theorem polyhedral_approximation_of_cost_independent {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {d : Fin n → WithTop ℕ} {ε : ℝ}
    (hA : ∀ r i, 0 ≤ A r i) (hb : ∀ r, 0 ≤ b r) (hd : ∀ i, d i ≠ ⊤)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let L' := costIndepExtendedProj A b d (filterParamIndep k ε)
    convexHull ℝ (PackingIP A b d) ⊆ L' ∧
      (fun y ↦ (1 - ε) • y) '' L' ⊆ convexHull ℝ (PackingIP A b d) := by
  intro L'
  have hsub : PackingIP A b d ⊆ L' :=
    packingIP_subset_costIndepExtendedProj hA (filterParamIndep_pos k ε)
  have hconvL : Convex ℝ L' := convex_disjunctiveProj A _ _ _
  refine ⟨convexHull_min hsub hconvL, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  by_contra hnotmem
  have hKconv : Convex ℝ (convexHull ℝ (PackingIP A b d)) := convex_convexHull ℝ _
  have hKclosed : IsClosed (convexHull ℝ (PackingIP A b d)) :=
    ((packingIP_finite_of_ne_top A b hd).isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨f, u, hfu, hfy⟩ := geometric_hahn_banach_closed_point hKconv hKclosed hnotmem
  let cRaw : Fin n → ℝ := fun i ↦ f (Pi.single i 1)
  have hf_eq : ∀ x : Fin n → ℝ, f x = cRaw ⬝ᵥ x := by
    intro x
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, cRaw]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  let cPos : Fin n → ℝ := fun i ↦ max 0 (cRaw i)
  have hcPos : ∀ i, 0 ≤ cPos i := fun i ↦ le_max_left _ _
  obtain ⟨z, hz, hgap⟩ := (theorem_maintwo (d := d) hA hb hε0).2.2.2.2.2 cPos hcPos y hy
  have hzIP := mem_packingIP_iff.1 hz
  have hzLP := mem_packingLP_iff.1 hzIP.2
  -- Zero out coordinates of `z` with `cRaw i < 0` to stay in `PackingIP A b d`.
  classical
  let z' : Fin n → ℝ := fun i ↦ if 0 ≤ cRaw i then z i else 0
  have hz'_le : z' ≤ z := fun i ↦ by
    by_cases h : 0 ≤ cRaw i
    · simp [z', h]
    · simp [z', h, hzLP.1 i]
  have hz'_mem : z' ∈ PackingIP A b d := by
    rw [mem_packingIP_iff, mem_packingLP_iff]
    refine ⟨isIntegralVec_iff.2 fun i ↦ ?_, fun i ↦ ?_,
      withinUpperBound_iff.2 fun i m hm ↦
        le_trans (hz'_le i) ((withinUpperBound_iff.1 hzLP.2.1) i m hm),
      le_trans (mulVec_mono_of_nonneg hA hz'_le) hzLP.2.2⟩
    · by_cases h : 0 ≤ cRaw i
      · simp only [z', h, ↓reduceIte]; exact (isIntegralVec_iff.1 hzIP.1) i
      · exact ⟨0, by simp [z', h]⟩
    · by_cases h : 0 ≤ cRaw i <;> simp [z', h, hzLP.1 i]
  have hcz : cPos ⬝ᵥ z = f z' := by
    rw [hf_eq]
    simp only [dotProduct, cPos, z']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : 0 ≤ cRaw i
    · simp [h]
    · push Not at h
      simp [max_eq_left h.le, not_le.2 h]
  have hcy : f ((1 - ε) • y) ≤ (1 - ε) * (cPos ⬝ᵥ y) := by
    rw [map_smul, smul_eq_mul, hf_eq]
    have hyLP := mem_packingLP_iff.1 (costIndepExtendedProj_subset_packingLP A b d _ hy)
    have hle : cRaw ⬝ᵥ y ≤ cPos ⬝ᵥ y :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (le_max_right 0 (cRaw i)) (hyLP.1 i)
    exact mul_le_mul_of_nonneg_left hle (sub_nonneg.2 hε1)
  have hfz'_lt : f z' < u := hfu z' (subset_convexHull ℝ _ hz'_mem)
  linarith

end PolyhedralApproximation

section NonDegenerateWitnesses

/-- **Joint non-vacuity witness** on a genuine non-degenerate 2-dimensional, 3-item (`k = 2, n = 3`)
instance with a nontrivial fractional extreme point (`x* = (1/2, 1/2, 0)`), bounded capacities
`d = (1, 1, 1)`, and `ε = 1/2`: simultaneously inhabits all hypotheses of Lemma 3
(`lemma:knapstruct`), Corollary 4 (`cor:knapround`), Theorem 1 (packing and covering), Theorem 2,
and the polyhedral approximation corollary. -/
theorem nondegenerate_2d_3item_witness :
    let A : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun r i ↦ match r.1, i.1 with
        | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 1
        | _, 0 => 1 | _, 1 => 2 | _, _ => 1
    let b : Fin 2 → ℝ := fun _ ↦ 3 / 2
    let c : Fin 3 → ℝ := fun i ↦ match i.1 with | 0 => 3 | 1 => 3 | _ => 1
    let d : Fin 3 → WithTop ℕ := zeroOneBound 3
    let xStar : Fin 3 → ℝ := fun i ↦ match i.1 with | 0 => 1 / 2 | 1 => 1 / 2 | _ => 0
    (∀ r i, 0 ≤ A r i) ∧ (∀ r, 0 ≤ b r) ∧ (∀ i, 0 ≤ c i) ∧ (∀ i, d i ≠ ⊤) ∧
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1) ∧
    xStar ∈ (PackingLP A b d).extremePoints ℝ ∧
    (fracCoords xStar).card = 2 ∧
    (CoveringIP A b d).Nonempty := by
  intro A b c d xStar
  have hA : ∀ r i, 0 ≤ A r i := fun r i ↦ by fin_cases r <;> fin_cases i <;> norm_num [A]
  have hb : ∀ r, 0 ≤ b r := fun _ ↦ by norm_num [b]
  have hc : ∀ i, 0 ≤ c i := fun i ↦ by fin_cases i <;> norm_num [c]
  have hd : ∀ i, d i ≠ ⊤ := fun _ ↦ by simp [d, zeroOneBound_apply]
  have hxLP : xStar ∈ PackingLP A b d := by
    rw [mem_packingLP_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [xStar],
      withinUpperBound_iff.2 fun i m hm ↦ ?_, fun r ↦ ?_⟩
    · have hm1 : 1 = m := WithTop.coe_injective (by simpa [d, zeroOneBound_apply] using hm)
      fin_cases i <;> norm_num [xStar, ← hm1]
    · fin_cases r <;> norm_num [A, b, xStar, mulVec, dotProduct, Fin.sum_univ_three]
  have hxExt : xStar ∈ (PackingLP A b d).extremePoints ℝ := by
    refine mem_extremePoints_iff_left.2 ⟨hxLP, fun u hu v hv hseg ↦ ?_⟩
    have hu' := mem_packingLP_iff.1 hu
    have hv' := mem_packingLP_iff.1 hv
    obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hseg
    have h0 : α * u 0 + β * v 0 = 1 / 2 := by
      simpa [xStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hcomb 0
    have h1 : α * u 1 + β * v 1 = 1 / 2 := by
      simpa [xStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hcomb 1
    have h2 : α * u 2 + β * v 2 = 0 := by
      simpa [xStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hcomb 2
    have hu2 : u 2 = 0 := by nlinarith [hu'.1 2, hv'.1 2]
    have hv2 : v 2 = 0 := by nlinarith [hu'.1 2, hv'.1 2]
    have hu_r0 : 2 * u 0 + u 1 ≤ 3 / 2 := by
      have := hu'.2.2 0
      simp only [A, b, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Fin.val_zero,
        Fin.val_one, Fin.val_two, hu2, mul_zero, add_zero] at this
      linarith
    have hv_r0 : 2 * v 0 + v 1 ≤ 3 / 2 := by
      have := hv'.2.2 0
      simp only [A, b, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Fin.val_zero,
        Fin.val_one, Fin.val_two, hv2, mul_zero, add_zero] at this
      linarith
    have hu_r1 : u 0 + 2 * u 1 ≤ 3 / 2 := by
      have := hu'.2.2 1
      simp only [A, b, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Fin.val_zero,
        Fin.val_one, Fin.val_two, hu2, mul_zero, add_zero] at this
      linarith
    have hv_r1 : v 0 + 2 * v 1 ≤ 3 / 2 := by
      have := hv'.2.2 1
      simp only [A, b, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Fin.val_zero,
        Fin.val_one, Fin.val_two, hv2, mul_zero, add_zero] at this
      linarith
    have hu_eq0 : 2 * u 0 + u 1 = 3 / 2 := by nlinarith
    have hu_eq1 : u 0 + 2 * u 1 = 3 / 2 := by nlinarith
    ext i
    fin_cases i
    · change u 0 = 1 / 2; linarith
    · change u 1 = 1 / 2; linarith
    · change u 2 = 0; exact hu2
  have hfrac : (fracCoords xStar).card = 2 := by
    have hset : fracCoords xStar = {(0 : Fin 3), (1 : Fin 3)} := by
      ext i
      rw [mem_fracCoords_iff]
      fin_cases i
      · change (¬∃ z : ℤ, (1 / 2 : ℝ) = (z : ℝ)) ↔ (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))
        simp only [Finset.mem_insert, Finset.mem_singleton, true_or, iff_true]
        rintro ⟨z, hz⟩
        have h2z : (2 : ℤ) * z = 1 := by
          have : ((2 * z : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      · change (¬∃ z : ℤ, (1 / 2 : ℝ) = (z : ℝ)) ↔ (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))
        simp only [Finset.mem_insert, Finset.mem_singleton, or_true, iff_true]
        rintro ⟨z, hz⟩
        have h2z : (2 : ℤ) * z = 1 := by
          have : ((2 * z : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      · change (¬∃ z : ℤ, (0 : ℝ) = (z : ℝ)) ↔ (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))
        have hnot : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
        simp only [hnot, iff_false, not_not]
        exact ⟨0, by norm_num⟩
    rw [hset]
    decide
  have hcov : (CoveringIP A b d).Nonempty := by
    refine ⟨fun _ ↦ 1, mem_coveringIP_iff.2 ⟨isIntegralVec_iff.2 fun _ ↦ ⟨1, by simp⟩,
      mem_coveringLP_iff.2 ⟨fun _ ↦ zero_le_one, withinUpperBound_iff.2 fun i m hm ↦ ?_,
        fun r ↦ ?_⟩⟩⟩
    · have hm1 : 1 = m := WithTop.coe_injective (by simpa [d, zeroOneBound_apply] using hm)
      simp [← hm1]
    · fin_cases r <;> norm_num [A, b, mulVec, dotProduct, Fin.sum_univ_three]
  exact ⟨hA, hb, hc, hd, ⟨by norm_num, by norm_num⟩, hxExt, hfrac, hcov⟩

end NonDegenerateWitnesses

end Papers.arxiv_1005_3324
