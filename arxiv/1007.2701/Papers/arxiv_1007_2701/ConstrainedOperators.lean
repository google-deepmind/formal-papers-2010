module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelei Tian, Jingsong He, Jipeng Cheng, Yi
   Cheng, "Additional symmetries of constrained CKP and BKP hierarchies", arXiv:1007.2701 (v1),
   https://arxiv.org/abs/1007.2701, DOI: https://doi.org/10.1007/s11425-010-4076-6. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1007_2701.KPHierarchy

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Shared Rank-One Constrained Lax Operator Calculus

This module establishes the shared pseudo-differential operator calculus for finite rank-one
constrained Lax operators
$$L = \partial + \sum_{\alpha \in \iota} f_\alpha \partial^{-1} g_\alpha$$
used uniformly across the constrained CKP and BKP hierarchies.

## Main declarations

- `rankOneOp_formalAdjoint`, `rankOneOp_posPart`, `del_mul_rankOneOp`, `rankOneOp_mul_del`.
- `comm_rankOneSum_rankOneLax_negPart`: general commutator `[X, L]_-` for `X = ∑ k, M_k ∂⁻¹ N_k`.
- `addSymm_comm_lax_flows`: unified flow commutativity `[∂^*_k, ∂_{t_{2n+1}}] S = 0`.
- `addSymm_wave_bracket_of_generator_curv`: unified centerless `W_{1+∞}` wave-operator bracket
  `[∂^*_k, ∂^*_l] S = -2(k - l) ∂^*_{k+l-1} S` for revised flows `∂^*_k S = (-(A_{1,k})_- + Y_k) S`.

## Source correspondence

- `main.tex` (`arXiv:1007.2701v1`): Sections 3 and 4
  (eq. (3.1) through Theorem 4.3, unifying Lemmas 3.4/4.4 and Theorems
  3.2/3.3/4.2/4.3).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_1007_2701

open Derivation.PseudoDiffOperator

private lemma bimod_leibniz_op {R : Type*} [Ring R] [Algebra ℚ R]
    (δ : TauCeti.BimoduleDerivation ℚ R R) (a b : R) :
    δ (a * b) = δ a * b + a * δ b := by
  rw [δ.leibniz]
  simp [smul_eq_mul, add_comm]

section RankOneCalculus

variable {A : Type u} [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A)

/-- Formal adjoint `(f ∂⁻¹ g)^* = -g ∂⁻¹ f`. -/
theorem rankOneOp_formalAdjoint (f g : A) :
    formalAdjoint (rankOneOp D f g) = -rankOneOp D g f := by
  rw [rankOneOp_def, rankOneOp_def, formalAdjoint_mul, formalAdjoint_mul, formalAdjoint_ofCoeff,
    formalAdjoint_ofCoeff, formalAdjoint_delInv]
  simp only [mul_neg, neg_mul, mul_assoc]

/-- The positive part `(f ∂⁻¹ g)_+` vanishes. -/
theorem rankOneOp_posPart (f g : A) : posPart (rankOneOp D f g) = 0 := by
  have hof : ∀ a : A, ∀ r : ℤ, (0 : ℤ) < r → (ofCoeff D a).coeff r = 0 := by
    intro a r hr
    rw [coeff_ofCoeff, ite_eq_right_iff.mpr (fun h => by omega)]
  have hdelInv : ∀ r : ℤ, (-1 : ℤ) < r → (delInv D).coeff r = 0 := by
    intro r hr
    rw [coeff_delInv, ite_eq_right_iff.mpr (fun h => by omega)]
  have h1 : ∀ r : ℤ, (-1 : ℤ) < r → (ofCoeff D f * delInv D).coeff r = 0 := fun r hr =>
    coeff_mul_eq_zero_of_gt (hof f) hdelInv (by omega)
  ext (i : ℤ)
  by_cases hi : 0 ≤ i
  · rw [coeff_posPart, ite_eq_left_iff.mpr (fun h => absurd hi h), coeff_zero, rankOneOp_def]
    exact coeff_mul_eq_zero_of_gt h1 (hof g) (by omega)
  · simp [coeff_posPart, hi]

/-- Every rank-one operator `f ∂⁻¹ g` is purely negative: `(f ∂⁻¹ g)_- = f ∂⁻¹ g`. -/
theorem rankOneOp_negPart (f g : A) : negPart (rankOneOp D f g) = rankOneOp D f g := by
  have h := Derivation.PseudoDiffOperator.posPart_add_negPart (rankOneOp D f g)
  rw [rankOneOp_posPart D f g, zero_add] at h
  exact h

/-- Left multiplication by `∂`: `(∂ (f ∂⁻¹ g))_- = (D f) ∂⁻¹ g`. -/
theorem del_mul_rankOneOp_negPart (f g : A) :
    negPart (del D * rankOneOp D f g) = rankOneOp D (D f) g := by
  have hprod : del D * rankOneOp D f g = ofCoeff D (f * g) + rankOneOp D (D f) g := by
    rw [rankOneOp_def, rankOneOp_def]
    calc
      del D * (ofCoeff D f * delInv D * ofCoeff D g)
        = (del D * ofCoeff D f) * delInv D * ofCoeff D g := by simp only [mul_assoc]
      _ = (ofCoeff D f * del D + ofCoeff D (D f)) * delInv D * ofCoeff D g := by
          rw [del_mul_ofCoeff]
      _ = ofCoeff D f * (del D * delInv D) * ofCoeff D g +
            ofCoeff D (D f) * delInv D * ofCoeff D g := by
          simp only [add_mul, mul_assoc]
      _ = ofCoeff D (f * g) + ofCoeff D (D f) * delInv D * ofCoeff D g := by
          rw [del_mul_delInv, mul_one, ← ofCoeff_mul]
  have hof_neg : negPart (ofCoeff D (f * g)) = 0 := by
    ext (i : ℤ)
    by_cases hi : i < 0
    · rw [coeff_negPart, ite_eq_left_iff.mpr (fun h => absurd hi h), coeff_zero,
        coeff_ofCoeff, ite_eq_right_iff.mpr (fun h => by omega)]
    · simp [coeff_negPart, hi]
  rw [hprod, negPart_add, hof_neg, zero_add, rankOneOp_negPart]

/-- Right multiplication by `∂`: `((f ∂⁻¹ g) ∂)_- = -f ∂⁻¹ (D g)`. -/
theorem rankOneOp_mul_del_negPart (f g : A) :
    negPart (rankOneOp D f g * del D) = -rankOneOp D f (D g) := by
  have hcomm : ofCoeff D g * del D = del D * ofCoeff D g - ofCoeff D (D g) := by
    have h := del_mul_ofCoeff (D := D) g
    calc
      ofCoeff D g * del D = (ofCoeff D g * del D + ofCoeff D (D g)) - ofCoeff D (D g) := by abel
      _ = del D * ofCoeff D g - ofCoeff D (D g) := by rw [← h]
  have hprod : rankOneOp D f g * del D = ofCoeff D (f * g) - rankOneOp D f (D g) := by
    rw [rankOneOp_def, rankOneOp_def]
    calc
      (ofCoeff D f * delInv D * ofCoeff D g) * del D
        = ofCoeff D f * delInv D * (ofCoeff D g * del D) := by simp only [mul_assoc]
      _ = ofCoeff D f * delInv D * (del D * ofCoeff D g - ofCoeff D (D g)) := by rw [hcomm]
      _ = ofCoeff D f * (delInv D * del D) * ofCoeff D g -
            ofCoeff D f * delInv D * ofCoeff D (D g) := by
          simp only [mul_sub, mul_assoc]
      _ = ofCoeff D (f * g) - ofCoeff D f * delInv D * ofCoeff D (D g) := by
          rw [delInv_mul_del, mul_one, ← ofCoeff_mul]
  have hof_neg : negPart (ofCoeff D (f * g)) = 0 := by
    ext (i : ℤ)
    by_cases hi : i < 0
    · rw [coeff_negPart, ite_eq_left_iff.mpr (fun h => absurd hi h), coeff_zero,
        coeff_ofCoeff, ite_eq_right_iff.mpr (fun h => by omega)]
    · simp [coeff_negPart, hi]
  rw [hprod, negPart_sub, hof_neg, zero_sub, rankOneOp_negPart]

/-- Rank-one constrained Lax operator `L = ∂ + ∑_{α ∈ ι} f_α ∂⁻¹ g_α`. -/
noncomputable def rankOneLax {ι : Type*} [Fintype ι] (f g : ι → A) : D.PseudoDiffOperator :=
  del D + ∑ α : ι, rankOneOp D (f α) (g α)

/-- Unfolding lemma for `rankOneLax`. -/
theorem rankOneLax_def {ι : Type*} [Fintype ι] (f g : ι → A) :
    rankOneLax D f g = del D + ∑ α : ι, rankOneOp D (f α) (g α) := by
  unfold rankOneLax; rfl

/-- Positive part `(rankOneLax D f g)_+ = ∂`. -/
theorem rankOneLax_posPart {ι : Type*} [Fintype ι] (f g : ι → A) :
    posPart (rankOneLax D f g) = del D := by
  have hsum_pos : posPart (∑ α : ι, rankOneOp D (f α) (g α)) = 0 := by
    ext (i : ℤ)
    by_cases hi : 0 ≤ i
    · rw [coeff_posPart, ite_eq_left_iff.mpr (fun h => absurd hi h), coeff_finset_sum, coeff_zero]
      refine Finset.sum_eq_zero fun α _ => ?_
      have hp := congrArg (fun X => X.coeff i) (rankOneOp_posPart D (f α) (g α))
      simpa [coeff_posPart, hi] using hp
    · simp [coeff_posPart, hi]
  unfold rankOneLax
  rw [posPart_add, posPart_del, hsum_pos, add_zero]

/-- Negative part `(rankOneLax D f g)_- = ∑_{α ∈ ι} f_α ∂⁻¹ g_α`. -/
theorem rankOneLax_negPart {ι : Type*} [Fintype ι] (f g : ι → A) :
    negPart (rankOneLax D f g) = ∑ α : ι, rankOneOp D (f α) (g α) := by
  have h := Derivation.PseudoDiffOperator.posPart_add_negPart (rankOneLax D f g)
  rw [rankOneLax_posPart D f g] at h
  unfold rankOneLax at h
  exact add_left_cancel h

/-- Helper: `negPart` distributes over finite sums. -/
theorem negPart_finset_sum {ι : Type*} (s : Finset ι) (F : ι → D.PseudoDiffOperator) :
    negPart (∑ α ∈ s, F α) = ∑ α ∈ s, negPart (F α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Derivation.PseudoDiffOperator.negPart_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, negPart_add, ih]

private lemma ofCoeff_finset_sum {γ : Type*} (s : Finset γ) (c : γ → A) :
    ofCoeff D (∑ x ∈ s, c x) = ∑ x ∈ s, ofCoeff D (c x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ofCoeff_zero]
  | @insert a s ha ih => simp [Finset.sum_insert ha, ofCoeff_add, ih]

private lemma rankOneOp_mul_rankOneOp {f g a b u : A} (hu : D u = g * a) :
    rankOneOp D f g * rankOneOp D a b =
      rankOneOp D (f * u) b - rankOneOp D f (u * b) := by
  simp only [rankOneOp_def]
  exact rankOne_mul_rankOne hu

/-- Left multiplication of `a ∂⁻¹ b` by `L = ∂ + ∑_α f_α ∂⁻¹ g_α` using antiderivatives
`D (U α) = g_α * a`. -/
theorem negPart_rankOneLax_mul_rankOneOp {ι : Type*} [Fintype ι] (f g : ι → A)
    (a b : A) (U : ι → A) (hU : ∀ α : ι, D (U α) = g α * a) :
    negPart (rankOneLax D f g * rankOneOp D a b) =
      rankOneOp D (D a + ∑ α : ι, f α * U α) b -
        ∑ α : ι, rankOneOp D (f α) (U α * b) := by
  unfold rankOneLax
  rw [add_mul, Finset.sum_mul, negPart_add, del_mul_rankOneOp_negPart, negPart_finset_sum]
  have hterm : ∀ α : ι,
      negPart (rankOneOp D (f α) (g α) * rankOneOp D a b) =
        rankOneOp D (f α * U α) b - rankOneOp D (f α) (U α * b) := by
    intro α
    rw [rankOneOp_mul_rankOneOp D (hU α), negPart_sub, rankOneOp_negPart, rankOneOp_negPart]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsum_left :
      rankOneOp D (D a) b + ∑ α : ι, rankOneOp D (f α * U α) b =
        rankOneOp D (D a + ∑ α : ι, f α * U α) b := by
    ext (i : ℤ)
    simp only [rankOneOp_def]
    rw [ofCoeff_add, ofCoeff_finset_sum, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
  rw [← add_sub_assoc, hsum_left]

/-- Right multiplication of `a ∂⁻¹ b` by `L = ∂ + ∑_α f_α ∂⁻¹ g_α` using antiderivatives
`D (V α) = f_α * b`. -/
theorem negPart_rankOneOp_mul_rankOneLax {ι : Type*} [Fintype ι] (f g : ι → A)
    (a b : A) (V : ι → A) (hV : ∀ α : ι, D (V α) = f α * b) :
    negPart (rankOneOp D a b * rankOneLax D f g) =
      rankOneOp D a (-D b - ∑ α : ι, g α * V α) +
        ∑ α : ι, rankOneOp D (a * V α) (g α) := by
  unfold rankOneLax
  rw [mul_add, Finset.mul_sum, negPart_add, rankOneOp_mul_del_negPart, negPart_finset_sum]
  have hterm : ∀ α : ι,
      negPart (rankOneOp D a b * rankOneOp D (f α) (g α)) =
        rankOneOp D (a * V α) (g α) - rankOneOp D a (V α * g α) := by
    intro α
    have hV' : D (V α) = b * f α := by rw [hV α, mul_comm]
    rw [rankOneOp_mul_rankOneOp D hV', negPart_sub, rankOneOp_negPart, rankOneOp_negPart]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsum_right :
      -rankOneOp D a (D b) - ∑ α : ι, rankOneOp D a (V α * g α) =
        rankOneOp D a (-D b - ∑ α : ι, g α * V α) := by
    simp only [rankOneOp_def]
    have hsum_coeff : ∑ α : ι, ofCoeff D a * delInv D * ofCoeff D (V α * g α) =
        ofCoeff D a * delInv D * ofCoeff D (∑ α : ι, g α * V α) := by
      rw [ofCoeff_finset_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [mul_comm (V α) (g α)]
    rw [hsum_coeff, sub_eq_add_neg, ofCoeff_sub, ofCoeff_neg, mul_sub, mul_neg, sub_eq_add_neg]
  calc
    -rankOneOp D a (D b) + ((∑ α : ι, rankOneOp D (a * V α) (g α)) -
        ∑ α : ι, rankOneOp D a (V α * g α))
      = (-rankOneOp D a (D b) - ∑ α : ι, rankOneOp D a (V α * g α)) +
          ∑ α : ι, rankOneOp D (a * V α) (g α) := by abel
    _ = rankOneOp D a (-D b - ∑ α : ι, g α * V α) +
          ∑ α : ι, rankOneOp D (a * V α) (g α) := by rw [hsum_right]

/-- Master commutator formula `[X, L]_-` for `X = ∑_{k ∈ κ} M_k ∂⁻¹ N_k` and
`L = ∂ + ∑_{α ∈ ι} f_α ∂⁻¹ g_α`, where `Uf k α` is an antiderivative of `N_k * f_α` and `Vg k α`
is an antiderivative of `M_k * g_α`. -/
theorem comm_rankOneSum_rankOneLax_negPart
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f g : ι → A) (M N : κ → A)
    (Uf : κ → ι → A) (hUf : ∀ k α, D (Uf k α) = N k * f α)
    (Vg : κ → ι → A) (hVg : ∀ k α, D (Vg k α) = M k * g α) :
    let L := rankOneLax D f g
    let X := ∑ k : κ, rankOneOp D (M k) (N k)
    let LM : κ → A := fun k => D (M k) + ∑ α : ι, f α * Vg k α
    let LadjN : κ → A := fun k => -D (N k) - ∑ α : ι, g α * Uf k α
    let Xf : ι → A := fun α => ∑ k : κ, M k * Uf k α
    let Xadjg : ι → A := fun α => -∑ k : κ, N k * Vg k α
    negPart (X * L - L * X) =
      ∑ k : κ, (-rankOneOp D (LM k) (N k) + rankOneOp D (M k) (LadjN k)) +
        ∑ α : ι, (rankOneOp D (Xf α) (g α) - rankOneOp D (f α) (Xadjg α)) := by
  intro L X LM LadjN Xf Xadjg
  have hXL : negPart (X * L) =
      ∑ k : κ, (rankOneOp D (M k) (LadjN k) + ∑ α : ι, rankOneOp D (M k * Uf k α) (g α)) := by
    dsimp only [X]
    rw [Finset.sum_mul, negPart_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact negPart_rankOneOp_mul_rankOneLax D f g (M k) (N k) (fun α => Uf k α)
      (fun α => by rw [hUf k α, mul_comm])
  have hLX : negPart (L * X) =
      ∑ k : κ, (rankOneOp D (LM k) (N k) - ∑ α : ι, rankOneOp D (f α) (Vg k α * N k)) := by
    dsimp only [X]
    rw [Finset.mul_sum, negPart_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact negPart_rankOneLax_mul_rankOneOp D f g (M k) (N k) (fun α => Vg k α)
      (fun α => by rw [hVg k α, mul_comm])
  have hsum_Xf : ∑ k : κ, ∑ α : ι, rankOneOp D (M k * Uf k α) (g α) =
      ∑ α : ι, rankOneOp D (Xf α) (g α) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    ext (i : ℤ)
    dsimp only [Xf]
    simp only [rankOneOp_def]
    rw [ofCoeff_finset_sum, Finset.sum_mul, Finset.sum_mul]
  have hsum_Xadjg : ∑ k : κ, ∑ α : ι, rankOneOp D (f α) (Vg k α * N k) =
      -∑ α : ι, rankOneOp D (f α) (Xadjg α) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    ext (i : ℤ)
    dsimp only [Xadjg]
    simp only [rankOneOp_def]
    rw [ofCoeff_neg, ofCoeff_finset_sum, mul_neg, Finset.mul_sum]
    simp only [coeff_finset_sum, neg_neg, mul_comm _ (N _)]
  rw [negPart_sub, hXL, hLX]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hsum_Xf, hsum_Xadjg]
  abel

/-- `formalAdjoint` distributes over finite sums. -/
theorem formalAdjoint_finset_sum {ι : Type*} (s : Finset ι) (F : ι → D.PseudoDiffOperator) :
    formalAdjoint (∑ i ∈ s, F i) = ∑ i ∈ s, formalAdjoint (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [formalAdjoint_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, formalAdjoint_add, ih]

/-- `posPart` distributes over finite sums. -/
theorem posPart_finset_sum {ι : Type*} (s : Finset ι) (F : ι → D.PseudoDiffOperator) :
    posPart (∑ i ∈ s, F i) = ∑ i ∈ s, posPart (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Derivation.PseudoDiffOperator.posPart_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, posPart_add, ih]

/-- `evalDiff` distributes over finite sums in the operator argument. -/
theorem evalDiff_finset_sum {ι : Type*} (s : Finset ι) (F : ι → D.PseudoDiffOperator) (f : A) :
    evalDiff (∑ i ∈ s, F i) f = ∑ i ∈ s, evalDiff (F i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalDiff_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalDiff_add, ih]

/-- `evalDiff P` is additive in its ring argument. -/
theorem evalDiff_map_add (P : D.PseudoDiffOperator) (f g : A) :
    evalDiff P (f + g) = evalDiff P f + evalDiff P g := by
  rw [evalDiff_eq_of_bound P.bddAbove.choose_spec (f + g),
    evalDiff_eq_of_bound P.bddAbove.choose_spec f,
    evalDiff_eq_of_bound P.bddAbove.choose_spec g]
  simp only [iterDeriv_map_add, mul_add, Finset.sum_add_distrib]

/-- `evalDiff P` commutes with negation in its ring argument. -/
theorem evalDiff_map_neg (P : D.PseudoDiffOperator) (f : A) :
    evalDiff P (-f) = -evalDiff P f := by
  have h := evalDiff_map_add D P f (-f)
  rw [add_neg_cancel, show evalDiff P 0 = 0 by
    rw [evalDiff_eq_of_bound P.bddAbove.choose_spec 0]; simp] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- A multiplication operator `ofCoeff D a` has zero negative part. -/
theorem negPart_ofCoeff_eq_zero (a : A) : negPart (ofCoeff D a) = 0 := by
  ext (i : ℤ)
  by_cases hi : i < 0
  · rw [coeff_negPart, ite_eq_left_iff.mpr (fun h => absurd hi h), coeff_zero,
      coeff_ofCoeff, ite_eq_right_iff.mpr (fun h => by omega)]
  · simp [coeff_negPart, hi]

theorem rankOneOp_zero_left (g : A) : rankOneOp D 0 g = 0 := by
  simp [rankOneOp_def, ofCoeff_zero]

theorem rankOneOp_zero_right (f : A) : rankOneOp D f 0 = 0 := by
  simp [rankOneOp_def, ofCoeff_zero]

theorem rankOneOp_neg_left (f g : A) : rankOneOp D (-f) g = -rankOneOp D f g := by
  simp only [rankOneOp_def, ofCoeff_neg, neg_mul]

theorem rankOneOp_neg_right (f g : A) : rankOneOp D f (-g) = -rankOneOp D f g := by
  simp only [rankOneOp_def, ofCoeff_neg, mul_neg]

theorem rankOneOp_smul_left (c : ℚ) (f g : A) :
    rankOneOp D (c • f) g = c • rankOneOp D f g := by
  simp only [rankOneOp_def, ofCoeff_smul, Algebra.smul_mul_assoc]

theorem rankOneOp_smul_right (c : ℚ) (f g : A) :
    rankOneOp D f (c • g) = c • rankOneOp D f g := by
  simp only [rankOneOp_def, ofCoeff_smul, Algebra.mul_smul_comm]

theorem rankOneOp_add_left (f₁ f₂ g : A) :
    rankOneOp D (f₁ + f₂) g = rankOneOp D f₁ g + rankOneOp D f₂ g := by
  simp only [rankOneOp_def, ofCoeff_add, add_mul]

theorem rankOneOp_add_right (f g₁ g₂ : A) :
    rankOneOp D f (g₁ + g₂) = rankOneOp D f g₁ + rankOneOp D f g₂ := by
  simp only [rankOneOp_def, ofCoeff_add, mul_add]

theorem rankOneOp_sub_left (f₁ f₂ g : A) :
    rankOneOp D (f₁ - f₂) g = rankOneOp D f₁ g - rankOneOp D f₂ g := by
  simp only [rankOneOp_def, ofCoeff_sub, sub_mul]

theorem rankOneOp_sub_right (f g₁ g₂ : A) :
    rankOneOp D f (g₁ - g₂) = rankOneOp D f g₁ - rankOneOp D f g₂ := by
  simp only [rankOneOp_def, ofCoeff_sub, mul_sub]

theorem rankOneOp_finset_sum_right {ι : Type*} (s : Finset ι) (f : A) (g : ι → A) :
    (∑ i ∈ s, rankOneOp D f (g i)) = rankOneOp D f (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rankOneOp_zero_right]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, rankOneOp_add_right]

/-- Full product `∂ * (f ∂⁻¹ g) = f g + (D f) ∂⁻¹ g`. -/
theorem del_mul_rankOneOp (f g : A) :
    del D * rankOneOp D f g = ofCoeff D (f * g) + rankOneOp D (D f) g := by
  rw [rankOneOp_def, rankOneOp_def]
  calc
    del D * (ofCoeff D f * delInv D * ofCoeff D g)
      = (del D * ofCoeff D f) * delInv D * ofCoeff D g := by simp only [mul_assoc]
    _ = (ofCoeff D f * del D + ofCoeff D (D f)) * delInv D * ofCoeff D g := by
        rw [del_mul_ofCoeff]
    _ = ofCoeff D f * (del D * delInv D) * ofCoeff D g +
          ofCoeff D (D f) * delInv D * ofCoeff D g := by
        simp only [add_mul, mul_assoc]
    _ = ofCoeff D (f * g) + ofCoeff D (D f) * delInv D * ofCoeff D g := by
        rw [del_mul_delInv, mul_one, ← ofCoeff_mul]

/-- Full product `(f ∂⁻¹ g) * ∂ = f g - f ∂⁻¹ (D g)`. -/
theorem rankOneOp_mul_del (f g : A) :
    rankOneOp D f g * del D = ofCoeff D (f * g) - rankOneOp D f (D g) := by
  have hcomm : ofCoeff D g * del D = del D * ofCoeff D g - ofCoeff D (D g) :=
    eq_sub_of_add_eq (del_mul_ofCoeff g).symm
  rw [rankOneOp_def, rankOneOp_def]
  calc
    (ofCoeff D f * delInv D * ofCoeff D g) * del D
      = ofCoeff D f * delInv D * (ofCoeff D g * del D) := by simp only [mul_assoc]
    _ = ofCoeff D f * delInv D * (del D * ofCoeff D g - ofCoeff D (D g)) := by rw [hcomm]
    _ = ofCoeff D f * (delInv D * del D) * ofCoeff D g -
          ofCoeff D f * delInv D * ofCoeff D (D g) := by
        simp only [mul_sub, mul_assoc]
    _ = ofCoeff D (f * g) - ofCoeff D f * delInv D * ofCoeff D (D g) := by
        rw [delInv_mul_del, mul_one, ← ofCoeff_mul]

/-- Residue coefficient `(f ∂⁻¹ g).coeff (-1) = f * g`. -/
theorem coeff_rankOneOp_neg_one (f g : A) :
    (rankOneOp D f g).coeff (-1) = f * g := by
  have hof : ∀ a : A, ofCoeff D a = single D a 0 := fun a => by
    ext (i : ℤ); simp [coeff_ofCoeff, coeff_single]
  have hdelInv : delInv D = single D 1 (-1) := by
    ext (i : ℤ); simp [coeff_delInv, coeff_single]
  have h1 : (single D 1 (-1) * single D g 0).coeff (-1) = g := by
    rw [coeff_single_mul_single]
    split_ifs with h
    · have h0 : (-1 + 0 - (-1) : ℤ).toNat = 0 := by decide
      rw [h0, genBinom_zero, iterDeriv_zero, one_smul, one_mul]
    · omega
  have h1_bdd : ∀ l : ℤ, (-1 : ℤ) < l → (single D 1 (-1) * single D g 0).coeff l = 0 := by
    intro l hl
    rw [coeff_single_mul_single, ite_eq_right (by omega)]
  have hof_bdd : ∀ i : ℤ, (0 : ℤ) < i → (single D f 0).coeff i = 0 := by
    intro i hi
    rw [coeff_single, ite_eq_right (by omega)]
  rw [rankOneOp_def, mul_assoc, hof f, hof g, hdelInv, coeff_mul_eq hof_bdd h1_bdd (-1)]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp [h1]
    · intro i _ hi0; simp [hi0]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
  · intro j _ hj0
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi0 : i = 0
    · subst hi0
      have hl : (-1 : ℤ) < -1 + (j : ℤ) - 0 := by omega
      rw [h1_bdd _ hl, iterDeriv_map_zero, mul_zero, smul_zero]
    · simp [hi0]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Positive part of `∂ * P_-` is multiplication by the residue `P_-.coeff (-1)`. -/
theorem posPart_del_mul_negPart (P : D.PseudoDiffOperator) :
    posPart (del D * negPart P) = ofCoeff D ((negPart P).coeff (-1)) := by
  ext (n : ℤ)
  have hneg_bdd : ∀ i : ℤ, (-1 : ℤ) < i → (negPart P).coeff i = 0 := fun i hi => by
    rw [coeff_negPart, ite_eq_right_iff.mpr (fun hc => by omega)]
  have hdel : del D = single D 1 1 := by ext i; simp [coeff_del, coeff_single]
  rw [coeff_posPart, coeff_ofCoeff]
  by_cases hn : 0 ≤ n
  · simp only [hn, ↓reduceIte]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [↓reduceIte]
      rw [hdel, coeff_mul_eq (N₁ := 1) (N₂ := -1)
        (fun i hi => by simp [ne_of_gt hi]) hneg_bdd]
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 1]
        · simp
        · intro i _ hi1; simp [hi1]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
      · intro j hj hj0
        have hj_lt := Finset.mem_range.mp hj
        omega
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hn0, ↓reduceIte]
      rw [hdel]
      exact coeff_mul_eq_zero_of_gt (N₁ := 1) (N₂ := -1)
        (fun i hi => by simp [ne_of_gt hi]) hneg_bdd (by omega)
  · simp only [hn, ↓reduceIte]; rw [ite_eq_right (by omega)]

private lemma coeff_mul_del_of_coeff_zero (R : D.PseudoDiffOperator) (k : ℤ) :
    (R * del D).coeff k = R.coeff (k - 1) := by
  have hdel : del D = single D 1 1 := by ext i; simp [coeff_del, coeff_single]
  obtain ⟨NR, hNR⟩ := R.bddAbove
  have hNR' : ∀ i : ℤ, max NR (k - 1) < i → R.coeff i = 0 :=
    fun i hi => hNR i (lt_of_le_of_lt (le_max_left _ _) hi)
  rw [hdel, coeff_mul_eq (N₁ := max NR (k - 1)) (N₂ := 1) hNR'
    (fun l hl => by simp [ne_of_gt hl])]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single (k - 1)]
    · simp
    · intro i _ hne; rw [coeff_single]; split_ifs with h <;> [omega; simp]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩) hnot
  · intro j _ hj0
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : k + (j : ℤ) - i = 1
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hiter : iterDeriv D j (1 : A) = 0 := by
        rw [hm, iterDeriv_succ]; clear hm hj0
        induction m with
        | zero => simp
        | succ m ihm => rw [iterDeriv_succ, ihm, map_zero]
      simp [h1, hiter]
    · simp [h1]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma diff_decomp_del_of_bound {K : D.PseudoDiffOperator}
    (hK : negPart K = 0) {d : ℕ} (hd : ∀ i : ℤ, ((d + 1 : ℕ) : ℤ) < i → K.coeff i = 0) :
    ∃ R : D.PseudoDiffOperator, negPart R = 0 ∧ (∀ i : ℤ, (d : ℤ) < i → R.coeff i = 0) ∧
      K = ofCoeff D (K.coeff 0) + R * del D := by
  let R : D.PseudoDiffOperator := {
    coeff := fun i => if 0 ≤ i then K.coeff (i + 1) else 0
    bddAbove := ⟨d, fun i hi => by
      split_ifs with h0
      · exact hd (i + 1) (by push_cast; omega)
      · rfl⟩
  }
  refine ⟨R, (negPart_eq_zero_iff R).mpr fun i hi => by simp [R, show ¬0 ≤ i by omega], ?_, ?_⟩
  · intro i hi; simp [R, show 0 ≤ i by omega, hd (i + 1) (by push_cast; omega)]
  · ext (k : ℤ)
    rw [coeff_add, coeff_ofCoeff, coeff_mul_del_of_coeff_zero]
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte, zero_sub, R]; rw [ite_eq_right (by omega), add_zero]
    · by_cases hk_pos : 0 < k
      · simp only [hk0, ↓reduceIte, zero_add, R]; rw [ite_eq_left (by omega), sub_add_cancel]
      · have hK0 : K.coeff k = 0 := (negPart_eq_zero_iff K).mp hK k (by omega)
        simp only [hk0, ↓reduceIte, zero_add, R]; rw [ite_eq_right (by omega), hK0]

private lemma negPart_diff_mul_rankOneOp_aux :
    ∀ (d : ℕ) (K : D.PseudoDiffOperator), negPart K = 0 →
      (∀ i : ℤ, (d : ℤ) < i → K.coeff i = 0) → ∀ (f h : A),
        negPart (K * rankOneOp D f h) = rankOneOp D (evalDiff K f) h := by
  have hof_rank : ∀ (c u v : A), negPart (ofCoeff D c * rankOneOp D u v) =
      rankOneOp D (c * u) v := fun c u v => by
    have heq : ofCoeff D c * rankOneOp D u v = rankOneOp D (c * u) v := by
      simp only [rankOneOp_def, ← mul_assoc, ← ofCoeff_mul]
    rw [heq, rankOneOp_negPart]
  intro d
  induction d with
  | zero =>
    intro K hK hd f h
    have hK0 : K = ofCoeff D (K.coeff 0) := by
      ext (k : ℤ); rw [coeff_ofCoeff]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hk_pos : 0 < k
        · simp [hk0, hd k (by push_cast; omega)]
        · simp [hk0, (negPart_eq_zero_iff K).mp hK k (by omega)]
    rw [hK0, hof_rank, evalDiff_ofCoeff]
  | succ d ih =>
    intro K hK hd f h
    obtain ⟨R, hR, hdR, hdecomp⟩ := diff_decomp_del_of_bound (D := D) hK hd
    rw [hdecomp, add_mul, negPart_add, hof_rank, evalDiff_add, evalDiff_ofCoeff, rankOneOp_add_left,
      mul_assoc R, del_mul_rankOneOp, mul_add, negPart_add,
      negPart_mul_of_negPart_eq_zero hR (negPart_ofCoeff_eq_zero D _), zero_add,
      ih R hR hdR (D f) h, evalDiff_mul hR negPart_del, evalDiff_del]

/-- Left multiplication of `f ∂⁻¹ h` by a purely differential operator `K` (`negPart K = 0`):
`(K * (f ∂⁻¹ h))_- = K_+(f) ∂⁻¹ h`. -/
theorem negPart_diff_mul_rankOneOp {K : D.PseudoDiffOperator}
    (hK : negPart K = 0) (f h : A) :
    negPart (K * rankOneOp D f h) = rankOneOp D (evalDiff K f) h := by
  obtain ⟨N, hN⟩ := K.bddAbove
  refine negPart_diff_mul_rankOneOp_aux D (max N 0).toNat K hK (fun i hi => hN i ?_) f h
  have hmax : ((max N 0).toNat : ℤ) = max N 0 := Int.toNat_of_nonneg (le_max_right _ _)
  have hNle : N ≤ max N 0 := le_max_left _ _
  omega

/-- Right multiplication of `u ∂⁻¹ v` by a purely differential operator `K` (`negPart K = 0`):
`((u ∂⁻¹ v) * K)_- = u ∂⁻¹ K^*(v)`. -/
theorem negPart_rankOneOp_mul_diff {K : D.PseudoDiffOperator}
    (hK : negPart K = 0) (u v : A) :
    negPart (rankOneOp D u v * K) = rankOneOp D u (evalDiff (formalAdjoint K) v) := by
  have hcomm := comm_diff_rankOne_negPart hK u v
  rw [negPart_sub, ← rankOneOp_def, ← rankOneOp_def, ← rankOneOp_def,
    negPart_diff_mul_rankOneOp D hK u v] at hcomm
  exact sub_right_inj.mp hcomm

private lemma evalDiff_posPart_mul_rankOneOp_aux (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a) :
    ∀ (d : ℕ) (K : D.PseudoDiffOperator), negPart K = 0 →
      (∀ i : ℤ, (d : ℤ) < i → K.coeff i = 0) → ∀ (f h g : A),
        evalDiff (posPart (K * rankOneOp D f h)) g + evalDiff K f * intOp (h * g) =
          evalDiff K (f * intOp (h * g)) := by
  have hof_rank : ∀ (c u v : A), posPart (ofCoeff D c * rankOneOp D u v) = 0 := fun c u v => by
    have heq : ofCoeff D c * rankOneOp D u v = rankOneOp D (c * u) v := by
      simp only [rankOneOp_def, ← mul_assoc, ← ofCoeff_mul]
    rw [heq, rankOneOp_posPart]
  intro d
  induction d with
  | zero =>
    intro K hK hd f h g
    have hK0 : K = ofCoeff D (K.coeff 0) := by
      ext (k : ℤ); rw [coeff_ofCoeff]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hk_pos : 0 < k
        · simp [hk0, hd k (by push_cast; omega)]
        · simp [hk0, (negPart_eq_zero_iff K).mp hK k (by omega)]
    rw [hK0, hof_rank, evalDiff_zero, zero_add, evalDiff_ofCoeff, evalDiff_ofCoeff, mul_assoc]
  | succ d ih =>
    intro K hK hd f h g
    obtain ⟨R, hR, hdR, hdecomp⟩ := diff_decomp_del_of_bound (D := D) hK hd
    rw [hdecomp, add_mul, posPart_add, evalDiff_add, evalDiff_add, evalDiff_add,
      hof_rank, evalDiff_zero, zero_add, evalDiff_ofCoeff, evalDiff_ofCoeff, mul_assoc]
    have hRof_pos : posPart (R * ofCoeff D (f * h)) = R * ofCoeff D (f * h) := by
      have h1 := Derivation.PseudoDiffOperator.posPart_add_negPart (R * ofCoeff D (f * h))
      rwa [negPart_mul_of_negPart_eq_zero hR (negPart_ofCoeff_eq_zero D _), add_zero] at h1
    rw [del_mul_rankOneOp, mul_add, posPart_add, hRof_pos, evalDiff_add,
      evalDiff_mul hR (negPart_ofCoeff_eq_zero D _), evalDiff_ofCoeff,
      evalDiff_mul hR negPart_del, evalDiff_del,
      evalDiff_mul hR negPart_del, evalDiff_del]
    have hleib : D (f * intOp (h * g)) = f * h * g + D f * intOp (h * g) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hintR]; ring
    rw [hleib, evalDiff_map_add]
    have hih := ih R hR hdR (D f) h g
    calc
      evalDiff R (f * h * g) + evalDiff (posPart (R * rankOneOp D (D f) h)) g +
          (K.coeff 0 * f + evalDiff R (D f)) * intOp (h * g)
        = K.coeff 0 * (f * intOp (h * g)) + evalDiff R (f * h * g) +
            (evalDiff (posPart (R * rankOneOp D (D f) h)) g +
              evalDiff R (D f) * intOp (h * g)) := by ring
      _ = K.coeff 0 * (f * intOp (h * g)) +
            (evalDiff R (f * h * g) + evalDiff R (D f * intOp (h * g))) := by rw [hih]; ring

/-- Differential evaluation of `(K * (f ∂⁻¹ h))_+` on `g` for a purely differential operator `K`
(`negPart K = 0`) and `D (intOp a) = a`:
`(K * (f ∂⁻¹ h))_+(g) + K_+(f) * intOp (h * g) = K_+(f * intOp (h * g))`. -/
theorem evalDiff_posPart_mul_rankOneOp (intOp : A →ₗ[ℚ] A)
    (hintR : ∀ a : A, D (intOp a) = a)
    {K : D.PseudoDiffOperator} (hK : negPart K = 0) (f h g : A) :
    evalDiff (posPart (K * rankOneOp D f h)) g + evalDiff K f * intOp (h * g) =
      evalDiff K (f * intOp (h * g)) := by
  obtain ⟨N, hN⟩ := K.bddAbove
  refine evalDiff_posPart_mul_rankOneOp_aux D intOp hintR (max N 0).toNat K hK
    (fun i hi => hN i ?_) f h g
  have hmax : ((max N 0).toNat : ℤ) = max N 0 := Int.toNat_of_nonneg (le_max_right _ _)
  have hNle : N ≤ max N 0 := le_max_left _ _
  omega

end RankOneCalculus

section GeneralSymmetryFlows

variable {A : Type u} [CommRing A] [Algebra ℚ A] {D : Derivation ℚ A A}

/-- Unified commutativity `[δstar, δt] S = 0` for revised additional symmetry flows
`δstar S = (-(A_k)_- + Y_k) S` with `(Y_k)_+ = 0` and `δt Y_k = [(L^r)_+, Y_k]_-`. -/
theorem addSymm_comm_lax_flows
    {δstar δt : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator}
    (hneg_star : ∀ P, δstar (negPart P) = negPart (δstar P))
    (hneg_t : ∀ P, δt (negPart P) = negPart (δt P))
    {S L Ak Yk : D.PseudoDiffOperator}
    {r : ℕ}
    (hYk_pos : posPart Yk = 0)
    (hSt : δt S = -negPart (L ^ r) * S)
    (hSstar : δstar S = (-negPart Ak + Yk) * S)
    (hLstar : δstar L = (-negPart Ak + Yk) * L - L * (-negPart Ak + Yk))
    (hAkt : δt Ak = posPart (L ^ r) * Ak - Ak * posPart (L ^ r))
    (hYkt : δt Yk = negPart (posPart (L ^ r) * Yk - Yk * posPart (L ^ r))) :
    δstar (δt S) - δt (δstar S) = 0 := by
  let Gk := -negPart Ak + Yk
  let Br := posPart (L ^ r)
  let Nr := negPart (L ^ r)
  have hYk_neg : negPart Yk = Yk := by
    have h := Derivation.PseudoDiffOperator.posPart_add_negPart Yk
    rw [hYk_pos, zero_add] at h
    exact h
  have hLpow_star : ∀ n : ℕ, δstar (L ^ n) = Gk * L ^ n - L ^ n * Gk := by
    have hLstar' : δstar L = Gk * L - L * Gk := hLstar
    intro n
    induction n with
    | zero => simp [δstar.map_one_eq_zero]
    | succ n ih => rw [pow_succ, bimod_leibniz_op, ih, hLstar']; noncomm_ring
  have hLr_star : δstar (L ^ r) = Gk * L ^ r - L ^ r * Gk := hLpow_star r
  have hNr_star : δstar Nr = negPart (Gk * L ^ r - L ^ r * Gk) := by
    dsimp only [Nr]
    rw [hneg_star, hLr_star]
  have hGkt : δt Gk = negPart (Br * Gk - Gk * Br) := by
    dsimp only [Gk, Br]
    rw [map_add, map_neg, hneg_t, hAkt, hYkt,
      negPart_comm_posPart_left (negPart_posPart (L ^ r)) Ak]
    have hlin : -negPart (posPart (L ^ r) * negPart Ak - negPart Ak * posPart (L ^ r)) +
        negPart (posPart (L ^ r) * Yk - Yk * posPart (L ^ r)) =
        negPart (posPart (L ^ r) * (-negPart Ak + Yk) -
          (-negPart Ak + Yk) * posPart (L ^ r)) := by
      have halg : -(posPart (L ^ r) * negPart Ak - negPart Ak * posPart (L ^ r)) +
          (posPart (L ^ r) * Yk - Yk * posPart (L ^ r)) =
          posPart (L ^ r) * (-negPart Ak + Yk) - (-negPart Ak + Yk) * posPart (L ^ r) := by
        noncomm_ring
      rw [← halg, negPart_add, Derivation.PseudoDiffOperator.negPart_neg]
    exact hlin
  have hGk_neg : negPart Gk = Gk := by
    dsimp only [Gk]
    rw [negPart_add, Derivation.PseudoDiffOperator.negPart_neg, negPart_negPart, hYk_neg]
  have hcurv : -δstar Nr - δt Gk - (Nr * Gk - Gk * Nr) = 0 := by
    have hcomm_neg : negPart (Nr * Gk - Gk * Nr) = Nr * Gk - Gk * Nr := by
      rw [negPart_sub]
      have h1 : negPart (Nr * Gk) = Nr * Gk := by
        have h := Derivation.PseudoDiffOperator.posPart_add_negPart (Nr * Gk)
        rw [posPart_mul_of_posPart_eq_zero (posPart_negPart _)
          (by simp [Gk, Derivation.PseudoDiffOperator.posPart_neg, posPart_negPart, hYk_pos]),
          zero_add] at h
        exact h
      have h2 : negPart (Gk * Nr) = Gk * Nr := by
        have h := Derivation.PseudoDiffOperator.posPart_add_negPart (Gk * Nr)
        rw [posPart_mul_of_posPart_eq_zero
          (by simp [Gk, Derivation.PseudoDiffOperator.posPart_neg, posPart_negPart, hYk_pos])
          (posPart_negPart _), zero_add] at h
        exact h
      rw [h1, h2]
    have hLr_decomp : L ^ r = Br + Nr :=
      (Derivation.PseudoDiffOperator.posPart_add_negPart (L ^ r)).symm
    have halg : -(Gk * L ^ r - L ^ r * Gk) - (Br * Gk - Gk * Br) - (Nr * Gk - Gk * Nr) = 0 := by
      rw [hLr_decomp]
      noncomm_ring
    calc
      -δstar Nr - δt Gk - (Nr * Gk - Gk * Nr)
        = -negPart (Gk * L ^ r - L ^ r * Gk) - negPart (Br * Gk - Gk * Br) -
            negPart (Nr * Gk - Gk * Nr) := by
          rw [hNr_star, hGkt, hcomm_neg]
      _ = negPart (-(Gk * L ^ r - L ^ r * Gk) - (Br * Gk - Gk * Br) - (Nr * Gk - Gk * Nr)) := by
          simp only [negPart_sub, Derivation.PseudoDiffOperator.negPart_neg]
      _ = 0 := by rw [halg, Derivation.PseudoDiffOperator.negPart_zero]
  have hk_eval : δstar (δt S) = (-δstar Nr - Nr * Gk) * S := by
    rw [show δt S = -Nr * S from hSt, bimod_leibniz_op, map_neg, hSstar]
    dsimp only [Gk]
    noncomm_ring
  have ht_eval : δt (δstar S) = (δt Gk - Gk * Nr) * S := by
    rw [show δstar S = Gk * S from hSstar, bimod_leibniz_op, show δt S = -Nr * S from hSt]
    noncomm_ring
  rw [hk_eval, ht_eval, ← sub_mul, show (-δstar Nr - Nr * Gk) - (δt Gk - Gk * Nr) =
    -δstar Nr - δt Gk - (Nr * Gk - Gk * Nr) by noncomm_ring, hcurv, zero_mul]

/-- Unified centerless `W_{1+∞}` wave-operator bracket `[δ_k, δ_l] S = -2(k - l) δ_{k+l-1} S`
for revised flows `δ_r S = (-(A_r)_- + Y_r) S` given `[A_k, A_l] = 2(k - l) A_{k+l-1}` and the
reduced `Y`-curvature identity `(δ_k Y_l - [(A_k)_+, Y_l]_-) - (δ_l Y_k - [(A_l)_+, Y_k]_-) -
[Y_k, Y_l] = -2(k - l) Y_{k+l-1}`. -/
theorem addSymm_wave_bracket_of_generator_curv
    {δk δl : TauCeti.BimoduleDerivation ℚ D.PseudoDiffOperator D.PseudoDiffOperator}
    (hneg_k : ∀ P, δk (negPart P) = negPart (δk P))
    (hneg_l : ∀ P, δl (negPart P) = negPart (δl P))
    (Aop : ℕ → D.PseudoDiffOperator)
    {S Yk Yl Ykl : D.PseudoDiffOperator}
    {k l : ℕ}
    (hYk_pos : posPart Yk = 0) (hYl_pos : posPart Yl = 0)
    (hA_br : Aop k * Aop l - Aop l * Aop k = (2 * ((k : ℤ) - l) : ℚ) • Aop (k + l - 1))
    (hSk : δk S = (-negPart (Aop k) + Yk) * S)
    (hSl : δl S = (-negPart (Aop l) + Yl) * S)
    (hAk_Al : δk (Aop l) = (-negPart (Aop k) + Yk) * Aop l - Aop l * (-negPart (Aop k) + Yk))
    (hAl_Ak : δl (Aop k) = (-negPart (Aop l) + Yl) * Aop k - Aop k * (-negPart (Aop l) + Yl))
    (hYcurv :
      (δk Yl - negPart (posPart (Aop k) * Yl - Yl * posPart (Aop k))) -
        (δl Yk - negPart (posPart (Aop l) * Yk - Yk * posPart (Aop l))) -
        (Yk * Yl - Yl * Yk) =
      (-2 * ((k : ℤ) - l) : ℚ) • Ykl) :
    δk (δl S) - δl (δk S) =
      (-2 * ((k : ℤ) - l) : ℚ) • ((-negPart (Aop (k + l - 1)) + Ykl) * S) := by
  let Ak := Aop k
  let Al := Aop l
  let Nk := negPart Ak
  let Nl := negPart Al
  let Gk := -Nk + Yk
  let Gl := -Nl + Yl
  have hYk_neg : negPart Yk = Yk := by
    have h := Derivation.PseudoDiffOperator.posPart_add_negPart Yk
    rw [hYk_pos, zero_add] at h
    exact h
  have hYl_neg : negPart Yl = Yl := by
    have h := Derivation.PseudoDiffOperator.posPart_add_negPart Yl
    rw [hYl_pos, zero_add] at h
    exact h
  have hcomm_Y_A : ∀ (Y B : D.PseudoDiffOperator), posPart Y = 0 → negPart Y = Y →
      negPart (Y * B - B * Y) =
        negPart (Y * posPart B - posPart B * Y) + (Y * negPart B - negPart B * Y) := by
    intro Y B hYp hYn
    have hB : B = posPart B + negPart B :=
      (Derivation.PseudoDiffOperator.posPart_add_negPart B).symm
    have hneg_part : negPart (Y * negPart B - negPart B * Y) = Y * negPart B - negPart B * Y := by
      rw [negPart_sub]
      have h1 : negPart (Y * negPart B) = Y * negPart B := by
        have h := Derivation.PseudoDiffOperator.posPart_add_negPart (Y * negPart B)
        rw [posPart_mul_of_posPart_eq_zero hYp (posPart_negPart _), zero_add] at h
        exact h
      have h2 : negPart (negPart B * Y) = negPart B * Y := by
        have h := Derivation.PseudoDiffOperator.posPart_add_negPart (negPart B * Y)
        rw [posPart_mul_of_posPart_eq_zero (posPart_negPart _) hYp, zero_add] at h
        exact h
      rw [h1, h2]
    have halg : Y * B - B * Y =
        (Y * posPart B - posPart B * Y) + (Y * negPart B - negPart B * Y) := by
      conv_lhs => rw [hB]
      noncomm_ring
    rw [halg, negPart_add, hneg_part]
  have hNk_curv : -δk Nl + δl Nk - (Nk * Nl - Nl * Nk) =
      (-2 * ((k : ℤ) - l) : ℚ) • (-negPart (Aop (k + l - 1))) +
        (-negPart (posPart Ak * Yl - Yl * posPart Ak) +
          negPart (posPart Al * Yk - Yk * posPart Al) -
          (Nk * Yl - Yl * Nk) + (Nl * Yk - Yk * Nl)) := by
    have h1 : δk Nl = negPart (Gk * Al - Al * Gk) := by
      dsimp only [Nl]; rw [hneg_k, hAk_Al]
    have h2 : δl Nk = negPart (Gl * Ak - Ak * Gl) := by
      dsimp only [Nk]; rw [hneg_l, hAl_Ak]
    have hneg_br : negPart (Nk * Nl - Nl * Nk) = Nk * Nl - Nl * Nk := by
      rw [negPart_sub]
      have hmul1 : negPart (Nk * Nl) = Nk * Nl := by
        have h := Derivation.PseudoDiffOperator.posPart_add_negPart (Nk * Nl)
        rw [posPart_mul_of_posPart_eq_zero (posPart_negPart _) (posPart_negPart _), zero_add] at h
        exact h
      have hmul2 : negPart (Nl * Nk) = Nl * Nk := by
        have h := Derivation.PseudoDiffOperator.posPart_add_negPart (Nl * Nk)
        rw [posPart_mul_of_posPart_eq_zero (posPart_negPart _) (posPart_negPart _), zero_add] at h
        exact h
      rw [hmul1, hmul2]
    have halg : -(Gk * Al - Al * Gk) + (Gl * Ak - Ak * Gl) - (Nk * Nl - Nl * Nk) =
        (Ak * Al - Al * Ak) - (Yk * Al - Al * Yk) + (Yl * Ak - Ak * Yl) -
          (posPart Ak * posPart Al - posPart Al * posPart Ak) := by
      have hAk' : posPart Ak = Ak - Nk :=
        eq_sub_of_add_eq (Derivation.PseudoDiffOperator.posPart_add_negPart Ak)
      have hAl' : posPart Al = Al - Nl :=
        eq_sub_of_add_eq (Derivation.PseudoDiffOperator.posPart_add_negPart Al)
      dsimp only [Gk, Gl]
      rw [hAk', hAl']
      noncomm_ring
    have hpos_neg0 : negPart (posPart Ak * posPart Al - posPart Al * posPart Ak) = 0 := by
      rw [negPart_sub, negPart_mul_of_negPart_eq_zero (negPart_posPart _) (negPart_posPart _),
        negPart_mul_of_negPart_eq_zero (negPart_posPart _) (negPart_posPart _), sub_self]
    have hflip1 : negPart (Yk * posPart Al - posPart Al * Yk) =
        -negPart (posPart Al * Yk - Yk * posPart Al) := by
      rw [show Yk * posPart Al - posPart Al * Yk = -(posPart Al * Yk - Yk * posPart Al) by abel,
        Derivation.PseudoDiffOperator.negPart_neg]
    have hflip2 : negPart (Yl * posPart Ak - posPart Ak * Yl) =
        -negPart (posPart Ak * Yl - Yl * posPart Ak) := by
      rw [show Yl * posPart Ak - posPart Ak * Yl = -(posPart Ak * Yl - Yl * posPart Ak) by abel,
        Derivation.PseudoDiffOperator.negPart_neg]
    calc
      -δk Nl + δl Nk - (Nk * Nl - Nl * Nk)
        = -negPart (Gk * Al - Al * Gk) + negPart (Gl * Ak - Ak * Gl) -
            negPart (Nk * Nl - Nl * Nk) := by rw [h1, h2, hneg_br]
      _ = negPart (-(Gk * Al - Al * Gk) + (Gl * Ak - Ak * Gl) - (Nk * Nl - Nl * Nk)) := by
          simp only [negPart_add, negPart_sub, Derivation.PseudoDiffOperator.negPart_neg]
      _ = negPart ((Ak * Al - Al * Ak) - (Yk * Al - Al * Yk) + (Yl * Ak - Ak * Yl) -
            (posPart Ak * posPart Al - posPart Al * posPart Ak)) := by rw [halg]
      _ = negPart (Ak * Al - Al * Ak) - negPart (Yk * Al - Al * Yk) +
            negPart (Yl * Ak - Ak * Yl) := by
          rw [negPart_sub, negPart_add, negPart_sub, hpos_neg0, sub_zero]
      _ = (-2 * ((k : ℤ) - l) : ℚ) • (-negPart (Aop (k + l - 1))) +
            (-negPart (posPart Ak * Yl - Yl * posPart Ak) +
              negPart (posPart Al * Yk - Yk * posPart Al) -
              (Nk * Yl - Yl * Nk) + (Nl * Yk - Yk * Nl)) := by
          rw [show Ak * Al - Al * Ak = (2 * ((k : ℤ) - l) : ℚ) • Aop (k + l - 1) from hA_br,
            negPart_smul, hcomm_Y_A Yk Al hYk_pos hYk_neg, hcomm_Y_A Yl Ak hYl_pos hYl_neg,
            hflip1, hflip2, sub_eq_add_neg, add_assoc]
          congr 1
          · rw [show (-2 * ((k : ℤ) - l) : ℚ) = -(2 * ((k : ℤ) - l) : ℚ) by ring,
              neg_smul, smul_neg, neg_neg]
          · dsimp only [Nk, Nl]
            abel
  have hS_step : δk (δl S) - δl (δk S) = (δk Gl - δl Gk - (Gk * Gl - Gl * Gk)) * S := by
    have hk_eval : δk (δl S) = (δk Gl + Gl * Gk) * S := by
      rw [show δl S = Gl * S from hSl, bimod_leibniz_op, show δk S = Gk * S from hSk]
      noncomm_ring
    have hl_eval : δl (δk S) = (δl Gk + Gk * Gl) * S := by
      rw [show δk S = Gk * S from hSk, bimod_leibniz_op, show δl S = Gl * S from hSl]
      noncomm_ring
    rw [hk_eval, hl_eval, ← sub_mul]
    congr 1
    noncomm_ring
  have hsplit : δk Gl - δl Gk - (Gk * Gl - Gl * Gk) =
      (-δk Nl + δl Nk - (Nk * Nl - Nl * Nk)) +
        (δk Yl - δl Yk + (Nk * Yl - Yl * Nk) - (Nl * Yk - Yk * Nl) - (Yk * Yl - Yl * Yk)) := by
    dsimp only [Gk, Gl]
    rw [map_add, map_neg, map_add, map_neg]
    noncomm_ring
  have htotal : δk Gl - δl Gk - (Gk * Gl - Gl * Gk) =
      (-2 * ((k : ℤ) - l) : ℚ) • (-negPart (Aop (k + l - 1)) + Ykl) := by
    rw [hsplit, hNk_curv]
    have hrem : (-negPart (posPart Ak * Yl - Yl * posPart Ak) +
          negPart (posPart Al * Yk - Yk * posPart Al) -
          (Nk * Yl - Yl * Nk) + (Nl * Yk - Yk * Nl)) +
        (δk Yl - δl Yk + (Nk * Yl - Yl * Nk) - (Nl * Yk - Yk * Nl) - (Yk * Yl - Yl * Yk)) =
        (δk Yl - negPart (posPart Ak * Yl - Yl * posPart Ak)) -
          (δl Yk - negPart (posPart Al * Yk - Yk * posPart Al)) -
          (Yk * Yl - Yl * Yk) := by
      abel
    rw [add_assoc, hrem, hYcurv, smul_add]
  rw [hS_step, htotal, Algebra.smul_mul_assoc]

end GeneralSymmetryFlows

end Papers.arxiv_1007_2701
