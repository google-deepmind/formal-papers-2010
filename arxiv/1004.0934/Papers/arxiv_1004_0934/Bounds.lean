module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ahmad M. A. Alghamdi and Francesco G. Russo, "A generalization of the probability that the
commutator of two group elements is equal to a given element", arXiv:1004.0934 (v5),
https://arxiv.org/abs/1004.0934. Original paper copyright (c) 2010 Ahmad M. A. Alghamdi and
Francesco G. Russo, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_1004_0934.TechnicalProperties

import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

/-!
# Upper and Lower Bounds for Target-Element Commutativity (`arXiv:1004.0934v5`)

Formalization of Section 3 (Theorem 3.1, Corollary 3.2, Theorem 3.3, Corollary 3.4) of Alghamdi
and Russo (`arXiv:1004.0934v5`), with repaired bounds and finite-group counterexamples inside
`namespace Papers.«arxiv-1004.0934»`.

## Main declarations

- **Comparison chain (Theorem 3.1)**: `commutatorSolutionCount_le_one`,
  `relCommProbAt_le_one_target`, `relCommProbAt_one_one_right_anti_right`,
  `relCommProbAt_one_one_right_top_le_self`, `relCommProbAt_scaled_{top_top_le,
  le_top_right,chain,chain_m_one}`, `exists_relCommProbAt_{top_top_gt_subgroup,
  one_gt_right_top}_three`.
- **Centerless bounds (Corollary 3.2)**: `commProb_le_one_half_of_center_eq_bot`,
  `{multRelCommProb_top_top,relCommProbAt_top_top,scaled_relCommProbAt}_le_of_center_eq_bot`,
  `exists_relCommProbAt_gt_of_center_eq_bot_three`.
- **Smallest-prime bounds & restrictions (Theorem 3.3, Corollary 3.4)**:
  `relCommProbAt_one_ge_minFac{_sharp}`,
  `relCommProbAt_one_one_le_{inv_minFac_add,two_mul_minFac_sub_one_div_sq,three_fourths,
  minFac_bound}`, `relIndex_centralizer_{le_of_one_div_minFac_lt,
  eq_minFac_of_relCommProbAt_eq}`, `exists_relCommProbAt_{lt_printed_lower_bound,
  one_one_two_gt_printed_bound}_three`, `exists_relCommProbAt_gt_minFac_bound_of_abelian`,
  `exists_relCommProbAt_four_one_gt_minFac_bound`,
  `exists_relIndex_centralizer_gt_printed_bound_three`, `bounds_extremum_witness_three`.

## Source correspondence and formalization notes (`main.tex`)

- **Theorem 3.1** (lines 473–500): `commutatorSolutionCount_le_one`,
  `relCommProbAt_le_one_target`, `relCommProbAt_one_one_right_top_le_self`, and
  `relCommProbAt_scaled_chain{_m_one}` hold unconditionally; the unscaled 1st/3rd bounds fail on
  `DihedralGroup 3` (`|H|^n |K|^m` and `|K|^m` omitted at line 492).
- **Corollary 3.2** (lines 502–506): `commProb_le_one_half_of_center_eq_bot` and
  `{multRelCommProb,relCommProbAt}_top_top_le_of_center_eq_bot` hold for nontrivial centerless `G`,
  whereas unscaled subgroup bounds fail on `DihedralGroup 3` (`2 / 3 > 1 / 2`); `scaled_*` repairs.
- **Theorem 3.3** (lines 510–549, Eq. (3.6)): (ii) holds at `g = 1`
  (`relCommProbAt_one_ge_minFac{_sharp}`), fails at `g ≠ 1` on `DihedralGroup 3` (`0 < 1 / 9`);
  (i) holds at `(1, 1)` when `[H, K] ≠ 1`, fails when `[H, K] = 1` (`Multiplicative (ZMod 3)`),
  `m ≥ 2` (`DihedralGroup 3` at `(1, 2)`), or `m = 1, n ≥ 4` (order-`21` Frobenius group at
  `(4, 1)`).
- **Corollary 3.4** (lines 552–567): `relCommProbAt_one_one_le_inv_minFac_add` and
  `relIndex_centralizer_{le_of_one_div_minFac_lt,eq_minFac_of_relCommProbAt_eq}` replace the
  printed index bound refuted on `DihedralGroup 3` at `(2, 1)` (`3 > 0`).
-/

public section

namespace Papers.arxiv_1004_0934
open Group

open scoped BigOperators commutatorElement

section Helpers

private lemma coe_finSnoc_subgroup {G : Type*} [Group G] {H : Subgroup G} {n : ℕ}
    (p : Fin n → H) (x : H) :
    (fun i : Fin (n + 1) ↦ (Fin.snoc (α := fun _ ↦ H) p x i : G)) =
      Fin.snoc (α := fun _ ↦ G) (fun i ↦ (p i : G)) (x : G) := by
  funext i; exact Fin.lastCases (by simp) (fun j ↦ by simp only [Fin.snoc_castSucc]) i

private lemma centralizer_one_eq_top {G : Type*} [Group G] :
    Subgroup.centralizer ({1} : Set G) = ⊤ :=
  Subgroup.centralizer_eq_top_iff_subset.mpr fun _ hy ↦ by
    simp only [Set.mem_singleton_iff] at hy; subst hy
    exact Subgroup.mem_center_iff.mpr fun _ ↦ by simp

private lemma relIndex_ne_zero_of_finite {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) : H.relIndex K ≠ 0 := (H.subgroupOf K).index_ne_zero

private lemma sum_ite_const_eq_card {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (a b : ℕ) :
    (∑ x : α, if P x then a else b) =
      Nat.card {x : α // P x} * a + (Nat.card α - Nat.card {x : α // P x}) * b := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hc1 : (Finset.univ.filter P).card = Nat.card {x : α // P x} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have hc2 : (Finset.univ.filter P).card + (Finset.univ.filter (fun x ↦ ¬ P x)).card =
      Nat.card α := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rw [hc1, show (Finset.univ.filter (fun x ↦ ¬ P x)).card =
    Nat.card α - Nat.card {x : α // P x} by omega]

private lemma card_subtype_le_card {α : Type*} [Finite α] (P : α → Prop) :
    Nat.card {x : α // P x} ≤ Nat.card α := by
  classical
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le P

end Helpers

/-! ### Target-`1` dominance, `m = 1` antimonotonicity, and scaled chain -/

section MonotonicityAndScaledChain

private lemma natCard_commutatorFiber_le_one {G : Type*} [Group G] (u g : G) (K : Subgroup G) :
    Nat.card {k : K // ⁅u, (k : G)⁆ = g} ≤ Nat.card {k : K // ⁅u, (k : G)⁆ = 1} := by
  rw [natCard_commutatorFiber_eq_of_mem_kConjClass (u := u) (g := 1)
    (by rw [inv_one, one_mul]; exact mem_kConjClass_self)]
  by_cases h : g⁻¹ * u ∈ kConjClass K u
  · rw [natCard_commutatorFiber_eq_of_mem_kConjClass h]
  · rw [natCard_commutatorFiber_eq_zero_of_notMem_kConjClass h]; exact Nat.zero_le _

private lemma natCard_leftIteratedComm_sum {G : Type*} [Group G] [Finite G]
    (g : G) (r : ℕ) (H : Subgroup G) [Fintype H] :
    Nat.card {x : Fin (r + 2) → H // leftIteratedComm (r + 1) (fun i ↦ (x i : G)) = g} =
      ∑ y : Fin (r + 1) → H,
        Nat.card {z : H // ⁅leftIteratedComm r (fun i ↦ (y i : G)), (z : G)⁆ = g} := by
  have heqv : {x : Fin (r + 2) → H // leftIteratedComm (r + 1) (fun i ↦ (x i : G)) = g} ≃
      Σ y : Fin (r + 1) → H,
        {z : H // ⁅leftIteratedComm r (fun i ↦ (y i : G)), (z : G)⁆ = g} :=
    ⟨fun x ↦ ⟨Fin.init x.1, ⟨x.1 (Fin.last (r + 1)), by
        have hx := x.2; rw [leftIteratedComm_succ] at hx; exact hx⟩⟩,
     fun s ↦ ⟨Fin.snoc (α := fun _ ↦ H) s.1 s.2.1, by
        rw [coe_finSnoc_subgroup, leftIteratedComm_snoc]; exact s.2.2⟩,
     fun x ↦ Subtype.ext (Fin.snoc_init_self x.1),
     fun ⟨y, z, hz⟩ ↦ Sigma.ext (by simp)
       ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp)).mpr (Subtype.ext (by simp)))⟩
  rw [Nat.card_congr heqv, Nat.card_sigma]

private lemma natCard_leftIteratedComm_le_one {G : Type*} [Group G] [Finite G]
    (g : G) (r : ℕ) (H : Subgroup G) :
    Nat.card {x : Fin (r + 1) → H // leftIteratedComm r (fun i ↦ (x i : G)) = g} ≤
      Nat.card {x : Fin (r + 1) → H // leftIteratedComm r (fun i ↦ (x i : G)) = 1} := by
  classical
  cases r with
  | zero =>
      exact (Finite.card_le_one_iff_subsingleton.mpr ⟨fun p q ↦ Subtype.ext (funext fun i ↦ by
        rw [Fin.eq_zero i]; exact Subtype.ext (p.2.trans q.2.symm))⟩).trans
        (Finite.card_pos_iff.mpr ⟨⟨fun _ ↦ 1, rfl⟩⟩)
  | succ r =>
      let _ := Fintype.ofFinite H
      rw [natCard_leftIteratedComm_sum, natCard_leftIteratedComm_sum]
      exact Finset.sum_le_sum fun y _ ↦
        natCard_commutatorFiber_le_one (leftIteratedComm r (fun i ↦ (y i : G))) g H

private lemma commutatorSolutionCount_mono_subgroups {G : Type*} [Group G] [Finite G]
    (g : G) (n m : ℕ) {H H' K K' : Subgroup G} (hH : H ≤ H') (hK : K ≤ K') :
    commutatorSolutionCount g n m H K ≤ commutatorSolutionCount g n m H' K' := by
  rw [commutatorSolutionCount_def, commutatorSolutionCount_def]
  refine Nat.card_le_card_of_injective
    (fun p ↦ ⟨(fun i ↦ Subgroup.inclusion hH (p.1.1 i),
        fun j ↦ Subgroup.inclusion hK (p.1.2 j)), p.2⟩) fun p q hpq ↦ Subtype.ext (Prod.ext
    (funext fun i ↦ Subgroup.inclusion_injective hH (congrFun (congrArg (fun r ↦ r.1.1) hpq) i))
    (funext fun j ↦ Subgroup.inclusion_injective hK (congrFun (congrArg (fun r ↦ r.1.2) hpq) j)))

/-- Target-`1` dominance for `commutatorSolutionCount`: in any finite group `G`,
`commutatorSolutionCount g n m H K ≤ commutatorSolutionCount 1 n m H K` for all `g : G`, `n m : ℕ`,
and `H K : Subgroup G`. -/
theorem commutatorSolutionCount_le_one {G : Type*} [Group G] [Finite G]
    (g : G) (n m : ℕ) (H K : Subgroup G) :
    commutatorSolutionCount g n m H K ≤ commutatorSolutionCount 1 n m H K := by
  classical
  cases n with
  | zero => cases m with
    | zero =>
        by_cases hg : g = 1
        · subst hg; exact le_rfl
        · rw [commutatorSolutionCount_def, Nat.card_eq_zero.mpr (Or.inl ((isEmpty_subtype _).2
            fun p hp ↦ hg (by simpa using hp.symm)))]
          exact Nat.zero_le _
    | succ m =>
        have heqv : ∀ t : G, {p : (Fin 0 → H) × (Fin (m + 1) → K) //
              iteratedTupleComm 0 (m + 1) (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) = t} ≃
              {y : Fin (m + 1) → K // leftIteratedComm m (fun j ↦ (y j : G)) = t} := fun t ↦
          ⟨fun p ↦ ⟨p.1.2, by simpa only [iteratedTupleComm_zero_succ] using p.2⟩,
           fun y ↦ ⟨(Fin.elim0, y.1), by simpa only [iteratedTupleComm_zero_succ] using y.2⟩,
           fun p ↦ Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl), fun _ ↦ rfl⟩
        rw [commutatorSolutionCount_def, commutatorSolutionCount_def,
          Nat.card_congr (heqv g), Nat.card_congr (heqv 1)]
        exact natCard_leftIteratedComm_le_one g m K
  | succ n => cases m with
    | zero =>
        have heqv : ∀ t : G, {p : (Fin (n + 1) → H) × (Fin 0 → K) //
              iteratedTupleComm (n + 1) 0 (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) = t} ≃
              {x : Fin (n + 1) → H // leftIteratedComm n (fun i ↦ (x i : G)) = t} := fun t ↦
          ⟨fun p ↦ ⟨p.1.1, by simpa only [iteratedTupleComm_succ_zero] using p.2⟩,
           fun x ↦ ⟨(x.1, Fin.elim0), by simpa only [iteratedTupleComm_succ_zero] using x.2⟩,
           fun p ↦ Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _)), fun _ ↦ rfl⟩
        rw [commutatorSolutionCount_def, commutatorSolutionCount_def,
          Nat.card_congr (heqv g), Nat.card_congr (heqv 1)]
        exact natCard_leftIteratedComm_le_one g n H
    | succ m =>
        let _ := Fintype.ofFinite H
        let _ := Fintype.ofFinite K
        rw [commutatorSolutionCount_succ_succ, commutatorSolutionCount_succ_succ,
          finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hmem : (1 : G)⁻¹ * iteratedTupleComm (n + 1) m (fun i ↦ (p.1 i : G))
            (fun j ↦ (p.2 j : G)) ∈ kConjClass K
              (iteratedTupleComm (n + 1) m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G))) := by
          rw [inv_one, one_mul]; exact mem_kConjClass_self
        simp_rw [eq_true hmem, finsum_true]
        by_cases hg : g⁻¹ * iteratedTupleComm (n + 1) m (fun i ↦ (p.1 i : G))
            (fun j ↦ (p.2 j : G)) ∈ kConjClass K
              (iteratedTupleComm (n + 1) m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)))
        · simp_rw [eq_true hg, finsum_true]; exact le_rfl
        · simp_rw [eq_false hg, finsum_false]; exact Nat.zero_le _

/-- Target-`1` dominance for `relCommProbAt`: in any finite group `G`,
`relCommProbAt g n m H K ≤ relCommProbAt 1 n m H K` for all `g : G`, `n m : ℕ`, and
`H K : Subgroup G`. -/
theorem relCommProbAt_le_one_target {G : Type*} [Group G] [Finite G]
    (g : G) (n m : ℕ) (H K : Subgroup G) :
    relCommProbAt g n m H K ≤ relCommProbAt 1 n m H K := by
  rw [relCommProbAt_def, relCommProbAt_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (commutatorSolutionCount_le_one g n m H K))
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) n) (pow_nonneg (Nat.cast_nonneg _) m))

private lemma card_inf_centralizer_mul_card_le_of_le {G : Type*} [Group G] [Finite G]
    {K₁ K₂ : Subgroup G} (hK : K₁ ≤ K₂) (u : G) :
    Nat.card ↥(K₂ ⊓ Subgroup.centralizer {u}) * Nat.card K₁ ≤
      Nat.card ↥(K₁ ⊓ Subgroup.centralizer {u}) * Nat.card K₂ := by
  let C := Subgroup.centralizer ({u} : Set G)
  let A := K₂ ⊓ C
  have hAK1 : A ⊓ K₁ = K₁ ⊓ C := by
    ext z; simp only [A, Subgroup.mem_inf]
    exact ⟨fun ⟨⟨_, hC⟩, h1⟩ ↦ ⟨h1, hC⟩, fun ⟨h1, hC⟩ ↦ ⟨⟨hK h1, hC⟩, h1⟩⟩
  have hAK2 : A ⊓ K₂ = K₂ ⊓ C := by
    ext z; simp only [A, Subgroup.mem_inf]
    exact ⟨fun ⟨⟨h2, hC⟩, _⟩ ↦ ⟨h2, hC⟩, fun ⟨h2, hC⟩ ↦ ⟨⟨h2, hC⟩, h2⟩⟩
  have hidx := Subgroup.relIndex_le_of_le_right hK (relIndex_ne_zero_of_finite A K₂)
  have hc1 : A.relIndex K₁ * Nat.card ↥(K₁ ⊓ C) = Nat.card K₁ := by
    simpa only [hAK1] using A.relIndex_mul_card (K := K₁)
  have hc2 : A.relIndex K₂ * Nat.card ↥(K₂ ⊓ C) = Nat.card K₂ := by
    simpa only [hAK2] using A.relIndex_mul_card (K := K₂)
  calc _ = Nat.card ↥(K₂ ⊓ C) * (A.relIndex K₁ * Nat.card ↥(K₁ ⊓ C)) := by rw [hc1]
    _ ≤ Nat.card ↥(K₂ ⊓ C) * (A.relIndex K₂ * Nat.card ↥(K₁ ⊓ C)) := by gcongr
    _ = Nat.card ↥(K₁ ⊓ C) * Nat.card K₂ := by rw [← hc2]; ring

/-- Antimonotonicity in the second subgroup argument at `g = 1` and `m = 1`: whenever `K₁ ≤ K₂`
in a finite group `G`, `relCommProbAt 1 n 1 H K₂ ≤ relCommProbAt 1 n 1 H K₁` for every `n : ℕ`
and `H : Subgroup G`. -/
theorem relCommProbAt_one_one_right_anti_right {G : Type*} [Group G] [Finite G]
    (n : ℕ) (H : Subgroup G) {K₁ K₂ : Subgroup G} (hK : K₁ ≤ K₂) :
    relCommProbAt 1 n 1 H K₂ ≤ relCommProbAt 1 n 1 H K₁ := by
  classical
  cases n with
  | zero =>
      rw [relCommProbAt_one_one_right, relCommProbAt_one_one_right,
        multRelCommProb_zero, multRelCommProb_zero]
      exact inv_anti₀ (Nat.cast_pos.mpr Nat.card_pos)
        (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hK)))
  | succ n =>
      let _ := Fintype.ofFinite H
      have hrw : ∀ K : Subgroup G, relCommProbAt (1 : G) (n + 1) 1 H K =
          (∑ x : Fin (n + 1) → H, (Nat.card
            ↥(K ⊓ Subgroup.centralizer {leftIteratedComm n (fun i ↦ (x i : G))}) : ℚ)) /
            ((Nat.card H : ℚ) ^ (n + 1) * (Nat.card K : ℚ)) := fun K ↦ by
        rw [relCommProbAt_succ_one, finsum_eq_sum_of_fintype]
        congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hmem : (1 : G)⁻¹ * leftIteratedComm n (fun i ↦ (x i : G)) ∈
            kConjClass K (leftIteratedComm n (fun i ↦ (x i : G))) := by
          rw [inv_one, one_mul]; exact mem_kConjClass_self
        simp_rw [eq_true hmem, finsum_true]
      rw [hrw K₂, hrw K₁, div_le_div_iff₀
        (mul_pos (pow_pos (Nat.cast_pos.mpr Nat.card_pos) _) (Nat.cast_pos.mpr Nat.card_pos))
        (mul_pos (pow_pos (Nat.cast_pos.mpr Nat.card_pos) _) (Nat.cast_pos.mpr Nat.card_pos))]
      have hsum_rat : (∑ x : Fin (n + 1) → H, (Nat.card
            ↥(K₂ ⊓ Subgroup.centralizer {leftIteratedComm n (fun i ↦ (x i : G))}) : ℚ)) *
            (Nat.card K₁ : ℚ) ≤
          (∑ x : Fin (n + 1) → H, (Nat.card
            ↥(K₁ ⊓ Subgroup.centralizer {leftIteratedComm n (fun i ↦ (x i : G))}) : ℚ)) *
            (Nat.card K₂ : ℚ) := by
        exact_mod_cast (by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_le_sum fun x _ ↦
            card_inf_centralizer_mul_card_le_of_le hK (leftIteratedComm n (fun i ↦ (x i : G))) :
          (∑ x : Fin (n + 1) → H, Nat.card ↥(K₂ ⊓
              Subgroup.centralizer {leftIteratedComm n (fun i ↦ (x i : G))})) * Nat.card K₁ ≤
            (∑ x : Fin (n + 1) → H, Nat.card ↥(K₁ ⊓
              Subgroup.centralizer {leftIteratedComm n (fun i ↦ (x i : G))})) * Nat.card K₂)
      nlinarith [pow_nonneg (Nat.cast_nonneg (Nat.card H) : (0 : ℚ) ≤ _) (n + 1)]

/-- Rightmost inequality of the comparison chain at `m = 1`: in any finite group `G`,
`relCommProbAt 1 n 1 H ⊤ ≤ relCommProbAt 1 n 1 H H` unconditionally. -/
theorem relCommProbAt_one_one_right_top_le_self {G : Type*} [Group G] [Finite G]
    (n : ℕ) (H : Subgroup G) :
    relCommProbAt 1 n 1 H ⊤ ≤ relCommProbAt 1 n 1 H H :=
  relCommProbAt_one_one_right_anti_right n H le_top

/-- Scaled first comparison inequality: in any finite group `G`,
`((Nat.card H : ℚ) ^ n * (Nat.card K : ℚ) ^ m) * relCommProbAt g n m H K ≤`
`(Nat.card G : ℚ) ^ (n + m) * relCommProbAt g n m ⊤ ⊤`. -/
theorem relCommProbAt_scaled_top_top_le {G : Type*} [Group G] [Finite G]
    (g : G) (n m : ℕ) (H K : Subgroup G) :
    ((Nat.card H : ℚ) ^ n * (Nat.card K : ℚ) ^ m) * relCommProbAt g n m H K ≤
      (Nat.card G : ℚ) ^ (n + m) * relCommProbAt g n m ⊤ ⊤ := by
  have htop : Nat.card ↥(⊤ : Subgroup G) = Nat.card G := Nat.card_congr Subgroup.topEquiv.toEquiv
  rw [relCommProbAt_def, relCommProbAt_def, mul_div_cancel₀ _ (mul_pos
      (pow_pos (Nat.cast_pos.mpr Nat.card_pos) n) (pow_pos (Nat.cast_pos.mpr Nat.card_pos) m)).ne',
    show (Nat.card G : ℚ) ^ (n + m) = (Nat.card ↥(⊤ : Subgroup G) : ℚ) ^ n *
      (Nat.card ↥(⊤ : Subgroup G) : ℚ) ^ m by rw [htop, pow_add], mul_div_cancel₀ _ (mul_pos
      (pow_pos (Nat.cast_pos.mpr Nat.card_pos) n) (pow_pos (Nat.cast_pos.mpr Nat.card_pos) m)).ne']
  exact Nat.cast_le.mpr (commutatorSolutionCount_mono_subgroups g n m le_top le_top)

/-- Scaled third comparison inequality: in any finite group `G`,
`(Nat.card K : ℚ) ^ m * relCommProbAt g n m H K ≤`
`(Nat.card G : ℚ) ^ m * relCommProbAt g n m H ⊤`. -/
theorem relCommProbAt_scaled_le_top_right {G : Type*} [Group G] [Finite G]
    (g : G) (n m : ℕ) (H K : Subgroup G) :
    (Nat.card K : ℚ) ^ m * relCommProbAt g n m H K ≤
      (Nat.card G : ℚ) ^ m * relCommProbAt g n m H ⊤ := by
  have hH_pos : (0 : ℚ) < (Nat.card H : ℚ) ^ n := pow_pos (Nat.cast_pos.mpr Nat.card_pos) n
  have htop : Nat.card ↥(⊤ : Subgroup G) = Nat.card G := Nat.card_congr Subgroup.topEquiv.toEquiv
  refine le_of_mul_le_mul_left ?_ hH_pos
  rw [← mul_assoc, relCommProbAt_def, mul_div_cancel₀ _ (mul_pos hH_pos (pow_pos
      (Nat.cast_pos.mpr Nat.card_pos) m)).ne', ← mul_assoc, relCommProbAt_def, ← htop,
    mul_div_cancel₀ _ (mul_pos hH_pos (pow_pos (Nat.cast_pos.mpr Nat.card_pos) m)).ne']
  exact Nat.cast_le.mpr (commutatorSolutionCount_mono_subgroups g n m le_rfl le_top)

/-- Repaired general scaled comparison chain for arbitrary `n m : ℕ`, `g : G`, and
`H K : Subgroup G` in any finite group `G`. -/
theorem relCommProbAt_scaled_chain {G : Type*} [Group G] [Finite G]
    (g : G) (n m : ℕ) (H K : Subgroup G) :
    ((Nat.card H : ℚ) ^ n * (Nat.card K : ℚ) ^ m) * relCommProbAt g n m H K ≤
        (Nat.card G : ℚ) ^ (n + m) * relCommProbAt g n m ⊤ ⊤ ∧
      relCommProbAt g n m H K ≤ relCommProbAt 1 n m H K ∧
      (Nat.card K : ℚ) ^ m * relCommProbAt 1 n m H K ≤
        (Nat.card G : ℚ) ^ m * relCommProbAt 1 n m H ⊤ :=
  ⟨relCommProbAt_scaled_top_top_le g n m H K, relCommProbAt_le_one_target g n m H K,
   relCommProbAt_scaled_le_top_right 1 n m H K⟩

/-- Full four-step comparison chain at right weight `m = 1` in any finite group `G`. -/
theorem relCommProbAt_scaled_chain_m_one {G : Type*} [Group G] [Finite G]
    (g : G) (n : ℕ) (H K : Subgroup G) :
    ((Nat.card H : ℚ) ^ n * (Nat.card K : ℚ)) * relCommProbAt g n 1 H K ≤
        (Nat.card G : ℚ) ^ (n + 1) * relCommProbAt g n 1 ⊤ ⊤ ∧
      relCommProbAt g n 1 H K ≤ relCommProbAt 1 n 1 H K ∧
      (Nat.card K : ℚ) * relCommProbAt 1 n 1 H K ≤
        (Nat.card G : ℚ) * relCommProbAt 1 n 1 H ⊤ ∧
      relCommProbAt 1 n 1 H ⊤ ≤ relCommProbAt 1 n 1 H H :=
  ⟨by simpa only [pow_one] using relCommProbAt_scaled_top_top_le g n 1 H K,
   relCommProbAt_le_one_target g n 1 H K,
   by simpa only [pow_one] using relCommProbAt_scaled_le_top_right 1 n 1 H K,
   relCommProbAt_one_one_right_top_le_self n H⟩

end MonotonicityAndScaledChain

/-! ### Centerless probability bounds -/

section CenterlessBounds

/-- In any nontrivial finite centerless group `G` (`Subgroup.center G = ⊥`),
`commProb G ≤ 1 / 2`. -/
theorem commProb_le_one_half_of_center_eq_bot {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hc : Subgroup.center G = ⊥) : commProb G ≤ 1 / 2 := by
  by_cases heven : Even (Nat.card G)
  · rcases heven with ⟨q, hq⟩
    have h2k := Group.two_mul_card_conjClasses_le_card_add_card_center (G := G)
    rw [show Nat.card ↥(Subgroup.center G) = 1 by rw [hc, Nat.card_unique], hq] at h2k
    rw [commProb_def', div_le_div_iff₀ (Nat.cast_pos.mpr Nat.card_pos) two_pos]
    exact_mod_cast (by omega : Nat.card (ConjClasses G) * 2 ≤ 1 * Nat.card G)
  · have hodd : Odd (Nat.card G) := Nat.not_even_iff_odd.mp heven
    have hnc : ¬ IsMulCommutative G := fun hcomm ↦
      bot_ne_top (α := Subgroup G) (hc.symm.trans (Subgroup.center_eq_top_iff.mpr hcomm))
    linarith [commProb_le_eleven_twenty_sevenths_of_odd_card_of_not_isMulCommutative hodd hnc]

private lemma natCard_centralizer_le_half_of_center_eq_bot {G : Type*} [Group G] [Finite G]
    (hc : Subgroup.center G = ⊥) {u : G} (hu : u ≠ 1) :
    2 * Nat.card ↥(Subgroup.centralizer ({u} : Set G)) ≤ Nat.card G := by
  have hne_top : Subgroup.centralizer ({u} : Set G) ≠ ⊤ := fun htop ↦ hu <| by
    have hu_mem : u ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g ↦
      Subgroup.mem_centralizer_singleton_iff.mp (htop.ge (Subgroup.mem_top g))
    rwa [hc, Subgroup.mem_bot] at hu_mem
  have hidx : 2 ≤ (Subgroup.centralizer ({u} : Set G)).index :=
    Subgroup.one_lt_index_of_ne_top hne_top
  calc 2 * Nat.card ↥(Subgroup.centralizer ({u} : Set G))
      ≤ (Subgroup.centralizer ({u} : Set G)).index *
          Nat.card ↥(Subgroup.centralizer ({u} : Set G)) := by gcongr
    _ = Nat.card G := Subgroup.index_mul_card _

private lemma multRelCommProb_top_top_succ_le_half_add {G : Type*} [Group G] [Finite G]
    (hc : Subgroup.center G = ⊥) (m : ℕ) :
    multRelCommProb (m + 1 + 1) (⊤ : Subgroup G) (⊤ : Subgroup G) ≤
      (1 + multRelCommProb (m + 1) (⊤ : Subgroup G) (⊤ : Subgroup G)) / 2 := by
  classical
  let _ := Fintype.ofFinite (⊤ : Subgroup G)
  have htop : Nat.card ↥(⊤ : Subgroup G) = Nat.card G := Nat.card_congr Subgroup.topEquiv.toEquiv
  let P : (Fin (m + 1 + 1) → (⊤ : Subgroup G)) → Prop :=
    fun x ↦ leftIteratedComm (m + 1) (fun i ↦ (x i : G)) = 1
  let N₁ : ℕ := Nat.card {x : Fin (m + 1 + 1) → (⊤ : Subgroup G) // P x}
  have hN1_eq : N₁ = Nat.card {p : (Fin (m + 1) → (⊤ : Subgroup G)) × (⊤ : Subgroup G) //
      iteratedElemCommutator (m + 1) (fun i ↦ (p.1 i : G)) (p.2 : G) = 1} :=
    Nat.card_congr ⟨fun x ↦ ⟨(Fin.init x.1, x.1 (Fin.last (m + 1))), by
        have hx := x.2; dsimp only [P] at hx; rw [leftIteratedComm_succ] at hx; exact hx⟩,
      fun p ↦ ⟨Fin.snoc (α := fun _ ↦ (⊤ : Subgroup G)) p.1.1 p.1.2, by
        dsimp only [P]; rw [coe_finSnoc_subgroup, leftIteratedComm_snoc]; exact p.2⟩,
      fun x ↦ Subtype.ext (Fin.snoc_init_self x.1),
      fun p ↦ Subtype.ext (Prod.ext (by simp) (by simp))⟩
  have hN1_le : N₁ ≤ Nat.card G ^ (m + 1 + 1) :=
    (card_subtype_le_card P).trans_eq (by rw [Nat.card_fun, Nat.card_fin, htop])
  have hsum_nat : 2 * ∑ x : Fin (m + 1 + 1) → (⊤ : Subgroup G),
        Nat.card ↥(Subgroup.centralizer {leftIteratedComm (m + 1) (fun i ↦ (x i : G))}) ≤
      (Nat.card G ^ (m + 1 + 1) + N₁) * Nat.card G := by
    have hite : ∑ x : Fin (m + 1 + 1) → (⊤ : Subgroup G),
          (if P x then 2 * Nat.card G else Nat.card G) =
        (Nat.card G ^ (m + 1 + 1) + N₁) * Nat.card G := by
      rw [sum_ite_const_eq_card P (2 * Nat.card G) (Nat.card G), Nat.card_fun, Nat.card_fin, htop]
      set M : ℕ := Nat.card G ^ (m + 1 + 1)
      change N₁ * (2 * Nat.card G) + (M - N₁) * Nat.card G = (M + N₁) * Nat.card G
      have hsub : N₁ ≤ M := hN1_le
      zify [hsub]; ring
    rw [Finset.mul_sum, ← hite]; refine Finset.sum_le_sum fun x _ ↦ ?_
    split_ifs with hx
    · rw [show leftIteratedComm (m + 1) (fun i ↦ (x i : G)) = 1 from hx,
        centralizer_one_eq_top, htop]
    · exact natCard_centralizer_le_half_of_center_eq_bot hc hx
  have hG_pos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
  have hpow_ne : (Nat.card G : ℚ) ^ (m + 1 + 1) ≠ 0 := (pow_pos hG_pos (m + 1 + 1)).ne'
  have hmult_m1 : (N₁ : ℚ) = (Nat.card G : ℚ) ^ (m + 1 + 1) *
      multRelCommProb (m + 1) (⊤ : Subgroup G) (⊤ : Subgroup G) := by
    rw [multRelCommProb_def, ← hN1_eq, htop, ← pow_succ (Nat.card G : ℚ) (m + 1)]
    exact (mul_div_cancel₀ _ hpow_ne).symm
  rw [multRelCommProb_succ_top, finsum_eq_sum_of_fintype, htop]
  refine (div_le_div_iff₀ (mul_pos (pow_pos hG_pos (m + 1 + 1)) hG_pos) two_pos).mpr ?_
  have hsum_rat : 2 * ∑ x : Fin (m + 1 + 1) → (⊤ : Subgroup G), (Nat.card
        ↥(Subgroup.centralizer {leftIteratedComm (m + 1) (fun i ↦ (x i : G))}) : ℚ) ≤
      ((Nat.card G : ℚ) ^ (m + 1 + 1) + (N₁ : ℚ)) * (Nat.card G : ℚ) := by exact_mod_cast hsum_nat
  calc _ = 2 * ∑ x : Fin (m + 1 + 1) → (⊤ : Subgroup G), (Nat.card
          ↥(Subgroup.centralizer {leftIteratedComm (m + 1) (fun i ↦ (x i : G))}) : ℚ) :=
        mul_comm _ _
    _ ≤ ((Nat.card G : ℚ) ^ (m + 1 + 1) + (N₁ : ℚ)) * (Nat.card G : ℚ) := hsum_rat
    _ = (1 + multRelCommProb (m + 1) (⊤ : Subgroup G) (⊤ : Subgroup G)) *
          ((Nat.card G : ℚ) ^ (m + 1 + 1) * (Nat.card G : ℚ)) := by rw [hmult_m1]; ring

/-- For every `1 ≤ n` and every nontrivial finite centerless group `G`,
`multRelCommProb n ⊤ ⊤ ≤ (2 ^ n - 1 : ℚ) / 2 ^ n`. -/
theorem multRelCommProb_top_top_le_of_center_eq_bot {G : Type*} [Group G] [Finite G]
    [Nontrivial G] (hc : Subgroup.center G = ⊥) {n : ℕ} (hn : 1 ≤ n) :
    multRelCommProb n (⊤ : Subgroup G) (⊤ : Subgroup G) ≤ (2 ^ n - 1 : ℚ) / 2 ^ n := by
  refine Nat.le_induction ?_ (fun k hk ih ↦ ?_) n hn
  · rw [multRelCommProb_one_eq_relCommProb, relCommProb_top_top_eq_commProb]
    norm_num; exact commProb_le_one_half_of_center_eq_bot hc
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hbound : (1 + multRelCommProb (m + 1) (⊤ : Subgroup G) (⊤ : Subgroup G)) / 2 ≤
        (1 + ((2 ^ (m + 1) - 1 : ℚ) / 2 ^ (m + 1))) / 2 := by gcongr
    have halg : (1 + ((2 ^ (m + 1) - 1 : ℚ) / 2 ^ (m + 1))) / 2 =
        (2 ^ (m + 1 + 1) - 1 : ℚ) / 2 ^ (m + 1 + 1) := by
      have hp : (2 : ℚ) ^ (m + 1) ≠ 0 := by positivity
      rw [pow_succ (2 : ℚ) (m + 1)]; field_simp; ring
    exact (multRelCommProb_top_top_succ_le_half_add hc m).trans (hbound.trans_eq halg)

/-- Target-`g` centerless upper bound for `(⊤, ⊤)` at right weight `1`. -/
theorem relCommProbAt_top_top_le_of_center_eq_bot {G : Type*} [Group G] [Finite G]
    [Nontrivial G] (hc : Subgroup.center G = ⊥) (g : G) {n : ℕ} (hn : 1 ≤ n) :
    relCommProbAt g n 1 (⊤ : Subgroup G) (⊤ : Subgroup G) ≤ (2 ^ n - 1 : ℚ) / 2 ^ n :=
  (relCommProbAt_le_one_target g n 1 ⊤ ⊤).trans (by
    rw [relCommProbAt_one_one_right]; exact multRelCommProb_top_top_le_of_center_eq_bot hc hn)

/-- Scaled centerless upper bound for arbitrary subgroups `H K : Subgroup G` at right weight `1`. -/
theorem scaled_relCommProbAt_le_of_center_eq_bot {G : Type*} [Group G] [Finite G]
    [Nontrivial G] (hc : Subgroup.center G = ⊥) (g : G) {n : ℕ} (hn : 1 ≤ n)
    (H K : Subgroup G) :
    ((Nat.card H : ℚ) ^ n * (Nat.card K : ℚ) / (Nat.card G : ℚ) ^ (n + 1)) *
        relCommProbAt g n 1 H K ≤ (2 ^ n - 1 : ℚ) / 2 ^ n := by
  have hG_pos : (0 : ℚ) < (Nat.card G : ℚ) ^ (n + 1) :=
    pow_pos (Nat.cast_pos.mpr Nat.card_pos) (n + 1)
  have h1 := relCommProbAt_scaled_top_top_le g n 1 H K; rw [pow_one] at h1
  have h2 : ((Nat.card H : ℚ) ^ n * (Nat.card K : ℚ) / (Nat.card G : ℚ) ^ (n + 1)) *
        relCommProbAt g n 1 H K ≤ relCommProbAt g n 1 (⊤ : Subgroup G) (⊤ : Subgroup G) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hG_pos]
    simpa only [mul_comm (relCommProbAt g n 1 (⊤ : Subgroup G) (⊤ : Subgroup G))] using h1
  exact h2.trans (relCommProbAt_top_top_le_of_center_eq_bot hc g hn)

end CenterlessBounds

/-! ### Smallest-prime bounds and structural restrictions -/

section MinFacBounds

private lemma iteratedCommRight_cons_one_of_comm {G : Type*} [Group G] {u k : G}
    (huk : ⁅u, k⁆ = 1) :
    ∀ (m' : ℕ), iteratedCommRight u (m' + 1)
      (fun j : Fin (m' + 1) ↦ if j = 0 then k else 1) = 1
  | 0 => by simp [iteratedCommRight_one, huk]
  | m' + 1 => by
      rw [iteratedCommRight_succ]
      have hlast : (Fin.last (m' + 1) : Fin (m' + 2)) ≠ 0 := fun h ↦
        absurd (congrArg Fin.val h) (Nat.succ_ne_zero m')
      simp only [hlast, ↓reduceIte, commutatorElement_one_right]

private lemma card_iteratedCommRight_one_ge_minFac {G : Type*} [Group G] [Finite G]
    (u : G) (m' : ℕ) (K : Subgroup G) (hne : K ⊓ Subgroup.centralizer {u} ≠ ⊥) :
    (Nat.card G).minFac ≤
      Nat.card {y : Fin (m' + 1) → K // iteratedCommRight u (m' + 1) (fun j ↦ (y j : G)) = 1} := by
  let L := K ⊓ Subgroup.centralizer {u}
  have hnt : Nontrivial L := (Subgroup.bot_or_nontrivial L).resolve_left hne
  have hp_le_L : (Nat.card G).minFac ≤ Nat.card L :=
    Nat.minFac_le_of_dvd Finite.one_lt_card (Subgroup.card_subgroup_dvd_card L)
  let f : L →
      {y : Fin (m' + 1) → K // iteratedCommRight u (m' + 1) (fun j ↦ (y j : G)) = 1} :=
    fun k ↦ ⟨fun j ↦ if j = 0 then ⟨(k : G), k.2.1⟩ else 1, by
      have huk : ⁅u, (k : G)⁆ = 1 :=
        commutatorElement_eq_one_iff_mul_comm.mpr
          (Subgroup.mem_centralizer_singleton_iff.mp k.2.2).symm
      rw [show (fun j : Fin (m' + 1) ↦ ((if j = 0 then (⟨(k : G), k.2.1⟩ : K) else 1 : K) : G)) =
          fun j : Fin (m' + 1) ↦ if j = 0 then (k : G) else 1 from by funext j; split_ifs <;> rfl]
      exact iteratedCommRight_cons_one_of_comm huk m'⟩
  exact hp_le_L.trans (Nat.card_le_card_of_injective f fun k₁ k₂ hk ↦
    Subtype.ext (by simpa [f] using congrArg (fun s ↦ (s.1 0 : G)) hk))

/-- Sharp unconditional smallest-prime lower bound at target `g = 1` for all `1 ≤ n` and `1 ≤ m`
in any nontrivial finite group `G` (where `p = (Nat.card G).minFac` is prime). -/
theorem relCommProbAt_one_ge_minFac_sharp {G : Type*} [Group G] [Finite G] [Nontrivial G]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (H K : Subgroup G) :
    let p := (Nat.card G).minFac
    Nat.Prime p ∧
      ((1 - (p : ℚ)) * (Nat.card ↥(trivialCentralizerTuples n H K) : ℚ) +
          (p : ℚ) * (Nat.card H : ℚ) ^ n) /
          ((Nat.card H : ℚ) ^ n * (Nat.card K : ℚ) ^ m) ≤
        relCommProbAt 1 n m H K := by
  classical
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  let _ := Fintype.ofFinite H
  let p := (Nat.card G).minFac
  refine ⟨Nat.minFac_prime (Finite.one_lt_card (α := G)).ne', ?_⟩
  have heqv : {q : (Fin (n' + 1) → H) × (Fin (m' + 1) → K) //
        iteratedTupleComm (n' + 1) (m' + 1) (fun i ↦ (q.1 i : G)) (fun j ↦ (q.2 j : G)) = 1} ≃
      Σ x : Fin (n' + 1) → H, {y : Fin (m' + 1) → K // iteratedCommRight
          (leftIteratedComm n' (fun i ↦ (x i : G))) (m' + 1) (fun j ↦ (y j : G)) = 1} :=
    ⟨fun q ↦ ⟨q.1.1, ⟨q.1.2, by simpa only [iteratedTupleComm_succ] using q.2⟩⟩,
     fun s ↦ ⟨(s.1, s.2.1), by simpa only [iteratedTupleComm_succ] using s.2.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  let Y := trivialCentralizerTuples (n' + 1) H K
  let cY : ℕ := Nat.card ↥Y
  have hcY_le : cY ≤ Nat.card H ^ (n' + 1) := by
    simpa only [Nat.card_fun, Nat.card_fin] using
      card_subtype_le_card (fun x : Fin (n' + 1) → H ↦ x ∈ Y)
  have hite : ∑ x : Fin (n' + 1) → H, (if x ∈ Y then 1 else p) =
      cY + (Nat.card H ^ (n' + 1) - cY) * p := by
    rw [sum_ite_const_eq_card (fun x : Fin (n' + 1) → H ↦ x ∈ Y) 1 p,
      Nat.card_fun, Nat.card_fin, mul_one]
  have hcnt_ge : cY + (Nat.card H ^ (n' + 1) - cY) * p ≤
      commutatorSolutionCount (1 : G) (n' + 1) (m' + 1) H K := by
    rw [commutatorSolutionCount_def, Nat.card_congr heqv, Nat.card_sigma, ← hite]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    split_ifs with hx
    · exact Finite.card_pos_iff.mpr ⟨⟨fun _ ↦ 1, by
        rw [iteratedCommRight_succ]; simp only [OneMemClass.coe_one, commutatorElement_one_right]⟩⟩
    · exact card_iteratedCommRight_one_ge_minFac _ m' K
        (by simpa only [Y, mem_trivialCentralizerTuples_succ_iff] using hx)
  have hcnt_rat : (1 - (p : ℚ)) * (cY : ℚ) + (p : ℚ) * (Nat.card H : ℚ) ^ (n' + 1) ≤
      (commutatorSolutionCount (1 : G) (n' + 1) (m' + 1) H K : ℚ) := by
    have hq : ((cY + (Nat.card H ^ (n' + 1) - cY) * p : ℕ) : ℚ) ≤
        (commutatorSolutionCount (1 : G) (n' + 1) (m' + 1) H K : ℚ) := Nat.cast_le.mpr hcnt_ge
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hcY_le, Nat.cast_pow] at hq; linarith
  rw [relCommProbAt_def]
  exact div_le_div_of_nonneg_right hcnt_rat
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _))

/-- Printed smallest-prime lower bound at target `g = 1` for all `1 ≤ n` and `1 ≤ m` in any
nontrivial finite group `G` (where `p = (Nat.card G).minFac` is prime). -/
theorem relCommProbAt_one_ge_minFac {G : Type*} [Group G] [Finite G] [Nontrivial G]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (H K : Subgroup G) :
    let p := (Nat.card G).minFac
    Nat.Prime p ∧
      ((1 - (p : ℚ)) * (Nat.card ↥(trivialCentralizerTuples n H K) : ℚ) +
          (p : ℚ) * (Nat.card H : ℚ) ^ n) /
          ((Nat.card H : ℚ) ^ n * (Nat.card K : ℚ) ^ m) -
        ((Nat.card K : ℚ) + (p : ℚ)) *
          (Nat.card ↥(H ⊓ Subgroup.centralizer (K : Set G)) : ℚ) ^ n /
          ((Nat.card H : ℚ) ^ n * (Nat.card K : ℚ) ^ m) ≤
        relCommProbAt 1 n m H K := by
  obtain ⟨hprime, hsharp⟩ := relCommProbAt_one_ge_minFac_sharp hn hm H K
  refine ⟨hprime, ?_⟩
  have hnonneg : 0 ≤ ((Nat.card K : ℚ) + ((Nat.card G).minFac : ℚ)) *
      (Nat.card ↥(H ⊓ Subgroup.centralizer (K : Set G)) : ℚ) ^ n /
      ((Nat.card H : ℚ) ^ n * (Nat.card K : ℚ) ^ m) := by positivity
  linarith

/-- Unconditional `(1, 1)` smallest-prime central-index upper bound: in any nontrivial finite group
`G`, `relCommProbAt g 1 1 H K ≤ 1 / p + (p - 1) / (p * |H : C_H(K)|)`. -/
theorem relCommProbAt_one_one_le_inv_minFac_add {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (g : G) (H K : Subgroup G) :
    let p := (Nat.card G).minFac
    relCommProbAt g 1 1 H K ≤
      1 / (p : ℚ) +
        ((p : ℚ) - 1) / ((p : ℚ) * ((Subgroup.centralizer (K : Set G)).relIndex H : ℚ)) := by
  classical
  let _ := Fintype.ofFinite H
  let p := (Nat.card G).minFac
  have hp2 : 2 ≤ p := (Nat.minFac_prime (Finite.one_lt_card (α := G)).ne').two_le
  have hprob : relCommProbAt g 1 1 H K ≤ relCommProb H K :=
    (relCommProbAt_le_one_target g 1 1 H K).trans_eq (relCommProbAt_one_one_one H K)
  have hsum : (Nat.card H : ℚ) * (Nat.card K : ℚ) * relCommProb H K =
      ∑ x : H, (Nat.card ↥(K ⊓ Subgroup.centralizer {(x : G)}) : ℚ) := by
    rw [← relCommProbAt_one_one_one, relCommProbAt_one_one, finsum_eq_sum_of_fintype,
      mul_div_cancel₀ _ (mul_pos (Nat.cast_pos.mpr Nat.card_pos)
        (Nat.cast_pos.mpr Nat.card_pos)).ne']
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hmem : (1 : G)⁻¹ * (x : G) ∈ kConjClass K (x : G) := by
      rw [inv_one, one_mul]; exact mem_kConjClass_self
    simp_rw [eq_true hmem, finsum_true]
  let CK := Subgroup.centralizer (K : Set G)
  let CHK := H ⊓ CK
  have hCHK_le : Nat.card ↥CHK ≤ Nat.card H :=
    Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective inf_le_left)
  have heqv_chk : {x : H // (x : G) ∈ CK} ≃ ↥CHK :=
    ⟨fun x ↦ ⟨(x.1 : G), x.1.2, x.2⟩, fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum_nat : p * ∑ x : H, Nat.card ↥(K ⊓ Subgroup.centralizer {(x : G)}) ≤
      (Nat.card H + (p - 1) * Nat.card ↥CHK) * Nat.card K := by
    have hite : ∑ x : H, (if (x : G) ∈ CK then p * Nat.card K else Nat.card K) =
        (Nat.card H + (p - 1) * Nat.card ↥CHK) * Nat.card K := by
      rw [sum_ite_const_eq_card (fun x : H ↦ (x : G) ∈ CK) (p * Nat.card K) (Nat.card K),
        Nat.card_congr heqv_chk]; zify [hCHK_le, show 1 ≤ p by omega]; ring
    rw [Finset.mul_sum, ← hite]; refine Finset.sum_le_sum fun x _ ↦ ?_
    split_ifs with hx
    · rw [inf_eq_left.mpr fun k hk ↦
        Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp hx k hk)]
    · have hnot_le : ¬ K ≤ Subgroup.centralizer {(x : G)} := fun hle ↦ hx <|
        Subgroup.mem_centralizer_iff.mpr fun k hk ↦
          Subgroup.mem_centralizer_singleton_iff.mp (hle hk)
      have hidx_ne1 := mt Subgroup.relIndex_eq_one.mp hnot_le
      have hidx_pos : 0 < (Subgroup.centralizer {(x : G)}).relIndex K :=
        Nat.pos_of_ne_zero (relIndex_ne_zero_of_finite _ _)
      have hp_le_idx : p ≤ (Subgroup.centralizer {(x : G)}).relIndex K := Nat.minFac_le_of_dvd
        (by omega) ((Subgroup.relIndex_dvd_card (H := Subgroup.centralizer {(x : G)})
          (K := K)).trans (Subgroup.card_subgroup_dvd_card K))
      have hcard_K : (Subgroup.centralizer {(x : G)}).relIndex K *
          Nat.card ↥(K ⊓ Subgroup.centralizer {(x : G)}) = Nat.card K := by
        simpa only [inf_comm] using
          Subgroup.relIndex_mul_card (H := Subgroup.centralizer {(x : G)}) (K := K)
      exact (Nat.mul_le_mul_right _ hp_le_idx).trans_eq hcard_K
  have hsum_rat : (p : ℚ) * ∑ x : H, (Nat.card ↥(K ⊓ Subgroup.centralizer {(x : G)}) : ℚ) ≤
      ((Nat.card H : ℚ) + ((p : ℚ) - 1) * (Nat.card ↥CHK : ℚ)) * (Nat.card K : ℚ) := by
    have hq : ((p * ∑ x : H, Nat.card ↥(K ⊓ Subgroup.centralizer {(x : G)}) : ℕ) : ℚ) ≤
        (((Nat.card H + (p - 1) * Nat.card ↥CHK) * Nat.card K : ℕ) : ℚ) := Nat.cast_le.mpr hsum_nat
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ p),
      Nat.cast_one] using hq
  have hrel_mul : (CK.relIndex H : ℚ) * (Nat.card ↥CHK : ℚ) = (Nat.card H : ℚ) := by
    have h := Subgroup.relIndex_mul_card (H := CK) (K := H); rw [inf_comm] at h; exact_mod_cast h
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr (by omega)
  have hH_pos : (0 : ℚ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
  have hK_pos : (0 : ℚ) < Nat.card K := Nat.cast_pos.mpr Nat.card_pos
  have hr_pos : (0 : ℚ) < CK.relIndex H :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (relIndex_ne_zero_of_finite CK H))
  have hcancelK : (p : ℚ) * (Nat.card H : ℚ) * relCommProb H K ≤
      (Nat.card H : ℚ) + ((p : ℚ) - 1) * (Nat.card ↥CHK : ℚ) := by
    nlinarith [show (p : ℚ) * (Nat.card H : ℚ) * (Nat.card K : ℚ) * relCommProb H K ≤
        ((Nat.card H : ℚ) + ((p : ℚ) - 1) * (Nat.card ↥CHK : ℚ)) * (Nat.card K : ℚ) by
      calc _ = (p : ℚ) * ((Nat.card H : ℚ) * (Nat.card K : ℚ) * relCommProb H K) := by ring
        _ = (p : ℚ) * ∑ x : H, (Nat.card ↥(K ⊓ Subgroup.centralizer {(x : G)}) : ℚ) := by rw [hsum]
        _ ≤ _ := hsum_rat]
  have hcancelH : relCommProb H K * ((p : ℚ) * (CK.relIndex H : ℚ)) ≤
      (CK.relIndex H : ℚ) + ((p : ℚ) - 1) := by
    nlinarith [show (p : ℚ) * (CK.relIndex H : ℚ) * (Nat.card H : ℚ) * relCommProb H K ≤
        ((CK.relIndex H : ℚ) + ((p : ℚ) - 1)) * (Nat.card H : ℚ) by
      calc _ = (CK.relIndex H : ℚ) * ((p : ℚ) * (Nat.card H : ℚ) * relCommProb H K) := by ring
        _ ≤ (CK.relIndex H : ℚ) * ((Nat.card H : ℚ) + ((p : ℚ) - 1) * (Nat.card ↥CHK : ℚ)) := by
            gcongr
        _ = ((CK.relIndex H : ℚ) + ((p : ℚ) - 1)) * (Nat.card H : ℚ) := by
            linear_combination ((p : ℚ) - 1) * hrel_mul]
  have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
  have hr_ne : (CK.relIndex H : ℚ) ≠ 0 := hr_pos.ne'
  have hrhs : 1 / (p : ℚ) + ((p : ℚ) - 1) / ((p : ℚ) * (CK.relIndex H : ℚ)) =
      ((CK.relIndex H : ℚ) + ((p : ℚ) - 1)) / ((p : ℚ) * (CK.relIndex H : ℚ)) := by field_simp
  exact hprob.trans (hrhs ▸ (le_div_iff₀ (mul_pos hp_pos hr_pos)).mpr hcancelH)

private lemma nontrivial_of_commutator_ne_bot {G : Type*} [Group G] {H K : Subgroup G}
    (hcomm : ⁅H, K⁆ ≠ ⊥) : Nontrivial G := by
  by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
  exact hcomm ((Subgroup.eq_bot_iff_forall _).mpr fun x _ ↦ Subsingleton.elim x 1)

private lemma minFac_le_relIndex_centralizer_of_commutator_ne_bot {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hcomm : ⁅H, K⁆ ≠ ⊥) :
    (Nat.card G).minFac ≤ (Subgroup.centralizer (K : Set G)).relIndex H := by
  have hnot_le : ¬ H ≤ Subgroup.centralizer (K : Set G) := by
    rwa [← Subgroup.commutator_eq_bot_iff_le_centralizer]
  have hne1 := mt Subgroup.relIndex_eq_one.mp hnot_le
  have hpos : 0 < (Subgroup.centralizer (K : Set G)).relIndex H :=
    Nat.pos_of_ne_zero (relIndex_ne_zero_of_finite _ _)
  exact Nat.minFac_le_of_dvd (by omega)
    ((Subgroup.relIndex_dvd_card (H := Subgroup.centralizer (K : Set G)) (K := H)).trans
      (Subgroup.card_subgroup_dvd_card H))

/-- Das–Nath `(2p - 1) / p^2` upper bound at `(n, m) = (1, 1)` whenever `⁅H, K⁆ ≠ ⊥`. -/
theorem relCommProbAt_one_one_le_two_mul_minFac_sub_one_div_sq {G : Type*} [Group G] [Finite G]
    (g : G) {H K : Subgroup G} (hcomm : ⁅H, K⁆ ≠ ⊥) :
    let p := (Nat.card G).minFac
    relCommProbAt g 1 1 H K ≤ (2 * (p : ℚ) - 1) / (p : ℚ) ^ 2 := by
  have hnt : Nontrivial G := nontrivial_of_commutator_ne_bot hcomm
  have hp_prime := Nat.minFac_prime (Finite.one_lt_card (α := G)).ne'
  have hp_pos : (0 : ℚ) < (Nat.card G).minFac := Nat.cast_pos.mpr hp_prime.pos
  have hp_ge1 : (1 : ℚ) ≤ (Nat.card G).minFac := by exact_mod_cast hp_prime.one_lt.le
  have hidx_rat : ((Nat.card G).minFac : ℚ) ≤
      ((Subgroup.centralizer (K : Set G)).relIndex H : ℚ) :=
    Nat.cast_le.mpr (minFac_le_relIndex_centralizer_of_commutator_ne_bot hcomm)
  have hstep : 1 / ((Nat.card G).minFac : ℚ) + (((Nat.card G).minFac : ℚ) - 1) /
        (((Nat.card G).minFac : ℚ) * ((Subgroup.centralizer (K : Set G)).relIndex H : ℚ)) ≤
      1 / ((Nat.card G).minFac : ℚ) + (((Nat.card G).minFac : ℚ) - 1) /
        (((Nat.card G).minFac : ℚ) * ((Nat.card G).minFac : ℚ)) := by gcongr
  have hp_ne : ((Nat.card G).minFac : ℚ) ≠ 0 := hp_pos.ne'
  exact (@relCommProbAt_one_one_le_inv_minFac_add G _ _ hnt g H K).trans
    (hstep.trans_eq (by field_simp; ring))

/-- Universal `3 / 4` upper bound at `(n, m) = (1, 1)` whenever `⁅H, K⁆ ≠ ⊥`. -/
theorem relCommProbAt_one_one_le_three_fourths {G : Type*} [Group G] [Finite G]
    (g : G) {H K : Subgroup G} (hcomm : ⁅H, K⁆ ≠ ⊥) :
    relCommProbAt g 1 1 H K ≤ 3 / 4 := by
  have hnt : Nontrivial G := nontrivial_of_commutator_ne_bot hcomm
  have hp2 : (2 : ℚ) ≤ (Nat.card G).minFac := by
    exact_mod_cast (Nat.minFac_prime (Finite.one_lt_card (α := G)).ne').two_le
  exact (relCommProbAt_one_one_le_two_mul_minFac_sub_one_div_sq g hcomm).trans
    (by rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by norm_num)]; nlinarith)

/-- Printed smallest-prime upper bound at `(n, m) = (1, 1)` whenever `⁅H, K⁆ ≠ ⊥`. -/
theorem relCommProbAt_one_one_le_minFac_bound {G : Type*} [Group G] [Finite G]
    (g : G) {H K : Subgroup G} (hcomm : ⁅H, K⁆ ≠ ⊥) :
    let p := (Nat.card G).minFac
    relCommProbAt g 1 1 H K ≤ (2 * (p : ℚ) ^ 1 + (p : ℚ) - 2) / (p : ℚ) ^ (1 + 1) := by
  have hnt : Nontrivial G := nontrivial_of_commutator_ne_bot hcomm
  have hp2 : (2 : ℚ) ≤ (Nat.card G).minFac := by
    exact_mod_cast (Nat.minFac_prime (Finite.one_lt_card (α := G)).ne').two_le
  refine (relCommProbAt_one_one_le_two_mul_minFac_sub_one_div_sq g hcomm).trans ?_
  rw [pow_one, show (1 + 1 : ℕ) = 2 by rfl]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Repaired structural index restriction: whenever `1 / p < relCommProbAt g 1 1 H K`,
`|H : C_H(K)| ≤ (p - 1) / (p * relCommProbAt g 1 1 H K - 1)`. -/
theorem relIndex_centralizer_le_of_one_div_minFac_lt {G : Type*} [Group G] [Finite G]
    [Nontrivial G] (g : G) {H K : Subgroup G}
    (hgt : 1 / ((Nat.card G).minFac : ℚ) < relCommProbAt g 1 1 H K) :
    (((Subgroup.centralizer (K : Set G)).relIndex H : ℕ) : ℚ) ≤
      (((Nat.card G).minFac : ℚ) - 1) /
        ((Nat.card G).minFac * relCommProbAt g 1 1 H K - 1) := by
  let p := (Nat.card G).minFac
  have hp_pos : (0 : ℚ) < p :=
    Nat.cast_pos.mpr (Nat.minFac_prime (Finite.one_lt_card (α := G)).ne').pos
  have hr_pos : (0 : ℚ) < (Subgroup.centralizer (K : Set G)).relIndex H :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (relIndex_ne_zero_of_finite _ _))
  have hbound := relCommProbAt_one_one_le_inv_minFac_add g H K
  have hdiff_pos : 0 < (p : ℚ) * relCommProbAt g 1 1 H K - 1 := by
    have h1 : 1 < (p : ℚ) * relCommProbAt g 1 1 H K := by
      simpa only [mul_comm] using (div_lt_iff₀ hp_pos).mp hgt
    linarith
  have hsub : (p : ℚ) * relCommProbAt g 1 1 H K - 1 ≤
      ((p : ℚ) - 1) / ((Subgroup.centralizer (K : Set G)).relIndex H : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_left hbound hp_pos.le
    have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
    have hsimp : (p : ℚ) * (1 / (p : ℚ) +
        ((p : ℚ) - 1) / ((p : ℚ) * ((Subgroup.centralizer (K : Set G)).relIndex H : ℚ))) =
        1 + ((p : ℚ) - 1) / ((Subgroup.centralizer (K : Set G)).relIndex H : ℚ) := by field_simp
    linarith
  exact (le_div_iff₀ hdiff_pos).mpr
    ((mul_le_mul_of_nonneg_left hsub hr_pos.le).trans_eq (mul_div_cancel₀ _ hr_pos.ne'))

/-- Sharp extremum rigidity at `(n, m) = (1, 1)`: if `⁅H, K⁆ ≠ ⊥` and
`relCommProbAt g 1 1 H K = (2 * p - 1) / p ^ 2`, then
`(Subgroup.centralizer (K : Set G)).relIndex H = (Nat.card G).minFac`. -/
theorem relIndex_centralizer_eq_minFac_of_relCommProbAt_eq {G : Type*} [Group G] [Finite G]
    (g : G) {H K : Subgroup G} (hcomm : ⁅H, K⁆ ≠ ⊥)
    (heq : relCommProbAt g 1 1 H K =
      (2 * ((Nat.card G).minFac : ℚ) - 1) / ((Nat.card G).minFac : ℚ) ^ 2) :
    (Subgroup.centralizer (K : Set G)).relIndex H = (Nat.card G).minFac := by
  have hnt : Nontrivial G := nontrivial_of_commutator_ne_bot hcomm
  have hp2 : (2 : ℚ) ≤ (Nat.card G).minFac := by
    exact_mod_cast (Nat.minFac_prime (Finite.one_lt_card (α := G)).ne').two_le
  have hp_pos : (0 : ℚ) < (Nat.card G).minFac := by linarith
  have hgt : 1 / ((Nat.card G).minFac : ℚ) < relCommProbAt g 1 1 H K := by
    rw [heq, div_lt_div_iff₀ hp_pos (sq_pos_of_pos hp_pos)]; nlinarith
  have hle_rat := @relIndex_centralizer_le_of_one_div_minFac_lt G _ _ hnt g H K hgt
  rw [heq] at hle_rat
  have hp_ne : ((Nat.card G).minFac : ℚ) ≠ 0 := hp_pos.ne'
  have hsub_ne : ((Nat.card G).minFac : ℚ) - 1 ≠ 0 := by linarith
  rw [show ((Nat.card G).minFac : ℚ) * ((2 * ((Nat.card G).minFac : ℚ) - 1) /
      ((Nat.card G).minFac : ℚ) ^ 2) - 1 =
      (((Nat.card G).minFac : ℚ) - 1) / ((Nat.card G).minFac : ℚ) by field_simp; ring,
    div_div_eq_mul_div, mul_div_cancel_left₀ _ hsub_ne] at hle_rat
  exact Nat.le_antisymm (by exact_mod_cast hle_rat)
    (minFac_le_relIndex_centralizer_of_commutator_ne_bot hcomm)

end MinFacBounds

/-! ### Finite-group counterexamples and non-degenerate witness -/

section CounterexamplesAndWitnesses

open DihedralGroup

private lemma d3_natCard_top : Nat.card ↥(⊤ : Subgroup (DihedralGroup 3)) = 6 := by
  rw [Nat.card_congr Subgroup.topEquiv.toEquiv, DihedralGroup.nat_card]

private lemma d3_minFac : (Nat.card (DihedralGroup 3)).minFac = 2 := by
  rw [DihedralGroup.nat_card, show 2 * 3 = 6 by rfl]
  have h2 : 2 ≤ (6 : ℕ).minFac := (Nat.minFac_prime (by decide)).two_le
  have hle : (6 : ℕ).minFac ≤ 2 := Nat.minFac_le_of_dvd (by decide) (by decide)
  omega

private lemma d3_subgroup_ne_top {H : Subgroup (DihedralGroup 3)} (hlt : Nat.card H < 6) :
    H ≠ ⊤ := fun htop ↦ by
  have h := congrArg (fun S : Subgroup (DihedralGroup 3) ↦ Nat.card S) htop
  rw [d3_natCard_top] at h; omega

private lemma d3_comm_sr0_r1 : ⁅sr (0 : ZMod 3), r (1 : ZMod 3)⁆ = r (1 : ZMod 3) := by
  simp only [commutatorElement_def, inv_sr, inv_r, sr_mul_r, sr_mul_sr, r_mul_r]; decide

private lemma d3_comm_sr0_sr1 : ⁅sr (0 : ZMod 3), sr (1 : ZMod 3)⁆ = r (2 : ZMod 3) := by
  simp only [commutatorElement_def, inv_sr, sr_mul_sr]; decide

private lemma d3_comm_ne_bot_of_sr0_r1 {H K : Subgroup (DihedralGroup 3)}
    (hsr : sr (0 : ZMod 3) ∈ H) (hr : r (1 : ZMod 3) ∈ K) : ⁅H, K⁆ ≠ ⊥ := fun hbot ↦ by
  have hmem : ⁅sr (0 : ZMod 3), r (1 : ZMod 3)⁆ ∈ ⁅H, K⁆ :=
    Subgroup.commutator_mem_commutator hsr hr
  rw [hbot, Subgroup.mem_bot, d3_comm_sr0_r1] at hmem
  exact absurd (r.inj (hmem.trans r_zero.symm)) (by decide)

private lemma d3_mem_zpowers_r_one_iff (g : DihedralGroup 3) :
    g ∈ Subgroup.zpowers (r (1 : ZMod 3)) ↔ ∃ i : ZMod 3, g = r i :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨(1 : ZMod 3) * k, by rw [← hk]; dsimp only; rw [r_zpow]⟩,
   fun ⟨i, hi⟩ ↦ ⟨(i.val : ℤ), by dsimp only; rw [zpow_natCast, r_pow, one_mul,
     ZMod.natCast_zmod_val, hi]⟩⟩

private lemma d3_natCard_zpowers_r_one : Nat.card ↥(Subgroup.zpowers (r (1 : ZMod 3))) = 3 := by
  rw [Nat.card_zpowers, orderOf_r_one]

private lemma d3_mem_zpowers_sr_iff (j : ZMod 3) (g : DihedralGroup 3) :
    g ∈ Subgroup.zpowers (sr j) ↔ g = 1 ∨ g = sr j := by
  have hsq : sr j * sr j = 1 := sr_mul_self j
  constructor
  · rintro ⟨k, rfl⟩
    have h2 : sr j ^ (2 : ℤ) = 1 := by simp [sq, hsq]
    obtain ⟨q, rfl | rfl⟩ : ∃ q : ℤ, k = 2 * q ∨ k = 2 * q + 1 := ⟨k / 2, by omega⟩
    · exact Or.inl (by simp [zpow_mul, h2])
    · exact Or.inr (by simp [zpow_add, zpow_mul, h2])
  · rintro (rfl | rfl) <;> [exact Subgroup.one_mem _; exact Subgroup.mem_zpowers _]

private lemma d3_natCard_zpowers_sr (j : ZMod 3) :
    Nat.card ↥(Subgroup.zpowers (sr j)) = 2 := by rw [Nat.card_zpowers, orderOf_sr]

private lemma d3_zpowers_sr_nontrivial (j : ZMod 3) : Nontrivial (Subgroup.zpowers (sr j)) :=
  Finite.one_lt_card_iff_nontrivial.mp (by rw [d3_natCard_zpowers_sr j]; decide)

private lemma d3_zpowers_r_one_nontrivial : Nontrivial (Subgroup.zpowers (r (1 : ZMod 3))) :=
  Finite.one_lt_card_iff_nontrivial.mp (by rw [d3_natCard_zpowers_r_one]; decide)

private lemma d3_zpowers_r_one_normal : (Subgroup.zpowers (r (1 : ZMod 3))).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (d3_mem_zpowers_r_one_iff n).mp hn
  rcases g with j | j
  · exact (d3_mem_zpowers_r_one_iff _).mpr ⟨i, by simp [r_mul_r, inv_r]⟩
  · exact (d3_mem_zpowers_r_one_iff _).mpr ⟨-i, by simp [sr_mul_r, sr_mul_sr, inv_sr]⟩

private lemma d3_commutator_mem_zpowers_r_one (x y : DihedralGroup 3) :
    ⁅x, y⁆ ∈ Subgroup.zpowers (r (1 : ZMod 3)) := by
  rw [d3_mem_zpowers_r_one_iff]; rcases x with i | i <;> rcases y with j | j
  · exact ⟨0, by simp [commutatorElement_def]⟩
  · exact ⟨i + i, by simp [commutatorElement_def]; ring_nf⟩
  · exact ⟨-j - j, by simp [commutatorElement_def]; ring_nf⟩
  · exact ⟨j - i + (j - i), by simp [commutatorElement_def]; ring_nf⟩

private lemma d3_centralizer_sr (i : ZMod 3) :
    Subgroup.centralizer ({sr i} : Set (DihedralGroup 3)) = Subgroup.zpowers (sr i) := by
  ext g; rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, Subgroup.mem_zpowers_iff]
  constructor
  · intro h; rcases g with j | j
    · simp only [sr_mul_r, r_mul_sr, sr.injEq] at h
      obtain rfl : j = 0 := (by decide : ∀ a b : ZMod 3, a - b = a + b → b = 0) i j h
      exact ⟨0, by simp [r_zero]⟩
    · simp only [sr_mul_sr, r.injEq] at h
      obtain rfl : j = i := (by decide : ∀ a b : ZMod 3, a - b = b - a → b = a) i j h
      exact ⟨1, by simp⟩
  · rintro ⟨k, rfl⟩; exact (Commute.zpow_left rfl k).eq

private lemma d3_relCommProbAt_one_sr_zero_top :
    relCommProbAt (1 : DihedralGroup 3) 1 1 (Subgroup.zpowers (sr (0 : ZMod 3))) ⊤ =
      2 / 3 := by
  classical
  let H := Subgroup.zpowers (sr (0 : ZMod 3))
  rw [relCommProbAt_one_one_top, finsum_eq_sum_of_fintype]
  let heqv : H ≃ Bool :=
    ⟨fun x ↦ decide ((x : DihedralGroup 3) = 1),
     fun b ↦ if b then ⟨1, Subgroup.one_mem _⟩ else ⟨sr 0, Subgroup.mem_zpowers _⟩,
     fun x ↦ by
       rcases (d3_mem_zpowers_sr_iff 0 (x : DihedralGroup 3)).mp x.2 with h | h
       · simp only [h, decide_true, ↓reduceIte]; exact Subtype.ext h.symm
       · have hne : sr (0 : ZMod 3) ≠ 1 := by simp [← r_zero]
         simp only [h, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
         exact Subtype.ext h.symm,
     fun b ↦ by cases b <;> simp [← r_zero]⟩
  rw [Fintype.sum_equiv heqv _ (fun b ↦ (∑ᶠ (_ : (1 : DihedralGroup 3)⁻¹ *
        ((heqv.symm b : H) : DihedralGroup 3) ∈
        (ConjClasses.mk ((heqv.symm b : H) : DihedralGroup 3)).carrier),
      (Nat.card ↥(Subgroup.centralizer {((heqv.symm b : H) : DihedralGroup 3)}) : ℚ)))
    (fun _ ↦ by simp)]
  have hm1 : (1 : DihedralGroup 3)⁻¹ * 1 ∈ (ConjClasses.mk (1 : DihedralGroup 3)).carrier := by
    rw [inv_one, one_mul]; exact ConjClasses.mem_carrier_mk
  have hm2 : (1 : DihedralGroup 3)⁻¹ * sr (0 : ZMod 3) ∈
      (ConjClasses.mk (sr (0 : ZMod 3))).carrier := by
    rw [inv_one, one_mul]; exact ConjClasses.mem_carrier_mk
  rw [Fintype.sum_bool, d3_natCard_zpowers_sr, DihedralGroup.nat_card,
    show ((heqv.symm true : H) : DihedralGroup 3) = 1 by dsimp only [heqv]; simp,
    show ((heqv.symm false : H) : DihedralGroup 3) = sr 0 by dsimp only [heqv]; simp]
  simp_rw [eq_true hm1, eq_true hm2, finsum_true, centralizer_one_eq_top, d3_natCard_top,
    d3_centralizer_sr, d3_natCard_zpowers_sr]; norm_num

/-- On `DihedralGroup 3` with proper nontrivial subgroups `H = K = ⟨sr 0⟩` and `g = r 1`,
`relCommProbAt g 1 1 H K = 0 < relCommProbAt g 1 1 ⊤ ⊤`, refuting unscaled ambient-to-subgroup
dominance for target `g ≠ 1`. -/
theorem exists_relCommProbAt_top_top_gt_subgroup_three :
    ∃ H K : Subgroup (DihedralGroup 3), ∃ g : DihedralGroup 3,
      Nontrivial H ∧ Nontrivial K ∧ H ≠ ⊤ ∧ K ≠ ⊤ ∧
      relCommProbAt g 1 1 H K = 0 ∧ 0 < relCommProbAt g 1 1 ⊤ ⊤ ∧
      ¬ (relCommProbAt g 1 1 ⊤ ⊤ ≤ relCommProbAt g 1 1 H K) := by
  let H := Subgroup.zpowers (sr (0 : ZMod 3))
  let g := r (1 : ZMod 3)
  have hne_top : H ≠ ⊤ := d3_subgroup_ne_top (by rw [d3_natCard_zpowers_sr]; decide)
  have hzero : relCommProbAt g 1 1 H H = 0 := by
    rw [relCommProbAt_eq_zero_iff]; rintro ⟨x, y, hxy⟩
    rw [iteratedTupleComm_one_one] at hxy
    have h1 : ⁅(x 0 : DihedralGroup 3), (y 0 : DihedralGroup 3)⁆ = 1 := by
      rcases (d3_mem_zpowers_sr_iff 0 (x 0 : DihedralGroup 3)).mp (x 0).2 with hx | hx <;>
        rcases (d3_mem_zpowers_sr_iff 0 (y 0 : DihedralGroup 3)).mp (y 0).2 with hy | hy <;>
        simp [hx, hy]
    rw [h1] at hxy; exact absurd (r.inj (by simpa only [← r_zero] using hxy.symm)) (by decide)
  have hpos : 0 < relCommProbAt g 1 1 ⊤ ⊤ := by
    refine lt_of_le_of_ne (relCommProbAt_nonneg g 1 1 ⊤ ⊤) fun h0 ↦ ?_
    rw [eq_comm, relCommProbAt_eq_zero_iff] at h0
    exact h0 ⟨fun _ ↦ ⟨sr 0, trivial⟩, fun _ ↦ ⟨r 1, trivial⟩,
      by rw [iteratedTupleComm_one_one]; exact d3_comm_sr0_r1⟩
  exact ⟨H, H, g, d3_zpowers_sr_nontrivial 0, d3_zpowers_sr_nontrivial 0, hne_top, hne_top,
    hzero, hpos, by linarith⟩

/-- On `DihedralGroup 3` with proper nontrivial subgroups `H = K = ⟨sr 0⟩`,
`relCommProbAt 1 1 1 H K = 1` whereas `relCommProbAt 1 1 1 H ⊤ = 2 / 3`, refuting unscaled
right-ambient monotonicity at `g = 1`. -/
theorem exists_relCommProbAt_one_gt_right_top_three :
    ∃ H K : Subgroup (DihedralGroup 3),
      Nontrivial H ∧ Nontrivial K ∧ H ≠ ⊤ ∧ K ≠ ⊤ ∧
      relCommProbAt (1 : DihedralGroup 3) 1 1 H K = 1 ∧
      relCommProbAt (1 : DihedralGroup 3) 1 1 H ⊤ = 2 / 3 ∧
      ¬ (relCommProbAt (1 : DihedralGroup 3) 1 1 H K ≤
        relCommProbAt (1 : DihedralGroup 3) 1 1 H ⊤) := by
  let H := Subgroup.zpowers (sr (0 : ZMod 3))
  have hne_top : H ≠ ⊤ := d3_subgroup_ne_top (by rw [d3_natCard_zpowers_sr]; decide)
  have hHH : relCommProbAt (1 : DihedralGroup 3) 1 1 H H = 1 := by
    rw [relCommProbAt_one_eq_one_iff_forall]
    intro x y; rw [iteratedTupleComm_one_one]
    rcases (d3_mem_zpowers_sr_iff 0 (x 0 : DihedralGroup 3)).mp (x 0).2 with hx | hx <;>
      rcases (d3_mem_zpowers_sr_iff 0 (y 0 : DihedralGroup 3)).mp (y 0).2 with hy | hy <;>
      simp [hx, hy]
  refine ⟨H, H, d3_zpowers_sr_nontrivial 0, d3_zpowers_sr_nontrivial 0, hne_top, hne_top,
    hHH, d3_relCommProbAt_one_sr_zero_top, ?_⟩
  rw [hHH, d3_relCommProbAt_one_sr_zero_top]; norm_num

/-- On centerless `DihedralGroup 3`, with `H = ⟨sr 0⟩` and `K = ⊤`, `⁅H, K⁆ ≠ ⊥` and
`relCommProbAt 1 1 1 H K = 2 / 3 > 1 / 2`, refuting the unscaled centerless bound `(2^n - 1)/2^n`
on proper subgroups. -/
theorem exists_relCommProbAt_gt_of_center_eq_bot_three :
    Subgroup.center (DihedralGroup 3) = ⊥ ∧
      ∃ H K : Subgroup (DihedralGroup 3),
        Nontrivial H ∧ Nontrivial K ∧ ⁅H, K⁆ ≠ ⊥ ∧
        relCommProbAt (1 : DihedralGroup 3) 1 1 H K = 2 / 3 ∧
        ((2 ^ 1 - 1 : ℚ) / 2 ^ 1) < relCommProbAt (1 : DihedralGroup 3) 1 1 H K ∧
        ¬ (relCommProbAt (1 : DihedralGroup 3) 1 1 H K ≤ (2 ^ 1 - 1 : ℚ) / 2 ^ 1) := by
  let H := Subgroup.zpowers (sr (0 : ZMod 3))
  let K : Subgroup (DihedralGroup 3) := ⊤
  have hK_nt : Nontrivial K :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [d3_natCard_top]; decide)
  refine ⟨center_eq_bot_of_odd_ne_one (by decide) (by decide), H, K,
    d3_zpowers_sr_nontrivial 0, hK_nt, d3_comm_ne_bot_of_sr0_r1 (Subgroup.mem_zpowers _) trivial,
    d3_relCommProbAt_one_sr_zero_top, ?_, ?_⟩ <;>
    [rw [d3_relCommProbAt_one_sr_zero_top]; rw [d3_relCommProbAt_one_sr_zero_top]] <;> norm_num

/-- On `DihedralGroup 3` with `H = K = ⊤` and non-identity target `g = sr 0`,
`relCommProbAt (sr 0) 1 1 ⊤ ⊤ = 0 < 1 / 9`, refuting the smallest-prime lower bound formula when
`g ≠ 1`. -/
theorem exists_relCommProbAt_lt_printed_lower_bound_three :
    ∃ g : DihedralGroup 3, g ≠ 1 ∧
      let p := (Nat.card (DihedralGroup 3)).minFac
      let H : Subgroup (DihedralGroup 3) := ⊤
      let K : Subgroup (DihedralGroup 3) := ⊤
      ⁅H, K⁆ ≠ ⊥ ∧ relCommProbAt g 1 1 H K = 0 ∧
      ((1 - (p : ℚ)) * (Nat.card ↥(trivialCentralizerTuples 1 H K) : ℚ) +
          (p : ℚ) * (Nat.card H : ℚ) ^ 1) / ((Nat.card H : ℚ) ^ 1 * (Nat.card K : ℚ) ^ 1) -
        ((Nat.card K : ℚ) + (p : ℚ)) *
          (Nat.card ↥(H ⊓ Subgroup.centralizer (K : Set (DihedralGroup 3))) : ℚ) ^ 1 /
          ((Nat.card H : ℚ) ^ 1 * (Nat.card K : ℚ) ^ 1) = 1 / 9 ∧
      ¬ (((1 - (p : ℚ)) * (Nat.card ↥(trivialCentralizerTuples 1 H K) : ℚ) +
            (p : ℚ) * (Nat.card H : ℚ) ^ 1) / ((Nat.card H : ℚ) ^ 1 * (Nat.card K : ℚ) ^ 1) -
          ((Nat.card K : ℚ) + (p : ℚ)) *
            (Nat.card ↥(H ⊓ Subgroup.centralizer (K : Set (DihedralGroup 3))) : ℚ) ^ 1 /
            ((Nat.card H : ℚ) ^ 1 * (Nat.card K : ℚ) ^ 1) ≤
          relCommProbAt g 1 1 H K) := by
  let H : Subgroup (DihedralGroup 3) := ⊤
  let K : Subgroup (DihedralGroup 3) := ⊤
  have hzero : relCommProbAt (sr (0 : ZMod 3)) 1 1 H K = 0 := by
    rw [relCommProbAt_eq_zero_iff]; rintro ⟨x, y, hxy⟩
    rw [iteratedTupleComm_one_one] at hxy
    obtain ⟨i, hi⟩ := (d3_mem_zpowers_r_one_iff _).mp
      (d3_commutator_mem_zpowers_r_one (x 0 : DihedralGroup 3) (y 0 : DihedralGroup 3))
    rw [hxy] at hi; cases hi
  have hY : Nat.card ↥(trivialCentralizerTuples 1 H K) = 0 :=
    Nat.card_eq_zero.mpr (Or.inl ((isEmpty_subtype _).2 fun x hx ↦ by
      rw [mem_trivialCentralizerTuples_succ_iff, Group.leftIteratedComm_zero, top_inf_eq,
        Subgroup.eq_bot_iff_forall] at hx
      have h1 := hx (x 0 : DihedralGroup 3) (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
      rcases hx0 : (x 0 : DihedralGroup 3) with i | i
      · rw [hx0] at h1; obtain rfl : i = 0 := r.inj (h1.trans r_zero.symm)
        exact absurd (r.inj ((hx (r 1) (Subgroup.mem_centralizer_singleton_iff.mpr
          (by rw [hx0, r_zero]; simp))).trans r_zero.symm)) (by decide)
      · rw [hx0] at h1; exact absurd h1 (by simp [← r_zero])))
  have hCHK : Nat.card ↥(H ⊓ Subgroup.centralizer (K : Set (DihedralGroup 3))) = 1 := by
    have heq : H ⊓ Subgroup.centralizer (K : Set (DihedralGroup 3)) =
        Subgroup.center (DihedralGroup 3) := by
      ext x; simp only [H, K, Subgroup.mem_inf, Subgroup.mem_top, true_and,
        Subgroup.mem_centralizer_iff, Subgroup.mem_center_iff]
      exact ⟨fun h g ↦ h g trivial, fun h g _ ↦ h g⟩
    rw [heq, center_eq_bot_of_odd_ne_one (by decide) (by decide), Nat.card_unique]
  refine ⟨sr 0, by simp [← r_zero], d3_comm_ne_bot_of_sr0_r1 trivial trivial, hzero, ?_, ?_⟩ <;>
    [skip; rw [hzero]] <;> rw [d3_minFac, hY, hCHK, d3_natCard_top] <;> norm_num

/-- On `DihedralGroup 3` with `H = K = ⊤` at `(n, m) = (1, 2)`, `bipartiteIteratedComm 1 2 ⊤ ⊤ ≠ ⊥`
and `relCommProbAt 1 1 2 ⊤ ⊤ = 3 / 4 > 1 / 2`, refuting the `(2p^n + p - 2) / p^(n + m)` upper
bound when `m ≥ 2`. -/
theorem exists_relCommProbAt_one_one_two_gt_printed_bound_three :
    let p := (Nat.card (DihedralGroup 3)).minFac
    let H : Subgroup (DihedralGroup 3) := ⊤
    let K : Subgroup (DihedralGroup 3) := ⊤
    bipartiteIteratedComm 1 2 H K ≠ ⊥ ∧
      relCommProbAt (1 : DihedralGroup 3) 1 2 H K = 3 / 4 ∧
      (2 * (p : ℚ) ^ 1 + (p : ℚ) - 2) / (p : ℚ) ^ (1 + 2) = 1 / 2 ∧
      ¬ (relCommProbAt (1 : DihedralGroup 3) 1 2 H K ≤
        (2 * (p : ℚ) ^ 1 + (p : ℚ) - 2) / (p : ℚ) ^ (1 + 2)) := by
  let H : Subgroup (DihedralGroup 3) := ⊤
  let K : Subgroup (DihedralGroup 3) := ⊤
  have hcomm_ne : bipartiteIteratedComm 1 2 H K ≠ ⊥ := fun hbot ↦ by
    have hmem : ⁅⁅sr (0 : ZMod 3), r (1 : ZMod 3)⁆, sr (0 : ZMod 3)⁆ ∈
        bipartiteIteratedComm 1 2 H K := by
      rw [bipartiteIteratedComm_succ_succ_right, bipartiteIteratedComm_one_one]
      exact Subgroup.commutator_mem_commutator
        (Subgroup.commutator_mem_commutator trivial trivial) trivial
    rw [hbot, Subgroup.mem_bot, d3_comm_sr0_r1] at hmem
    have hval : ⁅r (1 : ZMod 3), sr (0 : ZMod 3)⁆ = r (2 : ZMod 3) := by
      rw [← commutatorElement_inv, d3_comm_sr0_r1, inv_r]; decide
    rw [hval] at hmem; exact absurd (r.inj (hmem.trans r_zero.symm)) (by decide)
  have hprob := relCommProbAt_one_one_two_top_top_three
  refine ⟨hcomm_ne, hprob, ?_, ?_⟩ <;> [skip; rw [hprob]] <;> rw [d3_minFac] <;> norm_num

/-- On `DihedralGroup 3` with `n = 2`, `m = 1`, `H = ⟨r 1⟩`, and `K = ⊤`, `⁅H, K⁆ ≠ ⊥` and
`relCommProbAt 1 2 1 H K = (2 * p^2 + p - 2) / p^3 = 1`, yet `|H : C_H(K)| = 3 > 0`, refuting
both the pre-root rational and real `n`-th root forms of the printed index bound. -/
theorem exists_relIndex_centralizer_gt_printed_bound_three :
    ∃ H K : Subgroup (DihedralGroup 3),
      Nontrivial H ∧ Nontrivial K ∧ ⁅H, K⁆ ≠ ⊥ ∧
      let p := (Nat.card (DihedralGroup 3)).minFac
      let n : ℕ := 2
      let m : ℕ := 1
      relCommProbAt (1 : DihedralGroup 3) n m H K =
        (2 * (p : ℚ) ^ n + (p : ℚ) - 2) / (p : ℚ) ^ (m + n) ∧
      ¬ ((((Subgroup.centralizer (K : Set (DihedralGroup 3))).relIndex H : ℕ) : ℚ) ^ n ≤
          ((p : ℚ) ^ (n + 1) - (p : ℚ) ^ 3 - (p : ℚ) ^ 2 / 2 + (p : ℚ)) /
            (2 * (p : ℚ) ^ 2 + (p : ℚ) - 2)) ∧
      ¬ ((((Subgroup.centralizer (K : Set (DihedralGroup 3))).relIndex H : ℕ) : ℝ) ≤
          (((p : ℝ) ^ (n + 1) - (p : ℝ) ^ 3 - (p : ℝ) ^ 2 / 2 + (p : ℝ)) /
            (2 * (p : ℝ) ^ 2 + (p : ℝ) - 2)) ^ ((1 : ℝ) / n)) := by
  let H := Subgroup.zpowers (r (1 : ZMod 3))
  let K : Subgroup (DihedralGroup 3) := ⊤
  have hK_nt : Nontrivial K :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [d3_natCard_top]; decide)
  have hcomm_ne : ⁅H, K⁆ ≠ ⊥ := fun hbot ↦ by
    have hmem : ⁅r (1 : ZMod 3), sr (0 : ZMod 3)⁆ ∈ ⁅H, K⁆ :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_zpowers _) trivial
    rw [hbot, Subgroup.mem_bot, ← commutatorElement_inv, d3_comm_sr0_r1, inv_r] at hmem
    exact absurd (r.inj (by simpa only [← r_zero] using hmem.symm)) (by decide)
  have hprob : relCommProbAt (1 : DihedralGroup 3) 2 1 H K = 1 := by
    rw [relCommProbAt_one_eq_one_iff_forall]; intro x y
    rw [iteratedTupleComm_succ, iteratedCommRight_one, Group.leftIteratedComm_one]
    obtain ⟨i, hi⟩ := (d3_mem_zpowers_r_one_iff _).mp (x 0).2
    obtain ⟨j, hj⟩ := (d3_mem_zpowers_r_one_iff _).mp (x 1).2
    rw [show ⁅(x 0 : DihedralGroup 3), (x 1 : DihedralGroup 3)⁆ = 1 by
      rw [hi, hj]; simp [commutatorElement_def, r_mul_r], commutatorElement_one_left]
  have hbot : H ⊓ Subgroup.centralizer (K : Set (DihedralGroup 3)) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]; intro x ⟨_, hxK⟩
    have hxZ : x ∈ Subgroup.center (DihedralGroup 3) :=
      Subgroup.mem_center_iff.mpr fun g ↦ Subgroup.mem_centralizer_iff.mp hxK g trivial
    rwa [center_eq_bot_of_odd_ne_one (by decide) (by decide), Subgroup.mem_bot] at hxZ
  have hidx : (Subgroup.centralizer (K : Set (DihedralGroup 3))).relIndex H = 3 := by
    have hmul := Subgroup.relIndex_mul_card
      (H := Subgroup.centralizer (K : Set (DihedralGroup 3))) (K := H)
    rw [inf_comm, hbot, Nat.card_unique, mul_one, d3_natCard_zpowers_r_one] at hmul; exact hmul
  refine ⟨H, K, d3_zpowers_r_one_nontrivial, hK_nt, hcomm_ne, ?_, ?_, ?_⟩
  · rw [hprob, d3_minFac]; norm_num
  · rw [hidx, d3_minFac]; norm_num
  · rw [hidx, d3_minFac]
    rw [show (((2 : ℕ) : ℝ) ^ (2 + 1) - ((2 : ℕ) : ℝ) ^ 3 - ((2 : ℕ) : ℝ) ^ 2 / 2 +
        ((2 : ℕ) : ℝ)) / (2 * ((2 : ℕ) : ℝ) ^ 2 + ((2 : ℕ) : ℝ) - 2) = 0 by norm_num,
      Real.zero_rpow (by norm_num)]; norm_num

/-- Non-degenerate intended-domain joint witness on `DihedralGroup 3`: proper nontrivial
non-commuting subgroups `H' = ⟨sr 0⟩` and `K' = ⟨sr 1⟩` simultaneously inhabit the centerless,
trivial-centralizer, and Das–Nath extremum hypotheses (`relCommProbAt 1 1 1 H' K' = 3 / 4` and
`relIndex = 2 = minFac`), while `H' = ⟨sr 0⟩` and normal `K = ⟨r 1⟩` achieve `2 / 3 < 3 / 4`. -/
theorem bounds_extremum_witness_three :
    Nontrivial (DihedralGroup 3) ∧ Subgroup.center (DihedralGroup 3) = ⊥ ∧
      (Nat.card (DihedralGroup 3)).minFac = 2 ∧
      ∃ H K K' : Subgroup (DihedralGroup 3),
        Nontrivial H ∧ Nontrivial K ∧ Nontrivial K' ∧
        H ≠ ⊤ ∧ K ≠ ⊤ ∧ K' ≠ ⊤ ∧ K.Normal ∧ ⁅H, K⁆ ≠ ⊥ ∧ ⁅H, K'⁆ ≠ ⊥ ∧
        relCommProbAt (1 : DihedralGroup 3) 1 1 H K = 2 / 3 ∧
        relCommProbAt (1 : DihedralGroup 3) 1 1 H K' =
          (2 * ((Nat.card (DihedralGroup 3)).minFac : ℚ) - 1) /
            ((Nat.card (DihedralGroup 3)).minFac : ℚ) ^ 2 ∧
        (Subgroup.centralizer (K' : Set (DihedralGroup 3))).relIndex H =
          (Nat.card (DihedralGroup 3)).minFac := by
  let H := Subgroup.zpowers (sr (0 : ZMod 3))
  let K := Subgroup.zpowers (r (1 : ZMod 3))
  let K' := Subgroup.zpowers (sr (1 : ZMod 3))
  have hHK'_ne : ⁅H, K'⁆ ≠ ⊥ := fun hbot ↦ by
    have hmem : ⁅sr (0 : ZMod 3), sr (1 : ZMod 3)⁆ ∈ ⁅H, K'⁆ :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)
    rw [hbot, Subgroup.mem_bot, d3_comm_sr0_sr1] at hmem
    exact absurd (r.inj (hmem.trans r_zero.symm)) (by decide)
  have hcent_K : ∀ x : H, (x : DihedralGroup 3) ≠ 1 →
      K ⊓ Subgroup.centralizer {(x : DihedralGroup 3)} = ⊥ := fun x hx ↦ by
    rw [((d3_mem_zpowers_sr_iff 0 _).mp x.2).resolve_left hx, d3_centralizer_sr,
      Subgroup.eq_bot_iff_forall]
    intro y ⟨hyK, hyS⟩; obtain ⟨_, hi⟩ := (d3_mem_zpowers_r_one_iff _).mp hyK
    rcases (d3_mem_zpowers_sr_iff 0 _).mp hyS with rfl | rfl <;> [rfl; cases hi]
  have hcent_K' : ∀ x : H, (x : DihedralGroup 3) ≠ 1 →
      K' ⊓ Subgroup.centralizer {(x : DihedralGroup 3)} = ⊥ := fun x hx ↦ by
    rw [((d3_mem_zpowers_sr_iff 0 _).mp x.2).resolve_left hx, d3_centralizer_sr,
      Subgroup.eq_bot_iff_forall]
    intro y ⟨hyK', hyS⟩; rcases (d3_mem_zpowers_sr_iff 1 _).mp hyK' with rfl | rfl
    · rfl
    · rcases (d3_mem_zpowers_sr_iff 0 _).mp hyS with h1 | h2
      · exact h1
      · exact absurd (sr.inj h2) (by decide)
  have hprob_HK : relCommProbAt (1 : DihedralGroup 3) 1 1 H K = 2 / 3 := by
    rw [relCommProbAt_one_one_one_of_centralizer_eq_bot H K hcent_K,
      d3_natCard_zpowers_sr, d3_natCard_zpowers_r_one]; norm_num
  have hprob_HK' : relCommProbAt (1 : DihedralGroup 3) 1 1 H K' =
      (2 * ((Nat.card (DihedralGroup 3)).minFac : ℚ) - 1) /
        ((Nat.card (DihedralGroup 3)).minFac : ℚ) ^ 2 := by
    rw [relCommProbAt_one_one_one_of_centralizer_eq_bot H K' hcent_K',
      d3_natCard_zpowers_sr, d3_natCard_zpowers_sr, d3_minFac]; norm_num
  exact ⟨inferInstance, center_eq_bot_of_odd_ne_one (by decide) (by decide), d3_minFac, H, K, K',
    d3_zpowers_sr_nontrivial 0, d3_zpowers_r_one_nontrivial, d3_zpowers_sr_nontrivial 1,
    d3_subgroup_ne_top (by rw [d3_natCard_zpowers_sr]; decide),
    d3_subgroup_ne_top (by rw [d3_natCard_zpowers_r_one]; decide),
    d3_subgroup_ne_top (by rw [d3_natCard_zpowers_sr]; decide), d3_zpowers_r_one_normal,
    d3_comm_ne_bot_of_sr0_r1 (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _), hHK'_ne,
    hprob_HK, hprob_HK',
    relIndex_centralizer_eq_minFac_of_relCommProbAt_eq 1 hHK'_ne hprob_HK'⟩

/-- On `Multiplicative (ZMod 3)` (`p = 3`) with `H = K = ⊤`, `[H, K] = 1` and
`relCommProbAt 1 1 1 H K = 1 > 7 / 9 = (2 * p + p - 2) / p^2`, showing the necessity of
non-commutativity in the smallest-prime upper bound. -/
theorem exists_relCommProbAt_gt_minFac_bound_of_abelian :
    let G := Multiplicative (ZMod 3)
    let p := (Nat.card G).minFac
    let H : Subgroup G := ⊤
    let K : Subgroup G := ⊤
    Nontrivial H ∧ Nontrivial K ∧ relCommProbAt (1 : G) 1 1 H K = 1 ∧
      (2 * (p : ℚ) ^ 1 + (p : ℚ) - 2) / (p : ℚ) ^ (1 + 1) = 7 / 9 ∧
      ¬ (relCommProbAt (1 : G) 1 1 H K ≤
        (2 * (p : ℚ) ^ 1 + (p : ℚ) - 2) / (p : ℚ) ^ (1 + 1)) := by
  let G := Multiplicative (ZMod 3)
  let H : Subgroup G := ⊤
  let K : Subgroup G := ⊤
  have hcard : Nat.card G = 3 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hp : (Nat.card G).minFac = 3 := by rw [hcard]; exact Nat.Prime.minFac_eq (by decide)
  have hnt : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hcard]; decide)
  have hprob : relCommProbAt (1 : G) 1 1 H K = 1 := by
    rw [relCommProbAt_one_one_one, Group.relCommProb_eq_one]
  refine ⟨hnt, hnt, hprob, ?_, ?_⟩ <;> [skip; rw [hprob]] <;> rw [hp] <;> norm_num

private def f21Unit : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

private lemma f21Unit_ne1 : f21Unit ≠ 1 := by decide
private lemma f21Unit_sq_ne1 : f21Unit ^ 2 ≠ 1 := by decide
private lemma f21Unit_sq_ne : f21Unit ^ 2 ≠ f21Unit := by decide

private def f21Subgroup : Subgroup (TauCeti.AffineGroup (ZMod 7)) :=
  (Subgroup.zpowers f21Unit).comap SemidirectProduct.rightHom

private lemma mem_zpowers_f21Unit_iff (a : (ZMod 7)ˣ) :
    a ∈ Subgroup.zpowers f21Unit ↔ a = 1 ∨ a = f21Unit ∨ a = f21Unit ^ 2 := by
  rw [Subgroup.mem_zpowers_iff]; constructor
  · rintro ⟨k, rfl⟩
    rw [show k = 3 * (k / 3) + k % 3 from (Int.mul_ediv_add_emod k 3).symm, zpow_add, zpow_mul,
      show f21Unit ^ (3 : ℤ) = 1 from by decide, one_zpow, one_mul]
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;> rw [h]
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (by simp))
  · rintro (rfl | rfl | rfl) <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩; exact ⟨2, by simp⟩]

private def f21Equiv : f21Subgroup ≃ ZMod 7 × Fin 3 where
  toFun x := (x.1.left.toAdd, if x.1.right = 1 then 0 else if x.1.right = f21Unit then 1 else 2)
  invFun p := ⟨⟨Multiplicative.ofAdd p.1, f21Unit ^ (p.2 : ℕ)⟩,
    (Subgroup.mem_comap).mpr (_root_.pow_mem (Subgroup.mem_zpowers f21Unit) _)⟩
  left_inv x := by
    refine Subtype.ext (SemidirectProduct.ext (by simp) ?_); dsimp only
    rcases (mem_zpowers_f21Unit_iff x.1.right).mp x.2 with h | h | h <;>
      simp [h, f21Unit_ne1, f21Unit_sq_ne1, f21Unit_sq_ne]
  right_inv p := by
    rcases p with ⟨a, j⟩; refine Prod.ext (by simp) ?_; dsimp only; fin_cases j
    · simp
    · simp [f21Unit_ne1]
    · change (if (⟨Multiplicative.ofAdd a, f21Unit ^ 2⟩ : TauCeti.AffineGroup (ZMod 7)).right = 1
        then (0 : Fin 3) else if (⟨Multiplicative.ofAdd a, f21Unit ^ 2⟩ :
          TauCeti.AffineGroup (ZMod 7)).right = f21Unit then 1 else 2) = 2
      simp only [f21Unit_sq_ne1, f21Unit_sq_ne, ↓reduceIte]

private lemma f21_natCard : Nat.card f21Subgroup = 21 := by
  rw [Nat.card_congr f21Equiv, Nat.card_prod, Nat.card_zmod, Nat.card_fin]

private lemma f21_comm_eq_one_iff (x c : f21Subgroup) :
    x * c = c * x ↔
      ((c.1.right : ZMod 7) - 1) * x.1.left.toAdd =
        ((x.1.right : ZMod 7) - 1) * c.1.left.toAdd := by
  constructor
  · intro h; have hl := congrArg (fun z : f21Subgroup ↦ z.1.left.toAdd) h
    change (x.1.left * TauCeti.affineAction (ZMod 7) x.1.right c.1.left).toAdd =
      (c.1.left * TauCeti.affineAction (ZMod 7) c.1.right x.1.left).toAdd at hl
    simp only [toAdd_mul, TauCeti.affineAction_apply_toAdd] at hl; linear_combination -hl
  · intro h
    refine Subtype.ext (SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
      (mul_comm x.1.right c.1.right))
    change (x.1.left * TauCeti.affineAction (ZMod 7) x.1.right c.1.left).toAdd =
      (c.1.left * TauCeti.affineAction (ZMod 7) c.1.right x.1.left).toAdd
    simp only [toAdd_mul, TauCeti.affineAction_apply_toAdd]; linear_combination -h

private lemma f21_natCard_centralizer_of_right_eq_one {c : f21Subgroup}
    (hc1 : c ≠ 1) (hcr : c.1.right = 1) :
    Nat.card ↥(Subgroup.centralizer ({c} : Set f21Subgroup)) = 7 := by
  have hcl_ne : c.1.left.toAdd ≠ 0 := fun h0 ↦ hc1 <| Subtype.ext (SemidirectProduct.ext
    (Multiplicative.toAdd.injective (by
      simpa only [OneMemClass.coe_one, SemidirectProduct.one_left, toAdd_one] using h0)) hcr)
  have hdom : ∀ a b : ZMod 7, b ≠ 0 → a * b = 0 → a = 0 := by decide
  rw [Nat.card_congr (⟨fun x ↦ x.1.1.left.toAdd,
      fun i ↦ ⟨⟨⟨Multiplicative.ofAdd i, 1⟩, (Subgroup.mem_comap).mpr
          (by simp only [SemidirectProduct.rightHom_eq_right]; exact one_mem _)⟩,
        by
          rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, f21_comm_eq_one_iff]
          simp [hcr]⟩,
      fun x ↦ by
        have hx := (f21_comm_eq_one_iff x.1 c).mp (Subgroup.mem_centralizer_singleton_iff.mp x.2).eq
        rw [hcr, Units.val_one, sub_self, zero_mul] at hx
        exact Subtype.ext (Subtype.ext (SemidirectProduct.ext (by simp)
          (Units.ext (sub_eq_zero.mp (hdom _ _ hcl_ne hx.symm))).symm)), fun _ ↦ by simp⟩ :
    ↥(Subgroup.centralizer ({c} : Set f21Subgroup)) ≃ ZMod 7), Nat.card_zmod]

private lemma f21_natCard_centralizer_of_right_ne_one {c : f21Subgroup} (hcr : c.1.right ≠ 1) :
    Nat.card ↥(Subgroup.centralizer ({c} : Set f21Subgroup)) = 3 := by
  let invC : ZMod 7 := if c.1.right = f21Unit then 1 else 5
  have hmul : invC * ((c.1.right : ZMod 7) - 1) = 1 := by
    rcases ((mem_zpowers_f21Unit_iff c.1.right).mp c.2).resolve_left hcr with h | h
    · simp only [invC, h, ↓reduceIte]; decide
    · simp only [invC, h, f21Unit_sq_ne, ↓reduceIte]; decide
  let invF : Fin 3 → ↥(Subgroup.centralizer ({c} : Set f21Subgroup)) := fun j ↦
    ⟨⟨⟨Multiplicative.ofAdd (invC *
        ((((f21Unit ^ (j : ℕ) : (ZMod 7)ˣ) : ZMod 7) - 1) * c.1.left.toAdd)),
      f21Unit ^ (j : ℕ)⟩,
      (Subgroup.mem_comap).mpr (_root_.pow_mem (Subgroup.mem_zpowers f21Unit) _)⟩, by
      rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, f21_comm_eq_one_iff]
      simp only [toAdd_ofAdd]
      rw [← mul_assoc, mul_comm ((c.1.right : ZMod 7) - 1) invC, hmul, one_mul]⟩
  rw [Nat.card_congr (⟨fun x ↦ (f21Equiv x.1).2, invF,
    fun x ↦ by
      have hx := (f21_comm_eq_one_iff x.1 c).mp (Subgroup.mem_centralizer_singleton_iff.mp x.2).eq
      have hright : f21Unit ^ ((f21Equiv x.1).2 : ℕ) = x.1.1.right :=
        congrArg (fun z : f21Subgroup ↦ z.1.right) (f21Equiv.symm_apply_apply x.1)
      have hleft : invC * ((((f21Unit ^ ((f21Equiv x.1).2 : ℕ) : (ZMod 7)ˣ) : ZMod 7) - 1) *
          c.1.left.toAdd) = x.1.1.left.toAdd := by
        rw [hright, ← hx, ← mul_assoc, hmul, one_mul]
      exact Subtype.ext (Subtype.ext (SemidirectProduct.ext
        (Multiplicative.toAdd.injective (by simpa only [toAdd_ofAdd, invF] using hleft)) hright)),
    fun j ↦ congrArg Prod.snd (f21Equiv.apply_symm_apply (invC *
      ((((f21Unit ^ (j : ℕ) : (ZMod 7)ˣ) : ZMod 7) - 1) * c.1.left.toAdd), j))⟩ :
    ↥(Subgroup.centralizer ({c} : Set f21Subgroup)) ≃ Fin 3), Nat.card_fin]

private lemma f21_commutator_right_eq_one (x y : f21Subgroup) : ⁅x, y⁆.1.right = 1 := by
  have h : ⁅x, y⁆ = (x * y) * (y * x)⁻¹ := by group
  rw [h]; simp only [Subgroup.coe_mul, InvMemClass.coe_inv, SemidirectProduct.mul_right,
    SemidirectProduct.inv_right, mul_comm y.1.right x.1.right, mul_inv_cancel]

private lemma f21_count_top_zero_eq (m : ℕ) :
    commutatorSolutionCount (1 : f21Subgroup) (m + 1) 0 ⊤ ⊤ =
      Nat.card {x : Fin (m + 1) → f21Subgroup // leftIteratedComm m x = 1} := by
  rw [commutatorSolutionCount_def]
  exact Nat.card_congr
    ⟨fun p ↦ ⟨fun i ↦ (p.1.1 i : f21Subgroup),
        by simpa only [iteratedTupleComm_succ_zero] using p.2⟩,
     fun x ↦ ⟨(fun i ↦ ⟨x.1 i, trivial⟩, Fin.elim0),
        by simpa only [iteratedTupleComm_succ_zero] using x.2⟩,
     fun p ↦ Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _)), fun _ ↦ rfl⟩

private lemma f21_count_two_eq : commutatorSolutionCount (1 : f21Subgroup) 2 0 ⊤ ⊤ = 105 := by
  classical
  let _ : Fintype f21Subgroup := Fintype.ofEquiv _ f21Equiv.symm
  have heqv : {x : Fin 2 → f21Subgroup // leftIteratedComm 1 x = 1} ≃
      Σ c : f21Subgroup, ↥(Subgroup.centralizer ({c} : Set f21Subgroup)) :=
    ⟨fun x ↦ ⟨x.1 0, ⟨x.1 1, Subgroup.mem_centralizer_singleton_iff.mpr
        (commutatorElement_eq_one_iff_commute.mp (by
          simpa [leftIteratedComm_one] using x.2)).symm⟩⟩,
     fun s ↦ ⟨fun i ↦ if i = 0 then s.1 else s.2.1, by
        simpa [leftIteratedComm_one] using commutatorElement_eq_one_iff_commute.mpr
          (Subgroup.mem_centralizer_singleton_iff.mp s.2.2).symm⟩,
     fun x ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl), fun _ ↦ rfl⟩
  rw [f21_count_top_zero_eq 1, Nat.card_congr heqv, Nat.card_sigma, Fintype.sum_equiv f21Equiv _
    (fun p ↦ if p.2 = 0 then (if p.1 = 0 then 21 else 7) else 3) fun c ↦ ?_]
  · decide
  · by_cases hr : c.1.right = 1
    · by_cases hl : c.1.left.toAdd = 0
      · have hc1 : c = 1 := Subtype.ext (SemidirectProduct.ext (Multiplicative.toAdd.injective
            (by simpa only [OneMemClass.coe_one, SemidirectProduct.one_left, toAdd_one] using hl))
          hr)
        subst hc1
        rw [centralizer_one_eq_top, Nat.card_congr Subgroup.topEquiv.toEquiv, f21_natCard]
        change 21 = if (0 : Fin 3) = 0 then (if (0 : ZMod 7) = 0 then 21 else 7) else 3; simp
      · rw [f21_natCard_centralizer_of_right_eq_one (fun heq ↦ hl (by simp [heq])) hr]
        change 7 = if (if c.1.right = 1 then (0 : Fin 3) else
            if c.1.right = f21Unit then 1 else 2) = 0 then
          (if c.1.left.toAdd = 0 then 21 else 7) else 3
        simp only [hr, hl, ↓reduceIte]
    · have hne0 : (if c.1.right = 1 then (0 : Fin 3) else
          if c.1.right = f21Unit then 1 else 2) ≠ 0 := by
        simp only [hr, ↓reduceIte]; split_ifs <;> decide
      rw [f21_natCard_centralizer_of_right_ne_one hr]
      change 3 = if (if c.1.right = 1 then (0 : Fin 3) else
          if c.1.right = f21Unit then 1 else 2) = 0 then _ else 3
      simp only [hne0, ↓reduceIte]

private lemma f21_count_succ (r : ℕ) :
    commutatorSolutionCount (1 : f21Subgroup) (r + 3) 0 ⊤ ⊤ =
      14 * commutatorSolutionCount (1 : f21Subgroup) (r + 2) 0 ⊤ ⊤ + 7 * 21 ^ (r + 2) := by
  classical
  let _ : Fintype f21Subgroup := Fintype.ofEquiv _ f21Equiv.symm
  have heqv_split : {x : Fin (r + 3) → f21Subgroup // leftIteratedComm (r + 2) x = 1} ≃
      Σ x : Fin (r + 2) → f21Subgroup,
        {z : f21Subgroup // ⁅leftIteratedComm (r + 1) x, z⁆ = 1} :=
    ⟨fun x ↦ ⟨Fin.init x.1, ⟨x.1 (Fin.last (r + 2)), by
        have hx := x.2; rw [leftIteratedComm_succ] at hx; exact hx⟩⟩,
     fun s ↦ ⟨Fin.snoc s.1 s.2.1, by rw [leftIteratedComm_snoc]; exact s.2.2⟩,
     fun x ↦ Subtype.ext (Fin.snoc_init_self x.1),
     fun ⟨y, z, hz⟩ ↦ Sigma.ext (by simp)
       ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp)).mpr (Subtype.ext (by simp)))⟩
  rw [f21_count_top_zero_eq (r + 2), f21_count_top_zero_eq (r + 1),
    Nat.card_congr heqv_split, Nat.card_sigma]
  let P : (Fin (r + 2) → f21Subgroup) → Prop := fun x ↦ leftIteratedComm (r + 1) x = 1
  have hle : Nat.card {x : Fin (r + 2) → f21Subgroup // P x} ≤ 21 ^ (r + 2) :=
    (card_subtype_le_card P).trans_eq (by rw [Nat.card_fun, Nat.card_fin, f21_natCard])
  have hterm : ∀ x : Fin (r + 2) → f21Subgroup,
      Nat.card {z : f21Subgroup // ⁅leftIteratedComm (r + 1) x, z⁆ = 1} =
        if P x then 21 else 7 := fun x ↦ by
    rw [Nat.card_congr (⟨fun z ↦ ⟨z.1, Subgroup.mem_centralizer_singleton_iff.mpr
          (commutatorElement_eq_one_iff_commute.mp z.2).symm⟩,
        fun z ↦ ⟨z.1, commutatorElement_eq_one_iff_commute.mpr
          (Subgroup.mem_centralizer_singleton_iff.mp z.2).symm⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      {z : f21Subgroup // ⁅leftIteratedComm (r + 1) x, z⁆ = 1} ≃
        ↥(Subgroup.centralizer {leftIteratedComm (r + 1) x}))]
    split_ifs with hx
    · rw [show leftIteratedComm (r + 1) x = 1 from hx, centralizer_one_eq_top,
        Nat.card_congr Subgroup.topEquiv.toEquiv, f21_natCard]
    · exact f21_natCard_centralizer_of_right_eq_one hx
        (by rw [leftIteratedComm_succ]; exact f21_commutator_right_eq_one _ _)
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, sum_ite_const_eq_card P 21 7,
    Nat.card_fun, Nat.card_fin, f21_natCard]; zify [hle]; ring

private lemma f21_inl_comm_s (i : ZMod 7) :
    let x : f21Subgroup := ⟨SemidirectProduct.inl (Multiplicative.ofAdd i), (Subgroup.mem_comap).mpr
      (by simp only [SemidirectProduct.rightHom_eq_right]; exact one_mem _)⟩
    let s : f21Subgroup := ⟨SemidirectProduct.inr f21Unit,
      (Subgroup.mem_comap).mpr (Subgroup.mem_zpowers f21Unit)⟩
    ⁅x, s⁆ = ⟨SemidirectProduct.inl (Multiplicative.ofAdd (-i)), (Subgroup.mem_comap).mpr
      (by simp only [SemidirectProduct.rightHom_eq_right]; exact one_mem _)⟩ := by
  intro x s
  refine Subtype.ext (SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
    (by simpa only [SemidirectProduct.right_inl] using f21_commutator_right_eq_one x s))
  let a := SemidirectProduct.inl (φ := TauCeti.affineAction (ZMod 7)) (Multiplicative.ofAdd i)
  let b := SemidirectProduct.inr (N := Multiplicative (ZMod 7)) (φ := TauCeti.affineAction (ZMod 7))
    f21Unit
  have hc : ⁅x, s⁆.1 = a * (b * a⁻¹ * b⁻¹) := by change ⁅a, b⁆ = a * (b * a⁻¹ * b⁻¹); group
  have h1 : (b * a⁻¹ * b⁻¹).left.toAdd = -((f21Unit : ZMod 7) * i) := by
    simp only [a, b, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_left, SemidirectProduct.inv_right, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      map_one, MulAut.one_apply, mul_one, one_mul, inv_one, toAdd_inv, toAdd_ofAdd,
      TauCeti.affineAction_apply_toAdd]; ring
  rw [hc, SemidirectProduct.mul_left, toAdd_mul, show a.right = 1 by simp [a], map_one,
    MulAut.one_apply, h1, show a.left.toAdd = i by simp [a],
    show ((f21Unit : (ZMod 7)ˣ) : ZMod 7) = 2 by decide, SemidirectProduct.left_inl,
    toAdd_ofAdd]; ring

/-- On the Frobenius group of order `21` (`p = 3`), with `H = K = ⊤` at `(n, m) = (4, 1)`,
`bipartiteIteratedComm 4 1 ⊤ ⊤ ≠ ⊥` yet
`relCommProbAt 1 4 1 ⊤ ⊤ = 439 / 567 > 163 / 243 = (2 * 3^4 + 3 - 2) / 3^5`, showing that the
`(2p^n + p - 2) / p^(n + m)` bound can fail even when `m = 1` and `[_n H, K] ≠ 1`. -/
theorem exists_relCommProbAt_four_one_gt_minFac_bound :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      let p := (Nat.card G).minFac
      let H : Subgroup G := ⊤
      let K : Subgroup G := ⊤
      Nontrivial H ∧ Nontrivial K ∧ bipartiteIteratedComm 4 1 H K ≠ ⊥ ∧
      relCommProbAt (1 : G) 4 1 H K = 439 / 567 ∧
      (2 * (p : ℚ) ^ 4 + (p : ℚ) - 2) / (p : ℚ) ^ (4 + 1) = 163 / 243 ∧
      ¬ (relCommProbAt (1 : G) 4 1 H K ≤
        (2 * (p : ℚ) ^ 4 + (p : ℚ) - 2) / (p : ℚ) ^ (4 + 1)) := by
  classical
  let H : Subgroup f21Subgroup := ⊤; let K : Subgroup f21Subgroup := ⊤
  have hnt : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [Nat.card_congr Subgroup.topEquiv.toEquiv, f21_natCard]; decide)
  have hp : (Nat.card f21Subgroup).minFac = 3 := by
    rw [f21_natCard]
    have h2 : 2 ≤ (21 : ℕ).minFac := (Nat.minFac_prime (by decide)).two_le
    have hle : (21 : ℕ).minFac ≤ 3 := Nat.minFac_le_of_dvd (by decide) (by decide)
    have hne2 : (21 : ℕ).minFac ≠ 2 := fun heq ↦ absurd (heq ▸ Nat.minFac_dvd 21) (by decide)
    omega
  have hcomm_ne : bipartiteIteratedComm 4 1 H K ≠ ⊥ := by
    let a : f21Subgroup := ⟨SemidirectProduct.inl (Multiplicative.ofAdd 1),
      (Subgroup.mem_comap).mpr
        (by simp only [SemidirectProduct.rightHom_eq_right]; exact one_mem _)⟩
    let s : f21Subgroup := ⟨SemidirectProduct.inr f21Unit,
      (Subgroup.mem_comap).mpr (Subgroup.mem_zpowers f21Unit)⟩
    let x : Fin 4 → f21Subgroup := fun i ↦ if i = 0 then a else s
    let y : Fin 1 → f21Subgroup := fun _ ↦ s
    have hmem : iteratedTupleComm 4 1 x y ∈ bipartiteIteratedComm 4 1 H K :=
      iteratedTupleComm_mem_bipartiteIteratedComm (fun _ ↦ trivial) (fun _ ↦ trivial)
    have hval : iteratedTupleComm 4 1 x y = a := by
      rw [iteratedTupleComm_succ, iteratedCommRight_one,
        leftIteratedComm_succ, leftIteratedComm_succ, leftIteratedComm_succ, leftIteratedComm_zero]
      change ⁅⁅⁅⁅x 0, x 1⁆, x 2⁆, x 3⁆, y 0⁆ = a
      rw [show x 0 = a by simp [x], show x 1 = s by simp [x],
        show x 2 = s by simp [x], show x 3 = s by simp [x]]
      change ⁅⁅⁅⁅a, s⁆, s⁆, s⁆, s⁆ = a
      rw [f21_inl_comm_s 1, f21_inl_comm_s (-1), neg_neg, f21_inl_comm_s 1, f21_inl_comm_s (-1),
        neg_neg]
    intro hbot; rw [hbot, Subgroup.mem_bot, hval] at hmem
    have h1 := congrArg (fun z : f21Subgroup ↦ z.1.left.toAdd) hmem
    simp only [a, OneMemClass.coe_one, SemidirectProduct.left_inl, toAdd_ofAdd,
      SemidirectProduct.one_left, toAdd_one] at h1
    exact absurd h1 (by decide)
  have hc3 : commutatorSolutionCount (1 : f21Subgroup) 3 0 ⊤ ⊤ = 4557 := by
    rw [f21_count_succ 0, f21_count_two_eq]; norm_num
  have hc4 : commutatorSolutionCount (1 : f21Subgroup) 4 0 ⊤ ⊤ = 128625 := by
    rw [f21_count_succ 1, hc3]; norm_num
  have hc5 : commutatorSolutionCount (1 : f21Subgroup) 5 0 ⊤ ⊤ = 3162117 := by
    rw [f21_count_succ 2, hc4]; norm_num
  have hc41 : commutatorSolutionCount (1 : f21Subgroup) 4 1 H K = 3162117 := by
    rw [commutatorSolutionCount_def, Nat.card_congr (⟨fun p ↦ ⟨Fin.snoc (fun i ↦
          (p.1.1 i : f21Subgroup)) (p.1.2 0 : f21Subgroup), by
        rw [leftIteratedComm_snoc]; simpa only [iteratedTupleComm_succ, iteratedCommRight_one]
          using p.2⟩,
      fun x ↦ ⟨(fun i ↦ ⟨Fin.init x.1 i, trivial⟩, fun _ ↦ ⟨x.1 (Fin.last 4), trivial⟩), by
        have hx := x.2; rw [leftIteratedComm_succ] at hx
        simpa only [iteratedTupleComm_succ, iteratedCommRight_one] using hx⟩,
      fun p ↦ Subtype.ext (Prod.ext (funext fun i ↦ by simp) (funext fun j ↦ by
        rw [Fin.eq_zero j]; apply Subtype.ext; dsimp only; rw [Fin.snoc_last])),
      fun x ↦ Subtype.ext (Fin.snoc_init_self x.1)⟩ :
      {p : (Fin 4 → H) × (Fin 1 → K) // iteratedTupleComm 4 1 (fun i ↦ (p.1 i : f21Subgroup))
          (fun j ↦ (p.2 j : f21Subgroup)) = 1} ≃
        {x : Fin 5 → f21Subgroup // leftIteratedComm 4 x = 1}), ← f21_count_top_zero_eq 4, hc5]
  have hprob : relCommProbAt (1 : f21Subgroup) 4 1 H K = 439 / 567 := by
    rw [relCommProbAt_def, hc41, Nat.card_congr Subgroup.topEquiv.toEquiv, f21_natCard]; norm_num
  refine ⟨f21Subgroup, inferInstance, inferInstance, hnt, hnt, hcomm_ne, hprob, ?_, ?_⟩ <;>
    [skip; rw [hprob]] <;> rw [hp] <;> norm_num

end CounterexamplesAndWitnesses

end Papers.arxiv_1004_0934
