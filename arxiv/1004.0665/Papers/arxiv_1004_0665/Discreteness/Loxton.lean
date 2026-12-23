/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Calegari, Kim Morrison, Noah Snyder,
   "Cyclotomic integers, fusion categories, and subfactors", arXiv:1004.0665 (v2),
   https://arxiv.org/abs/1004.0665, DOI: https://doi.org/10.1007/s00220-010-1136-2. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1004_0665.CyclotomicInteger.Basic
public import Papers.arxiv_1004_0665.CyclotomicInteger.PrimeDecomposition

import Papers.arxiv_1004_0665.Cyclotomic84.Field7

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Loxton's theorem and the closure of the set of normalized traces

This file covers Section 9.1 of Calegari, Morrison, Snyder, *Cyclotomic integers, fusion
categories, and subfactors* (arXiv:1004.0665v2), together with Corollary 11.1.5, which is a
direct consequence of Loxton's theorem.

## Main definitions

* `normTraceSet`: the set of values `normTrace β` (the paper's `ℳ(β)`) for cyclotomic integers
  `β`.

## Main results

* `finite_isCyclotomicInt_mem_of_normTrace_le`: for fixed `N > 0` and `B`, only finitely many
  integers `β` of `ℚ(ζ_N)` have `normTrace β ≤ B`.
* `exists_numRoots_le_of_normTrace_lt`: for every `m : ℕ` there is `C` such that every cyclotomic
  integer with `normTrace β < m / 2` has `numRoots β ≤ C`.
* `exists_loxton_function`: Theorem 9.1.2 (Loxton), there is a continuous, strictly increasing,
  unbounded `g : ℝ → ℝ` with `g (numRoots β) ≤ normTrace β` for every cyclotomic integer `β`.
* `exists_numRoots_le_of_normTrace_le_five`: Corollary 11.1.5, `numRoots β` is bounded by an
  absolute constant on cyclotomic integers with `normTrace β ≤ 5`.
* `closure_normTraceSet_subset_range_ratCast`: Theorem 9.1.1, the closure of `normTraceSet` in
  `ℝ` consists of rational numbers.

## Implementation notes

The paper quotes Theorem 9.1.2 from Loxton, *On the maximum modulus of cyclotomic integers*
(Acta Arith. 22, 1972). Here only the existence of some such `g` is needed, and it is proved
directly: `exists_numRoots_le_of_normTrace_lt` is shown by induction on `m`, using the same
reductions as the paper's proof of Theorem 9.1.1 (a minimal `β`, the case `p ^ 2 ∣ N`, the case
of a large prime exactly dividing `N`, and finiteness for bounded conductor), and `g` is then a
piecewise linear function through suitable knots. No explicit growth rate for `g` is obtained.
-/

public section

open scoped BigOperators ComplexConjugate Real Polynomial
open Complex Polynomial

namespace Papers.arxiv_1004_0665

attribute [local instance] Complex.isCyclotomicExtension_cyclotomicIntermediateField

/-! ### Finiteness of bounded normalized trace in a fixed cyclotomic field -/

/-- Coefficient bound for a monic complex polynomial factored into linear factors `X - C z`
with all roots satisfying `‖z‖ ≤ R`. -/
private lemma norm_coeff_prod_X_sub_C_le (s : Multiset ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ z ∈ s, ‖z‖ ≤ R) (k : ℕ) :
    ‖((s.map (fun z : ℂ => Polynomial.X - Polynomial.C z)).prod).coeff k‖ ≤
      (1 + R) ^ s.card := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero]
    rw [Polynomial.coeff_one]
    split_ifs <;> simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    have ha : ‖a‖ ≤ R := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ z ∈ t, ‖z‖ ≤ R := fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    let p : ℂ[X] := (t.map (fun z : ℂ => Polynomial.X - Polynomial.C z)).prod
    have hmul : ((Polynomial.X - Polynomial.C a) * p).coeff k =
        (if k = 0 then 0 else p.coeff (k - 1)) - a * p.coeff k := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      congr 1
      cases k with
      | zero => simp
      | succ n => simp [Polynomial.coeff_X_mul]
    rw [hmul]
    have h1 : ‖if k = 0 then (0 : ℂ) else p.coeff (k - 1)‖ ≤ (1 + R) ^ t.card := by
      split_ifs
      · simpa using pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + R) t.card
      · exact ih ht (k - 1)
    have h2 : ‖a * p.coeff k‖ ≤ R * (1 + R) ^ t.card := by
      rw [norm_mul]
      exact mul_le_mul ha (ih ht k) (norm_nonneg _) hR
    calc
      ‖(if k = 0 then (0 : ℂ) else p.coeff (k - 1)) - a * p.coeff k‖
          ≤ ‖if k = 0 then (0 : ℂ) else p.coeff (k - 1)‖ + ‖a * p.coeff k‖ := norm_sub_le _ _
      _ ≤ (1 + R) ^ t.card + R * (1 + R) ^ t.card := add_le_add h1 h2
      _ = (1 + R) ^ t.card * (1 + R) := by ring

/-- For every `N > 0` and real bound `B`, there are only finitely many algebraic integers
`β ∈ ℚ(ζ_N)` with `normTrace β ≤ B`. -/
theorem finite_isCyclotomicInt_mem_of_normTrace_le {N : ℕ} (hN : 0 < N) (B : ℝ) :
    {β : ℂ | IsCyclotomicInt β ∧ β ∈ Complex.cyclotomicIntermediateField N ∧
      normTrace β ≤ B}.Finite := by
  have : NeZero N := ⟨hN.ne'⟩
  let R : ℝ := Real.sqrt ((N : ℝ) * max B 0)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  let M : ℤ := ⌈(1 + R) ^ N⌉
  let F : Set ℤ[X] := {f : ℤ[X] | f ≠ 0 ∧ f.natDegree ≤ N ∧ ∀ k : ℕ, |f.coeff k| ≤ M}
  have hF_fin : F.Finite := by
    let box : Set (Fin (N + 1) → ℤ) := Set.univ.pi (fun _ => Set.Icc (-M) M)
    have hbox_fin : box.Finite := Set.Finite.pi (fun _ => Set.finite_Icc (-M) M)
    let φ : ℤ[X] → (Fin (N + 1) → ℤ) := fun f i => f.coeff i.val
    refine hbox_fin.subset ?_ |>.of_finite_image (f := φ) ?_
    · rintro _ ⟨f, hf, rfl⟩ i _
      exact abs_le.mp (hf.right.right i.val)
    · intro f hf g hg hfg
      ext k
      by_cases hk : k ≤ N
      · exact congrFun hfg ⟨k, Nat.lt_succ_of_le hk⟩
      · have hkf : f.natDegree < k := lt_of_le_of_lt hf.right.left (Nat.lt_of_not_le hk)
        have hkg : g.natDegree < k := lt_of_le_of_lt hg.right.left (Nat.lt_of_not_le hk)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hkf,
          Polynomial.coeff_eq_zero_of_natDegree_lt hkg]
  have hroots_fin : ∀ f ∈ F, {β : ℂ | Polynomial.aeval β f = 0}.Finite := by
    intro f hf
    have hmap_ne : f.map (algebraMap ℤ ℂ) ≠ 0 := by
      intro h0
      apply hf.left
      ext k
      have hk := congrArg (fun p : ℂ[X] => p.coeff k) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hk
      exact Int.cast_eq_zero.mp hk
    refine (f.map (algebraMap ℤ ℂ)).roots.toFinset.finite_toSet.subset ?_
    intro β hβ
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne,
      Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map]
    exact hβ
  refine (hF_fin.biUnion hroots_fin).subset ?_
  intro β ⟨hcyc, hmem, hle⟩
  have hint : IsIntegral ℤ β := hcyc.isIntegral
  have halg : IsAlgebraic ℚ β := hcyc.isAlgebraic
  let f : ℤ[X] := minpoly ℤ β
  have hf_monic : f.Monic := minpoly.monic hint
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  have hf_map_Q : f.map (algebraMap ℤ ℚ) = minpoly ℚ β :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint).symm
  have hf_map_C : f.map (algebraMap ℤ ℂ) = (minpoly ℚ β).map (algebraMap ℚ ℂ) := by
    rw [← hf_map_Q, Polynomial.map_map]; rfl
  have hdeg_eq : f.natDegree = (conjFinset β).card := by
    rw [card_conjFinset halg, ← hf_map_Q,
      Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)]
  have hcard_le : (conjFinset β).card ≤ N := by
    rw [← image_cyclotomicRingHom_eq_conjFinset hmem]
    calc
      (Finset.univ.image (fun u : (ZMod N)ˣ => Complex.cyclotomicRingHom N u β)).card
          ≤ Fintype.card (ZMod N)ˣ := Finset.card_image_le.trans (by simp)
      _ ≤ Fintype.card (ZMod N) := Fintype.card_le_of_injective Units.val Units.val_injective
      _ = N := ZMod.card N
  have hf_deg : f.natDegree ≤ N := hdeg_eq ▸ hcard_le
  have hcoeff_bound : ∀ k : ℕ, |f.coeff k| ≤ M := by
    intro k
    have hmonic_C : (f.map (algebraMap ℤ ℂ)).Monic := hf_monic.map _
    have hsplits_C : (f.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
    have hprod : f.map (algebraMap ℤ ℂ) =
        ((f.map (algebraMap ℤ ℂ)).roots.map (fun z : ℂ => Polynomial.X - Polynomial.C z)).prod :=
      hsplits_C.eq_prod_roots_of_monic hmonic_C
    have hroot_norm : ∀ z ∈ (f.map (algebraMap ℤ ℂ)).roots, ‖z‖ ≤ R := by
      intro z hz
      have hz_rootSet : z ∈ (minpoly ℚ β).rootSet ℂ := by
        rw [Polynomial.mem_rootSet]
        refine ⟨(minpoly.monic halg.isIntegral).ne_zero, ?_⟩
        rw [hf_map_C, Polynomial.mem_roots ((minpoly.monic halg.isIntegral).map _).ne_zero,
          Polynomial.IsRoot.def, Polynomial.eval_map] at hz
        exact hz
      have hz_conj : z ∈ conjFinset β := (mem_conjFinset_iff halg).mpr hz_rootSet
      have hcard_pos : (0 : ℝ) < ((conjFinset β).card : ℝ) :=
        Nat.cast_pos.mpr (conjFinset_nonempty halg).card_pos
      have hsum_eq : ∑ w ∈ conjFinset β, ‖w‖ ^ 2 = ((conjFinset β).card : ℝ) * normTrace β := by
        rw [normTrace_of_isAlgebraic halg, mul_div_cancel₀ _ hcard_pos.ne']
      have hsq : ‖z‖ ^ 2 ≤ (N : ℝ) * max B 0 := by
        calc
          ‖z‖ ^ 2 ≤ ∑ w ∈ conjFinset β, ‖w‖ ^ 2 :=
            Finset.single_le_sum (fun w _ => sq_nonneg ‖w‖) hz_conj
          _ = ((conjFinset β).card : ℝ) * normTrace β := hsum_eq
          _ ≤ (N : ℝ) * max B 0 :=
            mul_le_mul (Nat.cast_le.mpr hcard_le) (le_trans hle (le_max_left B 0))
              (normTrace_nonneg β) (Nat.cast_nonneg N)
      have hRsq : R ^ 2 = (N : ℝ) * max B 0 :=
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg N) (le_max_right B 0))
      nlinarith [norm_nonneg z, hR_nonneg, hRsq]
    have hcard_roots : (f.map (algebraMap ℤ ℂ)).roots.card ≤ N := by
      calc
        (f.map (algebraMap ℤ ℂ)).roots.card
            ≤ (f.map (algebraMap ℤ ℂ)).natDegree := Polynomial.card_roots' _
        _ ≤ f.natDegree := Polynomial.natDegree_map_le
        _ ≤ N := hf_deg
    have hnorm_k : ‖(f.map (algebraMap ℤ ℂ)).coeff k‖ ≤ (1 + R) ^ N := by
      calc
        ‖(f.map (algebraMap ℤ ℂ)).coeff k‖
            ≤ (1 + R) ^ (f.map (algebraMap ℤ ℂ)).roots.card := by
              conv_lhs => rw [hprod]
              exact norm_coeff_prod_X_sub_C_le _ hR_nonneg hroot_norm k
        _ ≤ (1 + R) ^ N := pow_le_pow_right₀ (by linarith) hcard_roots
    have hcoeff_real : (|f.coeff k| : ℝ) ≤ (1 + R) ^ N := by
      have h1 : ‖(f.map (algebraMap ℤ ℂ)).coeff k‖ = (|f.coeff k| : ℝ) := by
        rw [Polynomial.coeff_map]
        -- Unfold `algebraMap ℤ ℂ` to `Int.cast`.
        change ‖((f.coeff k : ℤ) : ℂ)‖ = (|f.coeff k| : ℝ)
        rw [Complex.norm_intCast, ← Int.cast_abs]
      rwa [h1] at hnorm_k
    exact_mod_cast le_trans hcoeff_real (Int.le_ceil _)
  exact Set.mem_iUnion₂.mpr ⟨f, ⟨hf_ne, hf_deg, hcoeff_bound⟩, minpoly.aeval ℤ β⟩

/-! ### Minimal conductor and decomposition along a prime -/

/-- Monotonicity of `Complex.cyclotomicIntermediateField` with respect to divisibility. -/
private lemma cyclotomicIntermediateField_le_of_dvd {M N : ℕ} [NeZero N]
    (hdvd : M ∣ N) :
    Complex.cyclotomicIntermediateField M ≤ Complex.cyclotomicIntermediateField N := by
  rw [Complex.cyclotomicIntermediateField_le_iff]
  intro z _ hz
  obtain ⟨k, rfl⟩ := hdvd
  exact Complex.mem_cyclotomicIntermediateField_of_pow_eq_one (by rw [pow_mul, hz, one_pow])

/-- Every squarefree positive integer whose prime factors all lie in a finite set `S` divides
the product of `S`. -/
private lemma dvd_prod_of_squarefree {N : ℕ} (hN : 0 < N) {S : Finset ℕ}
    (hsq : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ N)
    (hfac : ∀ p : ℕ, p.Prime → p ∣ N → p ∈ S) :
    N ∣ ∏ q ∈ S, q := by
  induction N using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · rw [hn1]; exact one_dvd _
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      let M := n / p
      have hM_mul : p * M = n := Nat.mul_div_cancel' hp_dvd
      have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hM_mul; exact hN.ne' hM_mul.symm
      have hM_lt : M < n := hM_mul ▸ lt_mul_of_one_lt_left hM_pos hp.one_lt
      have hp_not_M : ¬ p ∣ M := fun hpm =>
        hsq p hp (by rw [← hM_mul, sq]; exact mul_dvd_mul_left p hpm)
      have hcop : Nat.Coprime p M := hp.coprime_iff_not_dvd.mpr hp_not_M
      have hM_dvd : M ∣ ∏ q ∈ S, q :=
        ih M hM_lt hM_pos
          (fun q hq hq2 => hsq q hq (dvd_trans hq2 (hM_mul ▸ dvd_mul_left M p)))
          (fun q hq hqM => hfac q hq (dvd_trans hqM (hM_mul ▸ dvd_mul_left M p)))
      rw [← hM_mul]
      exact hcop.mul_dvd_of_dvd_of_dvd (Finset.dvd_prod_of_mem _ (hfac p hp hp_dvd)) hM_dvd

/-- Every cyclotomic integer `β` has a root-of-unity multiple `β' = ξ * β` realizing the minimal
positive conductor `N` among all root-of-unity multiples of `β`. -/
private lemma exists_minimal_conductor {β : ℂ} (hβ : IsCyclotomicInt β) :
    ∃ (N : ℕ) (β' : ℂ),
      0 < N ∧
      IsCyclotomicInt β' ∧
      β' ∈ Complex.cyclotomicIntermediateField N ∧
      normTrace β' = normTrace β ∧
      numRoots β' = numRoots β ∧
      ∀ (M : ℕ) (η : ℂ), 0 < M → M < N → IsRootOfUnity η →
        η * β' ∉ Complex.cyclotomicIntermediateField M := by
  classical
  have hex : ∃ N : ℕ, 0 < N ∧ ∃ ξ : ℂ, IsRootOfUnity ξ ∧
      ξ * β ∈ Complex.cyclotomicIntermediateField N := by
    obtain ⟨n, hn, hmem⟩ := hβ.exists_mem_cyclotomic
    exact ⟨n, hn, 1, isRootOfUnity_one, by simpa using hmem⟩
  let N := Nat.find hex
  obtain ⟨hN_pos, ξ, hξ, hmem⟩ := Nat.find_spec hex
  refine ⟨N, ξ * β, hN_pos, (IsCyclotomicInt.of_isRootOfUnity hξ).mul hβ, hmem,
    normTrace_mul_rootOfUnity hβ hξ, numRoots_mul_rootOfUnity hβ hξ, ?_⟩
  intro M η hM_pos hM_lt hη hmemM
  exact Nat.find_min hex hM_lt ⟨hM_pos, η * ξ, hη.mul hξ, by simpa [mul_assoc] using hmemM⟩

private lemma isCyclotomicInt_sum_mul_rootOfUnity {ι : Type*} (s : Finset ι)
    (α ω : ι → ℂ) (hα : ∀ i ∈ s, IsCyclotomicInt (α i))
    (hω : ∀ i ∈ s, IsRootOfUnity (ω i)) :
    IsCyclotomicInt (∑ i ∈ s, α i * ω i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCyclotomicInt.zero
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact ((hα a (Finset.mem_insert_self a t)).mul
      (IsCyclotomicInt.of_isRootOfUnity (hω a (Finset.mem_insert_self a t)))).add
      (ih (fun i hi => hα i (Finset.mem_insert_of_mem hi))
        (fun i hi => hω i (Finset.mem_insert_of_mem hi)))

/-- Sum of `numRoots` upper bound for a sum of cyclotomic integers twisted by roots of unity. -/
private lemma numRoots_sum_mul_rootOfUnity_le {ι : Type*} (s : Finset ι)
    (α ω : ι → ℂ) (hα : ∀ i ∈ s, IsCyclotomicInt (α i))
    (hω : ∀ i ∈ s, IsRootOfUnity (ω i)) :
    numRoots (∑ i ∈ s, α i * ω i) ≤ ∑ i ∈ s, numRoots (α i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [numRoots_zero]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have ha : IsCyclotomicInt (α a) := hα a (Finset.mem_insert_self a t)
    have hωa : IsRootOfUnity (ω a) := hω a (Finset.mem_insert_self a t)
    have hαt : ∀ i ∈ t, IsCyclotomicInt (α i) := fun i hi => hα i (Finset.mem_insert_of_mem hi)
    have hωt : ∀ i ∈ t, IsRootOfUnity (ω i) := fun i hi => hω i (Finset.mem_insert_of_mem hi)
    calc
      numRoots (α a * ω a + ∑ i ∈ t, α i * ω i)
          ≤ numRoots (α a * ω a) + numRoots (∑ i ∈ t, α i * ω i) :=
            numRoots_add_le (ha.mul (IsCyclotomicInt.of_isRootOfUnity hωa))
              (isCyclotomicInt_sum_mul_rootOfUnity t α ω hαt hωt)
      _ = numRoots (α a) + numRoots (∑ i ∈ t, α i * ω i) := by
            rw [mul_comm, numRoots_mul_rootOfUnity ha hωa]
      _ ≤ numRoots (α a) + ∑ i ∈ t, numRoots (α i) := Nat.add_le_add_left (ih hαt hωt) _

/-- If `s` has at least two elements and every `α i` (`i ∈ s`) is a nonzero algebraic integer,
then each term satisfies `normTrace (α r) + 1 ≤ ∑ i ∈ s, normTrace (α i)`. -/
private lemma normTrace_add_one_le_sum {ι : Type*} {s : Finset ι}
    (htwo : 2 ≤ s.card) (α : ι → ℂ)
    (hα : ∀ i ∈ s, IsIntegral ℤ (α i) ∧ α i ≠ 0) {r : ι} (hr : r ∈ s) :
    normTrace (α r) + 1 ≤ ∑ i ∈ s, normTrace (α i) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  obtain ⟨r', hr', hne⟩ : ∃ r' ∈ s, r' ≠ r := by
    by_cases har : a = r
    · exact ⟨b, hb, fun h => hab (har.trans h.symm)⟩
    · exact ⟨a, ha, har⟩
  have hsub : ({r, r'} : Finset ι) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => normTrace_nonneg (α i))
  rw [Finset.sum_pair hne.symm] at hle_sum
  have hr'_ge : 1 ≤ normTrace (α r') :=
    one_le_normTrace_of_ne_zero (hα r' hr').left (hα r' hr').right
  linarith

/-- Pigeonhole decomposition for the double Parseval sum over `Fin p`: shifting by a most
frequent value `c = α r₀` gives both the global lower bound `p * X` and the exact decomposition
into `2 * (p - X) * ∑_{nz} normTrace + D`. -/
private lemma shift_by_max_freq {p M : ℕ} (hp : p.Prime) (hM : 0 < M)
    {β : ℂ} (α : Fin p → ℂ)
    (hα : ∀ r, IsIntegral ℤ (α r) ∧ α r ∈ Complex.cyclotomicIntermediateField M)
    (hβ_eq : β = ∑ r : Fin p, α r * zeta p ^ r.val)
    (hparseval : 2 * ((p : ℝ) - 1) * normTrace β =
      ∑ r : Fin p, ∑ s : Fin p, normTrace (α r - α s)) :
    ∃ γ : Fin p → ℂ,
      (∀ r, IsIntegral ℤ (γ r) ∧ γ r ∈ Complex.cyclotomicIntermediateField M) ∧
      β = ∑ r : Fin p, γ r * zeta p ^ r.val ∧
      let s_nz := Finset.univ.filter (fun r : Fin p => γ r ≠ 0)
      let X := s_nz.card
      (p : ℝ) * (X : ℝ) ≤ 2 * ((p : ℝ) - 1) * normTrace β ∧
      2 * ((p : ℝ) - 1) * normTrace β =
        2 * (((p - X : ℕ) : ℝ) * ∑ r ∈ s_nz, normTrace (γ r)) +
          ∑ r ∈ s_nz, ∑ s ∈ s_nz, normTrace (γ r - γ s) := by
  classical
  have hne_fin : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp.pos⟩, Finset.mem_univ _⟩
  let freq : Fin p → ℕ := fun r => (Finset.univ.filter (fun s : Fin p => α s = α r)).card
  obtain ⟨r₀, _, hr₀_max⟩ := Finset.exists_max_image Finset.univ freq hne_fin
  let c : ℂ := α r₀
  let γ : Fin p → ℂ := fun r => α r - c
  have hγ_int : ∀ r, IsIntegral ℤ (γ r) ∧ γ r ∈ Complex.cyclotomicIntermediateField M := fun r =>
    ⟨(hα r).left.sub (hα r₀).left, sub_mem (hα r).right (hα r₀).right⟩
  have hγ_cyc : ∀ r, IsCyclotomicInt (γ r) := fun r =>
    isCyclotomicInt_iff.mpr ⟨(hγ_int r).left, M, hM, (hγ_int r).right⟩
  have hβ_γ : β = ∑ r : Fin p, γ r * zeta p ^ r.val := by
    calc
      β = ∑ r : Fin p, α r * zeta p ^ r.val := hβ_eq
      _ = (∑ r : Fin p, α r * zeta p ^ r.val) - c * (∑ r : Fin p, zeta p ^ r.val) := by
        rw [sum_zeta_prime_eq_zero hp, mul_zero, sub_zero]
      _ = ∑ r : Fin p, (α r - c) * zeta p ^ r.val := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
  have hsub_eq : ∀ r s : Fin p, α r - α s = γ r - γ s := fun r s => by dsimp [γ]; ring
  have hparseval_γ : 2 * ((p : ℝ) - 1) * normTrace β =
      ∑ r : Fin p, ∑ s : Fin p, normTrace (γ r - γ s) := by
    rw [hparseval]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [hsub_eq r s]
  let s_nz := Finset.univ.filter (fun r : Fin p => γ r ≠ 0)
  let s_z := Finset.univ.filter (fun r : Fin p => γ r = 0)
  have hcard_add : s_nz.card + s_z.card = p := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p)))
      (p := fun r : Fin p => γ r ≠ 0)
    have hsz : s_z = Finset.univ.filter (fun r : Fin p => ¬ γ r ≠ 0) := by ext r; simp [s_z]
    simpa [s_nz, hsz] using h
  have hsz_card : s_z.card = p - s_nz.card := by omega
  have hfreq_r₀ : freq r₀ = s_z.card := by
    dsimp [freq, s_z, γ, c]; congr 1; ext s; simp [sub_eq_zero]
  have hlower : (p : ℝ) * (s_nz.card : ℝ) ≤ 2 * ((p : ℝ) - 1) * normTrace β := by
    rw [hparseval_γ]
    have hrow : ∀ r : Fin p, (s_nz.card : ℝ) ≤ ∑ s : Fin p, normTrace (γ r - γ s) := by
      intro r
      let diff_r := Finset.univ.filter (fun s : Fin p => α s ≠ α r)
      have hcard_diff : s_nz.card ≤ diff_r.card := by
        have h1 : freq r ≤ freq r₀ := hr₀_max r (Finset.mem_univ r)
        have h2 : freq r + diff_r.card = p := by
          have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin p)))
            (p := fun s : Fin p => α s = α r)
          simpa [freq, diff_r] using h
        omega
      calc
        (s_nz.card : ℝ) ≤ (diff_r.card : ℝ) := Nat.cast_le.mpr hcard_diff
        _ = ∑ _s ∈ diff_r, (1 : ℝ) := by simp
        _ ≤ ∑ s ∈ diff_r, normTrace (γ r - γ s) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hne' : γ r - γ s ≠ 0 := by
            rw [← hsub_eq]; exact sub_ne_zero.mpr (Finset.mem_filter.mp hs).right.symm
          exact one_le_normTrace_of_ne_zero ((hγ_int r).left.sub (hγ_int s).left) hne'
        _ ≤ ∑ s : Fin p, normTrace (γ r - γ s) :=
          Finset.sum_le_univ_sum_of_nonneg (fun s => normTrace_nonneg _)
    calc
      (p : ℝ) * (s_nz.card : ℝ) = ∑ _r : Fin p, (s_nz.card : ℝ) := by simp
      _ ≤ ∑ r : Fin p, ∑ s : Fin p, normTrace (γ r - γ s) := Finset.sum_le_sum fun r _ => hrow r
  have hsplit : 2 * ((p : ℝ) - 1) * normTrace β =
      2 * (((p - s_nz.card : ℕ) : ℝ) * ∑ r ∈ s_nz, normTrace (γ r)) +
        ∑ r ∈ s_nz, ∑ s ∈ s_nz, normTrace (γ r - γ s) := by
    rw [hparseval_γ, ← hsz_card]
    have hpart : ∀ (f : Fin p → ℝ), ∑ r : Fin p, f r = (∑ r ∈ s_nz, f r) + ∑ r ∈ s_z, f r := by
      intro f
      have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin p))
        (fun r : Fin p => γ r ≠ 0) f
      have hsz : s_z = Finset.univ.filter (fun r : Fin p => ¬ γ r ≠ 0) := by ext r; simp [s_z]
      rw [← h, hsz]
    rw [hpart (fun r => ∑ s : Fin p, normTrace (γ r - γ s))]
    have h1 : ∑ r ∈ s_nz, ∑ s : Fin p, normTrace (γ r - γ s) =
        (∑ r ∈ s_nz, ∑ s ∈ s_nz, normTrace (γ r - γ s)) +
          (s_z.card : ℝ) * ∑ r ∈ s_nz, normTrace (γ r) := by
      have hinner : ∀ r ∈ s_nz, ∑ s : Fin p, normTrace (γ r - γ s) =
          (∑ s ∈ s_nz, normTrace (γ r - γ s)) + (s_z.card : ℝ) * normTrace (γ r) := by
        intro r _
        rw [hpart (fun s => normTrace (γ r - γ s))]
        congr 1
        calc
          ∑ s ∈ s_z, normTrace (γ r - γ s)
              = ∑ _s ∈ s_z, normTrace (γ r) :=
                Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).right, sub_zero]
          _ = (s_z.card : ℝ) * normTrace (γ r) := by simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ r ∈ s_z, ∑ s : Fin p, normTrace (γ r - γ s) =
        (s_z.card : ℝ) * ∑ s ∈ s_nz, normTrace (γ s) := by
      have hinner : ∀ r ∈ s_z, ∑ s : Fin p, normTrace (γ r - γ s) =
          ∑ s ∈ s_nz, normTrace (γ s) := by
        intro r hr
        have hr0 : γ r = 0 := (Finset.mem_filter.mp hr).right
        rw [hpart (fun s => normTrace (γ r - γ s))]
        have hzz : ∑ s ∈ s_z, normTrace (γ r - γ s) = 0 :=
          Finset.sum_eq_zero fun s hs => by
            rw [hr0, (Finset.mem_filter.mp hs).right, sub_self, normTrace_zero]
        rw [hzz, add_zero]
        exact Finset.sum_congr rfl fun s _ => by rw [hr0, zero_sub, normTrace_neg (hγ_cyc s)]
      rw [Finset.sum_congr rfl hinner]; simp
    rw [h1, h2]; ring
  exact ⟨γ, hγ_int, hβ_γ, hlower, hsplit⟩

/-- If `β` has minimal positive conductor `p * M` (`0 < M`) and `β = ∑ r : Fin p, α r * ω ^ r`
with `α r ∈ ℚ(ζ_M)` and `ω` a root of unity, then at least two `α r` are nonzero. -/
private lemma two_le_card_nonzero_of_minimal_conductor {p M : ℕ} (hp : p.Prime) (hM : 0 < M)
    {β ω : ℂ} (hω : IsRootOfUnity ω) (α : Fin p → ℂ)
    (hα_mem : ∀ r, α r ∈ Complex.cyclotomicIntermediateField M)
    (hβ_eq : β = ∑ r : Fin p, α r * ω ^ r.val)
    (hmin : ∀ (K : ℕ) (η : ℂ), 0 < K → K < p * M → IsRootOfUnity η →
      η * β ∉ Complex.cyclotomicIntermediateField K) :
    2 ≤ (Finset.univ.filter (fun r : Fin p => α r ≠ 0)).card := by
  classical
  set s_nz := Finset.univ.filter (fun r : Fin p => α r ≠ 0)
  have hM_lt : M < p * M := lt_mul_of_one_lt_left hM hp.one_lt
  by_contra hlt
  have hle1 : s_nz.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hall0 : ∀ r : Fin p, α r = 0 := fun r => by
      by_contra hr
      have hpos : 0 < s_nz.card :=
        Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
      omega
    have hβ0 : β = 0 := by rw [hβ_eq]; simp [hall0]
    exact hmin M 1 hM hM_lt isRootOfUnity_one (by rw [one_mul, hβ0]; exact zero_mem _)
  · obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp h1
    have hβ_single : β = α r₀ * ω ^ r₀.val := by
      rw [hβ_eq, ← Finset.sum_filter_of_ne (p := fun r : Fin p => α r ≠ 0)]
      · dsimp only [s_nz] at hr₀_eq
        rw [hr₀_eq, Finset.sum_singleton]
      · intro r _ hr h0; exact hr (by simp [h0])
    have hmul : (ω ^ r₀.val)⁻¹ * β = α r₀ := by
      rw [hβ_single, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ hω.ne_zero), mul_one]
    exact hmin M (ω ^ r₀.val)⁻¹ hM hM_lt (hω.pow r₀.val).inv (hmul ▸ hα_mem r₀)

/-! ### Theorem 9.1.2 (Loxton) and Corollary 11.1.5 -/

private lemma loxtonClosed_numRoots_le_of_prime_sq_dvd {m C' N p : ℕ} (hm3 : 3 ≤ m)
    (hC' : ∀ β : ℂ, IsCyclotomicInt β → normTrace β < ((m - 1 : ℕ) : ℝ) / 2 → numRoots β ≤ C')
    {β' : ℂ} (hN_pos : 0 < N) (hβ'_cyc : IsCyclotomicInt β')
    (hβ'_mem : β' ∈ Complex.cyclotomicIntermediateField N)
    (hlt' : normTrace β' < (m : ℝ) / 2)
    (hmin : ∀ (K : ℕ) (η : ℂ), 0 < K → K < N → IsRootOfUnity η →
      η * β' ∉ Complex.cyclotomicIntermediateField K)
    (hp : p.Prime) (hp2 : p ^ 2 ∣ N) : numRoots β' ≤ m * C' := by
  classical
  let M := N / p
  have hN_eq : p * M = N :=
    Nat.mul_div_cancel' (dvd_trans (dvd_pow_self p (by norm_num)) hp2)
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hN_eq; exact hN_pos.ne' hN_eq.symm
  have hp_dvd_M : p ∣ M := by
    obtain ⟨k, hk⟩ := hp2
    exact ⟨k, Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hN_eq, hk, sq, mul_assoc])⟩
  obtain ⟨α, hα, hβ'_sum, hnt_sum⟩ :=
    exists_decomp_prime_dvd hp hM_pos hp_dvd_M hβ'_cyc.isIntegral (hN_eq.symm ▸ hβ'_mem)
  let s_nz := Finset.univ.filter (fun r : Fin p => α r ≠ 0)
  have htwo : 2 ≤ s_nz.card :=
    two_le_card_nonzero_of_minimal_conductor hp hM_pos
      (isRootOfUnity_zeta (Nat.mul_pos hp.pos hM_pos)) α (fun r => (hα r).right) hβ'_sum
      (fun K η hK hKlt hη => hmin K η hK (hN_eq ▸ hKlt) hη)
  have hcard_le_m : s_nz.card ≤ m := by
    have hsum_ge : (s_nz.card : ℝ) ≤ normTrace β' := by
      rw [hnt_sum]
      calc
        (s_nz.card : ℝ) = ∑ _r ∈ s_nz, (1 : ℝ) := by simp
        _ ≤ ∑ r ∈ s_nz, normTrace (α r) := Finset.sum_le_sum fun r hr =>
          one_le_normTrace_of_ne_zero (hα r).left (Finset.mem_filter.mp hr).right
        _ ≤ ∑ r : Fin p, normTrace (α r) :=
          Finset.sum_le_univ_sum_of_nonneg (fun r => normTrace_nonneg _)
    exact_mod_cast (by linarith : (s_nz.card : ℝ) < (m : ℝ)).le
  have hnr_le : ∀ r ∈ s_nz, numRoots (α r) ≤ C' := by
    intro r hr
    have hpair := normTrace_add_one_le_sum htwo α
      (fun i hi => ⟨(hα i).left, (Finset.mem_filter.mp hi).right⟩) hr
    have hsum_le : ∑ i ∈ s_nz, normTrace (α i) ≤ normTrace β' := by
      rw [hnt_sum]; exact Finset.sum_le_univ_sum_of_nonneg (fun i => normTrace_nonneg _)
    have hnt_r : normTrace (α r) < ((m - 1 : ℕ) : ℝ) / 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; linarith
    exact hC' (α r) (isCyclotomicInt_iff.mpr ⟨(hα r).left, M, hM_pos, (hα r).right⟩) hnt_r
  have hβ'_nr_le : numRoots β' ≤ s_nz.card * C' := by
    calc
      numRoots β' = numRoots (∑ r : Fin p, α r * zeta (p * M) ^ r.val) := by rw [hβ'_sum]
      _ ≤ ∑ r : Fin p, numRoots (α r) :=
        numRoots_sum_mul_rootOfUnity_le Finset.univ α (fun r => zeta (p * M) ^ r.val)
          (fun r _ => isCyclotomicInt_iff.mpr ⟨(hα r).left, M, hM_pos, (hα r).right⟩)
          (fun r _ => (isRootOfUnity_zeta (Nat.mul_pos hp.pos hM_pos)).pow r.val)
      _ = ∑ r ∈ s_nz, numRoots (α r) := by
        rw [← Finset.sum_filter_of_ne (p := fun r : Fin p => α r ≠ 0)]
        intro r _ hne h0; exact hne (by rw [h0, numRoots_zero])
      _ ≤ ∑ _r ∈ s_nz, C' := Finset.sum_le_sum hnr_le
      _ = s_nz.card * C' := by simp
  exact le_trans hβ'_nr_le (Nat.mul_le_mul_right C' hcard_le_m)

private lemma loxtonClosed_numRoots_le_of_large_prime_dvd {m C' N p : ℕ} (hm3 : 3 ≤ m)
    (hC' : ∀ β : ℂ, IsCyclotomicInt β → normTrace β < ((m - 1 : ℕ) : ℝ) / 2 → numRoots β ≤ C')
    {β' : ℂ} (hN_pos : 0 < N) (hβ'_cyc : IsCyclotomicInt β')
    (hβ'_mem : β' ∈ Complex.cyclotomicIntermediateField N)
    (hlt' : normTrace β' < (m : ℝ) / 2)
    (hmin : ∀ (K : ℕ) (η : ℂ), 0 < K → K < N → IsRootOfUnity η →
      η * β' ∉ Complex.cyclotomicIntermediateField K)
    (hsq : ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ N)
    (hp : p.Prime) (hp_dvd : p ∣ N) (hp_gt : m * m + m + 2 < p) : numRoots β' ≤ m * C' := by
  classical
  let M := N / p
  have hN_eq : p * M = N := Nat.mul_div_cancel' hp_dvd
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hN_eq; exact hN_pos.ne' hN_eq.symm
  have hcop : Nat.Coprime p M := hp.coprime_iff_not_dvd.mpr fun hpm =>
    hsq p hp (by rw [← hN_eq, sq]; exact mul_dvd_mul_left p hpm)
  obtain ⟨α, hα, hβ'_sum, hparseval⟩ :=
    exists_decomp_prime_coprime hp hM_pos hcop hβ'_cyc.isIntegral (hN_eq.symm ▸ hβ'_mem)
  obtain ⟨γ, hγ, hβ'_γ, hlower, hsplit⟩ :=
    shift_by_max_freq hp hM_pos α hα hβ'_sum hparseval
  let s_nz := Finset.univ.filter (fun r : Fin p => γ r ≠ 0)
  have hX_lt_m : s_nz.card < m := by
    have hp_posR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hp1 : (0 : ℝ) < 2 * ((p : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp.two_le; linarith
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : (p : ℝ) * (s_nz.card : ℝ) < (p : ℝ) * (m : ℝ) := by
      have hlt1 := mul_lt_mul_of_pos_left hlt' hp1
      nlinarith
    exact_mod_cast lt_of_mul_lt_mul_left h1 hp_posR.le
  have htwo : 2 ≤ s_nz.card :=
    two_le_card_nonzero_of_minimal_conductor hp hM_pos (isRootOfUnity_zeta hp.pos) γ
      (fun r => (hγ r).right) hβ'_γ (fun K η hK hKlt hη => hmin K η hK (hN_eq ▸ hKlt) hη)
  have hf0_pos : 0 < p - s_nz.card := by
    have : m ≤ m * m + m + 2 := by nlinarith
    omega
  have hsum_bound : ∑ r ∈ s_nz, normTrace (γ r) < ((m : ℝ) + 1) / 2 := by
    have hD_nonneg : 0 ≤ ∑ r ∈ s_nz, ∑ s ∈ s_nz, normTrace (γ r - γ s) :=
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => normTrace_nonneg _
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp.two_le; linarith
    have hlt_mul : ((p - s_nz.card : ℕ) : ℝ) * ∑ r ∈ s_nz, normTrace (γ r) <
        ((p : ℝ) - 1) * ((m : ℝ) / 2) :=
      lt_of_le_of_lt (by linarith) (mul_lt_mul_of_pos_left hlt' hp1)
    have hkey : ((p : ℝ) - 1) * ((m : ℝ) / 2) ≤
        ((p - s_nz.card : ℕ) : ℝ) * (((m : ℝ) + 1) / 2) := by
      rw [Nat.cast_sub (by omega : s_nz.card ≤ p)]
      have hp_gtR : (m : ℝ) * (m : ℝ) + (m : ℝ) + 2 < (p : ℝ) := by exact_mod_cast hp_gt
      have hX_leR : (s_nz.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hX_lt_m.le
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt_mul hkey) (Nat.cast_pos.mpr hf0_pos).le
  have hnr_le : ∀ r ∈ s_nz, numRoots (γ r) ≤ C' := by
    intro r hr
    have hpair := normTrace_add_one_le_sum htwo γ
      (fun i hi => ⟨(hγ i).left, (Finset.mem_filter.mp hi).right⟩) hr
    have hnt_r : normTrace (γ r) < ((m - 1 : ℕ) : ℝ) / 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; linarith
    exact hC' (γ r) (isCyclotomicInt_iff.mpr ⟨(hγ r).left, M, hM_pos, (hγ r).right⟩) hnt_r
  have hβ'_nr_le : numRoots β' ≤ s_nz.card * C' := by
    calc
      numRoots β' = numRoots (∑ r : Fin p, γ r * zeta p ^ r.val) := by rw [hβ'_γ]
      _ ≤ ∑ r : Fin p, numRoots (γ r) :=
        numRoots_sum_mul_rootOfUnity_le Finset.univ γ (fun r => zeta p ^ r.val)
          (fun r _ => isCyclotomicInt_iff.mpr ⟨(hγ r).left, M, hM_pos, (hγ r).right⟩)
          (fun r _ => (isRootOfUnity_zeta hp.pos).pow r.val)
      _ = ∑ r ∈ s_nz, numRoots (γ r) := by
        rw [← Finset.sum_filter_of_ne (p := fun r : Fin p => γ r ≠ 0)]
        intro r _ hne h0; exact hne (by rw [h0, numRoots_zero])
      _ ≤ ∑ _r ∈ s_nz, C' := Finset.sum_le_sum hnr_le
      _ = s_nz.card * C' := by simp
  exact le_trans hβ'_nr_le (Nat.mul_le_mul_right C' hX_lt_m.le)

/-- A bound on `normTrace` bounds `numRoots`: for every `m : ℕ` there is a constant `C : ℕ` such
that every cyclotomic integer `β` with `normTrace β < m / 2` satisfies `numRoots β ≤ C`. This is
the consequence of Loxton's theorem that the paper uses; no explicit value of `C` is given. -/
theorem exists_numRoots_le_of_normTrace_lt (m : ℕ) :
    ∃ C : ℕ, ∀ β : ℂ, IsCyclotomicInt β → normTrace β < (m : ℝ) / 2 → numRoots β ≤ C := by
  classical
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm2 : m ≤ 2
    · refine ⟨0, fun β hβ hlt => ?_⟩
      have hm2R : (m : ℝ) ≤ 2 := Nat.cast_le.mpr hm2
      have hβ0 : β = 0 := by
        by_contra hne
        linarith [one_le_normTrace_of_ne_zero hβ.isIntegral hne]
      rw [hβ0, numRoots_zero]
    · have hm3 : 3 ≤ m := by omega
      obtain ⟨C', hC'⟩ := ih (m - 1) (by omega)
      let P : ℕ := m * m + m + 2
      let S_P : Finset ℕ := (Finset.range (P + 1)).filter Nat.Prime
      let N₀ : ℕ := ∏ q ∈ S_P, q
      have hN₀_pos : 0 < N₀ := Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).right.pos
      have : NeZero N₀ := ⟨hN₀_pos.ne'⟩
      let S₀ : Set ℂ := {β' : ℂ | IsCyclotomicInt β' ∧
        β' ∈ Complex.cyclotomicIntermediateField N₀ ∧ normTrace β' ≤ (m : ℝ) / 2}
      have himg_fin : (numRoots '' S₀).Finite :=
        (finite_isCyclotomicInt_mem_of_normTrace_le hN₀_pos ((m : ℝ) / 2)).image numRoots
      let C_fin : ℕ := himg_fin.toFinset.sup id
      have hC_fin : ∀ β' ∈ S₀, numRoots β' ≤ C_fin := fun β' hβ' =>
        Finset.le_sup (f := id) (himg_fin.mem_toFinset.mpr ⟨β', hβ', rfl⟩)
      refine ⟨max (m * C') C_fin, fun β hβ hlt => ?_⟩
      obtain ⟨N, β', hN_pos, hβ'_cyc, hβ'_mem, hβ'_nt, hβ'_nr, hmin⟩ :=
        exists_minimal_conductor hβ
      have : NeZero N := ⟨hN_pos.ne'⟩
      rw [← hβ'_nr]
      have hlt' : normTrace β' < (m : ℝ) / 2 := hβ'_nt.symm ▸ hlt
      by_cases hsq : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ N
      · obtain ⟨p, hp, hp2⟩ := hsq
        exact le_trans (loxtonClosed_numRoots_le_of_prime_sq_dvd hm3 hC' hN_pos hβ'_cyc hβ'_mem
          hlt' hmin hp hp2) (le_max_left _ _)
      · push Not at hsq
        by_cases hbig : ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ P < p
        · obtain ⟨p, hp, hp_dvd, hp_gt⟩ := hbig
          exact le_trans (loxtonClosed_numRoots_le_of_large_prime_dvd hm3 hC' hN_pos hβ'_cyc
            hβ'_mem hlt' hmin hsq hp hp_dvd hp_gt) (le_max_left _ _)
        · push Not at hbig
          have hN_dvd : N ∣ N₀ := dvd_prod_of_squarefree hN_pos hsq fun p hp hpdvd =>
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbig p hp hpdvd)), hp⟩
          exact le_trans (hC_fin β' ⟨hβ'_cyc, cyclotomicIntermediateField_le_of_dvd hN_dvd hβ'_mem,
            hlt'.le⟩) (le_max_right _ _)

/-- A strictly increasing sequence of knots built from a family of bounds `C`, where `C m` bounds
`numRoots β` whenever `normTrace β < m / 2`. -/
private def loxtonKnot (C : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => max (loxtonKnot C (n + 1) + 1) (C (n + 3) + 1)

private lemma loxtonKnot_strictMono (C : ℕ → ℕ) : StrictMono (loxtonKnot C) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  cases n with
  | zero => simp [loxtonKnot]
  | succ k => exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma exists_lt_loxtonKnot_succ (C : ℕ → ℕ) (t : ℝ) :
    ∃ k : ℕ, t < (loxtonKnot C (k + 1) : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt t
  exact ⟨k, lt_of_lt_of_le hk (Nat.cast_le.mpr (le_trans (Nat.le_succ k)
    ((loxtonKnot_strictMono C).id_le (k + 1))))⟩

private noncomputable def loxtonIdx (C : ℕ → ℕ) (t : ℝ) : ℕ :=
  Nat.find (exists_lt_loxtonKnot_succ C t)

private lemma lt_loxtonKnot_succ_idx (C : ℕ → ℕ) (t : ℝ) :
    t < (loxtonKnot C (loxtonIdx C t + 1) : ℝ) :=
  Nat.find_spec (exists_lt_loxtonKnot_succ C t)

private lemma loxtonKnot_idx_le (C : ℕ → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (loxtonKnot C (loxtonIdx C t) : ℝ) ≤ t := by
  unfold loxtonIdx
  generalize_proofs hex
  rcases hn : Nat.find hex with _ | k
  · simpa [loxtonKnot] using ht
  · exact not_lt.mp (Nat.find_min hex (by rw [hn]; exact Nat.lt_succ_self k))

/-- Piecewise-linear interpolation `g` through the knots `(loxtonKnot C n, n / 2)`. -/
private noncomputable def loxtonPiecewise (C : ℕ → ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then t / 2
  else
    let n := loxtonIdx C t
    (n : ℝ) / 2 + (t - (loxtonKnot C n : ℝ)) /
      (2 * ((loxtonKnot C (n + 1) : ℝ) - (loxtonKnot C n : ℝ)))

private lemma loxtonPiecewise_eq_on_Icc (C : ℕ → ℕ) (n : ℕ) {t : ℝ}
    (hlo : (loxtonKnot C n : ℝ) ≤ t) (hhi : t ≤ (loxtonKnot C (n + 1) : ℝ)) :
    loxtonPiecewise C t =
      (n : ℝ) / 2 + (t - (loxtonKnot C n : ℝ)) /
        (2 * ((loxtonKnot C (n + 1) : ℝ) - (loxtonKnot C n : ℝ))) := by
  have hK_lt : (loxtonKnot C n : ℝ) < (loxtonKnot C (n + 1) : ℝ) :=
    Nat.cast_lt.mpr (loxtonKnot_strictMono C (Nat.lt_succ_self n))
  have hden_ne : (loxtonKnot C (n + 1) : ℝ) - (loxtonKnot C n : ℝ) ≠ 0 :=
    sub_ne_zero.mpr hK_lt.ne'
  by_cases ht0 : t ≤ 0
  · have hK0 : loxtonKnot C n = 0 := by
      exact_mod_cast le_antisymm (le_trans hlo ht0) (Nat.cast_nonneg _)
    have hn0 : n = 0 := by
      have hnid : n ≤ loxtonKnot C n := (loxtonKnot_strictMono C).id_le n
      omega
    subst hn0
    have ht_eq0 : t = 0 := le_antisymm ht0 (by simpa [loxtonKnot] using hlo)
    simp [loxtonPiecewise, ht_eq0, loxtonKnot]
  · simp only [loxtonPiecewise, ht0, ↓reduceIte]
    set m := loxtonIdx C t
    have hm_lt_K : t < (loxtonKnot C (m + 1) : ℝ) := lt_loxtonKnot_succ_idx C t
    have hm_le_K : (loxtonKnot C m : ℝ) ≤ t := loxtonKnot_idx_le C (le_of_not_ge ht0)
    by_cases ht_lt : t < (loxtonKnot C (n + 1) : ℝ)
    · have hm_eq : m = n := by
        have hm_le : m ≤ n := Nat.find_min' (exists_lt_loxtonKnot_succ C t) ht_lt
        by_contra hne
        have hle_K : (loxtonKnot C (m + 1) : ℝ) ≤ (loxtonKnot C n : ℝ) :=
          Nat.cast_le.mpr ((loxtonKnot_strictMono C).monotone (by omega))
        linarith
      rw [hm_eq]
    · have ht_eq : t = (loxtonKnot C (n + 1) : ℝ) := le_antisymm hhi (not_lt.mp ht_lt)
      have hm_eq : m = n + 1 := by
        have hm_le : m ≤ n + 1 := Nat.find_min' (exists_lt_loxtonKnot_succ C t) (by
          rw [ht_eq]; exact Nat.cast_lt.mpr (loxtonKnot_strictMono C (Nat.lt_succ_self (n + 1))))
        by_contra hne
        have hle_K : (loxtonKnot C (m + 1) : ℝ) ≤ (loxtonKnot C (n + 1) : ℝ) :=
          Nat.cast_le.mpr ((loxtonKnot_strictMono C).monotone (by omega))
        linarith
      rw [hm_eq, ht_eq]
      field_simp [hden_ne]
      push_cast
      ring

private lemma loxtonPiecewise_knot (C : ℕ → ℕ) (n : ℕ) :
    loxtonPiecewise C (loxtonKnot C n : ℝ) = (n : ℝ) / 2 := by
  simpa using loxtonPiecewise_eq_on_Icc C n le_rfl
    (Nat.cast_le.mpr ((loxtonKnot_strictMono C).monotone (Nat.le_succ n)))

private lemma loxtonPiecewise_continuous (C : ℕ → ℕ) : Continuous (loxtonPiecewise C) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx0 : x < 0
  · refine ((continuous_id.div_const 2).continuousAt).congr ?_
    filter_upwards [Iio_mem_nhds hx0] with t ht
    simp [loxtonPiecewise, le_of_lt ht]
  · have hx_nonneg : 0 ≤ x := not_lt.mp hx0
    set n := loxtonIdx C x
    have hx_lt : x < (loxtonKnot C (n + 1) : ℝ) := lt_loxtonKnot_succ_idx C x
    have hx_ge : (loxtonKnot C n : ℝ) ≤ x := loxtonKnot_idx_le C hx_nonneg
    let L : ℕ → ℝ → ℝ := fun m t =>
      (m : ℝ) / 2 + (t - (loxtonKnot C m : ℝ)) /
        (2 * ((loxtonKnot C (m + 1) : ℝ) - (loxtonKnot C m : ℝ)))
    have hL_cont : ∀ m, Continuous (L m) := fun m =>
      continuous_const.add ((continuous_id.sub continuous_const).div_const _)
    by_cases hxeq : x = (loxtonKnot C n : ℝ)
    · have hright : ContinuousWithinAt (loxtonPiecewise C) (Set.Ici x) x := by
        have hEq : Set.EqOn (loxtonPiecewise C) (L n) (Set.Icc x (loxtonKnot C (n + 1) : ℝ)) :=
          fun t ht => loxtonPiecewise_eq_on_Icc C n (hxeq ▸ ht.left) ht.right
        exact ((hL_cont n).continuousWithinAt).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Icc_mem_nhdsGE hx_lt) hEq) (hEq ⟨le_rfl, hx_lt.le⟩)
      have hleft : ContinuousWithinAt (loxtonPiecewise C) (Set.Iic x) x := by
        rcases eq_or_ne n 0 with hn0 | hn_ne
        · have hx_is0 : x = 0 := by rw [hxeq, hn0, loxtonKnot, Nat.cast_zero]
          have hEq : Set.EqOn (loxtonPiecewise C) (fun t => t / 2) (Set.Iic x) := fun t ht => by
            have ht0 : t ≤ 0 := hx_is0 ▸ ht
            simp [loxtonPiecewise, ht0]
          exact ((continuous_id.div_const 2).continuousWithinAt).congr hEq (hEq le_rfl)
        · obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero hn_ne
          have hprev_lt : (loxtonKnot C k : ℝ) < x := by
            rw [hxeq, hk]
            exact Nat.cast_lt.mpr (loxtonKnot_strictMono C (Nat.lt_succ_self k))
          have hEq : Set.EqOn (loxtonPiecewise C) (L k) (Set.Icc (loxtonKnot C k : ℝ) x) :=
            fun t ht => loxtonPiecewise_eq_on_Icc C k ht.left
              (by rw [← hk, ← hxeq]; exact ht.right)
          exact ((hL_cont k).continuousWithinAt).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (Icc_mem_nhdsLE hprev_lt) hEq) (hEq ⟨hprev_lt.le, le_rfl⟩)
      exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
    · refine ((hL_cont n).continuousAt).congr ?_
      filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne hx_ge (Ne.symm hxeq)) hx_lt] with t ht
      exact (loxtonPiecewise_eq_on_Icc C n ht.left.le ht.right.le).symm

private lemma loxtonPiecewise_strictMono (C : ℕ → ℕ) : StrictMono (loxtonPiecewise C) := by
  intro x y hxy
  by_cases hy0 : y ≤ 0
  · have hx0 : x ≤ 0 := le_trans hxy.le hy0
    simp only [loxtonPiecewise, hx0, hy0, ↓reduceIte]; linarith
  · have hy_pos : 0 < y := not_le.mp hy0
    set ny := loxtonIdx C y
    have hy_lt : y < (loxtonKnot C (ny + 1) : ℝ) := lt_loxtonKnot_succ_idx C y
    have hy_ge : (loxtonKnot C ny : ℝ) ≤ y := loxtonKnot_idx_le C hy_pos.le
    have hgy_ge : (ny : ℝ) / 2 ≤ loxtonPiecewise C y := by
      rw [loxtonPiecewise_eq_on_Icc C ny hy_ge hy_lt.le]
      have hden : 0 < 2 * ((loxtonKnot C (ny + 1) : ℝ) - (loxtonKnot C ny : ℝ)) := by
        have := Nat.cast_lt (α := ℝ).mpr (loxtonKnot_strictMono C (Nat.lt_succ_self ny)); linarith
      have := div_nonneg (sub_nonneg.mpr hy_ge) hden.le
      linarith
    by_cases hx0 : x ≤ 0
    · have hgx_le : loxtonPiecewise C x ≤ 0 := by
        simp only [loxtonPiecewise, hx0, ↓reduceIte]; linarith
      have hgy_pos : 0 < loxtonPiecewise C y := by
        rcases eq_or_ne ny 0 with hny0 | hny_ne
        · rw [loxtonPiecewise_eq_on_Icc C 0 (hny0 ▸ hy_ge) (hny0 ▸ hy_lt.le)]
          simp only [loxtonKnot, Nat.cast_zero, Nat.cast_one, zero_div, sub_zero, zero_add, mul_one]
          linarith
        · have : (1 : ℝ) ≤ (ny : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hny_ne
          linarith
      linarith
    · have hx_pos : 0 < x := not_le.mp hx0
      set nx := loxtonIdx C x
      have hx_lt : x < (loxtonKnot C (nx + 1) : ℝ) := lt_loxtonKnot_succ_idx C x
      have hx_ge : (loxtonKnot C nx : ℝ) ≤ x := loxtonKnot_idx_le C hx_pos.le
      have hnx_le : nx ≤ ny := by
        by_contra hlt
        have hle_K : (loxtonKnot C (ny + 1) : ℝ) ≤ (loxtonKnot C nx : ℝ) :=
          Nat.cast_le.mpr ((loxtonKnot_strictMono C).monotone (by omega))
        linarith
      rcases eq_or_lt_of_le hnx_le with hEq | hLt
      · rw [loxtonPiecewise_eq_on_Icc C nx hx_ge hx_lt.le,
          loxtonPiecewise_eq_on_Icc C nx (hEq ▸ hy_ge) (hEq ▸ hy_lt.le)]
        have hden : 0 < 2 * ((loxtonKnot C (nx + 1) : ℝ) - (loxtonKnot C nx : ℝ)) := by
          have := Nat.cast_lt (α := ℝ).mpr (loxtonKnot_strictMono C (Nat.lt_succ_self nx)); linarith
        linarith [div_lt_div_of_pos_right (sub_lt_sub_right hxy (loxtonKnot C nx : ℝ)) hden]
      · have hgx_lt : loxtonPiecewise C x < ((nx + 1 : ℕ) : ℝ) / 2 := by
          rw [loxtonPiecewise_eq_on_Icc C nx hx_ge hx_lt.le]
          have hden : 0 < (loxtonKnot C (nx + 1) : ℝ) - (loxtonKnot C nx : ℝ) := by
            have := Nat.cast_lt (α := ℝ).mpr (loxtonKnot_strictMono C (Nat.lt_succ_self nx))
            linarith
          have h1 : (x - (loxtonKnot C nx : ℝ)) /
              (2 * ((loxtonKnot C (nx + 1) : ℝ) - (loxtonKnot C nx : ℝ))) < 1 / 2 := by
            rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith
          push_cast; linarith
        have hcast : ((nx + 1 : ℕ) : ℝ) / 2 ≤ (ny : ℝ) / 2 := by
          have : ((nx + 1 : ℕ) : ℝ) ≤ (ny : ℝ) := Nat.cast_le.mpr hLt
          linarith
        linarith

private lemma loxtonPiecewise_tendsto (C : ℕ → ℕ) :
    Filter.Tendsto (loxtonPiecewise C) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  let m : ℕ := ⌈max (2 * b) 0⌉₊
  refine ⟨(loxtonKnot C m : ℝ), fun t ht => ?_⟩
  have hmono := (loxtonPiecewise_strictMono C).monotone ht
  rw [loxtonPiecewise_knot] at hmono
  linarith [Nat.le_ceil (max (2 * b) 0), le_max_left (2 * b) 0]

/-- **Theorem 9.1.2** (Loxton). There is a continuous, strictly increasing, unbounded function
`g : ℝ → ℝ` such that `g (numRoots β) ≤ normTrace β` for every cyclotomic integer `β`. The paper
quotes this from Loxton; here the existence of `g` is derived from
`exists_numRoots_le_of_normTrace_lt`. -/
theorem exists_loxton_function :
    ∃ g : ℝ → ℝ, Continuous g ∧ StrictMono g ∧
      Filter.Tendsto g Filter.atTop Filter.atTop ∧
      ∀ β : ℂ, IsCyclotomicInt β → g (numRoots β : ℝ) ≤ normTrace β := by
  choose C hC using exists_numRoots_le_of_normTrace_lt
  refine ⟨loxtonPiecewise C, loxtonPiecewise_continuous C, loxtonPiecewise_strictMono C,
    loxtonPiecewise_tendsto C, fun β hβ => ?_⟩
  by_cases h0 : numRoots β = 0
  · rw [h0, Nat.cast_zero, show (0 : ℝ) = (loxtonKnot C 0 : ℝ) by simp [loxtonKnot],
      loxtonPiecewise_knot]
    simpa using normTrace_nonneg β
  · have hβ_ne : β ≠ 0 := fun h => h0 (by rw [h, numRoots_zero])
    set n := loxtonIdx C (numRoots β : ℝ)
    have hlt_n : numRoots β < loxtonKnot C (n + 1) := by
      exact_mod_cast lt_loxtonKnot_succ_idx C (numRoots β : ℝ)
    have hge_n : loxtonKnot C n ≤ numRoots β := by
      exact_mod_cast loxtonKnot_idx_le C (Nat.cast_nonneg (numRoots β))
    have h1_le_n : 1 ≤ n := by
      by_contra hn0
      have hn_eq : n = 0 := by omega
      rw [hn_eq, loxtonKnot] at hlt_n
      omega
    have hg_le : loxtonPiecewise C (numRoots β : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / 2 := by
      rw [← loxtonPiecewise_knot C (n + 1)]
      exact (loxtonPiecewise_strictMono C).monotone (Nat.cast_le.mpr hlt_n.le)
    have hnt_ge : ((n + 1 : ℕ) : ℝ) / 2 ≤ normTrace β := by
      rcases eq_or_lt_of_le h1_le_n with hn1 | hn2
      · rw [← hn1]
        have := one_le_normTrace_of_ne_zero hβ.isIntegral hβ_ne
        norm_num; linarith
      · obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
        rw [hk] at hge_n ⊢
        have hgt_C : C (k + 3) < numRoots β := by
          have : C (k + 3) + 1 ≤ loxtonKnot C (k + 2) := le_max_right _ _
          omega
        by_contra hlt_nt
        have hle_C := hC (k + 3) β hβ (not_le.mp hlt_nt)
        omega
    exact le_trans hg_le hnt_ge

/-- **Corollary 11.1.5.** There is an absolute constant `C : ℕ` such that every cyclotomic integer
`β` with `normTrace β ≤ 5` satisfies `numRoots β ≤ C`. -/
theorem exists_numRoots_le_of_normTrace_le_five :
    ∃ C : ℕ, ∀ β : ℂ, IsCyclotomicInt β → normTrace β ≤ 5 → numRoots β ≤ C := by
  obtain ⟨C, hC⟩ := exists_numRoots_le_of_normTrace_lt 11
  exact ⟨C, fun β hβ h5 => hC β hβ (by linarith)⟩

/-! ### Rationality of `normTrace`, a parallelogram bound, and sums of at most `m` elements -/

/-- For every cyclotomic integer `β`, `normTrace β` is a rational number. -/
private lemma normTrace_mem_range_ratCast {β : ℂ} (hβ : IsCyclotomicInt β) :
    normTrace β ∈ Set.range ((↑) : ℚ → ℝ) := by
  obtain ⟨N, hN_pos, hmem⟩ := hβ.exists_mem_cyclotomic
  have : NeZero N := ⟨hN_pos.ne'⟩
  let x : ℂ := ∑ u : (ZMod N)ˣ,
    Complex.cyclotomicRingHom N u β * star (Complex.cyclotomicRingHom N u β)
  have hx_real : x = ((∑ u : (ZMod N)ˣ, ‖Complex.cyclotomicRingHom N u β‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [x]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcoe_hom : ∀ w : (ZMod N)ˣ, Complex.cyclotomicRingHom N w β =
      (Complex.cyclotomicSubfieldAut N w ⟨β, hmem⟩ : ℂ) := fun w => by
    rw [Complex.cyclotomicRingHom_apply]
    exact Complex.cyclotomicRingEquiv_coe N w ⟨β, hmem⟩
  have hx_mem : x ∈ Complex.cyclotomicIntermediateField N := by
    refine sum_mem fun u _ => ?_
    have hu_mem : Complex.cyclotomicRingHom N u β ∈ Complex.cyclotomicIntermediateField N := by
      rw [hcoe_hom u]; exact (Complex.cyclotomicSubfieldAut N u ⟨β, hmem⟩).property
    exact mul_mem hu_mem (Complex.star_mem_cyclotomicIntermediateField hu_mem)
  have hx_fix : ∀ v : (ZMod N)ˣ, Complex.cyclotomicRingHom N v x = x := by
    intro v
    dsimp [x]
    rw [map_sum]
    have hstar_eq : ∀ w : (ZMod N)ˣ,
        star (Complex.cyclotomicRingHom N w β) = Complex.cyclotomicRingHom N (-w) β := fun w => by
      rw [hcoe_hom w, hcoe_hom (-w), ← Complex.coe_cyclotomicSubfieldAut_neg_one N,
        ← Complex.cyclotomicSubfieldAut_mul_apply N (-1) w ⟨β, hmem⟩, neg_one_mul]
    have hcomp : ∀ w : (ZMod N)ˣ,
        Complex.cyclotomicRingHom N v (Complex.cyclotomicRingHom N w β) =
          Complex.cyclotomicRingHom N (v * w) β := fun w => by
      rw [hcoe_hom w, Complex.cyclotomicRingHom_apply, Complex.cyclotomicRingEquiv_coe,
        ← Complex.cyclotomicSubfieldAut_mul_apply, ← hcoe_hom (v * w)]
    have hsum_eq : ∑ u : (ZMod N)ˣ,
          Complex.cyclotomicRingHom N v
            (Complex.cyclotomicRingHom N u β * star (Complex.cyclotomicRingHom N u β)) =
        ∑ u : (ZMod N)ˣ,
          Complex.cyclotomicRingHom N (v * u) β *
            star (Complex.cyclotomicRingHom N (v * u) β) :=
      Finset.sum_congr rfl fun u _ => by
        rw [map_mul, hstar_eq u, hstar_eq (v * u), hcomp u, hcomp (-u), mul_neg]
    exact hsum_eq.trans (Equiv.sum_comp (Equiv.mulLeft v) (fun w : (ZMod N)ˣ =>
      Complex.cyclotomicRingHom N w β * star (Complex.cyclotomicRingHom N w β)))
  have hx_alg : IsAlgebraic ℚ x := by
    have : FiniteDimensional ℚ (Complex.cyclotomicIntermediateField N) :=
      IsCyclotomicExtension.finiteDimensional {N} ℚ _
    have hsub : IsIntegral ℚ (⟨x, hx_mem⟩ : Complex.cyclotomicIntermediateField N) :=
      Algebra.IsIntegral.isIntegral _
    exact (hsub.map (Complex.cyclotomicIntermediateField N).val).isAlgebraic
  have hconj_eq : conjFinset x = {x} := by
    rw [← image_cyclotomicRingHom_eq_conjFinset hx_mem]
    ext z; simp [hx_fix, eq_comm]
  have hdeg : (minpoly ℚ x).natDegree = 1 := by
    rw [← card_conjFinset hx_alg, hconj_eq, Finset.card_singleton]
  have hmonic : (minpoly ℚ x).Monic := minpoly.monic hx_alg.isIntegral
  have hp_eq : minpoly ℚ x = Polynomial.X + Polynomial.C ((minpoly ℚ x).coeff 0) := by
    have h1 := Polynomial.eq_X_add_C_of_degree_le_one
      (by rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, hdeg]; exact le_rfl)
    have hlc : (minpoly ℚ x).coeff 1 = 1 := hdeg ▸ hmonic.leadingCoeff
    rw [hlc, map_one, one_mul] at h1
    exact h1
  have haeval : Polynomial.aeval x (minpoly ℚ x) = 0 := minpoly.aeval ℚ x
  rw [hp_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haeval
  have hx_rat : x = ((-(minpoly ℚ x).coeff 0 : ℚ) : ℂ) := by
    have hcast : algebraMap ℚ ℂ ((minpoly ℚ x).coeff 0) = (((minpoly ℚ x).coeff 0 : ℚ) : ℂ) := rfl
    rw [hcast] at haeval
    push_cast
    exact eq_neg_of_add_eq_zero_left haeval
  have hsum_rat : ∑ u : (ZMod N)ˣ, ‖Complex.cyclotomicRingHom N u β‖ ^ 2 =
      ((-(minpoly ℚ x).coeff 0 : ℚ) : ℝ) := by
    have h := congrArg Complex.re (hx_real.symm.trans hx_rat)
    rw [Complex.ofReal_re, Complex.ratCast_re] at h
    exact h
  refine ⟨(-(minpoly ℚ x).coeff 0) / (Fintype.card (ZMod N)ˣ : ℚ), ?_⟩
  rw [normTrace_eq_avg_cyclotomic hmem, hsum_rat]
  push_cast; rfl

/-- Parallelogram upper bound for `normTrace` on a common cyclotomic field:
`normTrace (α - β) ≤ 2 * normTrace α + 2 * normTrace β`. -/
private lemma normTrace_sub_le {M : ℕ} (hM : 0 < M) {α β : ℂ}
    (hα : α ∈ Complex.cyclotomicIntermediateField M)
    (hβ : β ∈ Complex.cyclotomicIntermediateField M) :
    normTrace (α - β) ≤ 2 * normTrace α + 2 * normTrace β := by
  have : NeZero M := ⟨hM.ne'⟩
  rw [normTrace_eq_avg_cyclotomic (sub_mem hα hβ), normTrace_eq_avg_cyclotomic hα,
    normTrace_eq_avg_cyclotomic hβ]
  have hcard_pos : (0 : ℝ) < (Fintype.card (ZMod M)ˣ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ u : (ZMod M)ˣ, ‖Complex.cyclotomicRingHom M u (α - β)‖ ^ 2 ≤
      2 * (∑ u : (ZMod M)ˣ, ‖Complex.cyclotomicRingHom M u α‖ ^ 2) +
        2 * (∑ u : (ZMod M)ˣ, ‖Complex.cyclotomicRingHom M u β‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [map_sub]
    have htri := norm_sub_le (Complex.cyclotomicRingHom M u α) (Complex.cyclotomicRingHom M u β)
    have hnn := norm_nonneg (Complex.cyclotomicRingHom M u α - Complex.cyclotomicRingHom M u β)
    have hsq := sq_nonneg (‖Complex.cyclotomicRingHom M u α‖ - ‖Complex.cyclotomicRingHom M u β‖)
    nlinarith
  have hdiv := div_le_div_of_nonneg_right hsum hcard_pos.le
  linarith [add_div (2 * ∑ u : (ZMod M)ˣ, ‖Complex.cyclotomicRingHom M u α‖ ^ 2)
    (2 * ∑ u : (ZMod M)ˣ, ‖Complex.cyclotomicRingHom M u β‖ ^ 2) (Fintype.card (ZMod M)ˣ : ℝ),
    mul_div_assoc (2 : ℝ) (∑ u : (ZMod M)ˣ, ‖Complex.cyclotomicRingHom M u α‖ ^ 2)
      (Fintype.card (ZMod M)ˣ : ℝ),
    mul_div_assoc (2 : ℝ) (∑ u : (ZMod M)ˣ, ‖Complex.cyclotomicRingHom M u β‖ ^ 2)
      (Fintype.card (ZMod M)ˣ : ℝ)]

/-- The set of sums of at most `m` elements of `U ⊆ ℝ`. -/
private def nSum (U : Set ℝ) : ℕ → Set ℝ
  | 0 => {0}
  | n + 1 => nSum U n ∪ (fun p : ℝ × ℝ => p.fst + p.snd) '' (nSum U n ×ˢ U)

private lemma nSum_mono {U : Set ℝ} {m n : ℕ} (hmn : m ≤ n) : nSum U m ⊆ nSum U n := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact Set.Subset.trans ih Set.subset_union_left

private lemma sum_mem_nSum {ι : Type*} {U : Set ℝ} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ U) :
    ∑ i ∈ s, f i ∈ nSum U s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nSum]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.card_insert_of_notMem hat]
    exact Or.inr ⟨(∑ i ∈ t, f i, f a), ⟨ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      hf a (Finset.mem_insert_self a t)⟩, add_comm _ _⟩

private lemma isCompact_nSum {U : Set ℝ} (hU : IsCompact U) (m : ℕ) : IsCompact (nSum U m) := by
  induction m with
  | zero => exact isCompact_singleton
  | succ n ih => exact ih.union ((ih.prod hU).image continuous_add)

private lemma nSum_subset_rat {U : Set ℝ} (hU : U ⊆ Set.range ((↑) : ℚ → ℝ)) (m : ℕ) :
    nSum U m ⊆ Set.range ((↑) : ℚ → ℝ) := by
  induction m with
  | zero => rintro _ rfl; exact ⟨0, by simp⟩
  | succ n ih =>
    rintro x (hx | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩)
    · exact ih hx
    · obtain ⟨qa, rfl⟩ := ih ha
      obtain ⟨qb, rfl⟩ := hU hb
      exact ⟨qa + qb, by push_cast; rfl⟩

/-! ### Theorem 9.1.1: the closure of the set of normalized traces lies in `ℚ` -/

/-- The set of values `normTrace β` attained by cyclotomic integers `β`. -/
def normTraceSet : Set ℝ :=
  {x : ℝ | ∃ β : ℂ, IsCyclotomicInt β ∧ normTrace β = x}

/-- The truncation `closure normTraceSet ∩ [0, d]`, written `ℒ(d)` in the proof of
Theorem 9.1.1. -/
private def LL (d : ℝ) : Set ℝ :=
  closure normTraceSet ∩ Set.Icc 0 d

private lemma isCompact_LL (d : ℝ) : IsCompact (LL d) :=
  isCompact_Icc.of_isClosed_subset (isClosed_closure.inter isClosed_Icc) Set.inter_subset_right

private lemma loxtonClosed_LL_case_prime_sq {d γ : ℝ} {M_bound : ℕ}
    {x : ℕ → ℝ} {N : ℕ → ℕ} {β : ℕ → ℂ}
    (hx_tend' : Filter.Tendsto x Filter.atTop (nhds γ))
    (hx_lt : ∀ k, x k < d + 3 / 4) (hM_bound_lt : ∀ k, x k < (M_bound : ℝ) / 2)
    (hN_pos : ∀ k, 0 < N k) (hβ_cyc : ∀ k, IsCyclotomicInt (β k))
    (hβ_mem : ∀ k, β k ∈ Complex.cyclotomicIntermediateField (N k))
    (hβ_nt : ∀ k, normTrace (β k) = x k)
    (hmin : ∀ k (M : ℕ) (η : ℂ), 0 < M → M < N k → IsRootOfUnity η →
      η * β k ∉ Complex.cyclotomicIntermediateField M)
    (hinf_sq : ∀ K : ℕ, ∃ k ≥ K, ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ N k)
    {ε : ℝ} (hε : 0 < ε) : ∃ y ∈ nSum (LL d) M_bound, dist y γ < ε := by
  classical
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hx_tend' ε hε
  obtain ⟨k, hkK₁, p, hp, hp2⟩ := hinf_sq K₁
  let M := N k / p
  have hN_eq : p * M = N k :=
    Nat.mul_div_cancel' (dvd_trans (dvd_pow_self p (by norm_num)) hp2)
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hN_eq; exact (hN_pos k).ne' hN_eq.symm
  have hp_dvd_M : p ∣ M := by
    obtain ⟨q, hq⟩ := hp2
    exact ⟨q, Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hN_eq, hq, sq, mul_assoc])⟩
  obtain ⟨α, hα, hβ_sum, hnt_sum⟩ :=
    exists_decomp_prime_dvd hp hM_pos hp_dvd_M (hβ_cyc k).isIntegral (hN_eq.symm ▸ hβ_mem k)
  let s_nz := Finset.univ.filter (fun r : Fin p => α r ≠ 0)
  have htwo : 2 ≤ s_nz.card :=
    two_le_card_nonzero_of_minimal_conductor hp hM_pos
      (isRootOfUnity_zeta (Nat.mul_pos hp.pos hM_pos)) α (fun r => (hα r).right) hβ_sum
      (fun K η hK hKlt hη => hmin k K η hK (hN_eq ▸ hKlt) hη)
  have hcard_le : s_nz.card ≤ M_bound := by
    have hsum_ge : (s_nz.card : ℝ) ≤ x k := by
      rw [← hβ_nt k, hnt_sum]
      calc
        (s_nz.card : ℝ) = ∑ _r ∈ s_nz, (1 : ℝ) := by simp
        _ ≤ ∑ r ∈ s_nz, normTrace (α r) := Finset.sum_le_sum fun r hr =>
          one_le_normTrace_of_ne_zero (hα r).left (Finset.mem_filter.mp hr).right
        _ ≤ ∑ r : Fin p, normTrace (α r) :=
          Finset.sum_le_univ_sum_of_nonneg (fun r => normTrace_nonneg _)
    exact_mod_cast (by linarith [hM_bound_lt k] : (s_nz.card : ℝ) < (M_bound : ℝ)).le
  have hmem_LL : ∀ r ∈ s_nz, normTrace (α r) ∈ LL d := by
    intro r hr
    have hpair := normTrace_add_one_le_sum htwo α
      (fun i hi => ⟨(hα i).left, (Finset.mem_filter.mp hi).right⟩) hr
    have hsum_le : ∑ i ∈ s_nz, normTrace (α i) ≤ x k := by
      rw [← hβ_nt k, hnt_sum]
      exact Finset.sum_le_univ_sum_of_nonneg (fun i => normTrace_nonneg _)
    refine ⟨subset_closure ⟨α r,
      isCyclotomicInt_iff.mpr ⟨(hα r).left, M, hM_pos, (hα r).right⟩, rfl⟩,
      normTrace_nonneg _, by linarith [hx_lt k]⟩
  have hxk_eq : x k = ∑ r ∈ s_nz, normTrace (α r) := by
    rw [← hβ_nt k, hnt_sum, ← Finset.sum_filter_of_ne (p := fun r : Fin p => α r ≠ 0)]
    intro r _ hne h0; exact hne (by rw [h0, normTrace_zero])
  exact ⟨x k, hxk_eq ▸ nSum_mono hcard_le (sum_mem_nSum s_nz _ hmem_LL), hK₁ k hkK₁⟩

private lemma loxtonClosed_LL_large_prime_close {p M M_bound : ℕ} {d xk ε : ℝ}
    (hp : p.Prime) (hM_pos : 0 < M) (hd_ge1 : 1 ≤ d) (hε : 0 < ε)
    {γ_f : Fin p → ℂ}
    (hγ_f : ∀ r, IsIntegral ℤ (γ_f r) ∧ γ_f r ∈ Complex.cyclotomicIntermediateField M)
    {s_nz : Finset (Fin p)} (hX_lt : s_nz.card < M_bound) (htwo : 2 ≤ s_nz.card)
    (hmem_LL : ∀ r ∈ s_nz, normTrace (γ_f r) ∈ LL d)
    (hsplit : 2 * ((p : ℝ) - 1) * xk =
      2 * (((p - s_nz.card : ℕ) : ℝ) * ∑ r ∈ s_nz, normTrace (γ_f r)) +
        ∑ r ∈ s_nz, ∑ s ∈ s_nz, normTrace (γ_f r - γ_f s))
    (hp_gt_P₂ : ⌈6 * (M_bound : ℝ) ^ 2 * d / ε⌉₊ + 2 < p) :
    |xk - ∑ r ∈ s_nz, normTrace (γ_f r)| < ε / 2 := by
  let y : ℝ := ∑ r ∈ s_nz, normTrace (γ_f r)
  let D : ℝ := ∑ r ∈ s_nz, ∑ s ∈ s_nz, normTrace (γ_f r - γ_f s)
  have hy_nonneg : 0 ≤ y := Finset.sum_nonneg fun r _ => normTrace_nonneg _
  have hy_le_Md : y ≤ (M_bound : ℝ) * d := by
    calc
      y ≤ ∑ _r ∈ s_nz, d := Finset.sum_le_sum fun r hr => (hmem_LL r hr).right.right
      _ = (s_nz.card : ℝ) * d := by simp
      _ ≤ (M_bound : ℝ) * d :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hX_lt.le) (by linarith)
  have hD_nonneg : 0 ≤ D :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => normTrace_nonneg _
  have hD_le : D ≤ 4 * (M_bound : ℝ) ^ 2 * d := by
    calc
      D ≤ ∑ _r ∈ s_nz, ∑ _s ∈ s_nz, (4 * d) :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => by
          linarith [normTrace_sub_le hM_pos (hγ_f r).right (hγ_f s).right,
            (hmem_LL r hr).right.right, (hmem_LL s hs).right.right]
      _ = (s_nz.card : ℝ) ^ 2 * (4 * d) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (M_bound : ℝ) ^ 2 * (4 * d) := by
        have hX_leR : (s_nz.card : ℝ) ≤ (M_bound : ℝ) := Nat.cast_le.mpr hX_lt.le
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
      _ = 4 * (M_bound : ℝ) ^ 2 * d := by ring
  have hX_le_p : s_nz.card ≤ p := le_trans (Finset.card_le_univ s_nz) (by simp)
  have hdiff_eq : 2 * ((p : ℝ) - 1) * (xk - y) = D - 2 * ((s_nz.card : ℝ) - 1) * y := by
    rw [Nat.cast_sub hX_le_p] at hsplit
    dsimp [y, D] at hsplit ⊢; linarith
  have hterm2_nonneg : 0 ≤ 2 * ((s_nz.card : ℝ) - 1) * y := by
    have hX1 : (1 : ℝ) ≤ (s_nz.card : ℝ) := by exact_mod_cast (show 1 ≤ s_nz.card by omega)
    nlinarith
  have hterm2_le : 2 * ((s_nz.card : ℝ) - 1) * y ≤ 2 * (M_bound : ℝ) ^ 2 * d := by
    have hX_leR : (s_nz.card : ℝ) ≤ (M_bound : ℝ) := Nat.cast_le.mpr hX_lt.le
    have hM0 : (0 : ℝ) ≤ (M_bound : ℝ) := Nat.cast_nonneg M_bound
    nlinarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp.two_le; linarith
  have hxy_le : |xk - y| ≤ (3 * (M_bound : ℝ) ^ 2 * d) / ((p : ℝ) - 1) := by
    have h1 : |2 * ((p : ℝ) - 1) * (xk - y)| ≤ 6 * (M_bound : ℝ) ^ 2 * d := by
      rw [hdiff_eq, abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * ((p : ℝ) - 1))] at h1
    rw [le_div_iff₀ hp1_pos]; linarith
  have hP₂_lt : 6 * (M_bound : ℝ) ^ 2 * d / ε < (p : ℝ) - 1 := by
    have hp_R : ((⌈6 * (M_bound : ℝ) ^ 2 * d / ε⌉₊ : ℕ) : ℝ) + 2 < (p : ℝ) := by
      exact_mod_cast hp_gt_P₂
    linarith [Nat.le_ceil (6 * (M_bound : ℝ) ^ 2 * d / ε)]
  have hfrac_lt : (3 * (M_bound : ℝ) ^ 2 * d) / ((p : ℝ) - 1) < ε / 2 := by
    rw [div_lt_div_iff₀ hp1_pos two_pos]
    have hmul := mul_lt_mul_of_pos_left hP₂_lt hε
    rw [mul_div_cancel₀ _ hε.ne'] at hmul
    linarith
  exact lt_of_le_of_lt hxy_le hfrac_lt

private lemma loxtonClosed_LL_case_large_prime {n : ℕ} {γ : ℝ}
    {x : ℕ → ℝ} {N : ℕ → ℕ} {β : ℕ → ℂ} (hn2 : 2 ≤ n)
    (hx_tend' : Filter.Tendsto x Filter.atTop (nhds γ))
    (hx_lt : ∀ k, x k < (n : ℝ) / 2 + 3 / 4)
    (hM_bound_lt : ∀ k, x k < ((n + 2 : ℕ) : ℝ) / 2)
    (hN_pos : ∀ k, 0 < N k) (hβ_cyc : ∀ k, IsCyclotomicInt (β k))
    (hβ_mem : ∀ k, β k ∈ Complex.cyclotomicIntermediateField (N k))
    (hβ_nt : ∀ k, normTrace (β k) = x k)
    (hmin : ∀ k (M : ℕ) (η : ℂ), 0 < M → M < N k → IsRootOfUnity η →
      η * β k ∉ Complex.cyclotomicIntermediateField M)
    (hbdd : ∀ B : ℕ, ∃ K : ℕ, ∀ k ≥ K, B < N k)
    (hK_sq : ∃ K_sq : ℕ, ∀ k ≥ K_sq, ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ N k)
    {ε : ℝ} (hε : 0 < ε) : ∃ y ∈ nSum (LL ((n : ℝ) / 2)) (n + 2), dist y γ < ε := by
  classical
  let d : ℝ := (n : ℝ) / 2
  let M_bound : ℕ := n + 2
  have hd_ge1 : 1 ≤ d := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
    dsimp [d]; linarith
  obtain ⟨K_sq, hK_sq⟩ := hK_sq
  obtain ⟨K_ε, hK_ε⟩ := Metric.tendsto_atTop.mp hx_tend' (ε / 2) (half_pos hε)
  let P₁ : ℕ := 4 * M_bound * (n + 2) + 4
  let P₂ : ℕ := ⌈6 * (M_bound : ℝ) ^ 2 * d / ε⌉₊ + 2
  let P : ℕ := max P₁ P₂
  let B_P : ℕ := ∏ q ∈ (Finset.range (P + 1)).filter Nat.Prime, q
  obtain ⟨K_B, hK_B⟩ := hbdd B_P
  let k : ℕ := max K_sq (max K_ε K_B)
  have hsq_k : ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ N k := hK_sq k (le_max_left _ _)
  have hbig_p : ∃ p : ℕ, p.Prime ∧ p ∣ N k ∧ P < p := by
    by_contra hnone; push Not at hnone
    have hdvd_B : N k ∣ B_P := dvd_prod_of_squarefree (hN_pos k) hsq_k fun p hp hpdvd =>
      Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hnone p hp hpdvd)), hp⟩
    have hB_pos : 0 < B_P := Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).right.pos
    have hle_B : N k ≤ B_P := Nat.le_of_dvd hB_pos hdvd_B
    have hgt_B : B_P < N k := hK_B k (le_trans (le_max_right _ _) (le_max_right _ _))
    omega
  obtain ⟨p, hp, hp_dvd, hp_gt⟩ := hbig_p
  let M := N k / p
  have hN_eq : p * M = N k := Nat.mul_div_cancel' hp_dvd
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hN_eq; exact (hN_pos k).ne' hN_eq.symm
  have hcop : Nat.Coprime p M := hp.coprime_iff_not_dvd.mpr fun hpm =>
    hsq_k p hp (by rw [← hN_eq, sq]; exact mul_dvd_mul_left p hpm)
  obtain ⟨α, hα, hβ_sum, hparseval⟩ :=
    exists_decomp_prime_coprime hp hM_pos hcop (hβ_cyc k).isIntegral (hN_eq.symm ▸ hβ_mem k)
  obtain ⟨γ_f, hγ_f, hβ_γ, hlower, hsplit⟩ :=
    shift_by_max_freq hp hM_pos α hα hβ_sum hparseval
  let s_nz := Finset.univ.filter (fun r : Fin p => γ_f r ≠ 0)
  have hX_lt : s_nz.card < M_bound := by
    have hp_posR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hp1 : (0 : ℝ) < 2 * ((p : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp.two_le; linarith
    have hM0 : (0 : ℝ) ≤ (M_bound : ℝ) := Nat.cast_nonneg M_bound
    have h1 : (p : ℝ) * (s_nz.card : ℝ) < (p : ℝ) * (M_bound : ℝ) := by
      rw [hβ_nt k] at hlower
      have := mul_lt_mul_of_pos_left (hM_bound_lt k) hp1
      nlinarith
    exact_mod_cast lt_of_mul_lt_mul_left h1 hp_posR.le
  have htwo : 2 ≤ s_nz.card :=
    two_le_card_nonzero_of_minimal_conductor hp hM_pos (isRootOfUnity_zeta hp.pos) γ_f
      (fun r => (hγ_f r).right) hβ_γ (fun K η hK hKlt hη => hmin k K η hK (hN_eq ▸ hKlt) hη)
  let y : ℝ := ∑ r ∈ s_nz, normTrace (γ_f r)
  have hp_gt_P₁ : P₁ < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hp_gt_P₂ : P₂ < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  have hf0_pos : 0 < p - s_nz.card := by
    have : M_bound ≤ P₁ := by dsimp [P₁, M_bound]; nlinarith
    omega
  have hy_lt : y < d + 1 := by
    have hD_nonneg : 0 ≤ ∑ r ∈ s_nz, ∑ s ∈ s_nz, normTrace (γ_f r - γ_f s) :=
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => normTrace_nonneg _
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp.two_le; linarith
    have hlt_mul : ((p - s_nz.card : ℕ) : ℝ) * y < ((p : ℝ) - 1) * (d + 3 / 4) := by
      rw [hβ_nt k] at hsplit
      exact lt_of_le_of_lt (by dsimp [y] at hsplit ⊢; linarith)
        (mul_lt_mul_of_pos_left (hx_lt k) hp1)
    have hkey : ((p : ℝ) - 1) * (d + 3 / 4) ≤ ((p - s_nz.card : ℕ) : ℝ) * (d + 1) := by
      rw [Nat.cast_sub (by omega : s_nz.card ≤ p)]
      have hX_leR : (s_nz.card : ℝ) ≤ (M_bound : ℝ) := Nat.cast_le.mpr hX_lt.le
      have hp_R : 4 * (M_bound : ℝ) * ((n : ℝ) + 2) + 4 < (p : ℝ) := by
        dsimp [P₁] at hp_gt_P₁; exact_mod_cast hp_gt_P₁
      have hd_le : d + 1 ≤ (n : ℝ) + 2 := by dsimp [d]; linarith
      have hM0 : (0 : ℝ) ≤ (M_bound : ℝ) := Nat.cast_nonneg M_bound
      nlinarith
    exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt_mul hkey) (Nat.cast_pos.mpr hf0_pos).le
  have hmem_LL : ∀ r ∈ s_nz, normTrace (γ_f r) ∈ LL d := by
    intro r hr
    have hpair := normTrace_add_one_le_sum htwo γ_f
      (fun i hi => ⟨(hγ_f i).left, (Finset.mem_filter.mp hi).right⟩) hr
    refine ⟨subset_closure ⟨γ_f r,
      isCyclotomicInt_iff.mpr ⟨(hγ_f r).left, M, hM_pos, (hγ_f r).right⟩, rfl⟩,
      normTrace_nonneg _, by dsimp [y] at hy_lt; linarith⟩
  have hxy_close : |x k - y| < ε / 2 :=
    loxtonClosed_LL_large_prime_close hp hM_pos hd_ge1 hε hγ_f hX_lt htwo hmem_LL
      (hβ_nt k ▸ hsplit) hp_gt_P₂
  refine ⟨y, nSum_mono hX_lt.le (sum_mem_nSum s_nz _ hmem_LL), ?_⟩
  have hdist_xk : dist γ (x k) < ε / 2 := by
    rw [dist_comm]
    exact hK_ε k (le_trans (le_max_left _ _) (le_max_right _ _))
  have hdist_xy : dist (x k) y < ε / 2 := by rwa [Real.dist_eq]
  rw [dist_comm]
  exact lt_of_le_of_lt (dist_triangle γ (x k) y) (by linarith)

private lemma LL_half_nat_subset_rat (n : ℕ) :
    LL ((n : ℝ) / 2) ⊆ Set.range ((↑) : ℚ → ℝ) := by
  classical
  induction n with
  | zero =>
    intro γ ⟨_, hγ_ge, hγ_le⟩
    exact ⟨0, by simp [le_antisymm (by simpa using hγ_le) hγ_ge]⟩
  | succ n ih =>
    by_cases hn1 : n ≤ 1
    · intro γ ⟨hγ_cl, _, hγ_le⟩
      have hsub : normTraceSet ⊆ ({0} : Set ℝ) ∪ Set.Ici 1 := by
        rintro x ⟨β, hβ, rfl⟩
        by_cases h0 : β = 0
        · left; simp [h0, normTrace_zero]
        · right; exact one_le_normTrace_of_ne_zero hβ.isIntegral h0
      have hγ_le1 : γ ≤ 1 := by
        have : ((n + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show n + 1 ≤ 2 by omega)
        linarith
      rcases closure_minimal hsub (isClosed_singleton.union isClosed_Ici) hγ_cl with rfl | hge1
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [le_antisymm hγ_le1 hge1]⟩
    · have hn2 : 2 ≤ n := by omega
      let d : ℝ := (n : ℝ) / 2
      intro γ ⟨hγ_cl, _, hγ_le⟩
      have hγ_le' : γ ≤ d + 1 / 2 := by dsimp [d]; push_cast at hγ_le; linarith
      obtain ⟨x_raw, hx_mem, hx_tend⟩ := mem_closure_iff_seq_limit.mp hγ_cl
      obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
        (hx_tend.eventually (Iio_mem_nhds (by linarith : γ < d + 3 / 4)))
      let x : ℕ → ℝ := fun k => x_raw (k + K₀)
      have hx_tend' : Filter.Tendsto x Filter.atTop (nhds γ) :=
        hx_tend.comp (Filter.tendsto_add_atTop_nat K₀)
      have hx_lt : ∀ k, x k < d + 3 / 4 := fun k => hK₀ (k + K₀) (Nat.le_add_left K₀ k)
      have hmin_all : ∀ k, ∃ (N : ℕ) (β' : ℂ),
          0 < N ∧ IsCyclotomicInt β' ∧ β' ∈ Complex.cyclotomicIntermediateField N ∧
          normTrace β' = x k ∧
          ∀ (M : ℕ) (η : ℂ), 0 < M → M < N → IsRootOfUnity η →
            η * β' ∉ Complex.cyclotomicIntermediateField M := fun k => by
        obtain ⟨β_raw, hβ_raw, hnt_raw⟩ := hx_mem (k + K₀)
        obtain ⟨N, β', hN_pos, hβ'_cyc, hβ'_mem, hβ'_nt, _, hmin⟩ :=
          exists_minimal_conductor hβ_raw
        exact ⟨N, β', hN_pos, hβ'_cyc, hβ'_mem, hβ'_nt.trans hnt_raw, hmin⟩
      choose N β hN_pos hβ_cyc hβ_mem hβ_nt hmin using hmin_all
      let M_bound : ℕ := n + 2
      have hM_bound_lt : ∀ k, x k < (M_bound : ℝ) / 2 := fun k => by
        have hk := hx_lt k
        dsimp only [M_bound, d] at hk ⊢
        push_cast; linarith
      by_cases hbdd : ∃ B : ℕ, ∀ K : ℕ, ∃ k ≥ K, N k ≤ B
      · obtain ⟨B, hB⟩ := hbdd
        have hBfac_pos : 0 < B.factorial := Nat.factorial_pos B
        have : NeZero B.factorial := ⟨hBfac_pos.ne'⟩
        let S_B : Set ℂ := {z : ℂ | IsCyclotomicInt z ∧
          z ∈ Complex.cyclotomicIntermediateField B.factorial ∧ normTrace z ≤ d + 1}
        let T_B : Set ℝ := normTrace '' S_B
        have hT_B_closed : IsClosed T_B :=
          ((finite_isCyclotomicInt_mem_of_normTrace_le hBfac_pos (d + 1)).image normTrace).isClosed
        have hγ_mem_TB : γ ∈ T_B := by
          rw [← hT_B_closed.closure_eq, Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hx_tend' ε hε
          obtain ⟨k, hkK₁, hkB⟩ := hB K₁
          have : NeZero (N k) := ⟨(hN_pos k).ne'⟩
          have hβk_S : β k ∈ S_B :=
            ⟨hβ_cyc k, cyclotomicIntermediateField_le_of_dvd
              (Nat.dvd_factorial (hN_pos k) hkB) (hβ_mem k), by linarith [hβ_nt k, hx_lt k]⟩
          exact ⟨x k, ⟨β k, hβk_S, hβ_nt k⟩, by rw [dist_comm]; exact hK₁ k hkK₁⟩
        obtain ⟨z, hz, rfl⟩ := hγ_mem_TB
        exact normTrace_mem_range_ratCast hz.left
      · push Not at hbdd
        have hnSum_closed : IsClosed (nSum (LL d) M_bound) :=
          (isCompact_nSum (isCompact_LL d) M_bound).isClosed
        suffices hγ_nSum : γ ∈ nSum (LL d) M_bound from nSum_subset_rat ih M_bound hγ_nSum
        rw [← hnSum_closed.closure_eq, Metric.mem_closure_iff]
        by_cases hinf_sq : ∀ K : ℕ, ∃ k ≥ K, ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ N k
        · intro ε hε
          obtain ⟨y, hy, hdist⟩ := loxtonClosed_LL_case_prime_sq hx_tend' hx_lt hM_bound_lt
            hN_pos hβ_cyc hβ_mem hβ_nt hmin hinf_sq hε
          exact ⟨y, hy, by rwa [dist_comm]⟩
        · push Not at hinf_sq
          intro ε hε
          obtain ⟨y, hy, hdist⟩ := loxtonClosed_LL_case_large_prime hn2 hx_tend' hx_lt hM_bound_lt
            hN_pos hβ_cyc hβ_mem hβ_nt hmin hbdd hinf_sq hε
          exact ⟨y, hy, by rwa [dist_comm]⟩

/-- **Theorem 9.1.1.** The closure in `ℝ` of the set of values `normTrace β`, for `β` a
cyclotomic integer, is contained in `ℚ`. -/
theorem closure_normTraceSet_subset_range_ratCast :
    closure normTraceSet ⊆ Set.range ((↑) : ℚ → ℝ) := by
  intro γ hγ
  have hγ_nonneg : 0 ≤ γ :=
    closure_minimal (by rintro x ⟨β, _, rfl⟩; exact normTrace_nonneg β) isClosed_Ici hγ
  let n : ℕ := ⌈2 * γ⌉₊
  have hγ_le : γ ≤ (n : ℝ) / 2 := by linarith [Nat.le_ceil (2 * γ)]
  exact LL_half_nat_subset_rat n ⟨hγ, hγ_nonneg, hγ_le⟩

end Papers.arxiv_1004_0665
