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

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_1002_4435.Encodings
public import Papers.arxiv_1002_4435.HamiltonianIdeals

import PaperLib.RingTheory.Nullstellensatz.ZeroDimensional
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Recognizing Uniquely Hamiltonian Graphs: Decomposition and Examples (Section 3)

Formalization of the cycle ideal radicality (`cycencodingthm`), Hamiltonian ideal decomposition
(`H_Gcountscycles`, `H_Gdecompthm`), uniquely Hamiltonian criteria, and Examples 3.11--3.12
(`ejc.tex:673-794`) from Section 3 of J. A. De Loera, C. Hillar, P. N. Malkin, and M. Omar,
*"Recognizing Graph Theoretic Properties with Polynomial Ideals"* (`arXiv:1002.4435v3`). The cycle
ideal definitions, reduced Gröbner bases (`cycleGB`), and affine Hilbert series corollary reside in
`Papers.arxiv_1002_4435.HamiltonianIdeals`.

All declarations live in `namespace Papers.arxiv_1002_4435` and use standard Lean axioms.

## Main declarations

* `cycencodingthm_directedFin`, `cycencodingthm_undirectedFin`, `cycencodingthm_directed`,
  `cycencodingthm_undirected`, `undirectedCycleIdeal_eq_inf_directedCycleIdeal`
* `zeroLocus_hamiltonianIdeal_eq_iUnion`, `zeroLocus_hamiltonianIdeal_toDigraph_eq_iUnion`,
  `isRadical_hamiltonianIdeal`, `hamiltonianIdeal_eq_iInf_directedCycleIdeal`,
  `hamiltonianIdeal_toDigraph_eq_iInf_undirectedCycleIdeal`, `IsUniquelyDirectedHamiltonian`,
  `IsUniquelyUndirectedHamiltonian`, `isUniquelyDirectedHamiltonian_iff_exists_cycleIdeal`,
  `isUniquelyUndirectedHamiltonian_iff_exists_cycleIdeal`,
  `natCard_zeroLocus_hamiltonianIdeal_eq_natCard_standardMonomials`,
  `isUniquelyDirectedHamiltonian_iff_natCard_standardMonomials`,
  `isUniquelyUndirectedHamiltonian_iff_natCard_standardMonomials`
* `example1Digraph`, `hamiltonianIdeal_example1Digraph_eq_directedCycleIdeal`, `k4PaperCycles`,
  `k4PaperCycles_duplicates`, `k4PaperCycleTuples`, `directedCycleArcs_k4PaperCycleTuples`,
  `hamiltonianIdeal_completeGraph_fin4_eq_iInf_twelve`,
  `hamiltonianIdeal_completeGraph_fin4_eq_iInf_six`,
  `hamiltonianIdeal_completeGraph_fin4_eq_iInf_three_undirected`,
  `not_isUniquelyUndirectedHamiltonian_completeGraph_fin4`,
  `hamiltonianIdeal_example1Digraph_zmod11`, `hamiltonianIdeal_completeGraph_fin4_zmod5`,
  `isUniquelyUndirectedHamiltonian_completeGraph_fin3`,
  `hamiltonianIdeal_completeGraph_fin3_zmod7`

## Source correspondence

* `ejc.tex` (Section 3, lines 673-794):
  Lemma 3.6 (`cycencodingthm`), Lemma 3.8, Theorem 3.9, Corollary 3.10 (`ejc.tex:760-764`),
  and Examples 3.11--3.12 (`ejc.tex:768-793`).

## Formalization Notes

* `ejc.tex:780-788`: `K_4` cycles `C_1..C_{12}` contain 6 duplicate pairs and yield 6 distinct
  directed cycles (`k4PaperCycles_duplicates`).
-/

public section

namespace Papers.arxiv_1002_4435

open MvPolynomial
open scoped MonomialOrder

/-! ### 4. Cycle Ideal Radicality and Zero-Locus Counts (`cycencodingthm`) -/

section CycEncodingThm

private lemma vanishingIdeal_zeroLocus_eq_self_of_natCard_standardMonomials_le_card
    {K σ : Type*} [Field K] (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ K))
    (hfin : (m.standardMonomials I).Finite) {S : Finset (σ → K)}
    (hS : (S : Set (σ → K)) ⊆ zeroLocus K I)
    (hle : Nat.card (m.standardMonomials I) ≤ S.card) :
    vanishingIdeal K (zeroLocus K I) = I := by
  have : Module.Finite K (MvPolynomial σ K ⧸ I) :=
    finite_quotient_of_finite_standardMonomials m I hfin
  rw [← finrank_quotient_eq_natCard_standardMonomials m I] at hle
  let ev : S → Module.Dual K (MvPolynomial σ K ⧸ I) := fun x ↦
    (Ideal.Quotient.liftₐ I (aeval (x : σ → K)) fun p hp ↦ hS x.2 p hp).toLinearMap
  have hev : LinearIndependent K ev :=
    (linearIndependent_eval_zeroLocus (k := K) (K := K) I).comp
      (fun x : S ↦ (⟨x.1, hS x.2⟩ : zeroLocus K I))
      (fun _ _ hxy ↦ Subtype.ext (congrArg (fun z : zeroLocus K I ↦ z.1) hxy))
  have hcard_eq : Fintype.card S =
      Module.finrank K (Module.Dual K (MvPolynomial σ K ⧸ I)) := by
    rw [Fintype.card_coe, Subspace.dual_finrank_eq]
    exact le_antisymm (by simpa [Fintype.card_coe, Subspace.dual_finrank_eq] using
      hev.fintype_card_le_finrank) hle
  have hspan := hev.span_eq_top_of_card_eq_finrank' hcard_eq
  refine le_antisymm (fun f hf ↦ Ideal.Quotient.eq_zero_iff_mem.mp
    ((Module.forall_dual_apply_eq_zero_iff K (Ideal.Quotient.mk I f)).mp fun φ ↦ ?_))
    (le_vanishingIdeal_zeroLocus I)
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂])
    (fun _ _ _ hψ ↦ by simp [hψ]) (hspan ▸ Submodule.mem_top : φ ∈ _)
  rintro _ ⟨x, rfl⟩; exact hf x.1 (hS x.2)

private lemma cycencoding_of_inj_mem {k : ℕ} {K σ ι : Type*} [Field K] [Fintype σ] [Fintype ι]
    (I : Ideal (MvPolynomial (Fin k) K)) (f : σ → (Fin k → K)) (hf : Function.Injective f)
    (hmem : ∀ s, f s ∈ zeroLocus K I) (g : ι → (Fin k →₀ ℕ)) (hg : Function.Injective g)
    (hstd : (MonomialOrder.degLex : MonomialOrder (Fin k)).standardMonomials I = Set.range g)
    (hcard : Fintype.card σ = Fintype.card ι) :
    I.IsRadical ∧ vanishingIdeal K (zeroLocus K I) = I ∧
      zeroLocus K I = Set.range f ∧ Nat.card (zeroLocus K I) = Fintype.card σ := by
  classical
  let S : Finset (Fin k → K) := Finset.univ.image f
  have hSsub : (S : Set (Fin k → K)) ⊆ zeroLocus K I := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rintro _ ⟨s, rfl⟩; exact hmem s
  have hfin : ((MonomialOrder.degLex : MonomialOrder (Fin k)).standardMonomials I).Finite := by
    rw [hstd]; exact Set.finite_range _
  have hstd_card : Nat.card ((MonomialOrder.degLex : MonomialOrder (Fin k)).standardMonomials I) =
      Fintype.card ι := by
    rw [hstd]; exact (Nat.card_congr (Equiv.ofInjective g hg).symm).trans Nat.card_eq_fintype_card
  have hle : Nat.card ((MonomialOrder.degLex : MonomialOrder (Fin k)).standardMonomials I) ≤
      S.card := by rw [hstd_card, Finset.card_image_of_injective _ hf, Finset.card_univ, hcard]
  refine ⟨isRadical_of_natCard_standardMonomials_le_card MonomialOrder.degLex _ hfin hSsub hle,
    vanishingIdeal_zeroLocus_eq_self_of_natCard_standardMonomials_le_card _ _ hfin hSsub hle,
    ?_, ?_⟩
  · rw [zeroLocus_eq_of_natCard_standardMonomials_le_card MonomialOrder.degLex _ hfin hSsub hle]
    ext x; simp [S]
  · rw [natCard_zeroLocus_eq_natCard_standardMonomials_of_le_card MonomialOrder.degLex _ hfin
      hSsub hle, hstd_card, hcard]

private lemma zpow_fin_neg_eq {k : ℕ} [NeZero k] {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω k) (j : Fin k) :
    ω ^ ((-j : Fin k).val : ℤ) = ω ^ (-(j.val : ℤ)) := by
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero (show ((-j : Fin k).val + j.val) % k = 0 from by
    change (-j + j).val = 0; simp)
  have heq : ((-j : Fin k).val : ℤ) = -(j.val : ℤ) + (k : ℤ) * (q : ℤ) := by omega
  rw [heq, zpow_add₀ (hω.ne_zero (NeZero.ne k)), zpow_mul]
  simp only [zpow_natCast, hω.pow_eq_one, one_pow, mul_one]

private lemma directed_pt_mem_zeroLocus {k : ℕ} (hk : 0 < k) {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω k) (r : Fin k) :
    (fun j : Fin k ↦ ω ^ (r.val + j.val)) ∈ zeroLocus K (directedCycleIdealFin hk ω) := by
  rw [directedCycleIdealFin_def, zeroLocus_span]; rintro _ ⟨i, rfl⟩
  rw [directedCycleGen_def]; split_ifs with hi
  · simp only [map_sub, map_mul, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    have hpow : ω ^ (r.val + (k - 2 - i.val)) = ω ^ (k - 1 - i.val) * ω ^ (r.val + (k - 1)) := by
      calc ω ^ (r.val + (k - 2 - i.val))
          = ω ^ (r.val + (k - 2 - i.val)) * ω ^ k := by rw [hω.pow_eq_one, mul_one]
        _ = ω ^ ((k - 1 - i.val) + (r.val + (k - 1))) := by
            rw [← pow_add, show r.val + (k - 2 - i.val) + k = (k - 1 - i.val) + (r.val + (k - 1))
              by omega]
        _ = ω ^ (k - 1 - i.val) * ω ^ (r.val + (k - 1)) := pow_add _ _ _
    rw [hpow, sub_self]
  · simp only [map_sub, map_pow, map_one, aeval_X]
    rw [← pow_mul, mul_comm _ k, pow_mul, hω.pow_eq_one, one_pow, sub_self]

private lemma undirected_base_eval_zero {k : ℕ} (hk : 2 < k) {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω k) (s : ℤ) (hs : s = 1 ∨ s = -1) (i : Fin k) :
    aeval (fun j : Fin k ↦ ω ^ (s * (j.val : ℤ))) (undirectedCycleGen hk ω i) = 0 := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  have hd : ω ^ 3 - ω ≠ 0 := omega_cube_sub_omega_ne_zero hk hω
  have hwsk : ω ^ (s * (k : ℤ)) = 1 := by
    rw [mul_comm, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow]
  have hw_k2 : ω ^ (s * ((k - 2 : ℕ) : ℤ)) = ω ^ (-(2 * s)) := by
    have h := congrArg (· * ω ^ (-(2 * s))) hwsk
    rw [one_mul, ← zpow_add₀ hω0] at h; rcases hs with rfl | rfl <;> convert h using 2 <;> omega
  have hw_k1 : ω ^ (s * ((k - 1 : ℕ) : ℤ)) = ω ^ (-s) := by
    have h := congrArg (· * ω ^ (-s)) hwsk
    rw [one_mul, ← zpow_add₀ hω0] at h; rcases hs with rfl | rfl <;> convert h using 2 <;> omega
  have zp : ∀ a b : ℤ, ω ^ a * ω ^ b = ω ^ (a + b) := fun a b ↦ (zpow_add₀ hω0 a b).symm
  have zp3 : ∀ a : ℤ, ω ^ 3 * ω ^ a = ω ^ (3 + a) := fun a ↦ by
    rw [← zpow_natCast ω 3]; exact zp 3 a
  have zp1 : ∀ a : ℤ, ω * ω ^ a = ω ^ (1 + a) := fun a ↦ by
    nth_rw 1 [← zpow_one ω]; exact zp 1 a
  rw [undirectedCycleGen_def]; split_ifs with hi1 hi2
  · apply mul_left_cancel₀ hd; rw [mul_zero]
    simp only [map_add, map_mul, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      mul_add, hw_k2, hw_k1]
    have hdiv : ∀ a b : K, (ω ^ 3 - ω) * (a / (ω ^ 3 - ω) * b) = a * b := fun a b ↦ by
      rw [← mul_assoc, mul_div_cancel₀ _ hd]
    rw [hdiv, hdiv, sub_mul, sub_mul, sub_mul, zp3, zp1, zp, zp, zp, zp]
    rcases hs with rfl | rfl
    · rw [show (3 : ℤ) + 1 * (i.val : ℤ) = ((i.val : ℤ) + 4) + -(1 : ℤ) by ring,
        show (1 : ℤ) + 1 * (i.val : ℤ) = ((i.val : ℤ) + 3) + -(2 * 1) by ring,
        show (1 - (i.val : ℤ)) + -(2 * (1 : ℤ)) = (-(i.val : ℤ)) + -(1 : ℤ) by ring]; ring
    · rw [show (3 : ℤ) + -1 * (i.val : ℤ) = (1 - (i.val : ℤ)) + -(2 * (-1 : ℤ)) by ring,
        show (1 : ℤ) + -1 * (i.val : ℤ) = (-(i.val : ℤ)) + -(-1 : ℤ) by ring,
        show ((i.val : ℤ) + 3) + -(2 * (-1 : ℤ)) = ((i.val : ℤ) + 4) + -(-1 : ℤ) by ring]; ring
  · simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      hw_k2, hw_k1]
    rcases hs with rfl | rfl
    · have h0 : ω ^ (-(2 * (1 : ℤ))) - ω⁻¹ * ω ^ (-(1 : ℤ)) = 0 := by
        rw [← zpow_neg_one, zp]; ring_nf
      rw [h0, mul_zero]
    · have h0 : ω ^ (-(2 * (-1 : ℤ))) - ω * ω ^ (-(-1 : ℤ)) = 0 := by rw [zp1]; ring_nf
      rw [h0, zero_mul]
  · simp only [map_sub, map_pow, map_one, aeval_X]
    rw [← zpow_natCast, ← zpow_mul, mul_assoc, mul_comm _ (k : ℤ), ← mul_assoc, zpow_mul,
      hwsk, one_zpow, sub_self]

private lemma undirected_pt_mem_zeroLocus {k : ℕ} (hk : 2 < k) {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω k) (p : Fin 2 × Fin k) :
    (if p.1 = 0 then fun j : Fin k ↦ ω ^ (p.2.val + j.val)
     else fun j : Fin k ↦ ω ^ ((p.2.val : ℤ) - (j.val : ℤ))) ∈
      zeroLocus K (undirectedCycleIdealFin hk ω) := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  rw [undirectedCycleIdealFin_def, zeroLocus_span]; rintro _ ⟨i, rfl⟩
  have hscale : ∀ (s : ℤ), s = 1 ∨ s = -1 →
      aeval (fun j : Fin k ↦ ω ^ ((p.2.val : ℤ) + s * (j.val : ℤ)))
        (undirectedCycleGen hk ω i) = 0 := fun s hs ↦ by
    have hbase := undirected_base_eval_zero hk hω s hs i
    have hpt : (fun j : Fin k ↦ ω ^ ((p.2.val : ℤ) + s * (j.val : ℤ))) =
        fun j : Fin k ↦ ω ^ (p.2.val : ℤ) * ω ^ (s * (j.val : ℤ)) :=
      funext fun j ↦ zpow_add₀ hω0 _ _
    rw [hpt, undirectedCycleGen_def] at *; split_ifs at hbase ⊢
    · simp only [map_add, map_mul, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
        at hbase ⊢; linear_combination ω ^ (p.2.val : ℤ) * hbase
    · simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
        at hbase ⊢; linear_combination (ω ^ (p.2.val : ℤ)) ^ 2 * hbase
    · simp only [map_sub, map_pow, map_one, aeval_X, mul_pow] at hbase ⊢
      rw [zpow_natCast, ← pow_mul, mul_comm p.2.val k, pow_mul, hω.pow_eq_one, one_pow, one_mul]
      exact hbase
  split_ifs
  · simpa [← zpow_natCast, one_mul] using hscale 1 (Or.inl rfl)
  · simpa [sub_eq_add_neg, neg_one_mul] using hscale (-1) (Or.inr rfl)

/-- **Lemma `cycencodingthm` (directed, `Fin k`)**. -/
theorem cycencodingthm_directedFin {k : ℕ} (hk : 0 < k) {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω k) :
    (directedCycleIdealFin hk ω).IsRadical ∧
      vanishingIdeal K (zeroLocus K (directedCycleIdealFin hk ω)) = directedCycleIdealFin hk ω ∧
      zeroLocus K (directedCycleIdealFin hk ω) =
        Set.range (fun r : Fin k ↦ fun j : Fin k ↦ ω ^ (r.val + j.val)) ∧
      Nat.card (zeroLocus K (directedCycleIdealFin hk ω)) = k := by
  have : NeZero k := ⟨hk.ne'⟩
  have h := cycencoding_of_inj_mem (σ := Fin k) (ι := Fin k) (directedCycleIdealFin hk ω)
    (fun r j : Fin k ↦ ω ^ (r.val + j.val))
    (fun r₁ r₂ h ↦ Fin.ext (hω.pow_inj r₁.isLt r₂.isLt (by simpa using congrFun h 0)))
    (directed_pt_mem_zeroLocus hk hω) (dMon hk) (dMon_inj hk)
    (standardMonomials_directedCycleIdealFin_eq hk ω) rfl
  exact ⟨h.1, h.2.1, h.2.2.1, by simpa using h.2.2.2⟩

/-- **Lemma `cycencodingthm` (undirected, `Fin k`)**. -/
theorem cycencodingthm_undirectedFin {k : ℕ} (hk : 2 < k) {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω k) :
    (undirectedCycleIdealFin hk ω).IsRadical ∧
      vanishingIdeal K (zeroLocus K (undirectedCycleIdealFin hk ω)) = undirectedCycleIdealFin hk ω ∧
      zeroLocus K (undirectedCycleIdealFin hk ω) =
        Set.range (fun p : Fin 2 × Fin k ↦
          if p.1 = 0 then fun j : Fin k ↦ ω ^ (p.2.val + j.val)
          else fun j : Fin k ↦ ω ^ ((p.2.val : ℤ) - (j.val : ℤ))) ∧
      Nat.card (zeroLocus K (undirectedCycleIdealFin hk ω)) = 2 * k := by
  have : NeZero k := ⟨by omega⟩; have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  let f : Fin 2 × Fin k → (Fin k → K) := fun p ↦
    if p.1 = 0 then fun j ↦ ω ^ (p.2.val + j.val)
    else fun j ↦ ω ^ ((p.2.val : ℤ) - (j.val : ℤ))
  have hdiff : ∀ {r₁ r₂ : Fin k}, (fun j : Fin k ↦ ω ^ (r₁.val + j.val)) ≠
      (fun j : Fin k ↦ ω ^ ((r₂.val : ℤ) - (j.val : ℤ))) := fun {r₁ r₂} h ↦ by
    obtain rfl : r₁ = r₂ := Fin.ext (hω.pow_inj r₁.isLt r₂.isLt (by simpa using congrFun h 0))
    have h1 := congrFun h ⟨1, by omega⟩; dsimp only [Fin.val_mk] at h1
    rw [← zpow_natCast, Nat.cast_add, Nat.cast_one, zpow_add₀ hω0, zpow_one,
      sub_eq_add_neg, zpow_add₀ hω0, zpow_neg_one] at h1
    have h' := mul_left_cancel₀ (zpow_ne_zero (r₁.val : ℤ) hω0) h1
    exact omega_sq_ne_one hk hω (by rw [pow_two]; calc ω * ω = ω * ω⁻¹ := by rw [← h']
      _ = 1 := mul_inv_cancel₀ hω0)
  have hf_inj : Function.Injective f := by
    rintro ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ h; dsimp only [f] at h; fin_cases a₁ <;> fin_cases a₂
    · exact Prod.ext rfl (Fin.ext (hω.pow_inj r₁.isLt r₂.isLt (by simpa using congrFun h 0)))
    · change (fun j : Fin k ↦ ω ^ (r₁.val + j.val)) =
        (fun j : Fin k ↦ ω ^ ((r₂.val : ℤ) - (j.val : ℤ))) at h; exact absurd h hdiff
    · change (fun j : Fin k ↦ ω ^ ((r₁.val : ℤ) - (j.val : ℤ))) =
        (fun j : Fin k ↦ ω ^ (r₂.val + j.val)) at h; exact absurd h.symm hdiff
    · exact Prod.ext rfl (Fin.ext (hω.pow_inj r₁.isLt r₂.isLt (by simpa using congrFun h 0)))
  have h := cycencoding_of_inj_mem (σ := Fin 2 × Fin k) (ι := Fin 2 × Fin k)
    (undirectedCycleIdealFin hk ω) f hf_inj (undirected_pt_mem_zeroLocus hk hω) (uMon hk)
    (uMon_inj hk) (standardMonomials_undirectedCycleIdealFin_eq hk ω) rfl
  exact ⟨h.1, h.2.1, h.2.2.1, by simpa [Fintype.card_prod] using h.2.2.2⟩

private lemma isRadical_map_algEquiv {σ τ K : Type*} [Field K]
    (Φ : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K) {I : Ideal (MvPolynomial σ K)}
    (hI : I.IsRadical) : (I.map Φ.toRingHom).IsRadical := fun f ⟨m, hm⟩ ↦ by
  obtain ⟨g, hg, hfg⟩ := (Ideal.mem_map_iff_of_surjective Φ.toRingHom Φ.surjective).mp hm
  have h1 : (Φ.symm f) ^ m ∈ I := by rw [← map_pow, ← hfg]; simpa using hg
  simpa using Ideal.mem_map_of_mem Φ.toRingHom (hI ⟨m, h1⟩)

private lemma vanishingIdeal_zeroLocus_map_algEquiv {σ τ K : Type*} [Field K]
    (Φ : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K) {I : Ideal (MvPolynomial σ K)}
    (hI : vanishingIdeal K (zeroLocus K I) = I) :
    vanishingIdeal K (zeroLocus K (I.map Φ.toRingHom)) = I.map Φ.toRingHom := by
  refine le_antisymm (fun f hf ↦ ?_) (le_vanishingIdeal_zeroLocus _)
  have hf' : Φ.symm f ∈ vanishingIdeal K (zeroLocus K I) := fun y hy ↦ by
    have hmem : (affineCoordAlgEquiv K Φ).symm y ∈ zeroLocus K (I.map Φ.toRingHom) := by
      rw [zeroLocus_map_algEquiv_eq_preimage, Set.mem_preimage, Equiv.apply_symm_apply]; exact hy
    have hev := hf _ hmem; rwa [affineCoordAlgEquiv_symm, aeval_affineCoordAlgEquiv] at hev
  rw [hI] at hf'; simpa using Ideal.mem_map_of_mem Φ.toRingHom hf'

/-- **Lemma `cycencodingthm` (directed, transported to `V`)**. -/
theorem cycencodingthm_directed {n : ℕ} (hn : 0 < n) {V K : Type*} [Field K]
    (v : Fin n ≃ V) {ω : K} (hω : IsPrimitiveRoot ω n) :
    (directedCycleIdeal hn v.toEmbedding ω).IsRadical ∧
      vanishingIdeal K (zeroLocus K (directedCycleIdeal hn v.toEmbedding ω)) =
        directedCycleIdeal hn v.toEmbedding ω ∧
      zeroLocus K (directedCycleIdeal hn v.toEmbedding ω) =
        {x : V → K | ∃ r : Fin n, ∀ j : Fin n, x (v j) = ω ^ (r.val + j.val)} ∧
      Nat.card (zeroLocus K (directedCycleIdeal hn v.toEmbedding ω)) = n := by
  obtain ⟨hrad, hvan, hzl, hcard⟩ := cycencodingthm_directedFin hn hω
  have hmap : directedCycleIdeal hn v.toEmbedding ω =
      (directedCycleIdealFin hn ω).map (renameEquiv K v).toRingHom :=
    directedCycleIdeal_eq_map_rename hn v.toEmbedding ω
  rw [hmap]
  refine ⟨isRadical_map_algEquiv (renameEquiv K v) hrad,
    vanishingIdeal_zeroLocus_map_algEquiv (renameEquiv K v) hvan, ?_, ?_⟩
  · ext x; rw [mem_zeroLocus_map_algEquiv_iff]
    have hcomp : (fun s ↦ aeval x (renameEquiv K v (X s))) = x ∘ v := by ext s; simp
    rw [hcomp, hzl]; simp [Set.mem_range, funext_iff, eq_comm]
  · exact (Nat.card_congr (zeroLocusMapAlgEquiv K (renameEquiv K v) _)).trans hcard

/-- **Lemma `cycencodingthm` (undirected, transported to `V`)**. -/
theorem cycencodingthm_undirected {n : ℕ} (hn : 2 < n) {V K : Type*} [Field K]
    (v : Fin n ≃ V) {ω : K} (hω : IsPrimitiveRoot ω n) :
    (undirectedCycleIdeal hn v.toEmbedding ω).IsRadical ∧
      vanishingIdeal K (zeroLocus K (undirectedCycleIdeal hn v.toEmbedding ω)) =
        undirectedCycleIdeal hn v.toEmbedding ω ∧
      zeroLocus K (undirectedCycleIdeal hn v.toEmbedding ω) =
        zeroLocus K (directedCycleIdeal (by omega) v.toEmbedding ω) ∪
          zeroLocus K (directedCycleIdeal (by omega) (revAtZeroFin.trans v).toEmbedding ω) ∧
      Nat.card (zeroLocus K (undirectedCycleIdeal hn v.toEmbedding ω)) = 2 * n := by
  have : NeZero n := ⟨by omega⟩; have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  obtain ⟨hrad, hvan, hzl, hcard⟩ := cycencodingthm_undirectedFin hn hω
  have hd₁ := (cycencodingthm_directed (by omega) v hω).2.2.1
  have hd₂ := (cycencodingthm_directed (by omega) (revAtZeroFin.trans v) hω).2.2.1
  have hmap : undirectedCycleIdeal hn v.toEmbedding ω =
      (undirectedCycleIdealFin hn ω).map (renameEquiv K v).toRingHom :=
    undirectedCycleIdeal_eq_map_rename hn v.toEmbedding ω
  rw [hmap]
  refine ⟨isRadical_map_algEquiv (renameEquiv K v) hrad,
    vanishingIdeal_zeroLocus_map_algEquiv (renameEquiv K v) hvan, ?_, ?_⟩
  · ext x; rw [mem_zeroLocus_map_algEquiv_iff]
    have hcomp : (fun s ↦ aeval x (renameEquiv K v (X s))) = x ∘ v := by ext s; simp
    rw [hcomp, hzl, Set.mem_union, hd₁, hd₂]
    simp only [Set.mem_range, Set.mem_ofPred_eq, funext_iff, Equiv.trans_apply,
      revAtZeroFin_apply, Function.comp_apply]
    constructor
    · rintro ⟨⟨a, r⟩, h⟩; fin_cases a
      · exact Or.inl ⟨r, fun j ↦ (h j).symm⟩
      · refine Or.inr ⟨r, fun j ↦ ?_⟩
        have hj : x (v (-j)) = ω ^ ((r.val : ℤ) - ((-j : Fin n).val : ℤ)) := by
          simpa using (h (-j)).symm
        rw [hj, sub_eq_add_neg, zpow_add₀ hω0, ← zpow_fin_neg_eq hω (-j), neg_neg,
          ← zpow_add₀ hω0, ← Nat.cast_add, zpow_natCast]
    · rintro (⟨r, h⟩ | ⟨r, h⟩)
      · exact ⟨(0, r), fun j ↦ by simp [(h j).symm]⟩
      · refine ⟨(1, r), fun j ↦ ?_⟩
        have hj : x (v j) = ω ^ (r.val + (-j : Fin n).val) := by
          simpa using h (-j)
        change ω ^ ((r.val : ℤ) - (j.val : ℤ)) = x (v j)
        rw [hj, sub_eq_add_neg, zpow_add₀ hω0, ← zpow_fin_neg_eq hω j, ← zpow_add₀ hω0,
          ← Nat.cast_add, zpow_natCast]
  · exact (Nat.card_congr (zeroLocusMapAlgEquiv K (renameEquiv K v) _)).trans hcard

/-- `undirectedCycleIdeal` equals the intersection of forward and reversed `directedCycleIdeal`s.
-/
theorem undirectedCycleIdeal_eq_inf_directedCycleIdeal {n : ℕ} (hn : 2 < n) {V K : Type*}
    [Field K] (v : Fin n ≃ V) {ω : K} (hω : IsPrimitiveRoot ω n) :
    undirectedCycleIdeal hn v.toEmbedding ω =
      directedCycleIdeal (by omega) v.toEmbedding ω ⊓
        directedCycleIdeal (by omega) (revAtZeroFin.trans v).toEmbedding ω := by
  have hu := cycencodingthm_undirected hn v hω
  have hd₁ := cycencodingthm_directed (by omega) v hω
  have hd₂ := cycencodingthm_directed (by omega) (revAtZeroFin.trans v) hω
  have hunion : ∀ S T : Set (V → K),
      vanishingIdeal K (S ∪ T) = vanishingIdeal K S ⊓ vanishingIdeal K T := fun S T ↦ by
    ext p; simp [mem_vanishingIdeal_iff, or_imp, forall_and]
  rw [← hu.2.1, hu.2.2.1, hunion, hd₁.2.1, hd₂.2.1]

/-- Invariance of `directedCycleIdeal` under cyclic shifts `shiftFin r`. -/
theorem directedCycleIdeal_shift {n : ℕ} (hn : 0 < n) {V K : Type*} [Field K]
    (v : Fin n ≃ V) (r : Fin n) {ω : K} (hω : IsPrimitiveRoot ω n) :
    directedCycleIdeal hn ((shiftFin r).trans v).toEmbedding ω =
      directedCycleIdeal hn v.toEmbedding ω := by
  have : NeZero n := ⟨hn.ne'⟩
  have h₁ := cycencodingthm_directed hn ((shiftFin r).trans v) hω
  have h₂ := cycencodingthm_directed hn v hω
  rw [← h₁.2.1, ← h₂.2.1]; congr 1; rw [h₁.2.2.1, h₂.2.2.1]; ext x
  simp only [Set.mem_ofPred_eq, Equiv.trans_apply, shiftFin_apply]
  have hpow : ∀ a b : Fin n, ω ^ (a.val + b.val) = ω ^ ((a + b).val) := fun a b ↦ by
    rw [Fin.val_add, ← Nat.div_add_mod (a.val + b.val) n, pow_add, pow_mul, hω.pow_eq_one,
      one_pow, one_mul, Nat.div_add_mod]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a - r, fun j ↦ ?_⟩, fun ⟨b, hb⟩ ↦ ⟨b + r, fun j ↦ ?_⟩⟩
  · have hj := ha (-r + j); rw [show r + (-r + j) = j by abel] at hj
    rw [hj, hpow, hpow]; congr 2; abel
  · rw [hb (r + j), hpow, hpow]; congr 2; abel

/-- Invariance of `undirectedCycleIdeal` under reversal `revAtZeroFin`. -/
theorem undirectedCycleIdeal_rev {n : ℕ} (hn : 2 < n) {V K : Type*} [Field K]
    (v : Fin n ≃ V) {ω : K} (hω : IsPrimitiveRoot ω n) :
    undirectedCycleIdeal hn (revAtZeroFin.trans v).toEmbedding ω =
      undirectedCycleIdeal hn v.toEmbedding ω := by
  have : NeZero n := ⟨by omega⟩
  rw [undirectedCycleIdeal_eq_inf_directedCycleIdeal hn _ hω,
    undirectedCycleIdeal_eq_inf_directedCycleIdeal hn v hω, inf_comm]
  congr 2; ext j; simp [revAtZeroFin_apply]

/-- Invariance of `undirectedCycleIdeal` under cyclic shifts `shiftFin r`. -/
theorem undirectedCycleIdeal_shift {n : ℕ} (hn : 2 < n) {V K : Type*} [Field K]
    (v : Fin n ≃ V) (r : Fin n) {ω : K} (hω : IsPrimitiveRoot ω n) :
    undirectedCycleIdeal hn ((shiftFin r).trans v).toEmbedding ω =
      undirectedCycleIdeal hn v.toEmbedding ω := by
  have : NeZero n := ⟨by omega⟩
  rw [undirectedCycleIdeal_eq_inf_directedCycleIdeal hn _ hω,
    undirectedCycleIdeal_eq_inf_directedCycleIdeal hn v hω,
    directedCycleIdeal_shift (by omega) v r hω]
  congr 1
  have hcomp : revAtZeroFin.trans ((shiftFin r).trans v) =
      (shiftFin (-r)).trans (revAtZeroFin.trans v) := by
    ext j; simp [revAtZeroFin_apply, shiftFin_apply]; abel
  rw [hcomp, directedCycleIdeal_shift (by omega) _ (-r) hω]

end CycEncodingThm

/-! ### 5. Hamiltonian Decomposition (`H_Gcountscycles`, `H_Gdecompthm`) & Uniqueness -/

section HamiltonianDecomposition

/-- Local decidable adjacency for `G.toDigraph`. -/
local instance instDecidableRelToDigraphAdj {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel G.toDigraph.Adj :=
  inferInstanceAs (DecidableRel G.Adj)

/-- **Lemma `H_Gcountscycles` (directed, `ejc.tex:724-736`)**:
`V(H_D) = ⋃ C, V(H_{D, C})` over all directed Hamiltonian cycle tuples `v`. -/
theorem zeroLocus_hamiltonianIdeal_eq_iUnion {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj] {K : Type*} [Field K]
    {ω : K} (hω : IsPrimitiveRoot ω (Fintype.card V)) :
    zeroLocus K (hamiltonianIdeal D ω) =
      ⋃ (v : Fin (Fintype.card V) ≃ V) (_ : IsDirectedCycleTuple D v.toEmbedding),
        zeroLocus K (directedCycleIdeal Fintype.card_pos v.toEmbedding ω) := by
  classical
  let n : ℕ := Fintype.card V; have hn : 0 < n := Fintype.card_pos; have : NeZero n := ⟨hn.ne'⟩
  ext x; simp only [Set.mem_iUnion, mem_zeroLocus_hamiltonianIdeal_iff, Algebra.algebraMap_self,
    RingHom.id_apply]
  constructor
  · rintro ⟨hpow, hadj⟩; obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    let f : V → V := fun v ↦ (hadj v).choose
    have hf_adj : ∀ v : V, D.Adj v (f v) := fun v ↦ (hadj v).choose_spec.1
    have hf_val : ∀ v : V, x (f v) = ω * x v := fun v ↦ (hadj v).choose_spec.2
    have hiter : ∀ m : ℕ, x (f^[m] v₀) = ω ^ m * x v₀ := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', hf_val, ih, pow_succ', mul_assoc]
    have hx0 : x v₀ ≠ 0 := fun h ↦
      (zero_ne_one : (0 : K) ≠ 1) (by simpa [h, hn.ne'] using hpow v₀)
    let g : Fin n → V := fun m ↦ f^[m.val] v₀
    have hg_inj : Function.Injective g := fun a b hab ↦ Fin.ext <|
      hω.pow_inj a.isLt b.isLt (mul_right_cancel₀ hx0 (by simpa [g, hiter] using congrArg x hab))
    let v : Fin n ≃ V := Equiv.ofBijective g
      ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, Fintype.card_fin n⟩)
    have hfn : f (f^[n - 1] v₀) = v₀ := by
      obtain ⟨j, hj⟩ := v.surjective (f^[n] v₀)
      have hωn : ω ^ n = 1 := hω.pow_eq_one
      have hxj : ω ^ j.val * x v₀ = ω ^ (0 : ℕ) * x v₀ := by
        have hx := congrArg x hj
        simpa only [v, Equiv.ofBijective_apply, g, hiter, hωn, one_mul, pow_zero] using hx
      have hj0 : j = 0 := Fin.ext (hω.pow_inj j.isLt hn (mul_right_cancel₀ hx0 hxj))
      rw [← Function.iterate_succ_apply' f (n - 1) v₀, show (n - 1).succ = n by omega, ← hj, hj0]
      change f^[0] v₀ = v₀; simp
    have hv_cyc : IsDirectedCycleTuple D v.toEmbedding :=
      (isDirectedCycleTuple_def _ _).mpr fun i ↦ by
      change D.Adj (g i) (g (i + 1)); by_cases hlast : i.val + 1 < n
      · simp only [g, fin_val_add_one, Nat.mod_eq_of_lt hlast, Function.iterate_succ_apply']
        exact hf_adj _
      · have hieq : i.val = n - 1 := by omega
        have hi0 : (i + 1).val = 0 := by
          rw [fin_val_add_one, show i.val + 1 = n by omega, Nat.mod_self]
        simp only [g, hi0, hieq, Function.iterate_zero, id_eq]; conv_rhs => rw [← hfn]
        exact hf_adj _
    obtain ⟨r, hr_lt, hr⟩ := hω.eq_pow_of_pow_eq_one (hpow v₀)
    refine ⟨v, hv_cyc, ?_⟩; rw [(cycencodingthm_directed hn v hω).2.2.1]
    exact ⟨⟨r, hr_lt⟩, fun j ↦ by change x (g j) = _; rw [hiter, ← hr, ← pow_add, add_comm j.val r]⟩
  · rintro ⟨v, hv, hx⟩
    rw [(cycencodingthm_directed hn v hω).2.2.1] at hx; obtain ⟨r, hr⟩ := hx
    refine ⟨fun u ↦ ?_, fun u ↦ ⟨v (v.symm u + 1), ?_, ?_⟩⟩
    · rw [← v.apply_symm_apply u, hr (v.symm u), ← pow_mul, mul_comm _ n, pow_mul,
        hω.pow_eq_one, one_pow]
    · simpa using (isDirectedCycleTuple_def _ _).mp hv (v.symm u)
    · conv_rhs => rw [← v.apply_symm_apply u, hr (v.symm u)]
      rw [hr (v.symm u + 1), fin_val_add_one]
      have hdiv : r.val + ((v.symm u).val + 1) =
          n * (((v.symm u).val + 1) / n) + (r.val + ((v.symm u).val + 1) % n) := by
        have := Nat.div_add_mod ((v.symm u).val + 1) n; omega
      calc ω ^ (r.val + ((v.symm u).val + 1) % n)
          = ω ^ (n * (((v.symm u).val + 1) / n)) * ω ^ (r.val + ((v.symm u).val + 1) % n) := by
              rw [pow_mul, hω.pow_eq_one, one_pow, one_mul]
        _ = ω ^ (r.val + ((v.symm u).val + 1)) := by rw [← pow_add, ← hdiv]
        _ = ω * ω ^ (r.val + (v.symm u).val) := by rw [← add_assoc, pow_succ']

/-- **Lemma `H_Gcountscycles` (doubly covered undirected, `ejc.tex:724-736`)**. -/
theorem zeroLocus_hamiltonianIdeal_toDigraph_eq_iUnion {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.toDigraph.Adj] (hn : 2 < Fintype.card V)
    {K : Type*} [Field K] {ω : K} (hω : IsPrimitiveRoot ω (Fintype.card V)) :
    zeroLocus K (hamiltonianIdeal G.toDigraph ω) =
      ⋃ (v : Fin (Fintype.card V) ≃ V) (_ : IsDirectedCycleTuple G.toDigraph v.toEmbedding),
        zeroLocus K (undirectedCycleIdeal hn v.toEmbedding ω) := by
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  rw [zeroLocus_hamiltonianIdeal_eq_iUnion G.toDigraph hω]
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun v hv ↦ Set.subset_iUnion_of_subset v <|
      Set.subset_iUnion_of_subset hv ?_) (Set.iUnion₂_subset fun v hv ↦ ?_)
  · rw [(cycencodingthm_undirected hn v hω).2.2.1]; exact Set.subset_union_left
  · rw [(cycencodingthm_undirected hn v hω).2.2.1]
    exact Set.union_subset
      (Set.subset_iUnion_of_subset v (Set.subset_iUnion_of_subset hv Set.Subset.rfl))
      (Set.subset_iUnion_of_subset (revAtZeroFin.trans v)
        (Set.subset_iUnion_of_subset (isDirectedCycleTuple_rev_toDigraph G hv) Set.Subset.rfl))

/-- `hamiltonianIdeal D ω` is radical and equals
`vanishingIdeal K (zeroLocus K (hamiltonianIdeal D ω))`. -/
theorem isRadical_hamiltonianIdeal {V : Type*} [Fintype V] [Nonempty V] (D : Digraph V)
    [DecidableRel D.Adj] {K : Type*} [Field K] {ω : K} (hω : IsPrimitiveRoot ω (Fintype.card V)) :
    (hamiltonianIdeal D ω).IsRadical ∧
      vanishingIdeal K (zeroLocus K (hamiltonianIdeal D ω)) = hamiltonianIdeal D ω := by
  have hsplit : ∀ v : V, ∃ S : Finset K,
      (∏ c ∈ S, (X v - C c : MvPolynomial V K)) ∈ hamiltonianIdeal D ω := fun v ↦ by
    refine ⟨Polynomial.nthRootsFinset (Fintype.card V) (1 : K), ?_⟩
    have hpoly := congrArg (Polynomial.aeval (X v : MvPolynomial V K))
      (Polynomial.X_pow_sub_one_eq_prod Fintype.card_pos hω)
    simp only [map_sub, map_pow, map_one, map_prod, Polynomial.aeval_X, Polynomial.aeval_C,
      algebraMap_eq] at hpoly
    rw [← hpoly, hamiltonianIdeal_def]; exact Ideal.subset_span (.inl ⟨v, rfl⟩)
  exact ⟨Ideal.isRadical_of_forall_prod_X_sub_C_mem _ hsplit,
    Ideal.vanishingIdeal_zeroLocus_eq_self_of_forall_prod_X_sub_C_mem _ hsplit⟩

private lemma vanishingIdeal_iUnion_eq_iInf {V K : Type*} [Field K] {ι : Type*}
    {P : ι → Prop} (I : Ideal (MvPolynomial V K)) (J : ι → Ideal (MvPolynomial V K))
    (hvanI : vanishingIdeal K (zeroLocus K I) = I)
    (hvanJ : ∀ i, vanishingIdeal K (zeroLocus K (J i)) = J i)
    (hzl : zeroLocus K I = ⋃ (i : ι) (_ : P i), zeroLocus K (J i)) :
    I = ⨅ (i : ι) (_ : P i), J i := by
  rw [← hvanI, hzl]; ext p
  simp only [mem_vanishingIdeal_iff, Set.mem_iUnion, exists_prop, forall_exists_index, and_imp,
    Ideal.mem_iInf]
  refine ⟨fun hp i hi ↦ ?_, fun hp x i hi hx ↦ ?_⟩
  · rw [← hvanJ i, mem_vanishingIdeal_iff]; exact fun x hx ↦ hp x i hi hx
  · have hpi := hp i hi; rw [← hvanJ i, mem_vanishingIdeal_iff] at hpi; exact hpi x hx

/-- **Theorem `H_Gdecompthm` (directed, `ejc.tex:740-756`)**:
`H_D = ⋂_C H_{D, C}` over all directed Hamiltonian cycles of `D`. -/
theorem hamiltonianIdeal_eq_iInf_directedCycleIdeal {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj] {K : Type*} [Field K]
    {ω : K} (hω : IsPrimitiveRoot ω (Fintype.card V)) :
    hamiltonianIdeal D ω =
      ⨅ (v : Fin (Fintype.card V) ≃ V) (_ : IsDirectedCycleTuple D v.toEmbedding),
        directedCycleIdeal Fintype.card_pos v.toEmbedding ω :=
  vanishingIdeal_iUnion_eq_iInf _ _ (isRadical_hamiltonianIdeal D hω).2
    (fun v ↦ (cycencodingthm_directed Fintype.card_pos v hω).2.1)
    (zeroLocus_hamiltonianIdeal_eq_iUnion D hω)

/-- **Theorem `H_Gdecompthm` (doubly covered undirected, `ejc.tex:740-756`)**:
`H_{G̃} = ⋂_C H_{G̃, C}` over all cycles of `G`. -/
theorem hamiltonianIdeal_toDigraph_eq_iInf_undirectedCycleIdeal {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.toDigraph.Adj] (hn : 2 < Fintype.card V)
    {K : Type*} [Field K] {ω : K} (hω : IsPrimitiveRoot ω (Fintype.card V)) :
    hamiltonianIdeal G.toDigraph ω =
      ⨅ (v : Fin (Fintype.card V) ≃ V) (_ : IsDirectedCycleTuple G.toDigraph v.toEmbedding),
        undirectedCycleIdeal hn v.toEmbedding ω :=
  vanishingIdeal_iUnion_eq_iInf _ _ (isRadical_hamiltonianIdeal G.toDigraph hω).2
    (fun v ↦ (cycencodingthm_undirected hn v hω).2.1)
    (zeroLocus_hamiltonianIdeal_toDigraph_eq_iUnion G hn hω)

/-- A directed graph on `n` vertices is *uniquely Hamiltonian* if it has a unique directed
Hamiltonian cycle up to cyclic shifts (`n` cycle tuples). -/
def IsUniquelyDirectedHamiltonian {V : Type*} [Fintype V] [NeZero (Fintype.card V)]
    (D : Digraph V) : Prop :=
  ∃ v₀ : Fin (Fintype.card V) ≃ V, IsDirectedCycleTuple D v₀.toEmbedding ∧
    ∀ v : Fin (Fintype.card V) ≃ V, IsDirectedCycleTuple D v.toEmbedding →
      ∃ r : Fin (Fintype.card V), v = (shiftFin r).trans v₀

lemma isUniquelyDirectedHamiltonian_def {V : Type*} [Fintype V] [NeZero (Fintype.card V)]
    (D : Digraph V) :
    IsUniquelyDirectedHamiltonian D =
      ∃ v₀ : Fin (Fintype.card V) ≃ V, IsDirectedCycleTuple D v₀.toEmbedding ∧
        ∀ v : Fin (Fintype.card V) ≃ V, IsDirectedCycleTuple D v.toEmbedding →
          ∃ r : Fin (Fintype.card V), v = (shiftFin r).trans v₀ := by
  delta IsUniquelyDirectedHamiltonian; rfl

/-- An undirected simple graph is *uniquely Hamiltonian* if it has a unique Hamiltonian cycle up to
cyclic shift and reversal (`2n` directed cycle tuples). -/
def IsUniquelyUndirectedHamiltonian {V : Type*} [Fintype V] [NeZero (Fintype.card V)]
    (G : SimpleGraph V) : Prop :=
  ∃ v₀ : Fin (Fintype.card V) ≃ V, IsDirectedCycleTuple G.toDigraph v₀.toEmbedding ∧
    ∀ v : Fin (Fintype.card V) ≃ V, IsDirectedCycleTuple G.toDigraph v.toEmbedding →
      ∃ r : Fin (Fintype.card V),
        v = (shiftFin r).trans v₀ ∨ v = (shiftFin r).trans (revAtZeroFin.trans v₀)

lemma isUniquelyUndirectedHamiltonian_def {V : Type*} [Fintype V] [NeZero (Fintype.card V)]
    (G : SimpleGraph V) :
    IsUniquelyUndirectedHamiltonian G =
      ∃ v₀ : Fin (Fintype.card V) ≃ V, IsDirectedCycleTuple G.toDigraph v₀.toEmbedding ∧
        ∀ v : Fin (Fintype.card V) ≃ V, IsDirectedCycleTuple G.toDigraph v.toEmbedding →
          ∃ r : Fin (Fintype.card V),
            v = (shiftFin r).trans v₀ ∨ v = (shiftFin r).trans (revAtZeroFin.trans v₀) := by
  delta IsUniquelyUndirectedHamiltonian; rfl

private lemma isDirectedCycleTuple_of_zeroLocus_directedCycleIdeal_subset {V : Type*} [Fintype V]
    [Nonempty V] (D : Digraph V) [DecidableRel D.Adj] {K : Type*} [Field K]
    {ω : K} (hω : IsPrimitiveRoot ω (Fintype.card V)) (v₀ : Fin (Fintype.card V) ≃ V)
    (hsub : zeroLocus K (directedCycleIdeal Fintype.card_pos v₀.toEmbedding ω) ⊆
      zeroLocus K (hamiltonianIdeal D ω)) :
    IsDirectedCycleTuple D v₀.toEmbedding := by
  have : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  let x : V → K := fun u ↦ ω ^ (v₀.symm u).val
  have hx : x ∈ zeroLocus K (directedCycleIdeal Fintype.card_pos v₀.toEmbedding ω) := by
    rw [(cycencodingthm_directed Fintype.card_pos v₀ hω).2.2.1]; exact ⟨0, fun j ↦ by simp [x]⟩
  have hmem := (mem_zeroLocus_hamiltonianIdeal_iff.mp (hsub hx)).2
  rw [isDirectedCycleTuple_def]
  intro i; obtain ⟨w, hdw, hxw⟩ := hmem (v₀ i)
  have hxinj : Function.Injective x := fun u₁ u₂ hu ↦ v₀.symm.injective <| Fin.ext <|
    hω.pow_inj (v₀.symm u₁).isLt (v₀.symm u₂).isLt hu
  have hweq : x w = x (v₀ (i + 1)) := by
    simp only [x, Equiv.symm_apply_apply, Algebra.algebraMap_self, RingHom.id_apply] at hxw ⊢
    rw [hxw, fin_val_add_one, ← pow_succ']
    have hdiv : i.val + 1 =
        Fintype.card V * ((i.val + 1) / Fintype.card V) + (i.val + 1) % Fintype.card V :=
      (Nat.div_add_mod (i.val + 1) (Fintype.card V)).symm
    calc ω ^ (i.val + 1)
        = ω ^ (Fintype.card V * ((i.val + 1) / Fintype.card V)) *
            ω ^ ((i.val + 1) % Fintype.card V) := by rw [← pow_add, ← hdiv]
      _ = ω ^ ((i.val + 1) % Fintype.card V) := by rw [pow_mul, hω.pow_eq_one, one_pow, one_mul]
  simpa only [Equiv.coe_toEmbedding, ← hxinj hweq] using hdw

private lemma pow_fin_val_add {n : ℕ} {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω n) (a b : Fin n) : ω ^ (a.val + b.val) = ω ^ (a + b).val := by
  rw [Fin.val_add]; nth_rw 1 [← Nat.div_add_mod (a.val + b.val) n]
  rw [pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]

private lemma shift_of_zeroLocus_subset_directed {V : Type*} [Fintype V] [Nonempty V]
    {K : Type*} [Field K] {ω : K} (hω : IsPrimitiveRoot ω (Fintype.card V))
    {v v₀ : Fin (Fintype.card V) ≃ V}
    (hsub : (fun u ↦ ω ^ (v.symm u).val) ∈
      zeroLocus K (directedCycleIdeal Fintype.card_pos v₀.toEmbedding ω)) :
    ∃ r : Fin (Fintype.card V), v = (shiftFin r).trans v₀ := by
  have : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  rw [(cycencodingthm_directed Fintype.card_pos v₀ hω).2.2.1] at hsub; obtain ⟨r, hr⟩ := hsub
  refine ⟨-r, Equiv.ext fun j ↦ ?_⟩
  have hpow : ω ^ (v.symm (v₀ (j - r))).val = ω ^ j.val := by
    have h1 := hr (j - r); dsimp only at h1; rw [h1, pow_fin_val_add hω]; congr 2; abel
  have heq := congrArg v (Fin.ext (hω.pow_inj (v.symm (v₀ (j - r))).isLt j.isLt hpow))
  simp only [Equiv.apply_symm_apply] at heq; simpa [shiftFin_apply, sub_eq_neg_add] using heq.symm

/-- **Uniquely Hamiltonian Corollary (directed, `ejc.tex:760-761`)**. -/
theorem isUniquelyDirectedHamiltonian_iff_exists_cycleIdeal {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj] {K : Type*} [Field K]
    {ω : K} (hω : IsPrimitiveRoot ω (Fintype.card V)) :
    IsUniquelyDirectedHamiltonian D ↔
      ∃ v₀ : Fin (Fintype.card V) ≃ V,
        hamiltonianIdeal D ω = directedCycleIdeal Fintype.card_pos v₀.toEmbedding ω := by
  constructor
  · rintro ⟨v₀, hv₀, hall⟩; refine ⟨v₀, ?_⟩
    rw [hamiltonianIdeal_eq_iInf_directedCycleIdeal D hω]
    refine le_antisymm (iInf₂_le v₀ hv₀) (le_iInf₂ fun v hv ↦ ?_)
    obtain ⟨r, rfl⟩ := hall v hv; rw [directedCycleIdeal_shift Fintype.card_pos v₀ r hω]
  · rintro ⟨v₀, heq⟩
    have hsub : zeroLocus K (directedCycleIdeal Fintype.card_pos v₀.toEmbedding ω) ⊆
        zeroLocus K (hamiltonianIdeal D ω) := by rw [heq]
    refine ⟨v₀, isDirectedCycleTuple_of_zeroLocus_directedCycleIdeal_subset D hω v₀ hsub,
      fun v hv ↦ ?_⟩
    have hvsub : zeroLocus K (directedCycleIdeal Fintype.card_pos v.toEmbedding ω) ⊆
        zeroLocus K (directedCycleIdeal Fintype.card_pos v₀.toEmbedding ω) := by
      rw [← heq, zeroLocus_hamiltonianIdeal_eq_iUnion D hω]
      exact Set.subset_iUnion_of_subset v (Set.subset_iUnion_of_subset hv Set.Subset.rfl)
    have hx : (fun u ↦ ω ^ (v.symm u).val) ∈
        zeroLocus K (directedCycleIdeal Fintype.card_pos v.toEmbedding ω) := by
      rw [(cycencodingthm_directed Fintype.card_pos v hω).2.2.1]; exact ⟨0, fun j ↦ by simp⟩
    exact shift_of_zeroLocus_subset_directed hω (hvsub hx)

/-- **Uniquely Hamiltonian Corollary (doubly covered undirected, `ejc.tex:760-761`)**. -/
theorem isUniquelyUndirectedHamiltonian_iff_exists_cycleIdeal {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.toDigraph.Adj] (hn : 2 < Fintype.card V)
    {K : Type*} [Field K] {ω : K} (hω : IsPrimitiveRoot ω (Fintype.card V)) :
    IsUniquelyUndirectedHamiltonian G ↔
      ∃ v₀ : Fin (Fintype.card V) ≃ V,
        hamiltonianIdeal G.toDigraph ω = undirectedCycleIdeal hn v₀.toEmbedding ω := by
  constructor
  · rintro ⟨v₀, hv₀, hall⟩; refine ⟨v₀, ?_⟩
    rw [hamiltonianIdeal_toDigraph_eq_iInf_undirectedCycleIdeal G hn hω]
    refine le_antisymm (iInf₂_le v₀ hv₀) (le_iInf₂ fun v hv ↦ ?_)
    obtain ⟨r, rfl | rfl⟩ := hall v hv
    · rw [undirectedCycleIdeal_shift hn v₀ r hω]
    · rw [undirectedCycleIdeal_shift hn (revAtZeroFin.trans v₀) r hω,
        undirectedCycleIdeal_rev hn v₀ hω]
  · rintro ⟨v₀, heq⟩
    have hsub : zeroLocus K (directedCycleIdeal Fintype.card_pos v₀.toEmbedding ω) ⊆
        zeroLocus K (hamiltonianIdeal G.toDigraph ω) := by
      rw [heq, (cycencodingthm_undirected hn v₀ hω).2.2.1]; exact Set.subset_union_left
    refine ⟨v₀, isDirectedCycleTuple_of_zeroLocus_directedCycleIdeal_subset G.toDigraph hω v₀ hsub,
      fun v hv ↦ ?_⟩
    have hx : (fun u ↦ ω ^ (v.symm u).val) ∈
        zeroLocus K (undirectedCycleIdeal hn v₀.toEmbedding ω) := by
      rw [← heq, zeroLocus_hamiltonianIdeal_eq_iUnion G.toDigraph hω]
      refine Set.subset_iUnion_of_subset v (Set.subset_iUnion_of_subset hv Set.Subset.rfl) ?_
      rw [(cycencodingthm_directed Fintype.card_pos v hω).2.2.1]; exact ⟨0, fun j ↦ by simp⟩
    rw [(cycencodingthm_undirected hn v₀ hω).2.2.1] at hx
    rcases hx with hx₁ | hx₂
    · exact (shift_of_zeroLocus_subset_directed hω hx₁).imp fun _ hr ↦ Or.inl hr
    · exact (shift_of_zeroLocus_subset_directed hω hx₂).imp fun _ hr ↦ Or.inr hr

private lemma finite_standardMonomials_hamiltonianIdeal {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj] {K : Type*} [Field K] (ω : K) (m : MonomialOrder V) :
    (m.standardMonomials (hamiltonianIdeal D ω)).Finite := by
  classical
  let n : ℕ := Fintype.card V; have hn : 0 < n := Fintype.card_pos
  have hsub : m.standardMonomials (hamiltonianIdeal D ω) ⊆
      {α : V →₀ ℕ | ∀ v : V, α v < n} := fun α hα v ↦ by
    have hmem : (X v ^ n - 1 : MvPolynomial V K) ∈ hamiltonianIdeal D ω := by
      rw [hamiltonianIdeal_def]; exact Ideal.subset_span (.inl ⟨v, rfl⟩)
    obtain ⟨hdeg, hmon⟩ := degree_add_eq_of_support_subset (degree_pow_X m v n)
        (support_neg_one_subset (σ := V) (K := K)) fun β hβ ↦ by
      rw [Finset.mem_singleton.mp hβ]
      exact lt_of_le_of_ne (by simp) (m.toSyn.injective.ne (Finsupp.single_ne_zero.mpr hn.ne').symm)
    rw [← sub_eq_add_neg] at hdeg hmon; by_contra hge
    refine (m.mem_standardMonomials_iff.mp hα) (X v ^ n - 1) hmem
        (hmon m.monic_X.pow).ne_zero fun s ↦ ?_
    rw [hdeg]; by_cases hs : s = v
    · subst hs; simp; omega
    · rw [Finsupp.single_eq_of_ne hs]; exact Nat.zero_le _
  let box : Finset (V → ℕ) := Fintype.piFinset fun _ : V ↦ Finset.range n
  exact (Set.Finite.of_finite_image (f := fun α : V →₀ ℕ ↦ (α : V → ℕ))
    (box.finite_toSet.subset fun _ ⟨α, hα, h⟩ ↦
      Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun v ↦
        Finset.mem_range.mpr (by rw [← h]; exact hα v)))
    fun _ _ _ _ h ↦ Finsupp.ext fun v ↦ congrFun h v).subset hsub

/-- Since `hamiltonianIdeal D ω` is radical with split univariate polynomials, the number of
standard monomials for any monomial order equals `|V(H_D)|` (`ejc.tex:763-764`). -/
theorem natCard_zeroLocus_hamiltonianIdeal_eq_natCard_standardMonomials {V : Type*} [Fintype V]
    [Nonempty V] (D : Digraph V) [DecidableRel D.Adj] {K : Type*} [Field K]
    {ω : K} (hω : IsPrimitiveRoot ω (Fintype.card V)) (m : MonomialOrder V) :
    Nat.card (zeroLocus K (hamiltonianIdeal D ω)) =
      Nat.card (m.standardMonomials (hamiltonianIdeal D ω)) := by
  have : Module.Finite K (MvPolynomial V K ⧸ hamiltonianIdeal D ω) :=
    finite_quotient_of_finite_standardMonomials m _
      (finite_standardMonomials_hamiltonianIdeal D ω m)
  have hfin_zl := finite_zeroLocus_of_finite (K := K) (hamiltonianIdeal D ω)
  let S := hfin_zl.toFinset
  let φ : (MvPolynomial V K ⧸ hamiltonianIdeal D ω) →ₗ[K] (S → K) :=
    { toFun := fun q x ↦ Ideal.Quotient.liftₐ (hamiltonianIdeal D ω) (aeval (x : V → K))
        (fun p hp ↦ (hfin_zl.mem_toFinset.mp x.2) p hp) q
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun q hq ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hp : p ∈ vanishingIdeal K (zeroLocus K (hamiltonianIdeal D ω)) := fun x hx ↦
      congrFun hq ⟨x, hfin_zl.mem_toFinset.mpr hx⟩
    rw [(isRadical_hamiltonianIdeal D hω).2] at hp; exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  have hle₁ := natCard_zeroLocus_le_finrank_quotient (k := K) (K := K) (hamiltonianIdeal D ω)
  have hle₂ : Module.finrank K (MvPolynomial V K ⧸ hamiltonianIdeal D ω) ≤ Fintype.card S := by
    simpa [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective hinj
  have hS : (Fintype.card S : ℕ) = Nat.card (zeroLocus K (hamiltonianIdeal D ω)) := by
    rw [Fintype.card_coe, ← Set.ncard_coe_finset S, hfin_zl.coe_toFinset, Nat.card_coe_set_eq]
  rw [← finrank_quotient_eq_natCard_standardMonomials m _]
  exact le_antisymm hle₁ (hle₂.trans_eq hS)

private lemma exists_unique_cycleIdeal_of_card_eq {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj] {K : Type*} [Field K]
    {ω : K} (hω : IsPrimitiveRoot ω (Fintype.card V)) (m : MonomialOrder V)
    (J : (Fin (Fintype.card V) ≃ V) → Ideal (MvPolynomial V K))
    (hJvan : ∀ v, vanishingIdeal K (zeroLocus K (J v)) = J v)
    (hJcard : ∀ v, Nat.card (zeroLocus K (J v)) = Nat.card (zeroLocus K (hamiltonianIdeal D ω)))
    (hzl : zeroLocus K (hamiltonianIdeal D ω) =
      ⋃ (v : Fin (Fintype.card V) ≃ V) (_ : IsDirectedCycleTuple D v.toEmbedding),
        zeroLocus K (J v))
    (hne_card : 0 < Nat.card (zeroLocus K (hamiltonianIdeal D ω))) :
    ∃ v₀ : Fin (Fintype.card V) ≃ V, hamiltonianIdeal D ω = J v₀ := by
  have : Module.Finite K (MvPolynomial V K ⧸ hamiltonianIdeal D ω) :=
    finite_quotient_of_finite_standardMonomials m _
      (finite_standardMonomials_hamiltonianIdeal D ω m)
  have hfinB := finite_zeroLocus_of_finite (K := K) (hamiltonianIdeal D ω)
  have hne : (zeroLocus K (hamiltonianIdeal D ω)).Nonempty := by
    by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem; simp [hem] at hne_card
  obtain ⟨x, hx⟩ := hne; rw [hzl, Set.mem_iUnion₂] at hx; obtain ⟨v₀, hv₀, _⟩ := hx
  have hsub : zeroLocus K (J v₀) ⊆ zeroLocus K (hamiltonianIdeal D ω) := by
    rw [hzl]; exact Set.subset_iUnion_of_subset v₀ (Set.subset_iUnion_of_subset hv₀ Set.Subset.rfl)
  have hA : (zeroLocus K (J v₀)).Finite := hfinB.subset hsub
  have hle : hfinB.toFinset.card ≤ hA.toFinset.card := by
    rw [← Set.ncard_coe_finset, hfinB.coe_toFinset, ← Nat.card_coe_set_eq,
      ← Set.ncard_coe_finset, hA.coe_toFinset, ← Nat.card_coe_set_eq, hJcard v₀]
  have heq : zeroLocus K (J v₀) = zeroLocus K (hamiltonianIdeal D ω) := by
    have hs := Finset.eq_of_subset_of_card_le
      (fun z hz ↦ hfinB.mem_toFinset.mpr (hsub (hA.mem_toFinset.mp hz))) hle
    ext z; rw [← hA.mem_toFinset, ← hfinB.mem_toFinset, hs]
  refine ⟨v₀, ?_⟩; have hvan := congrArg (vanishingIdeal K) heq
  rwa [hJvan v₀, (isRadical_hamiltonianIdeal D hω).2, eq_comm] at hvan

/-- **Standard-monomial criterion (`ejc.tex:763-764`, directed)**: `D` is uniquely directed
Hamiltonian iff `Nat.card (m.standardMonomials (hamiltonianIdeal D ω)) = Fintype.card V`. -/
theorem isUniquelyDirectedHamiltonian_iff_natCard_standardMonomials {V : Type*} [Fintype V]
    [Nonempty V] (D : Digraph V) [DecidableRel D.Adj] {K : Type*} [Field K]
    {ω : K} (hω : IsPrimitiveRoot ω (Fintype.card V)) (m : MonomialOrder V) :
    IsUniquelyDirectedHamiltonian D ↔
      Nat.card (m.standardMonomials (hamiltonianIdeal D ω)) = Fintype.card V := by
  rw [← natCard_zeroLocus_hamiltonianIdeal_eq_natCard_standardMonomials D hω m]
  refine ⟨fun h ↦ ?_, fun hcard ↦ ?_⟩
  · obtain ⟨v₀, heq⟩ := (isUniquelyDirectedHamiltonian_iff_exists_cycleIdeal D hω).mp h
    rw [heq]; exact (cycencodingthm_directed Fintype.card_pos v₀ hω).2.2.2
  · exact (isUniquelyDirectedHamiltonian_iff_exists_cycleIdeal D hω).mpr
      (exists_unique_cycleIdeal_of_card_eq D hω m
        (fun v ↦ directedCycleIdeal Fintype.card_pos v.toEmbedding ω)
        (fun v ↦ (cycencodingthm_directed Fintype.card_pos v hω).2.1)
        (fun v ↦ (cycencodingthm_directed Fintype.card_pos v hω).2.2.2.trans hcard.symm)
        (zeroLocus_hamiltonianIdeal_eq_iUnion D hω) (hcard ▸ Fintype.card_pos))

/-- **Standard-monomial criterion (`ejc.tex:763-764`, undirected)**: `G` is uniquely undirected
Hamiltonian iff `Nat.card (m.standardMonomials (hamiltonianIdeal G.toDigraph ω)) = 2 * |V|`. -/
theorem isUniquelyUndirectedHamiltonian_iff_natCard_standardMonomials {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.toDigraph.Adj] (hn : 2 < Fintype.card V)
    {K : Type*} [Field K] {ω : K} (hω : IsPrimitiveRoot ω (Fintype.card V))
    (m : MonomialOrder V) :
    IsUniquelyUndirectedHamiltonian G ↔
      Nat.card (m.standardMonomials (hamiltonianIdeal G.toDigraph ω)) = 2 * Fintype.card V := by
  rw [← natCard_zeroLocus_hamiltonianIdeal_eq_natCard_standardMonomials G.toDigraph hω m]
  refine ⟨fun h ↦ ?_, fun hcard ↦ ?_⟩
  · obtain ⟨v₀, heq⟩ := (isUniquelyUndirectedHamiltonian_iff_exists_cycleIdeal G hn hω).mp h
    rw [heq]; exact (cycencodingthm_undirected hn v₀ hω).2.2.2
  · exact (isUniquelyUndirectedHamiltonian_iff_exists_cycleIdeal G hn hω).mpr
      (exists_unique_cycleIdeal_of_card_eq G.toDigraph hω m
        (fun v ↦ undirectedCycleIdeal hn v.toEmbedding ω)
        (fun v ↦ (cycencodingthm_undirected hn v hω).2.1)
        (fun v ↦ (cycencodingthm_undirected hn v hω).2.2.2.trans hcard.symm)
        (zeroLocus_hamiltonianIdeal_toDigraph_eq_iUnion G hn hω) (by omega))

end HamiltonianDecomposition

/-! ### 6. Examples 3.11 & 3.12 (`ejc.tex:768-793`) and the `K_4` Erratum -/

section Examples

/-- Local decidable adjacency for `G.toDigraph` in Section 6 examples. -/
local instance instDecidableRelToDigraphAdjExamples {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel G.toDigraph.Adj :=
  inferInstanceAs (DecidableRel G.Adj)

/-- Directed 5-vertex graph from Example 3.11 (`ejc.tex:769`, vertices `0..4` for `1..5`). -/
@[expose] def example1Digraph : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 0)

/-- Decidable adjacency on `example1Digraph`. -/
instance instDecidableRelExample1DigraphAdj : DecidableRel example1Digraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable ((_ = 0 ∧ _) ∨ _))

/-- `example1Digraph` is loopless. -/
theorem isLoopless_example1Digraph : example1Digraph.IsLoopless := fun v ↦ by
  fin_cases v <;> decide

/-- Explicit out-neighborhood polynomials matching `ejc.tex:770`. -/
theorem hamiltonianOutPoly_example1Digraph {K : Type*} [Field K] (ω : K) :
    hamiltonianOutPoly example1Digraph ω 0 =
        (C ω * X 0 - X 1) * (C ω * X 0 - X 2) * (C ω * X 0 - X 3) ∧
      hamiltonianOutPoly example1Digraph ω 1 = C ω * X 1 - X 2 ∧
      hamiltonianOutPoly example1Digraph ω 2 = C ω * X 2 - X 3 ∧
      hamiltonianOutPoly example1Digraph ω 3 = C ω * X 3 - X 4 ∧
      hamiltonianOutPoly example1Digraph ω 4 = C ω * X 4 - X 0 := by
  have f0 : Finset.univ.filter (fun j ↦ example1Digraph.Adj 0 j) = {1, 2, 3} := by decide
  have f1 : Finset.univ.filter (fun j ↦ example1Digraph.Adj 1 j) = {2} := by decide
  have f2 : Finset.univ.filter (fun j ↦ example1Digraph.Adj 2 j) = {3} := by decide
  have f3 : Finset.univ.filter (fun j ↦ example1Digraph.Adj 3 j) = {4} := by decide
  have f4 : Finset.univ.filter (fun j ↦ example1Digraph.Adj 4 j) = {0} := by decide
  simp only [hamiltonianOutPoly_def, f0, f1, f2, f3, f4]
  refine ⟨?_, by simp, by simp, by simp, by simp⟩
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]; ring

private lemma example1_unique_cycle (v : Fin 5 ≃ Fin 5)
    (hv : IsDirectedCycleTuple example1Digraph v.toEmbedding) :
    ∃ r : Fin 5, v = (shiftFin r).trans (Equiv.refl (Fin 5)) := by
  have step : ∀ a b : Fin 5, Finset.univ.filter (example1Digraph.Adj a) = {b} →
      ∀ k : Fin 5, v k = a → v (k + 1) = b := fun a b hf k hk ↦ Finset.mem_singleton.mp <| by
    rw [← hf]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk ▸ (isDirectedCycleTuple_def _ _).mp hv k⟩
  let i₁ : Fin 5 := v.symm 1
  have hv1 : v (i₁ + 1) = 2 := step 1 2 (by decide) i₁ (v.apply_symm_apply 1)
  have hv2 : v (i₁ + 2) = 3 := by
    rw [show i₁ + 2 = i₁ + 1 + 1 by abel]; exact step 2 3 (by decide) _ hv1
  have hv3 : v (i₁ + 3) = 4 := by
    rw [show i₁ + 3 = i₁ + 2 + 1 by abel]; exact step 3 4 (by decide) _ hv2
  have hv4 : v (i₁ + 4) = 0 := by
    rw [show i₁ + 4 = i₁ + 3 + 1 by abel]; exact step 4 0 (by decide) _ hv3
  let r : Fin 5 := i₁ - 1
  have hshift : ∀ j : Fin 5, v (r + j) = j := fun j ↦ by
    fin_cases j
    · simpa [r, show i₁ - 1 + 0 = i₁ + 4 by abel] using hv4
    · simp [r, i₁]
    · simpa [r, show i₁ - 1 + 2 = i₁ + 1 by abel] using hv1
    · simpa [r, show i₁ - 1 + 3 = i₁ + 2 by abel] using hv2
    · simpa [r, show i₁ - 1 + 4 = i₁ + 3 by abel] using hv3
  refine ⟨(-r : Fin 5), Equiv.ext fun j ↦ ?_⟩
  simpa [shiftFin_apply, add_assoc] using hshift (-r + j)

/-- `example1Digraph` has a unique directed Hamiltonian cycle `(0, 1, 2, 3, 4)`. -/
theorem isUniquelyDirectedHamiltonian_example1Digraph :
    IsUniquelyDirectedHamiltonian example1Digraph :=
  ⟨Equiv.refl (Fin 5), (isDirectedCycleTuple_def _ _).mpr fun i ↦ by fin_cases i <;> decide,
    fun v hv ↦ example1_unique_cycle v hv⟩

/-- In Example 3.11 (`ejc.tex:768-774`), `H_G = H_{G, C}` (`C = (0,1,2,3,4)`). -/
theorem hamiltonianIdeal_example1Digraph_eq_directedCycleIdeal {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω 5) :
    hamiltonianIdeal example1Digraph ω = directedCycleIdealFin (by decide : 0 < 5) ω := by
  have h0 : IsDirectedCycleTuple example1Digraph (Equiv.refl (Fin 5)).toEmbedding :=
    (isDirectedCycleTuple_def _ _).mpr fun i ↦ by fin_cases i <;> decide
  have hrefl : directedCycleIdeal (by decide : 0 < 5) (Equiv.refl (Fin 5)).toEmbedding ω =
      directedCycleIdealFin (by decide : 0 < 5) ω := by
    rw [directedCycleIdeal_eq_map_rename]
    change Ideal.map (rename (R := K) id).toRingHom _ = _; simp
  rw [← hrefl, hamiltonianIdeal_eq_iInf_directedCycleIdeal example1Digraph (by simpa using hω)]
  refine le_antisymm (iInf₂_le (Equiv.refl (Fin 5)) h0) (le_iInf₂ fun v hv ↦ ?_)
  obtain ⟨r, hr⟩ := example1_unique_cycle v hv
  have heq : directedCycleIdeal Fintype.card_pos v.toEmbedding ω =
      directedCycleIdeal (by decide : 0 < 5) ((shiftFin r).trans (Equiv.refl (Fin 5))).toEmbedding
        ω :=
    congrArg (fun e : Fin 5 ≃ Fin 5 ↦ directedCycleIdeal (by decide : 0 < 5) e.toEmbedding ω) hr
  rw [heq, directedCycleIdeal_shift (by decide : 0 < 5) (Equiv.refl (Fin 5)) r hω]

/-- In Example 3.11 (`ejc.tex:771-773`), `(27)` is a reduced Gröbner basis of `H_G`. -/
theorem isReducedGroebnerBasis_hamiltonianIdeal_example1Digraph {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω 5) {m : MonomialOrder (Fin 5)}
    (hm : ∀ i j : Fin 5, i < j → Finsupp.single j 1 ≺[m] Finsupp.single i 1) :
    m.IsReducedGroebnerBasis (Set.range (directedCycleGen (by decide : 0 < 5) ω))
      (hamiltonianIdeal example1Digraph ω) := by
  rw [hamiltonianIdeal_example1Digraph_eq_directedCycleIdeal hω]
  exact isReducedGroebnerBasis_directedCycleIdealFin (by decide : 0 < 5) ω hm

/-- The 12 listed Hamiltonian cycles `C_1..C_{12}` (`0..11`) of `K_4` from `ejc.tex:782-787`. -/
@[expose] def k4PaperCycles : Fin 12 → Finset (Fin 4 × Fin 4)
  | 0  => {(0,1), (1,2), (2,3), (3,0)}
  | 1  => {(1,0), (2,1), (3,2), (0,3)}
  | 2  => {(0,1), (1,3), (3,2), (2,0)}
  | 3  => {(1,0), (3,1), (2,3), (0,2)}
  | 4  => {(0,2), (2,1), (1,3), (3,0)}
  | 5  => {(2,0), (1,2), (3,1), (0,3)}
  | 6  => {(0,2), (2,3), (3,1), (1,0)}
  | 7  => {(2,0), (3,2), (1,3), (0,1)}
  | 8  => {(0,3), (3,1), (1,2), (2,0)}
  | 9  => {(3,0), (1,3), (2,1), (0,2)}
  | 10 => {(0,3), (3,2), (2,1), (1,0)}
  | 11 => {(3,0), (2,3), (1,2), (0,1)}

/-- **Erratum (`ejc.tex:780-788`)**: `C_1..C_{12}` yield only 6 distinct directed cycles of `K_4`,
with 6 exact duplicate pairs `(C_1,C_{12}), (C_2,C_{11}), (C_3,C_8), (C_4,C_7), (C_5,C_{10}),
(C_6,C_9)`. -/
theorem k4PaperCycles_duplicates :
    k4PaperCycles 0 = k4PaperCycles 11 ∧ k4PaperCycles 1 = k4PaperCycles 10 ∧
      k4PaperCycles 2 = k4PaperCycles 7 ∧ k4PaperCycles 3 = k4PaperCycles 6 ∧
      k4PaperCycles 4 = k4PaperCycles 9 ∧ k4PaperCycles 5 = k4PaperCycles 8 ∧
      (Finset.univ.image k4PaperCycles).card = 6 := by decide

/-- The 6 canonical directed Hamiltonian cycle representatives of `K_4` fixing `0`. -/
@[expose] def k4DirectedReps : Fin 6 → (Fin 4 ≃ Fin 4)
  | 0 => Equiv.refl (Fin 4)
  | 1 => Equiv.swap 1 3
  | 2 => Equiv.swap 2 3
  | 3 => revAtZeroFin.trans (Equiv.swap 2 3)
  | 4 => Equiv.swap 1 2
  | 5 => revAtZeroFin.trans (Equiv.swap 1 2)

/-- The 12 listed Hamiltonian cycle permutations `C_1..C_{12}` (`0..11`) of `K_4` from
`ejc.tex:782-787` in exact order. -/
@[expose] def k4PaperCycleTuples : Fin 12 → (Fin 4 ≃ Fin 4)
  | 0  => Equiv.refl (Fin 4)
  | 1  => (shiftFin 1).trans (k4DirectedReps 1)
  | 2  => k4DirectedReps 2
  | 3  => (shiftFin 1).trans (k4DirectedReps 3)
  | 4  => k4DirectedReps 4
  | 5  => (shiftFin 1).trans (k4DirectedReps 5)
  | 6  => k4DirectedReps 3
  | 7  => (shiftFin 2).trans (k4DirectedReps 2)
  | 8  => k4DirectedReps 5
  | 9  => (shiftFin 3).trans (k4DirectedReps 4)
  | 10 => k4DirectedReps 1
  | 11 => (shiftFin 3).trans (k4DirectedReps 0)

/-- Each tuple `k4PaperCycleTuples i` induces the directed arc set `k4PaperCycles i`. -/
theorem directedCycleArcs_k4PaperCycleTuples (i : Fin 12) :
    directedCycleArcs (k4PaperCycleTuples i).toEmbedding = k4PaperCycles i := by
  fin_cases i <;> decide

/-- The 3 canonical undirected Hamiltonian cycle representatives of `K_4`. -/
@[expose] def k4UndirectedReps : Fin 3 → (Fin 4 ≃ Fin 4)
  | 0 => Equiv.refl (Fin 4)
  | 1 => Equiv.swap 2 3
  | 2 => Equiv.swap 1 2

/-- The image of `k4PaperCycles` coincides with the directed arc sets of `k4DirectedReps`. -/
theorem k4PaperCycles_image_eq :
    Finset.univ.image k4PaperCycles =
      Finset.univ.image fun i : Fin 6 ↦ directedCycleArcs (k4DirectedReps i).toEmbedding := by
  decide

private lemma k4_tuple_mem : ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
    ∃ i : Fin 6, a = k4DirectedReps i 1 ∧ b = k4DirectedReps i 2 ∧ c = k4DirectedReps i 3 := by
  decide

private lemma k4_exists_shift_rep (v : Fin 4 ≃ Fin 4) :
    ∃ i : Fin 6, ∃ r : Fin 4, v = (shiftFin r).trans (k4DirectedReps i) := by
  let w : Fin 4 ≃ Fin 4 := (shiftFin (v.symm 0)).trans v
  have hw0 : w 0 = 0 := by simp [w, shiftFin_apply]
  obtain ⟨i, h1, h2, h3⟩ := k4_tuple_mem (w 1) (w 2) (w 3)
    (hw0 ▸ w.injective.ne (by decide)) (hw0 ▸ w.injective.ne (by decide))
    (hw0 ▸ w.injective.ne (by decide)) (w.injective.ne (by decide))
    (w.injective.ne (by decide)) (w.injective.ne (by decide))
  have hk0 : k4DirectedReps i 0 = 0 := by fin_cases i <;> rfl
  have hi : w = k4DirectedReps i := Equiv.ext fun x ↦ by
    fin_cases x
    · exact hw0.trans hk0.symm
    · exact h1
    · exact h2
    · exact h3
  refine ⟨i, -(v.symm 0), Equiv.ext fun j ↦ ?_⟩
  have hj := congrArg (fun e : Fin 4 ≃ Fin 4 ↦ e (-(v.symm 0) + j)) hi
  simpa [w, shiftFin_apply, add_assoc] using hj

/-- Repaired Example 3.12 (`ejc.tex:778-793`): `H_{K_4}` is the intersection of the 6 distinct
directed cycle ideals. -/
theorem hamiltonianIdeal_completeGraph_fin4_eq_iInf_six {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω 4) :
    hamiltonianIdeal (SimpleGraph.completeGraph (Fin 4)).toDigraph ω =
      ⨅ i : Fin 6, directedCycleIdeal (by decide : 0 < 4) (k4DirectedReps i).toEmbedding ω := by
  have hcyc : ∀ v : Fin 4 ≃ Fin 4,
      IsDirectedCycleTuple (SimpleGraph.completeGraph (Fin 4)).toDigraph v.toEmbedding :=
    fun v ↦ (isDirectedCycleTuple_def _ _).mpr fun j ↦
      v.injective.ne (by fin_cases j <;> decide)
  rw [hamiltonianIdeal_eq_iInf_directedCycleIdeal _ (by simpa using hω)]
  refine le_antisymm (le_iInf fun i ↦ iInf₂_le (k4DirectedReps i) (hcyc _))
    (le_iInf₂ fun v _ ↦ ?_)
  obtain ⟨i, r, rfl⟩ := k4_exists_shift_rep v
  exact (directedCycleIdeal_shift (by decide : 0 < 4) (k4DirectedReps i) r hω).symm ▸ iInf_le _ i

/-- Example 3.12 (`ejc.tex:789-790`): `H_{K_4}` is the intersection of the 12 cycle ideals
`H_{G, C_1}, ..., H_{G, C_{12}}`. -/
theorem hamiltonianIdeal_completeGraph_fin4_eq_iInf_twelve {K : Type*} [Field K] {ω : K}
    (hω : IsPrimitiveRoot ω 4) :
    hamiltonianIdeal (SimpleGraph.completeGraph (Fin 4)).toDigraph ω =
      ⨅ i : Fin 12,
        directedCycleIdeal (by decide : 0 < 4) (k4PaperCycleTuples i).toEmbedding ω := by
  let f6 : Fin 6 → Ideal (MvPolynomial (Fin 4) K) :=
    fun i ↦ directedCycleIdeal (by decide : 0 < 4) (k4DirectedReps i).toEmbedding ω
  let f12 : Fin 12 → Ideal (MvPolynomial (Fin 4) K) :=
    fun i ↦ directedCycleIdeal (by decide : 0 < 4) (k4PaperCycleTuples i).toEmbedding ω
  change hamiltonianIdeal (SimpleGraph.completeGraph (Fin 4)).toDigraph ω = ⨅ i, f12 i
  rw [hamiltonianIdeal_completeGraph_fin4_eq_iInf_six hω]
  change ⨅ i, f6 i = ⨅ i, f12 i
  refine le_antisymm (le_iInf fun i ↦ ?_) (le_iInf fun j ↦ ?_)
  · fin_cases i <;> dsimp only [f12, k4PaperCycleTuples]
    · exact iInf_le f6 0
    · rw [directedCycleIdeal_shift _ _ _ hω]; exact iInf_le f6 1
    · exact iInf_le f6 2
    · rw [directedCycleIdeal_shift _ _ _ hω]; exact iInf_le f6 3
    · exact iInf_le f6 4
    · rw [directedCycleIdeal_shift _ _ _ hω]; exact iInf_le f6 5
    · exact iInf_le f6 3
    · rw [directedCycleIdeal_shift _ _ _ hω]; exact iInf_le f6 2
    · exact iInf_le f6 5
    · rw [directedCycleIdeal_shift _ _ _ hω]; exact iInf_le f6 4
    · exact iInf_le f6 1
    · rw [directedCycleIdeal_shift _ _ _ hω]; exact iInf_le f6 0
  · fin_cases j <;> dsimp only [f6]
    · exact iInf_le f12 0
    · exact iInf_le f12 10
    · exact iInf_le f12 2
    · exact iInf_le f12 6
    · exact iInf_le f12 4
    · exact iInf_le f12 8

/-- Repaired Example 3.12 (undirected): `H_{K_4}` is the intersection of the 3 undirected cycle
ideals. -/
theorem hamiltonianIdeal_completeGraph_fin4_eq_iInf_three_undirected {K : Type*} [Field K]
    {ω : K} (hω : IsPrimitiveRoot ω 4) :
    hamiltonianIdeal (SimpleGraph.completeGraph (Fin 4)).toDigraph ω =
      ⨅ i : Fin 3,
        undirectedCycleIdeal (by decide : 2 < 4) (k4UndirectedReps i).toEmbedding ω := by
  rw [hamiltonianIdeal_completeGraph_fin4_eq_iInf_six hω]
  have h00 : k4UndirectedReps 0 = k4DirectedReps 0 := rfl
  have hrev0 : k4DirectedReps 1 = revAtZeroFin.trans (k4UndirectedReps 0) :=
    Equiv.ext fun j ↦ by fin_cases j <;> rfl
  have hu0 : undirectedCycleIdeal (by decide : 2 < 4) (k4UndirectedReps 0).toEmbedding ω =
      directedCycleIdeal (by decide : 0 < 4) (k4DirectedReps 0).toEmbedding ω ⊓
        directedCycleIdeal (by decide : 0 < 4) (k4DirectedReps 1).toEmbedding ω := by
    rw [undirectedCycleIdeal_eq_inf_directedCycleIdeal (by decide : 2 < 4) (k4UndirectedReps 0) hω,
      ← hrev0, h00]
  have hu1 : undirectedCycleIdeal (by decide : 2 < 4) (k4UndirectedReps 1).toEmbedding ω =
      directedCycleIdeal (by decide : 0 < 4) (k4DirectedReps 2).toEmbedding ω ⊓
        directedCycleIdeal (by decide : 0 < 4) (k4DirectedReps 3).toEmbedding ω :=
    undirectedCycleIdeal_eq_inf_directedCycleIdeal (by decide : 2 < 4) (k4UndirectedReps 1) hω
  have hu2 : undirectedCycleIdeal (by decide : 2 < 4) (k4UndirectedReps 2).toEmbedding ω =
      directedCycleIdeal (by decide : 0 < 4) (k4DirectedReps 4).toEmbedding ω ⊓
        directedCycleIdeal (by decide : 0 < 4) (k4DirectedReps 5).toEmbedding ω :=
    undirectedCycleIdeal_eq_inf_directedCycleIdeal (by decide : 2 < 4) (k4UndirectedReps 2) hω
  refine le_antisymm (le_iInf fun i ↦ ?_) (le_iInf fun j ↦ ?_)
  · fin_cases i <;> dsimp only
    · exact hu0 ▸ le_inf (iInf_le _ 0) (iInf_le _ 1)
    · exact hu1 ▸ le_inf (iInf_le _ 2) (iInf_le _ 3)
    · exact hu2 ▸ le_inf (iInf_le _ 4) (iInf_le _ 5)
  · fin_cases j
    · exact (iInf_le _ 0).trans (hu0 ▸ inf_le_left)
    · exact (iInf_le _ 0).trans (hu0 ▸ inf_le_right)
    · exact (iInf_le _ 1).trans (hu1 ▸ inf_le_left)
    · exact (iInf_le _ 1).trans (hu1 ▸ inf_le_right)
    · exact (iInf_le _ 2).trans (hu2 ▸ inf_le_left)
    · exact (iInf_le _ 2).trans (hu2 ▸ inf_le_right)

private lemma fin4_ne_add_one : ∀ j : Fin 4, j ≠ j + 1 := by decide

private lemma k4UndirectedReps_card :
    (Finset.univ.image fun i : Fin 3 ↦
      directedCycleArcs (k4UndirectedReps i).toEmbedding).card = 3 := by decide

private lemma k4_not_unique_aux :
    ∀ {n : ℕ} [NeZero n], n = 4 → ∀ (v₀ : Fin n ≃ Fin 4),
      (∀ v : Fin n ≃ Fin 4,
        IsDirectedCycleTuple (SimpleGraph.completeGraph (Fin 4)).toDigraph v.toEmbedding →
          ∃ r : Fin n,
            v = (shiftFin r).trans v₀ ∨ v = (shiftFin r).trans (revAtZeroFin.trans v₀)) →
      False
  | 4, _, rfl, v₀, hall => by
    have hsub : (Finset.univ.image fun i : Fin 3 ↦
          directedCycleArcs (k4UndirectedReps i).toEmbedding) ⊆
        ({directedCycleArcs v₀.toEmbedding,
          directedCycleArcs (revAtZeroFin.trans v₀).toEmbedding} :
            Finset (Finset (Fin 4 × Fin 4))) := by
      intro s hs; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨r, hr | hr⟩ := hall (k4UndirectedReps i)
          ((isDirectedCycleTuple_def _ _).mpr fun j ↦
            (k4UndirectedReps i).injective.ne (fin4_ne_add_one j))
      · have hemb : ((shiftFin r).trans v₀).toEmbedding =
            (shiftFin r).toEmbedding.trans v₀.toEmbedding :=
          Function.Embedding.ext fun _ ↦ rfl
        rw [hr, hemb, directedCycleArcs_shift]; exact Finset.mem_insert_self _ _
      · have hemb : ((shiftFin r).trans (revAtZeroFin.trans v₀)).toEmbedding =
            (shiftFin r).toEmbedding.trans (revAtZeroFin.trans v₀).toEmbedding :=
          Function.Embedding.ext fun _ ↦ rfl
        rw [hr, hemb, directedCycleArcs_shift]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl)
    have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
    have h3 := k4UndirectedReps_card
    omega

/-- `K_4` is not uniquely undirected Hamiltonian (`3 > 1` undirected Hamiltonian cycles). -/
theorem not_isUniquelyUndirectedHamiltonian_completeGraph_fin4 :
    ¬ IsUniquelyUndirectedHamiltonian (SimpleGraph.completeGraph (Fin 4)) := by
  rintro ⟨v₀, _, hall⟩
  exact k4_not_unique_aux (Fintype.card_fin 4) v₀ hall

/-- Local primality instance for `11` in Section 6 finite-field examples. -/
local instance instFactPrime11Examples : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩

/-- Local primality instance for `5` in Section 6 finite-field examples. -/
local instance instFactPrime5Examples : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete finite-field non-vacuity witness over `ZMod 11` (`ω = 4`) for Example 3.11
(`ejc.tex:768-774`). -/
theorem hamiltonianIdeal_example1Digraph_zmod11 :
    (5 : ZMod 11) ≠ 0 ∧ IsPrimitiveRoot (4 : ZMod 11) 5 ∧
      (MvPolynomial.zeroLocus (ZMod 11)
        (hamiltonianIdeal example1Digraph (4 : ZMod 11))).Nonempty ∧
      hamiltonianIdeal example1Digraph (4 : ZMod 11) =
        directedCycleIdealFin (by decide : 0 < 5) (4 : ZMod 11) := by
  have h5 : ((5 : ℕ) : ZMod 11) ≠ 0 := by decide
  have hω : IsPrimitiveRoot (4 : ZMod 11) 5 :=
    (isPrimitiveRoot_iff_forall_Ico_geomSum_eq_zero (by decide) h5).mpr (by decide)
  have heq : hamiltonianIdeal example1Digraph (4 : ZMod 11) =
      directedCycleIdealFin (by decide : 0 < 5) (4 : ZMod 11) :=
    hamiltonianIdeal_example1Digraph_eq_directedCycleIdeal hω
  refine ⟨by decide, hω, ?_, heq⟩
  rw [heq]
  exact ⟨_, directed_pt_mem_zeroLocus (by decide : 0 < 5) hω 0⟩

/-- Concrete finite-field non-vacuity witness over `ZMod 5` (`ω = 2`) for Example 3.12
(`ejc.tex:778-793`). -/
theorem hamiltonianIdeal_completeGraph_fin4_zmod5 :
    (4 : ZMod 5) ≠ 0 ∧ IsPrimitiveRoot (2 : ZMod 5) 4 ∧
      hamiltonianIdeal (SimpleGraph.completeGraph (Fin 4)).toDigraph (2 : ZMod 5) =
        ⨅ i : Fin 6,
          directedCycleIdeal (by decide : 0 < 4) (k4DirectedReps i).toEmbedding (2 : ZMod 5) := by
  have h4 : ((4 : ℕ) : ZMod 5) ≠ 0 := by decide
  have hω : IsPrimitiveRoot (2 : ZMod 5) 4 :=
    (isPrimitiveRoot_iff_forall_Ico_geomSum_eq_zero (by decide) h4).mpr (by decide)
  exact ⟨by decide, hω, hamiltonianIdeal_completeGraph_fin4_eq_iInf_six hω⟩

private lemma fin3_perm_cases :
    ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (b = a + 1 ∧ c = a + 2) ∨ (b = -(-a + 1) ∧ c = -(-a + 2)) := by
  decide

private lemma fin3_equiv_shift_or_rev (v : Fin 3 ≃ Fin 3) :
    ∃ r : Fin 3, v = (shiftFin r).trans (Equiv.refl (Fin 3)) ∨
      v = (shiftFin r).trans (revAtZeroFin.trans (Equiv.refl (Fin 3))) := by
  rcases fin3_perm_cases (v 0) (v 1) (v 2) (v.injective.ne (by decide))
      (v.injective.ne (by decide)) (v.injective.ne (by decide)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨v 0, Or.inl (Equiv.ext fun j ↦ ?_)⟩
    fin_cases j <;> simp [shiftFin_apply, h1, h2]
  · refine ⟨-(v 0), Or.inr (Equiv.ext fun j ↦ ?_)⟩
    fin_cases j <;> simp [shiftFin_apply, revAtZeroFin_apply, h1, h2]

/-- Positive non-vacuity witness for undirected unique Hamiltonicity: `K_3` has `(0, 1, 2)` as a
doubly covered Hamiltonian cycle and is uniquely undirected Hamiltonian. -/
theorem isUniquelyUndirectedHamiltonian_completeGraph_fin3 :
    IsDoublyCoveredCycleTuple (SimpleGraph.completeGraph (Fin 3)).toDigraph
        (Equiv.refl (Fin 3)).toEmbedding ∧
      IsUniquelyUndirectedHamiltonian (SimpleGraph.completeGraph (Fin 3)) := by
  have hcyc : IsDirectedCycleTuple (SimpleGraph.completeGraph (Fin 3)).toDigraph
      (Equiv.refl (Fin 3)).toEmbedding :=
    (isDirectedCycleTuple_def _ _).mpr fun i ↦ by fin_cases i <;> decide
  exact ⟨(isDoublyCoveredCycleTuple_toDigraph_iff _ _).mpr hcyc,
    ⟨Equiv.refl (Fin 3), hcyc, fun v _ ↦ fin3_equiv_shift_or_rev v⟩⟩

/-- Local primality instance for `7` in Section 6 finite-field examples. -/
local instance instFactPrime7Examples : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete finite-field non-vacuity witness over `ZMod 7` (`ω = 2`) for uniquely undirected
Hamiltonian `K_3`. -/
theorem hamiltonianIdeal_completeGraph_fin3_zmod7 :
    (3 : ZMod 7) ≠ 0 ∧ IsPrimitiveRoot (2 : ZMod 7) 3 ∧
      hamiltonianIdeal (SimpleGraph.completeGraph (Fin 3)).toDigraph (2 : ZMod 7) =
        undirectedCycleIdealFin (by decide : 2 < 3) (2 : ZMod 7) := by
  have h3 : ((3 : ℕ) : ZMod 7) ≠ 0 := by decide
  have hω : IsPrimitiveRoot (2 : ZMod 7) 3 :=
    (isPrimitiveRoot_iff_forall_Ico_geomSum_eq_zero (by decide) h3).mpr (by decide)
  refine ⟨by decide, hω, ?_⟩
  have h0 : IsDirectedCycleTuple (SimpleGraph.completeGraph (Fin 3)).toDigraph
      (Equiv.refl (Fin 3)).toEmbedding :=
    (isDoublyCoveredCycleTuple_toDigraph_iff _ _).mp
      isUniquelyUndirectedHamiltonian_completeGraph_fin3.1
  have hrefl : undirectedCycleIdeal (by decide : 2 < 3)
      (Equiv.refl (Fin 3)).toEmbedding (2 : ZMod 7) =
      undirectedCycleIdealFin (by decide : 2 < 3) (2 : ZMod 7) := by
    rw [undirectedCycleIdeal_eq_map_rename]
    change Ideal.map (rename (R := ZMod 7) id).toRingHom _ = _; simp
  have hn3 : 2 < Fintype.card (Fin 3) := by rw [Fintype.card_fin]; decide
  rw [← hrefl, hamiltonianIdeal_toDigraph_eq_iInf_undirectedCycleIdeal
    (SimpleGraph.completeGraph (Fin 3)) hn3 (by simpa using hω)]
  refine le_antisymm (iInf₂_le (Equiv.refl (Fin 3)) h0) (le_iInf₂ fun v _ ↦ ?_)
  obtain ⟨r, hr | hr⟩ := fin3_equiv_shift_or_rev v
  · have heq : undirectedCycleIdeal hn3 v.toEmbedding (2 : ZMod 7) =
        undirectedCycleIdeal (by decide : 2 < 3)
          ((shiftFin r).trans (Equiv.refl (Fin 3))).toEmbedding (2 : ZMod 7) :=
      congrArg (fun e : Fin 3 ≃ Fin 3 ↦
        undirectedCycleIdeal (by decide : 2 < 3) e.toEmbedding (2 : ZMod 7)) hr
    rw [heq, undirectedCycleIdeal_shift (by decide : 2 < 3) (Equiv.refl (Fin 3)) r hω]
  · have heq : undirectedCycleIdeal hn3 v.toEmbedding (2 : ZMod 7) =
        undirectedCycleIdeal (by decide : 2 < 3)
          ((shiftFin r).trans (revAtZeroFin.trans (Equiv.refl (Fin 3)))).toEmbedding (2 : ZMod 7) :=
      congrArg (fun e : Fin 3 ≃ Fin 3 ↦
        undirectedCycleIdeal (by decide : 2 < 3) e.toEmbedding (2 : ZMod 7)) hr
    rw [heq, undirectedCycleIdeal_shift (by decide : 2 < 3)
        (revAtZeroFin.trans (Equiv.refl (Fin 3))) r hω,
      undirectedCycleIdeal_rev (by decide : 2 < 3) (Equiv.refl (Fin 3)) hω]

end Examples

end Papers.arxiv_1002_4435
