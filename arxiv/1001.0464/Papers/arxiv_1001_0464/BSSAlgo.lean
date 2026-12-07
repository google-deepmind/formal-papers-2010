module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kowalczyk, Jin-Yi Cai, "Holant
   Problems for Regular Graphs with Complex Edge Functions", arXiv:1001.0464v3,
   https://arxiv.org/abs/1001.0464v2. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0464.AlgebraicLemmas
public import Papers.arxiv_1001_0464.BSSTrans

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Straight-Line BSS Programs and Homogeneous Lagrange Interpolation

Builds the reusable BSS reduction and algorithm infrastructure used throughout the formalization:

* `homLagrange_eq`: exact closed-form homogeneous Lagrange interpolation identity over any field
  `K`, recovering `∑ j, z j * x ^ j * y ^ (n - j)` from values at `n + 1` pairwise linearly
  independent points `(u_k, v_k)` without pivoting or matrix inversion.
* `SLPOp`, `evalSLP`, `BSSOracleReducible.of_slp`, `BSSPolyTime.of_slp`: straight-line BSS
  program interpreter turning any polynomial-time discrete instruction compiler into a verified
  `BSSOracleMachine`.
* `BSSPolyTime.const`, `BSSPolyTime.of_polyTime_const_prod`: polynomial-time evaluation of
  guarded products of fixed constants (used for Categories 1–3 and holographic/FKT scaling).
* `BSSOracleReducible.of_two_queries_sub`, `BSSOracleReducible.of_scaled_query`: two-query
  subtraction (`SharpSAT ≤_T SharpTwoSAT`) and scaled single-query reductions.
* `BSSOracleReducible.of_homLagrange_2x2`: polynomial-time BSS Turing reduction implementing
  unary / symmetric-binary interpolation via a fixed `2 × 2` recurrence matrix `M` and starter `s`.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib.Complexity Turing.MultiTapeTM
open scoped Matrix BigOperators

/-! ### Closed-Form Homogeneous Lagrange Interpolation Over Any Field -/

private theorem poly_eval_sum {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial K) (x : K) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem poly_coeff_sum {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial K) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  simp

/-- Univariate-polynomial proof of homogeneous Lagrange interpolation for a single monomial
`x ^ j * y ^ (n - j)` when `y ≠ 0` and all `v_k ≠ 0`. -/
private theorem homLagrange_monomial_of_ne_zero {K : Type*} [Field K]
    {n : ℕ} (u v : Fin (n + 1) → K)
    (hli : ∀ k l : Fin (n + 1), k ≠ l → u k * v l - v k * u l ≠ 0)
    (hv : ∀ k, v k ≠ 0) (j : Fin (n + 1)) (x y : K) (hy : y ≠ 0) :
    x ^ j.val * y ^ (n - j.val) =
      ∑ k : Fin (n + 1), u k ^ j.val * v k ^ (n - j.val) *
        ∏ l ∈ Finset.univ.erase k, (x * v l - y * u l) / (u k * v l - v k * u l) := by
  classical
  let L : Fin (n + 1) → Polynomial K := fun k =>
    ∏ l ∈ Finset.univ.erase k,
      Polynomial.C ((u k * v l - v k * u l)⁻¹) *
        (Polynomial.C (v l) * Polynomial.X - Polynomial.C (y * u l))
  let P : Polynomial K :=
    Polynomial.C (y ^ (n - j.val)) * Polynomial.X ^ j.val -
      ∑ k : Fin (n + 1), Polynomial.C (u k ^ j.val * v k ^ (n - j.val)) * L k
  have hdegL : ∀ k : Fin (n + 1), (L k).natDegree ≤ n := by
    intro k
    have h1 : (L k).natDegree ≤ ∑ l ∈ Finset.univ.erase k,
        (Polynomial.C ((u k * v l - v k * u l)⁻¹) *
          (Polynomial.C (v l) * Polynomial.X - Polynomial.C (y * u l))).natDegree :=
      Polynomial.natDegree_prod_le _ _
    have h2 : ∀ l ∈ Finset.univ.erase k,
        (Polynomial.C ((u k * v l - v k * u l)⁻¹) *
          (Polynomial.C (v l) * Polynomial.X - Polynomial.C (y * u l))).natDegree ≤ 1 := by
      intro l _
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      rw [Polynomial.natDegree_C]
      exact max_le ((Polynomial.natDegree_mul_le).trans (by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X])) (Nat.zero_le 1)
    have h3 := h1.trans (Finset.sum_le_sum h2)
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_fin] at h3
    exact h3
  have hdegP : P.natDegree ≤ n := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_mul_le).trans (by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add]; omega)
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le n, fun k _ => ?_⟩
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact hdegL k
  -- Evaluate L k at r_m = y * u m / v m
  let r : Fin (n + 1) → K := fun m => y * u m / v m
  have hr_inj : Function.Injective r := by
    intro m₁ m₂ heq
    by_contra hne
    have h1 : y * u m₁ / v m₁ = y * u m₂ / v m₂ := heq
    rw [div_eq_div_iff (hv m₁) (hv m₂)] at h1
    have h2 : y * (u m₁ * v m₂ - v m₁ * u m₂) = 0 := by linear_combination h1
    exact hli m₁ m₂ hne ((mul_eq_zero.mp h2).resolve_left hy)
  have hLeval : ∀ k m : Fin (n + 1),
      (L k).eval (r m) = if m = k then (y / v k) ^ n else 0 := by
    intro k m
    simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X]
    by_cases hmk : m = k
    · subst hmk
      rw [ite_eq_left rfl]
      have hterm : ∀ l ∈ Finset.univ.erase m,
          (u m * v l - v m * u l)⁻¹ * (v l * r m - y * u l) = y / v m := by
        intro l hl
        have hne : m ≠ l := (Finset.ne_of_mem_erase hl).symm
        have hd : u m * v l - v m * u l ≠ 0 := hli m l hne
        dsimp only [r]
        field_simp [hv m, hd]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
      simp
    · rw [ite_eq_right hmk]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmk, Finset.mem_univ m⟩) ?_
      dsimp only [r]
      field_simp [hv m]
      ring
  have hPeval : ∀ m : Fin (n + 1), P.eval (r m) = 0 := by
    intro m
    simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, poly_eval_sum, hLeval, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    dsimp only [r]
    have hvm : v m ≠ 0 := hv m
    rw [div_pow, mul_pow, div_pow]
    field_simp [pow_ne_zero j.val hvm, pow_ne_zero n hvm]
    have h1 : j.val + (n - j.val) = n := by omega
    have h2 : y ^ j.val * y ^ (n - j.val) = y ^ n := by rw [← pow_add, h1]
    have h3 : v m ^ j.val * v m ^ (n - j.val) = v m ^ n := by rw [← pow_add, h1]
    linear_combination u m ^ j.val * v m ^ n * h2 - u m ^ j.val * y ^ n * h3
  have hP0 : P = 0 := by
    by_contra hne
    have hsub : Finset.univ.image r ⊆ P.roots.toFinset := by
      intro z hz
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hPeval m
    have hcard : n + 1 ≤ P.roots.card := by
      calc n + 1 = (Finset.univ : Finset (Fin (n + 1))).card := by simp
        _ = (Finset.univ.image r).card := (Finset.card_image_of_injective _ hr_inj).symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
    have hle := Polynomial.card_roots' P
    omega
  have hx := congrArg (Polynomial.eval x) hP0
  simp only [P, L, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, poly_eval_sum,
    Polynomial.eval_prod] at hx
  have hsub := sub_eq_zero.mp hx
  rw [mul_comm (y ^ (n - j.val)) (x ^ j.val)] at hsub
  rw [hsub]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [div_eq_inv_mul, mul_comm (v l) x]

/-- Same monomial identity when one `v_{k₀} = 0` and `y ≠ 0` (the remaining `v_k` are nonzero). -/
private theorem homLagrange_monomial_of_one_zero {K : Type*} [Field K]
    {n : ℕ} (u v : Fin (n + 1) → K)
    (hli : ∀ k l : Fin (n + 1), k ≠ l → u k * v l - v k * u l ≠ 0)
    (k₀ : Fin (n + 1)) (hk0 : v k₀ = 0) (j : Fin (n + 1)) (x y : K) (hy : y ≠ 0) :
    x ^ j.val * y ^ (n - j.val) =
      ∑ k : Fin (n + 1), u k ^ j.val * v k ^ (n - j.val) *
        ∏ l ∈ Finset.univ.erase k, (x * v l - y * u l) / (u k * v l - v k * u l) := by
  classical
  have hv_ne : ∀ k ≠ k₀, v k ≠ 0 := by
    intro k hk hv0
    exact hli k k₀ hk (by simp [hv0, hk0])
  cases n with
  | zero =>
      have hj0 : j = 0 := Fin.eq_zero j
      subst hj0
      simp
  | succ m =>
      have hu0 : u k₀ ≠ 0 := by
        have hex : ∃ l : Fin (m + 2), l ≠ k₀ := by
          by_cases h : k₀ = 0
          · refine ⟨1, ?_⟩
            rw [h]
            intro heq
            exact absurd (congrArg Fin.val heq) (by simp)
          · exact ⟨0, Ne.symm h⟩
        obtain ⟨l, hl⟩ := hex
        intro hu
        exact hli k₀ l hl.symm (by simp [hu, hk0])
      let L : Fin (m + 2) → Polynomial K := fun k =>
        ∏ l ∈ Finset.univ.erase k,
          Polynomial.C ((u k * v l - v k * u l)⁻¹) *
            (Polynomial.C (v l) * Polynomial.X - Polynomial.C (y * u l))
      let P : Polynomial K :=
        Polynomial.C (y ^ (m + 1 - j.val)) * Polynomial.X ^ j.val -
          ∑ k : Fin (m + 2), Polynomial.C (u k ^ j.val * v k ^ (m + 1 - j.val)) * L k
      -- For k ≠ k₀, the factor l = k₀ in L k is constant (degree 0), so natDegree (L k) ≤ m!
      have hdegL_ne : ∀ k : Fin (m + 2), k ≠ k₀ → (L k).natDegree ≤ m := by
        intro k hk
        have h1 : (L k).natDegree ≤ ∑ l ∈ Finset.univ.erase k,
            (Polynomial.C ((u k * v l - v k * u l)⁻¹) *
              (Polynomial.C (v l) * Polynomial.X - Polynomial.C (y * u l))).natDegree :=
          Polynomial.natDegree_prod_le _ _
        have h2 : ∀ l ∈ Finset.univ.erase k,
            (Polynomial.C ((u k * v l - v k * u l)⁻¹) *
              (Polynomial.C (v l) * Polynomial.X - Polynomial.C (y * u l))).natDegree ≤
            if l = k₀ then 0 else 1 := by
          intro l _
          by_cases hl : l = k₀
          · subst hl
            rw [ite_eq_left rfl, hk0, map_zero, zero_mul, zero_sub, ← map_neg, ← map_mul,
              Polynomial.natDegree_C]
          · rw [ite_eq_right hl]
            refine (Polynomial.natDegree_mul_le).trans ?_
            rw [Polynomial.natDegree_C, zero_add]
            refine (Polynomial.natDegree_sub_le _ _).trans ?_
            rw [Polynomial.natDegree_C]
            exact max_le ((Polynomial.natDegree_mul_le).trans (by
              rw [Polynomial.natDegree_C, Polynomial.natDegree_X])) (Nat.zero_le 1)
        have h3 := h1.trans (Finset.sum_le_sum h2)
        have hk0mem : k₀ ∈ Finset.univ.erase k :=
          Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ k₀⟩
        have hsum : (∑ l ∈ Finset.univ.erase k, if l = k₀ then 0 else 1) = m := by
          rw [← Finset.add_sum_erase _ _ hk0mem]
          simp only [↓reduceIte, zero_add]
          rw [Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.ne_of_mem_erase hx)]
          simp [Finset.card_erase_of_mem hk0mem]
        omega
      have hdegL_k0 : (L k₀).natDegree ≤ m + 1 := by
        have h1 := Polynomial.natDegree_prod_le (s := Finset.univ.erase k₀)
          (f := fun l => Polynomial.C ((u k₀ * v l - v k₀ * u l)⁻¹) *
            (Polynomial.C (v l) * Polynomial.X - Polynomial.C (y * u l)))
        have h2 : ∀ l ∈ Finset.univ.erase k₀,
            (Polynomial.C ((u k₀ * v l - v k₀ * u l)⁻¹) *
              (Polynomial.C (v l) * Polynomial.X - Polynomial.C (y * u l))).natDegree ≤ 1 := by
          intro l _
          refine (Polynomial.natDegree_mul_le).trans ?_
          rw [Polynomial.natDegree_C, zero_add]
          refine (Polynomial.natDegree_sub_le _ _).trans ?_
          rw [Polynomial.natDegree_C]
          exact max_le ((Polynomial.natDegree_mul_le).trans (by
            rw [Polynomial.natDegree_C, Polynomial.natDegree_X])) (Nat.zero_le 1)
        have h3 := h1.trans (Finset.sum_le_sum h2)
        rw [Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin] at h3
        exact h3
      have hcoeffL_k0 : (L k₀).coeff (m + 1) = (u k₀)⁻¹ ^ (m + 1) := by
        have hprod_coeff : ∀ (s : Finset (Fin (m + 2))) (f : Fin (m + 2) → Polynomial K),
            (∀ l ∈ s, (f l).natDegree ≤ 1) →
            (∏ l ∈ s, f l).coeff s.card = ∏ l ∈ s, (f l).coeff 1 := by
          intro s f hf
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
              have hda : (f a).natDegree ≤ 1 := hf a (Finset.mem_insert_self a s)
              have hds : (∏ l ∈ s, f l).natDegree ≤ s.card := by
                have := (Polynomial.natDegree_prod_le (s := s) (f := f)).trans
                  (Finset.sum_le_sum fun l hl => hf l (Finset.mem_insert_of_mem hl))
                simpa using this
              rw [Polynomial.coeff_mul, Finset.sum_eq_single (1, s.card)]
              · rw [ih (fun l hl => hf l (Finset.mem_insert_of_mem hl))]
              · intro ⟨i, j⟩ hij hne
                rw [Finset.mem_antidiagonal] at hij
                rcases lt_trichotomy i 1 with hi | rfl | hi
                · have hgt : s.card < j := by omega
                  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hds hgt), mul_zero]
                · exfalso; apply hne; exact Prod.ext rfl (by omega)
                · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hda hi), zero_mul]
              · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem
        have hcard : (Finset.univ.erase k₀ : Finset (Fin (m + 2))).card = m + 1 := by simp
        rw [← hcard]
        dsimp only [L]
        rw [hprod_coeff _ _ (fun l _ => by
          refine (Polynomial.natDegree_mul_le).trans ?_
          rw [Polynomial.natDegree_C, zero_add]
          refine (Polynomial.natDegree_sub_le _ _).trans ?_
          rw [Polynomial.natDegree_C]
          exact max_le ((Polynomial.natDegree_mul_le).trans (by
            rw [Polynomial.natDegree_C, Polynomial.natDegree_X])) (Nat.zero_le 1))]
        have hterm : ∀ l ∈ Finset.univ.erase k₀,
            (Polynomial.C ((u k₀ * v l - v k₀ * u l)⁻¹) *
              (Polynomial.C (v l) * Polynomial.X - Polynomial.C (y * u l))).coeff 1 = (u k₀)⁻¹ := by
          intro l hl
          have hne : l ≠ k₀ := Finset.ne_of_mem_erase hl
          have hvl : v l ≠ 0 := hv_ne l hne
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_one,
            Polynomial.coeff_C, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, sub_zero, hk0, zero_mul,
            mul_one]
          field_simp [hu0, hvl]
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, hcard]
      -- Show P.natDegree ≤ m (since coeff (m + 1) P = 0 and natDegree P ≤ m + 1)!
      have hdegP_le : P.natDegree ≤ m + 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_mul_le).trans (by
            rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add]; omega)
        · refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun k _ => ?_⟩
          refine (Polynomial.natDegree_mul_le).trans ?_
          rw [Polynomial.natDegree_C, zero_add]
          by_cases hk : k = k₀
          · subst hk; exact hdegL_k0
          · exact (hdegL_ne k hk).trans (Nat.le_succ m)
      have hcoeffP_top : P.coeff (m + 1) = 0 := by
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          poly_coeff_sum]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
        have hsum0 : ∑ k ∈ Finset.univ.erase k₀,
            u k ^ j.val * v k ^ (m + 1 - j.val) * (L k).coeff (m + 1) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hne : k ≠ k₀ := Finset.ne_of_mem_erase hk
          have hlt : (L k).natDegree < m + 1 := Nat.lt_succ_of_le (hdegL_ne k hne)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
        rw [hsum0, add_zero, hcoeffL_k0]
        by_cases hj : m + 1 = j.val
        · rw [ite_eq_left hj, ← hj, Nat.sub_self, pow_zero, pow_zero, mul_one, mul_one,
            inv_pow, mul_inv_cancel₀ (pow_ne_zero (m + 1) hu0), sub_self]
        · rw [ite_eq_right hj, mul_zero, hk0, zero_pow (by omega : m + 1 - j.val ≠ 0),
            mul_zero, zero_mul, sub_self]
      have hdegP : P.natDegree ≤ m := by
        by_cases htop : P.natDegree = m + 1
        · exfalso
          have hne : P ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at htop; omega
          have hlc : P.coeff (m + 1) ≠ 0 := htop ▸ Polynomial.leadingCoeff_ne_zero.mpr hne
          exact hlc hcoeffP_top
        · omega
      -- P vanishes at the m + 1 distinct roots r k = y * u k / v k for k ∈ univ.erase k₀!
      let r : Fin (m + 2) → K := fun k => y * u k / v k
      have hr_inj : Set.InjOn r ↑(Finset.univ.erase k₀) := by
        intro m₁ hm₁ m₂ hm₂ heq
        by_contra hne
        have hv1 : v m₁ ≠ 0 := hv_ne m₁ (Finset.ne_of_mem_erase (Finset.mem_coe.mp hm₁))
        have hv2 : v m₂ ≠ 0 := hv_ne m₂ (Finset.ne_of_mem_erase (Finset.mem_coe.mp hm₂))
        dsimp only [r] at heq
        rw [div_eq_div_iff hv1 hv2] at heq
        have h2 : y * (u m₁ * v m₂ - v m₁ * u m₂) = 0 := by linear_combination heq
        exact hli m₁ m₂ hne ((mul_eq_zero.mp h2).resolve_left hy)
      have hPeval : ∀ k ∈ Finset.univ.erase k₀, P.eval (r k) = 0 := by
        intro k hk
        have hvk : v k ≠ 0 := hv_ne k (Finset.ne_of_mem_erase hk)
        have hLeval : ∀ l : Fin (m + 2), (L l).eval (r k) =
            if l = k then (y / v k) ^ (m + 1) else 0 := by
          intro l
          simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_C, Polynomial.eval_X]
          by_cases hlk : l = k
          · subst hlk
            rw [ite_eq_left rfl]
            have hterm : ∀ t ∈ Finset.univ.erase l,
                (u l * v t - v l * u t)⁻¹ * (v t * r l - y * u t) = y / v l := by
              intro t ht
              have hd := hli l t (Finset.ne_of_mem_erase ht).symm
              dsimp only [r]; field_simp [hvk, hd]
            rw [Finset.prod_congr rfl hterm, Finset.prod_const]
            simp
          · rw [ite_eq_right hlk]
            refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hlk, Finset.mem_univ k⟩) ?_
            dsimp only [r]; field_simp [hvk]; ring
        simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, poly_eval_sum, hLeval, mul_ite,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        dsimp only [r]
        rw [div_pow, mul_pow, div_pow]
        field_simp [pow_ne_zero j.val hvk, pow_ne_zero (m + 1) hvk]
        have h1 : j.val + (m + 1 - j.val) = m + 1 := by omega
        have h2 : y ^ j.val * y ^ (m + 1 - j.val) = y ^ (m + 1) := by rw [← pow_add, h1]
        have h3 : v k ^ j.val * v k ^ (m + 1 - j.val) = v k ^ (m + 1) := by rw [← pow_add, h1]
        linear_combination u k ^ j.val * v k ^ (m + 1) * h2 - u k ^ j.val * y ^ (m + 1) * h3
      have hP0 : P = 0 := by
        by_contra hne
        have hsub : (Finset.univ.erase k₀).image r ⊆ P.roots.toFinset := by
          intro z hz
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
          exact hPeval k hk
        have hcard : m + 1 ≤ P.roots.card := by
          calc m + 1 = (Finset.univ.erase k₀ : Finset (Fin (m + 2))).card := by simp
            _ = ((Finset.univ.erase k₀).image r).card := (Finset.card_image_of_injOn hr_inj).symm
            _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ P.roots.card := Multiset.toFinset_card_le _
        have hle := Polynomial.card_roots' P
        omega
      have hx := congrArg (Polynomial.eval x) hP0
      simp only [P, L, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, poly_eval_sum,
        Polynomial.eval_prod] at hx
      have hsub := sub_eq_zero.mp hx
      rw [mul_comm (y ^ (m + 1 - j.val)) (x ^ j.val)] at hsub
      rw [hsub]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [div_eq_inv_mul, mul_comm (v l) x]

/-- Full monomial homogeneous Lagrange identity without assuming `y ≠ 0` or `v_k ≠ 0`. -/
theorem homLagrange_monomial {K : Type*} [Field K]
    {n : ℕ} (u v : Fin (n + 1) → K)
    (hli : ∀ k l : Fin (n + 1), k ≠ l → u k * v l - v k * u l ≠ 0)
    (j : Fin (n + 1)) (x y : K) :
    x ^ j.val * y ^ (n - j.val) =
      ∑ k : Fin (n + 1), u k ^ j.val * v k ^ (n - j.val) *
        ∏ l ∈ Finset.univ.erase k, (x * v l - y * u l) / (u k * v l - v k * u l) := by
  by_cases hy : y ≠ 0
  · by_cases hv : ∀ k, v k ≠ 0
    · exact homLagrange_monomial_of_ne_zero u v hli hv j x y hy
    · push Not at hv
      obtain ⟨k₀, hk0⟩ := hv
      exact homLagrange_monomial_of_one_zero u v hli k₀ hk0 j x y hy
  · push Not at hy
    subst hy
    by_cases hx : x ≠ 0
    · -- Swap (x, 0) <-> (0, x) and (u, v) <-> (v, u) with j' = n - j!
      have hli' : ∀ k l : Fin (n + 1), k ≠ l → v k * u l - u k * v l ≠ 0 := fun k l hne h =>
        hli k l hne (by linear_combination -h)
      let j' : Fin (n + 1) := ⟨n - j.val, by omega⟩
      have hswap : (0 : K) ^ j'.val * x ^ (n - j'.val) =
          ∑ k : Fin (n + 1), v k ^ j'.val * u k ^ (n - j'.val) *
            ∏ l ∈ Finset.univ.erase k, (0 * u l - x * v l) / (v k * u l - u k * v l) := by
        by_cases hu : ∀ k, u k ≠ 0
        · exact homLagrange_monomial_of_ne_zero v u hli' hu j' 0 x hx
        · push Not at hu
          obtain ⟨k₀, hk0⟩ := hu
          exact homLagrange_monomial_of_one_zero v u hli' k₀ hk0 j' 0 x hx
      have hj' : n - j'.val = j.val := by dsimp only [j']; omega
      rw [hj', mul_comm] at hswap
      rw [hswap]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm (v k ^ j'.val)]
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      have hnum : (0 : K) * u l - x * v l = -(x * v l - 0 * u l) := by ring
      have hden : v k * u l - u k * v l = -(u k * v l - v k * u l) := by ring
      rw [hnum, hden, neg_div_neg_eq]
    · push Not at hx
      subst hx
      cases n with
      | zero =>
          have hj0 : j = 0 := Fin.eq_zero j
          subst hj0; simp
      | succ m =>
          have hLHS : (0 : K) ^ j.val * (0 : K) ^ (m + 1 - j.val) = 0 := by
            by_cases hj : j.val = 0
            · rw [hj, Nat.sub_zero, zero_pow (Nat.succ_ne_zero m), mul_zero]
            · rw [zero_pow hj, zero_mul]
          rw [hLHS]
          symm
          refine Finset.sum_eq_zero fun k _ => ?_
          have hne : (Finset.univ.erase k : Finset (Fin (m + 2))).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro he
            have := congrArg Finset.card he
            simp at this
          obtain ⟨l, hl⟩ := hne
          rw [Finset.prod_eq_zero hl (by simp), mul_zero]

/-- **Closed-form homogeneous Lagrange interpolation identity** over any field `K`:
if `u, v : Fin (n + 1) → K` are pairwise linearly independent, then any degree-`n` homogeneous
polynomial `∑ j, z j * x ^ j * y ^ (n - j)` is recovered identically from its `n + 1` values
`Y k = ∑ j, z j * u k ^ j * v k ^ (n - j)`. -/
theorem homLagrange_eq {K : Type*} [Field K]
    {n : ℕ} (u v : Fin (n + 1) → K)
    (hli : ∀ k l : Fin (n + 1), k ≠ l → u k * v l - v k * u l ≠ 0)
    (z : Fin (n + 1) → K) (x y : K) :
    ∑ j : Fin (n + 1), z j * x ^ j.val * y ^ (n - j.val) =
      ∑ k : Fin (n + 1), (∑ j : Fin (n + 1), z j * u k ^ j.val * v k ^ (n - j.val)) *
        ∏ l ∈ Finset.univ.erase k, (x * v l - y * u l) / (u k * v l - v k * u l) := by
  have h1 : ∀ j : Fin (n + 1), z j * x ^ j.val * y ^ (n - j.val) =
      ∑ k : Fin (n + 1), (z j * u k ^ j.val * v k ^ (n - j.val)) *
        ∏ l ∈ Finset.univ.erase k, (x * v l - y * u l) / (u k * v l - v k * u l) := by
    intro j
    rw [mul_assoc, homLagrange_monomial u v hli j x y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]

/-! ### Straight-Line BSS Programs (`SLPOp`, `evalSLP`, `of_slp`) -/

/-- One instruction of an append-only straight-line BSS program with oracle queries in `β`. -/
inductive SLPOp (β : Type) where
  /-- Apply `op` to registers `lhs` and `rhs` and append the result. -/
  | fop (op : FieldOp) (lhs rhs : ℕ)
  /-- Query the oracle at `q` and append the result. -/
  | query (q : β)
  deriving DecidableEq, Repr

/-- Equivalence between `SLPOp β` and `(FieldOp × (ℕ × ℕ)) ⊕ β`. -/
@[expose] def slpOpEquiv (β : Type) : SLPOp β ≃ (FieldOp × (ℕ × ℕ)) ⊕ β where
  toFun
    | .fop op i j => .inl (op, (i, j))
    | .query q => .inr q
  invFun
    | .inl (op, (i, j)) => .fop op i j
    | .inr q => .query q
  left_inv a := by cases a <;> rfl
  right_inv a := by rcases a with ⟨_, _, _⟩ | _ <;> rfl

@[simp] theorem slpOpEquiv_fop {β : Type} (op : FieldOp) (i j : ℕ) :
    slpOpEquiv β (.fop op i j) = .inl (op, (i, j)) := rfl

@[simp] theorem slpOpEquiv_query {β : Type} (q : β) :
    slpOpEquiv β (.query q) = .inr q := rfl

/-- Binary encoding of `SLPOp β`. -/
@[expose] def encSLPOp {β : Type} (encB : β ↪ List Bool) : SLPOp β ↪ List Bool :=
  (slpOpEquiv β).toEmbedding.trans (encSum (encPair encFieldOp (encPair encNat encNat)) encB)

@[fun_prop]
theorem computableInPolyTime_slpFop {γ β : Type} {encG : γ ↪ List Bool} {encB : β ↪ List Bool}
    {op : γ → FieldOp} {i j : γ → ℕ}
    (hop : ComputableInPolyTime op encG encFieldOp)
    (hi : ComputableInPolyTime i encG encNat)
    (hj : ComputableInPolyTime j encG encNat) :
    ComputableInPolyTime (fun x => SLPOp.fop (op x) (i x) (j x)) encG (encSLPOp encB) :=
  (ComputableInPolyTime.of_eq (fun _ => rfl)).comp
    ((ComputableInPolyTime.sumInl _ encB).comp (hop.prod (hi.prod hj)))

@[fun_prop]
theorem computableInPolyTime_slpQuery {γ β : Type} {encG : γ ↪ List Bool} {encB : β ↪ List Bool}
    {q : γ → β} (hq : ComputableInPolyTime q encG encB) :
    ComputableInPolyTime (fun x => SLPOp.query (q x)) encG (encSLPOp encB) :=
  (ComputableInPolyTime.of_eq (fun _ => rfl)).comp
    ((ComputableInPolyTime.sumInr (encPair encFieldOp (encPair encNat encNat)) encB).comp hq)

/-- Execute a straight-line program starting from register bank `regs`, returning the final bank. -/
@[expose] def evalSLPRegs {K : Type*} [Field K] {β : Type} (O : β → K) :
    List K → List (SLPOp β) → List K
  | regs, [] => regs
  | regs, .fop op i j :: rest =>
      evalSLPRegs O (regs ++ [op.eval (regs.getD i 0) (regs.getD j 0)]) rest
  | regs, .query q :: rest =>
      evalSLPRegs O (regs ++ [O q]) rest

@[simp] theorem evalSLPRegs_nil {K : Type*} [Field K] {β : Type} (O : β → K) (regs : List K) :
    evalSLPRegs O regs [] = regs := rfl

@[simp] theorem evalSLPRegs_cons_fop {K : Type*} [Field K] {β : Type} (O : β → K)
    (regs : List K) (op : FieldOp) (i j : ℕ) (rest : List (SLPOp β)) :
    evalSLPRegs O regs (.fop op i j :: rest) =
      evalSLPRegs O (regs ++ [op.eval (regs.getD i 0) (regs.getD j 0)]) rest := rfl

@[simp] theorem evalSLPRegs_cons_query {K : Type*} [Field K] {β : Type} (O : β → K)
    (regs : List K) (q : β) (rest : List (SLPOp β)) :
    evalSLPRegs O regs (.query q :: rest) = evalSLPRegs O (regs ++ [O q]) rest := rfl

/-- Output of a straight-line BSS program `(prog, outReg)` starting from constants `consts`. -/
@[expose] def evalSLP {K : Type*} [Field K] {β : Type} (consts : List K) (O : β → K)
    (prog : List (SLPOp β)) (outReg : ℕ) : K :=
  (evalSLPRegs O consts prog).getD outReg 0

theorem evalSLP_eq_getD {K : Type*} [Field K] {β : Type} (consts : List K) (O : β → K)
    (prog : List (SLPOp β)) (outReg : ℕ) :
    evalSLP consts O prog outReg = (evalSLPRegs O consts prog).getD outReg 0 := rfl

theorem evalSLPRegs_append {K : Type*} [Field K] {β : Type} (O : β → K)
    (regs : List K) (p₁ p₂ : List (SLPOp β)) :
    evalSLPRegs O regs (p₁ ++ p₂) = evalSLPRegs O (evalSLPRegs O regs p₁) p₂ := by
  induction p₁ generalizing regs with
  | nil => rfl
  | cons op rest ih =>
      cases op <;> simp [evalSLPRegs, ih]

theorem evalSLPRegs_length {K : Type*} [Field K] {β : Type} (O : β → K)
    (regs : List K) (p : List (SLPOp β)) :
    (evalSLPRegs O regs p).length = regs.length + p.length := by
  induction p generalizing regs with
  | nil => simp [evalSLPRegs]
  | cons op rest ih =>
      cases op <;> simp [evalSLPRegs, ih] <;> omega

theorem evalSLPRegs_getD_prefix {K : Type*} [Field K] {β : Type} (O : β → K)
    (regs : List K) (p : List (SLPOp β)) {r : ℕ} (hr : r < regs.length) :
    (evalSLPRegs O regs p).getD r 0 = regs.getD r 0 := by
  induction p generalizing regs with
  | nil => rfl
  | cons op rest ih =>
      cases op with
      | fop f i j =>
          simp only [evalSLPRegs]
          rw [ih _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
            List.getElem_append_left hr, List.getD_eq_getElem _ _ hr]
      | query q =>
          simp only [evalSLPRegs]
          rw [ih _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
            List.getElem_append_left hr, List.getD_eq_getElem _ _ hr]

private def slpStepFn {β : Type} :
    List (SLPOp β) × ℕ → BSSAction (List (SLPOp β) × ℕ) β
  | ([], outReg) => .halt outReg
  | (.fop op i j :: rest, outReg) => .fop op i j (rest, outReg)
  | (.query q :: rest, outReg) => .query q (rest, outReg)

private theorem computableInPolyTime_slpStepFn {β : Type} (encB : β ↪ List Bool) :
    ComputableInPolyTime (slpStepFn (β := β))
      (encPair (encList (encSLPOp encB)) encNat)
      (encBSSAction (encPair (encList (encSLPOp encB)) encNat) encB) := by
  let encS := encPair (encList (encSLPOp encB)) encNat
  let encF := encPair encS (encPair encFieldOp (encPair encNat encNat))
  have hElimOp : ComputableInPolyTime
      (fun p : (List (SLPOp β) × ℕ) × SLPOp β =>
        match p.2 with
        | .fop op i j => BSSAction.fop op i j p.1
        | .query q => BSSAction.query q p.1)
      (encPair encS (encSLPOp encB)) (encBSSAction encS encB) := by
    have hFop : ComputableInPolyTime
        (fun p : (List (SLPOp β) × ℕ) × (FieldOp × (ℕ × ℕ)) =>
          BSSAction.fop p.2.1 p.2.2.1 p.2.2.2 p.1)
        encF (encBSSAction encS encB) := by
      have h1 : ComputableInPolyTime
          (fun p : (List (SLPOp β) × ℕ) × (FieldOp × (ℕ × ℕ)) => p.2.1) encF encFieldOp := by
        fun_prop
      have h2 : ComputableInPolyTime
          (fun p : (List (SLPOp β) × ℕ) × (FieldOp × (ℕ × ℕ)) => p.2.2.1) encF encNat := by
        fun_prop
      have h3 : ComputableInPolyTime
          (fun p : (List (SLPOp β) × ℕ) × (FieldOp × (ℕ × ℕ)) => p.2.2.2) encF encNat := by
        fun_prop
      have h4 : ComputableInPolyTime
          (fun p : (List (SLPOp β) × ℕ) × (FieldOp × (ℕ × ℕ)) => p.1) encF encS := by
        fun_prop
      exact computableInPolyTime_bssAction_fop h1 h2 h3 h4
    have hQ : ComputableInPolyTime
        (fun p : (List (SLPOp β) × ℕ) × β => BSSAction.query p.2 p.1)
        (encPair encS encB) (encBSSAction encS encB) :=
      computableInPolyTime_bssAction_query (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.fst _ _)
    have hSum := ComputableInPolyTime.sumElimSnd
      (left := fun (s : List (SLPOp β) × ℕ) (x : FieldOp × (ℕ × ℕ)) =>
        BSSAction.fop x.1 x.2.1 x.2.2 s)
      (right := fun (s : List (SLPOp β) × ℕ) (q : β) => BSSAction.query q s) hFop hQ
    have hConv : ComputableInPolyTime
        (fun p : (List (SLPOp β) × ℕ) × SLPOp β => (p.1, slpOpEquiv β p.2))
        (encPair encS (encSLPOp encB))
        (encPair encS (encSum (encPair encFieldOp (encPair encNat encNat)) encB)) :=
      (ComputableInPolyTime.fst _ _).prod
        ((ComputableInPolyTime.of_eq (fun _ => rfl)).comp (ComputableInPolyTime.snd _ _))
    convert hSum.comp hConv using 1
    funext ⟨s, op⟩; cases op <;> rfl
  have hEmpty : ComputableInPolyTime (fun s : List (SLPOp β) × ℕ => s.1.isEmpty) encS encBool :=
    (ComputableInPolyTime.listIsEmpty' (encSLPOp encB)).comp (ComputableInPolyTime.fst _ _)
  have hHalt : ComputableInPolyTime (fun s : List (SLPOp β) × ℕ =>
      BSSAction.halt (S := List (SLPOp β) × ℕ) (β := β) s.2) encS (encBSSAction encS encB) :=
    computableInPolyTime_bssAction_halt (ComputableInPolyTime.snd _ _)
  have hHd : ComputableInPolyTime
      (fun s : List (SLPOp β) × ℕ => s.1.headD (SLPOp.fop .add 0 0)) encS (encSLPOp encB) :=
    ComputableInPolyTime.listHeadDWithInput (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.const (SLPOp.fop .add 0 0))
  have hTl : ComputableInPolyTime
      (fun s : List (SLPOp β) × ℕ => s.1.tail) encS (encList (encSLPOp encB)) :=
    (ComputableInPolyTime.listTail (encSLPOp encB)).comp (ComputableInPolyTime.fst _ _)
  have hCons : ComputableInPolyTime
      (fun s : List (SLPOp β) × ℕ =>
        match s.1.headD (SLPOp.fop .add 0 0) with
        | .fop op i j => BSSAction.fop op i j (s.1.tail, s.2)
        | .query q => BSSAction.query q (s.1.tail, s.2))
      encS (encBSSAction encS encB) :=
    hElimOp.comp ((hTl.prod (ComputableInPolyTime.snd _ _)).prod hHd)
  have hMain := ComputableInPolyTime.ite' hEmpty hHalt hCons
  convert hMain using 1
  funext ⟨l, r⟩
  cases l with
  | nil => rfl
  | cons hd tl => cases hd <;> rfl

private theorem length_encList_cons_ge_tail {α : Type} (enc : α ↪ List Bool) (a : α) (l : List α) :
    (encList enc l).length + 1 ≤ (encList enc (a :: l)).length := by
  rw [length_encList, length_encList, List.map_cons, List.sum_cons]
  omega

private theorem length_le_encList {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have h := length_encList_cons_ge_tail enc a l
      simp only [List.length_cons]
      omega

/-- **Straight-line program compiler theorem**: any polynomial-time compiler
`compile : α → List (SLPOp β) × ℕ` evaluating to `f a` against oracle `g` yields a polynomial-time
BSS Turing reduction `f ≤_T^BSS g`. -/
theorem BSSOracleReducible.of_slp {K : Type*} [Field K] {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → K} {g : β → K}
    (consts : List K) (compile : α → List (SLPOp β) × ℕ)
    (hcomp : ComputableInPolyTime compile encA (encPair (encList (encSLPOp encB)) encNat))
    (heval : ∀ a, f a = evalSLP consts g (compile a).1 (compile a).2) :
    BSSOracleReducible K encA encB f g := by
  let encS := encPair (encList (encSLPOp encB)) encNat
  obtain ⟨P, hP⟩ := hcomp.exists_polynomial_eval_length_le Polynomial.X
  let M : BSSOracleMachine K encA encB :=
    { State := List (SLPOp β) × ℕ
      encState := encS
      consts := consts
      init := compile
      step := slpStepFn
      timeBound := P + Polynomial.C 1
      stateBound := P
      init_polyTime := hcomp
      step_polyTime := computableInPolyTime_slpStepFn encB }
  have hrun : ∀ (regs : List K) (prog : List (SLPOp β)) (outReg : ℕ),
      (M.execOne g)^[prog.length + 1] (.inr ((prog, outReg), regs)) =
        .inl ((evalSLPRegs g regs prog).getD outReg 0) ∧
      ∀ t ≤ prog.length + 1,
        M.configStateLen ((M.execOne g)^[t] (.inr ((prog, outReg), regs))) ≤
          (encS (prog, outReg)).length := by
    intro regs prog outReg
    induction prog generalizing regs with
    | nil =>
        have hstep0 : M.step ([], outReg) = .halt outReg := rfl
        refine ⟨by
          rw [List.length_nil, zero_add, Function.iterate_one, M.execOne_inr_halt g hstep0,
            evalSLPRegs_nil], fun t ht => ?_⟩
        rcases Nat.eq_or_lt_of_le ht with rfl | hlt
        · rw [List.length_nil, zero_add, Function.iterate_one, M.execOne_inr_halt g hstep0,
            BSSOracleMachine.configStateLen_inl]
          exact Nat.zero_le _
        · simp only [List.length_nil, zero_add] at hlt
          have ht0 : t = 0 := by omega
          subst ht0; exact le_rfl
    | cons hd tl ih =>
        have hlen_dec : (encS (tl, outReg)).length ≤ (encS (hd :: tl, outReg)).length := by
          simp only [encS, length_encPair]
          have h := length_encList_cons_ge_tail (encSLPOp encB) hd tl
          omega
        cases hd with
        | fop op i j =>
            let regs' := regs ++ [op.eval (regs.getD i 0) (regs.getD j 0)]
            have hstep1 : M.execOne g (.inr ((SLPOp.fop op i j :: tl, outReg), regs)) =
                .inr ((tl, outReg), regs') :=
              M.execOne_inr_fop g (by simp [M, slpStepFn])
            obtain ⟨hdone, hst⟩ := ih regs'
            refine ⟨?_, fun t ht => ?_⟩
            · rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, hstep1]
              exact hdone
            · cases t with
              | zero => exact le_rfl
              | succ t' =>
                  rw [Function.iterate_succ_apply, hstep1]
                  exact (hst t' (by simp at ht; omega)).trans hlen_dec
        | query q =>
            let regs' := regs ++ [g q]
            have hstep1 : M.execOne g (.inr ((SLPOp.query q :: tl, outReg), regs)) =
                .inr ((tl, outReg), regs') :=
              M.execOne_inr_query g (by simp [M, slpStepFn])
            obtain ⟨hdone, hst⟩ := ih regs'
            refine ⟨?_, fun t ht => ?_⟩
            · rw [List.length_cons, Nat.add_right_comm, Function.iterate_succ_apply, hstep1]
              exact hdone
            · cases t with
              | zero => exact le_rfl
              | succ t' =>
                  rw [Function.iterate_succ_apply, hstep1]
                  exact (hst t' (by simp at ht; omega)).trans hlen_dec
  refine ⟨M, fun a => ?_, fun a t ht => ?_⟩
  · have hlenP : (encS (compile a)).length ≤ P.eval (encA a).length := by
      simpa only [Polynomial.eval_X] using hP a
    have hprog_le : (compile a).1.length ≤ P.eval (encA a).length := by
      have h1 := length_le_encList (encSLPOp encB) (compile a).1
      have h2 := length_le_encPair_left (encList (encSLPOp encB)) encNat (compile a)
      change ((encList (encSLPOp encB)) (compile a).1).length ≤ (encS (compile a)).length at h2
      omega
    have hT : (compile a).1.length + 1 ≤ M.timeBound.eval (encA a).length := by
      simp only [M, Polynomial.eval_add, Polynomial.eval_C]; omega
    have hdone := (hrun consts (compile a).1 (compile a).2).1
    have h0 : M.configAt g a ((compile a).1.length + 1) = .inl (f a) := by
      rw [heval a, evalSLP]
      exact hdone
    exact BSSOracleMachine.configAt_inl_mono h0 hT
  · have hlenP : (encS (compile a)).length ≤ P.eval (encA a).length := by
      simpa only [Polynomial.eval_X] using hP a
    obtain ⟨hdone, hst⟩ := hrun consts (compile a).1 (compile a).2
    by_cases hle : t ≤ (compile a).1.length + 1
    · exact (hst t hle).trans hlenP
    · have h0 : M.configAt g a t =
      .inl ((evalSLPRegs g consts (compile a).1).getD (compile a).2 0) :=
        BSSOracleMachine.configAt_inl_mono hdone (by omega)
      rw [h0]; exact Nat.zero_le _

/-- Oracle-free straight-line BSS polynomial-time theorem. -/
theorem BSSPolyTime.of_slp {K : Type*} [Field K] {α : Type} {encA : α ↪ List Bool}
    {f : α → K} (consts : List K) (compile : α → List (SLPOp Empty) × ℕ)
    (hcomp : ComputableInPolyTime compile encA (encPair (encList (encSLPOp encEmpty)) encNat))
    (heval : ∀ a, f a = evalSLP consts Empty.elim (compile a).1 (compile a).2) :
    BSSPolyTime K encA f :=
  BSSOracleReducible.of_slp consts compile hcomp heval

/-! ### High-Level BSS Combinators Built on `of_slp` -/

/-- Every constant function `a ↦ c` is in `BSSPolyTime`. -/
theorem BSSPolyTime.const {K : Type*} [Field K] {α : Type} (encA : α ↪ List Bool) (c : K) :
    BSSPolyTime K encA (fun _ => c) :=
  BSSPolyTime.of_slp [c] (fun _ => ([], 0)) (ComputableInPolyTime.const _) (fun _ => rfl)

/-- Two-query subtraction reduction `f a = g (q₀ a) - g (q₁ a)`. -/
theorem BSSOracleReducible.of_two_queries_sub {K : Type*} [Field K] {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → K} {g : β → K} {q₀ q₁ : α → β}
    (hq₀ : ComputableInPolyTime q₀ encA encB)
    (hq₁ : ComputableInPolyTime q₁ encA encB)
    (hsub : ∀ a, f a = g (q₀ a) - g (q₁ a)) :
    BSSOracleReducible K encA encB f g := by
  let compile : α → List (SLPOp β) × ℕ := fun a =>
    ([.query (q₀ a), .query (q₁ a), .fop .sub 0 1], 2)
  have hcomp : ComputableInPolyTime compile encA (encPair (encList (encSLPOp encB)) encNat) := by
    have h0 : ComputableInPolyTime (fun a => SLPOp.query (q₀ a)) encA (encSLPOp encB) :=
      computableInPolyTime_slpQuery hq₀
    have h1 : ComputableInPolyTime (fun a => SLPOp.query (q₁ a)) encA (encSLPOp encB) :=
      computableInPolyTime_slpQuery hq₁
    have h2 : ComputableInPolyTime (fun _ : α => [SLPOp.fop (β := β) .sub 0 1]) encA
        (encList (encSLPOp encB)) := ComputableInPolyTime.const _
    have hlist := ComputableInPolyTime.cons' h0 (ComputableInPolyTime.cons' h1 h2)
    exact hlist.prod (ComputableInPolyTime.const 2)
  refine BSSOracleReducible.of_slp [] compile hcomp fun a => ?_
  simp [compile, evalSLP, hsub a]

/-- Compile a list of constant-register indices `idxs` into sequential multiplications starting from
register `1` (storing `1 : K`), with base register offset `base` (`consts` starts with `[0, 1]`). -/
@[expose] def constProdProg {β : Type} (base : ℕ) (idxs : List ℕ) : List (SLPOp β) × ℕ :=
  let ops := idxs.zipIdx.map fun (idx, step) =>
    SLPOp.fop .mul (if step = 0 then 1 else base + step - 1) idx
  (ops, if idxs.length = 0 then 1 else base + idxs.length - 1)

theorem constProdProg_fst {β : Type} (base : ℕ) (idxs : List ℕ) :
    (constProdProg (β := β) base idxs).1 =
      idxs.zipIdx.map fun (idx, step) =>
        SLPOp.fop .mul (if step = 0 then 1 else base + step - 1) idx := rfl

theorem constProdProg_snd {β : Type} (base : ℕ) (idxs : List ℕ) :
    (constProdProg (β := β) base idxs).2 =
      if idxs.length = 0 then 1 else base + idxs.length - 1 := rfl

/-- Clean induction helper for `constProdProg` with exact length invariant
`regs'.length = base + k`. -/
private theorem evalSLPRegs_constProd_aux {K : Type*} [Field K] {β : Type}
    (O : β → K) (base : ℕ) (consts : List K) (hge2 : 2 ≤ base) :
    ∀ (k : ℕ) (regs : List K) (l : List ℕ),
      regs.length = base + k →
      (∀ idx ∈ l, idx < base) →
      (∀ r < base, regs.getD r 0 = consts.getD r 0) →
      let accReg := if k = 0 then 1 else base + k - 1
      let ops := (l.zipIdx k).map fun (idx, step) =>
        SLPOp.fop (β := β) .mul (if step = 0 then 1 else base + step - 1) idx
      (evalSLPRegs O regs ops).getD
        (if l.length = 0 then accReg else base + (k + l.length) - 1) 0 =
      l.foldl (fun acc idx => acc * consts.getD idx 0) (regs.getD accReg 0) := by
  intro k regs l
  induction l generalizing k regs with
  | nil =>
      intro _ _ _; simp
  | cons idx rest ih =>
      intro hlen hl hpres
      have hidx_lt : idx < base := hl idx List.mem_cons_self
      let accReg := if k = 0 then 1 else base + k - 1
      let v := regs.getD accReg 0 * regs.getD idx 0
      have hv_eq : v = regs.getD accReg 0 * consts.getD idx 0 := by
        simp only [v, hpres idx hidx_lt]
      have hlen' : (regs ++ [v]).length = base + (k + 1) := by simp [hlen]; omega
      have hpres' : ∀ r < base, (regs ++ [v]).getD r 0 = consts.getD r 0 := by
        intro r hr
        rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_left (by omega),
          ← List.getD_eq_getElem _ _ (by omega)]
        exact hpres r hr
      have hnew_val : (regs ++ [v]).getD (base + (k + 1) - 1) 0 = v := by
        have heq : base + (k + 1) - 1 = regs.length := by omega
        rw [heq, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
        simp
      have hih := ih (k + 1) (regs ++ [v]) hlen'
        (fun x hx => hl x (List.mem_cons_of_mem idx hx)) hpres'
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hnew_val] at hih
      simp only [List.zipIdx_cons, List.map_cons, evalSLPRegs_cons_fop, FieldOp.eval_mul,
        List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.foldl_cons]
      have hidx_eq : base + (k + (rest.length + 1)) - 1 =
          if rest.length = 0 then base + (k + 1) - 1 else base + (k + 1 + rest.length) - 1 := by
        split_ifs <;> omega
      rw [hidx_eq]
      simpa only [hv_eq, accReg, v] using hih

/-- Any guarded product of fixed constants indexed by a polytime `idxList : α → List ℕ`
(with `consts = 0 :: 1 :: cs`) is in `BSSPolyTime`. -/
theorem BSSPolyTime.of_polyTime_const_prod {K : Type*} [Field K] {α : Type}
    {encA : α ↪ List Bool} (cs : List K)
    (cond : α → Bool) (idxList : α → List ℕ)
    (hcond : ComputableInPolyTime cond encA encBool)
    (hidx : ComputableInPolyTime idxList encA (encList encNat))
    (hbound : ∀ a, cond a = true → ∀ idx ∈ idxList a, idx < cs.length) :
    BSSPolyTime K encA fun a =>
      if cond a then (idxList a).foldl (fun acc i => acc * cs.getD i 0) 1 else 0 := by
  let consts : List K := 0 :: 1 :: cs
  let base : ℕ := consts.length
  let shifted (a : α) : List ℕ :=
    if cond a then (idxList a).map (· + 2) else [0]
  let compile : α → List (SLPOp Empty) × ℕ := fun a => constProdProg base (shifted a)
  have hsh : ComputableInPolyTime shifted encA (encList encNat) := by
    have hmap : ComputableInPolyTime (fun a => (idxList a).map (· + 2)) encA (encList encNat) :=
      ComputableInPolyTime.mapWithInput hidx
        (ComputableInPolyTime.binary_add.comp
          ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const 2)))
    exact ComputableInPolyTime.ite' hcond hmap (ComputableInPolyTime.const [0])
  have hcomp : ComputableInPolyTime compile encA
      (encPair (encList (encSLPOp encEmpty)) encNat) := by
    have hzip : ComputableInPolyTime (fun a => (shifted a).zipIdx) encA
        (encList (encPair encNat encUnary)) :=
      (ComputableInPolyTime.zipIdx encNat).comp hsh
    have hops : ComputableInPolyTime (fun a => (compile a).1) encA
        (encList (encSLPOp encEmpty)) := by
      refine ComputableInPolyTime.mapWithInput hzip ?_
      have hreg : ComputableInPolyTime
          (fun p : α × (ℕ × ℕ) => if p.2.2 = 0 then 1 else base + p.2.2 - 1)
          (encPair encA (encPair encNat encUnary)) encNat := by
        have hstepU : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => p.2.2)
            (encPair encA (encPair encNat encUnary)) encUnary := by fun_prop
        have hstep := ComputableInPolyTime.unary_to_binary.comp hstepU
        have hz := ComputableInPolyTime.decide_eq' hstep (ComputableInPolyTime.const 0)
        have h1 : ComputableInPolyTime (fun _ : α × (ℕ × ℕ) => (1 : ℕ))
            (encPair encA (encPair encNat encUnary)) encNat :=
          ComputableInPolyTime.const 1
        have h2 := ComputableInPolyTime.binary_sub.comp
          ((ComputableInPolyTime.binary_add.comp
            ((ComputableInPolyTime.const base).prod hstep)).prod (ComputableInPolyTime.const 1))
        convert ComputableInPolyTime.ite' hz h1 h2 using 1
        funext p; by_cases h : p.2.2 = 0 <;> simp [h]
      have hidx' : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => p.2.1)
          (encPair encA (encPair encNat encUnary)) encNat := by fun_prop
      exact computableInPolyTime_slpFop (ComputableInPolyTime.const FieldOp.mul) hreg hidx'
    have hout : ComputableInPolyTime (fun a => (compile a).2) encA encNat := by
      have hlenS := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length encNat).comp hsh)
      have hz := ComputableInPolyTime.decide_eq' hlenS (ComputableInPolyTime.const 0)
      have h1 := ComputableInPolyTime.const (encIn := encA) (encOut := encNat) (1 : ℕ)
      have h2 := ComputableInPolyTime.binary_sub.comp
        ((ComputableInPolyTime.binary_add.comp
          ((ComputableInPolyTime.const base).prod hlenS)).prod (ComputableInPolyTime.const 1))
      convert ComputableInPolyTime.ite' hz h1 h2 using 1
      funext a; cases shifted a <;> simp [compile, constProdProg]
    exact hops.prod hout
  refine BSSPolyTime.of_slp consts compile hcomp fun a => ?_
  have hsh_lt : ∀ idx ∈ shifted a, idx < base := by
    intro idx hidx'
    by_cases hc : cond a = true
    · simp only [shifted, hc, ↓reduceIte, List.mem_map] at hidx'
      obtain ⟨j, hj, rfl⟩ := hidx'
      have := hbound a hc j hj
      simp only [base, consts, List.length_cons]
      omega
    · simp only [shifted, Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte,
        List.mem_singleton] at hidx'
      subst hidx'; simp [base, consts]
  have hev := evalSLPRegs_constProd_aux (K := K) (β := Empty) Empty.elim base consts
    (by simp [base, consts]) 0 consts (shifted a) (by simp [base]) hsh_lt (fun _ _ => rfl)
  simp only [↓reduceIte, zero_add] at hev
  have h1c : consts.getD 1 0 = 1 := rfl
  rw [h1c] at hev
  have heq : evalSLP consts Empty.elim (compile a).1 (compile a).2 =
      (shifted a).foldl (fun acc idx => acc * consts.getD idx 0) 1 := by
    simpa [evalSLP, compile, constProdProg] using hev
  rw [heq]
  by_cases hc : cond a = true
  · simp only [hc, ↓reduceIte, shifted]
    have hfold : ∀ (l : List ℕ) (init : K),
        (l.map (· + 2)).foldl (fun acc idx => acc * consts.getD idx 0) init =
          l.foldl (fun acc i => acc * cs.getD i 0) init := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
          intro init
          simp only [List.map_cons, List.foldl_cons]
          have hget : consts.getD (x + 2) 0 = cs.getD x 0 := rfl
          rw [hget, ih]
    exact (hfold (idxList a) 1).symm
  · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, shifted,
      List.foldl_cons, List.foldl_nil]
    simp [consts]

/-- Single-query reduction scaled by a guarded product of fixed constants. -/
theorem BSSOracleReducible.of_scaled_const_prod_query {K : Type*} [Field K] {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → K} {g : β → K} (cs : List K)
    (cond : α → Bool) (idxList : α → List ℕ) (q : α → β)
    (hcond : ComputableInPolyTime cond encA encBool)
    (hidx : ComputableInPolyTime idxList encA (encList encNat))
    (hq : ComputableInPolyTime q encA encB)
    (hbound : ∀ a, cond a = true → ∀ idx ∈ idxList a, idx < cs.length)
    (heq : ∀ a, f a =
      if cond a then (idxList a).foldl (fun acc i => acc * cs.getD i 0) 1 * g (q a) else 0) :
    BSSOracleReducible K encA encB f g := by
  let consts : List K := 0 :: 1 :: cs
  let base : ℕ := consts.length
  let shifted (a : α) : List ℕ :=
    if cond a then (idxList a).map (· + 2) else [0]
  let compile : α → List (SLPOp β) × ℕ := fun a =>
    let p := constProdProg (β := β) base (shifted a)
    let qReg := base + p.1.length
    (p.1 ++ [.query (q a), .fop .mul p.2 qReg], qReg + 1)
  have hsh : ComputableInPolyTime shifted encA (encList encNat) := by
    have hmap : ComputableInPolyTime (fun a => (idxList a).map (· + 2)) encA (encList encNat) :=
      ComputableInPolyTime.mapWithInput hidx
        (ComputableInPolyTime.binary_add.comp
          ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const 2)))
    exact ComputableInPolyTime.ite' hcond hmap (ComputableInPolyTime.const [0])
  have hcomp : ComputableInPolyTime compile encA (encPair (encList (encSLPOp encB)) encNat) := by
    have hzip : ComputableInPolyTime (fun a => (shifted a).zipIdx) encA
        (encList (encPair encNat encUnary)) :=
      (ComputableInPolyTime.zipIdx encNat).comp hsh
    have hp1 : ComputableInPolyTime (fun a => (constProdProg (β := β) base (shifted a)).1) encA
        (encList (encSLPOp encB)) := by
      refine ComputableInPolyTime.mapWithInput hzip ?_
      have hreg : ComputableInPolyTime
          (fun p : α × (ℕ × ℕ) => if p.2.2 = 0 then 1 else base + p.2.2 - 1)
          (encPair encA (encPair encNat encUnary)) encNat := by
        have hstepU : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => p.2.2)
            (encPair encA (encPair encNat encUnary)) encUnary := by fun_prop
        have hstep := ComputableInPolyTime.unary_to_binary.comp hstepU
        have hz := ComputableInPolyTime.decide_eq' hstep (ComputableInPolyTime.const 0)
        have h1 : ComputableInPolyTime (fun _ : α × (ℕ × ℕ) => (1 : ℕ))
            (encPair encA (encPair encNat encUnary)) encNat :=
          ComputableInPolyTime.const 1
        have h2 := ComputableInPolyTime.binary_sub.comp
          ((ComputableInPolyTime.binary_add.comp
            ((ComputableInPolyTime.const base).prod hstep)).prod (ComputableInPolyTime.const 1))
        convert ComputableInPolyTime.ite' hz h1 h2 using 1
        funext p; by_cases h : p.2.2 = 0 <;> simp [h]
      have hidx' : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => p.2.1)
          (encPair encA (encPair encNat encUnary)) encNat := by fun_prop
      exact computableInPolyTime_slpFop (ComputableInPolyTime.const FieldOp.mul) hreg hidx'
    have hlenS := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length encNat).comp hsh)
    have hp2 : ComputableInPolyTime (fun a => (constProdProg (β := β) base (shifted a)).2) encA
        encNat := by
      have hz := ComputableInPolyTime.decide_eq' hlenS (ComputableInPolyTime.const 0)
      have h1 := ComputableInPolyTime.const (encIn := encA) (encOut := encNat) (1 : ℕ)
      have h2 := ComputableInPolyTime.binary_sub.comp
        ((ComputableInPolyTime.binary_add.comp
          ((ComputableInPolyTime.const base).prod hlenS)).prod (ComputableInPolyTime.const 1))
      convert ComputableInPolyTime.ite' hz h1 h2 using 1
      funext a; cases h : shifted a <;> simp [constProdProg, h]
    have hqReg : ComputableInPolyTime
        (fun a => base + (constProdProg (β := β) base (shifted a)).1.length) encA encNat := by
      have hlenP := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length (encSLPOp encB)).comp hp1)
      exact ComputableInPolyTime.binary_add.comp ((ComputableInPolyTime.const base).prod hlenP)
    have htail : ComputableInPolyTime
        (fun a => [SLPOp.query (q a),
          SLPOp.fop .mul (constProdProg (β := β) base (shifted a)).2
            (base + (constProdProg (β := β) base (shifted a)).1.length)])
        encA (encList (encSLPOp encB)) :=
      ComputableInPolyTime.cons' (computableInPolyTime_slpQuery hq)
        (ComputableInPolyTime.cons'
          (computableInPolyTime_slpFop (ComputableInPolyTime.const FieldOp.mul) hp2 hqReg)
          (ComputableInPolyTime.const []))
    have hops := ComputableInPolyTime.listAppend' hp1 htail
    have hout := ComputableInPolyTime.binary_add.comp (hqReg.prod (ComputableInPolyTime.const 1))
    exact hops.prod hout
  refine BSSOracleReducible.of_slp consts compile hcomp fun a => ?_
  have hsh_lt : ∀ idx ∈ shifted a, idx < base := by
    intro idx hidx'
    by_cases hc : cond a = true
    · simp only [shifted, hc, ↓reduceIte, List.mem_map] at hidx'
      obtain ⟨j, hj, rfl⟩ := hidx'
      have := hbound a hc j hj
      simp only [base, consts, List.length_cons]; omega
    · simp only [shifted, Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte,
        List.mem_singleton] at hidx'
      subst hidx'; simp [base, consts]
  let p := constProdProg (β := β) base (shifted a)
  let regs₁ := evalSLPRegs g consts p.1
  have hlen₁ : regs₁.length = base + p.1.length := evalSLPRegs_length g consts p.1
  have hp2_lt : p.2 < regs₁.length := by
    rw [hlen₁]; simp only [p, constProdProg, List.length_map, List.length_zipIdx]
    split_ifs <;> simp only [base, consts, List.length_cons] <;> omega
  have hev1 : regs₁.getD p.2 0 = (shifted a).foldl (fun acc idx => acc * consts.getD idx 0) 1 := by
    have h := evalSLPRegs_constProd_aux g base consts (by simp [base, consts]) 0 consts
      (shifted a) (by simp [base]) hsh_lt (fun _ _ => rfl)
    simp only [↓reduceIte, zero_add] at h
    have h1c : consts.getD 1 0 = 1 := rfl
    rw [h1c] at h
    simpa [regs₁, p, constProdProg] using h
  have hstep : evalSLP consts g (compile a).1 (compile a).2 = regs₁.getD p.2 0 * g (q a) := by
    simp only [evalSLP, compile, evalSLPRegs_append, evalSLPRegs_cons_query, evalSLPRegs_cons_fop,
      evalSLPRegs_nil, FieldOp.eval_mul]
    change ((regs₁ ++ [g (q a)]) ++
      [(regs₁ ++ [g (q a)]).getD p.2 0 * (regs₁ ++ [g (q a)]).getD (base + p.1.length) 0]).getD
      (base + p.1.length + 1) 0 = _
    have h1 : (regs₁ ++ [g (q a)]).getD p.2 0 = regs₁.getD p.2 0 := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hp2_lt,
        List.getD_eq_getElem _ _ hp2_lt]
    have h2 : (regs₁ ++ [g (q a)]).getD (base + p.1.length) 0 = g (q a) := by
      rw [← hlen₁, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp
    have h3 : ((regs₁ ++ [g (q a)]) ++ [regs₁.getD p.2 0 * g (q a)]).getD
        (base + p.1.length + 1) 0 = regs₁.getD p.2 0 * g (q a) := by
      have hl : (regs₁ ++ [g (q a)]).length = base + p.1.length + 1 := by simp [hlen₁]
      rw [← hl, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp
    rw [h1, h2, h3]
  rw [hstep, hev1, heq a]
  by_cases hc : cond a = true
  · simp only [hc, ↓reduceIte, shifted]
    have hfold : ∀ (l : List ℕ) (init : K),
        (l.map (· + 2)).foldl (fun acc idx => acc * consts.getD idx 0) init =
          l.foldl (fun acc i => acc * cs.getD i 0) init := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
          intro init; simp only [List.map_cons, List.foldl_cons]
          have hget : consts.getD (x + 2) 0 = cs.getD x 0 := rfl
          rw [hget, ih]
    rw [hfold]
  · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, shifted,
      List.foldl_cons, List.foldl_nil, consts]
    simp

end Papers.arxiv_1001_0464
