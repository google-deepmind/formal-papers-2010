module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gavinsky Alexander A. Sherstov, "A
   Separation of NP and coNP in Multiparty Communication Complexity", toc-v006a010, DOI:
   https://doi.org/10.4086/toc.2010.v006a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.NOF.Discrepancy
public import CslibFrontier.Computability.Communication.NOF.Randomized
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.Or
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Communication Models, and Proposition 2.1

This module establishes the shared definitions and basic properties for the formalization of
Gavinsky and Sherstov, *"A Separation of NP and coNP in Multiparty Communication Complexity"*
(Theory of Computing 6 (2010), 227–245, `doi:10.4086/toc.2010.v006a010`), reusing the
number-on-forehead (NOF) protocol, cylinder-intersection, discrepancy, Boolean Fourier analysis,
and approximate-degree infrastructure from `CslibFrontier`.

Following the paper's sign convention (`Cslib.BitString.signVal`), `true` corresponds to `-1` and
`false` corresponds to `+1`, so Boolean negation `!F x` corresponds to `-F(x)`.

## Main definitions

* `Papers.«toc-v006a010».innerProd`, `Papers.«toc-v006a010».hadamard`: real inner product and
  Hadamard product on finite domains.
* `Papers.«toc-v006a010».SizedSubset`, `Papers.«toc-v006a010».restrictSubset`: `m`-element
  subsets of `Fin N` and ordered coordinate restriction `x|_S`.
* `Papers.«toc-v006a010».approxDegreeSign`: `ε`-approximate degree for real-valued functions on
  `{0, 1}^n`.
* `Papers.«toc-v006a010».NondetProtocol`, `Papers.«toc-v006a010».nondetComplexity`,
  `Papers.«toc-v006a010».coNondetComplexity`: multiparty NOF nondeterministic and
  co-nondeterministic communication complexity (`N(F)` and `N(-F)`).
* `Papers.«toc-v006a010».MAProtocol`, `Papers.«toc-v006a010».maComplexity`,
  `Papers.«toc-v006a010».maComplexityStd`: multiparty NOF Merlin–Arthur communication complexity
  (`MA_ε(F)` and `MA(F) = MA_{1/3}(F)`).
* `Papers.«toc-v006a010».BPPcc`, `Papers.«toc-v006a010».NPcc`,
  `Papers.«toc-v006a010».coNPcc`, `Papers.«toc-v006a010».MAcc`: multiparty communication
  complexity classes.

## Main results

* `Papers.«toc-v006a010».card_bitString`, `Papers.«toc-v006a010».sum_pmf_comp_le_two_pow_sub_card`,
  `Papers.«toc-v006a010».proposition_2_1`: Proposition 2.1 (`paper.md:73-77`).
* `Papers.«toc-v006a010».approxDegreeSign_signVal_eq`,
  `Papers.«toc-v006a010».card_le_six_mul_approxDegreeSign_or_sq`: link between sign-valued
  approximate degree and `Cslib.QueryComplexity.approxDegree`.
* `Papers.«toc-v006a010».maComplexity_le_nondetComplexity`,
  `Papers.«toc-v006a010».maComplexity_le_randomized`: `MA_ε(F) ≤ min(N(F), R_ε(F))`.
* `Papers.«toc-v006a010».NPcc_subset_MAcc`, `Papers.«toc-v006a010».BPPcc_subset_MAcc`:
  standard class inclusions.
-/

public section

namespace Papers.toc_v006a010

open Finset Cslib Cslib.BitString Cslib.Communication Cslib.Probability
open scoped BigOperators NNReal

/-! ### Inner product, Hadamard product, and subset restriction -/

/-- The standard real inner product `⟨f, g⟩ = ∑ x, f x * g x` on a finite domain `α`. -/
@[expose] def innerProd {α : Type*} [Fintype α] (f g : α → ℝ) : ℝ :=
  ∑ x, f x * g x

theorem innerProd_eq_sum {α : Type*} [Fintype α] (f g : α → ℝ) :
    innerProd f g = ∑ x, f x * g x := rfl

/-- The pointwise (Hadamard) product `(f ∘ g)(x) = f(x) g(x)`. -/
@[expose] def hadamard {α : Type*} (f g : α → ℝ) : α → ℝ :=
  fun x => f x * g x

theorem hadamard_apply {α : Type*} (f g : α → ℝ) (x : α) :
    hadamard f g x = f x * g x := by
  rfl

theorem innerProd_comm {α : Type*} [Fintype α] (f g : α → ℝ) :
    innerProd f g = innerProd g f :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem innerProd_sub_left {α : Type*} [Fintype α] (f₁ f₂ g : α → ℝ) :
    innerProd (fun x => f₁ x - f₂ x) g = innerProd f₁ g - innerProd f₂ g := by
  simp only [innerProd, sub_mul, sum_sub_distrib]

theorem innerProd_add_left {α : Type*} [Fintype α] (f₁ f₂ g : α → ℝ) :
    innerProd (fun x => f₁ x + f₂ x) g = innerProd f₁ g + innerProd f₂ g := by
  simp only [innerProd, add_mul, sum_add_distrib]

/-- The real-valued mass function of a discrete probability distribution `P`. -/
@[expose] noncomputable def pmfReal {α : Type*} (P : PMF α) : α → ℝ :=
  fun x => (P x).toReal

theorem pmfReal_apply {α : Type*} (P : PMF α) (x : α) :
    pmfReal P x = (P x).toReal := by
  rfl

/-- Cardinality of `BitString n` is `2 ^ n`. -/
theorem card_bitString (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by
  simp [BitString]

/-- The family of `m`-element subsets of `Fin N`, written `binom([N], m)` in Section 2. -/
abbrev SizedSubset (N m : ℕ) : Type :=
  {S : Finset (Fin N) // S.card = m}

/-- The ordered restriction `x|_S ∈ {0, 1}^m` of `x ∈ {0, 1}^N` to a size-`m` subset `S`,
listing coordinates in increasing order. -/
@[expose] def restrictSubset {N m : ℕ} (x : BitString N) (S : SizedSubset N m) : BitString m :=
  fun i => x (S.1.orderEmbOfFin S.2 i)

theorem restrictSubset_apply {N m : ℕ} (x : BitString N) (S : SizedSubset N m) (i : Fin m) :
    restrictSubset x S i = x (S.1.orderEmbOfFin S.2 i) := rfl

/-- The number of `m`-element subsets of `Fin N` is `N.choose m`. -/
theorem card_sizedSubset (N m : ℕ) :
    Fintype.card (SizedSubset N m) = N.choose m := by
  classical
  have h1 : Fintype.card (SizedSubset N m) =
      #(Finset.powersetCard m (Finset.univ : Finset (Fin N))) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun S => ⟨S.1, mem_powersetCard.mpr ⟨subset_univ _, S.2⟩⟩
        invFun := fun S => ⟨S.1, (mem_powersetCard.mp S.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For an injective coordinate map `e : β ↪ α`, the fiber `{x : α → Bool | x ∘ e = z}` has
cardinality `2 ^ (|α| - |β|)`. -/
theorem card_filter_comp_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (e : β ↪ α) (z : β → Bool) :
    #{x : α → Bool | (fun j => x (e j)) = z} = 2 ^ (Fintype.card α - Fintype.card β) := by
  classical
  set R : Finset α := univ.map e
  have hRcard : #R = Fintype.card β := by simp [R]
  have hcompl : #{a : α | a ∉ R} = Fintype.card α - Fintype.card β := by
    have hadd := card_filter_add_card_filter_not (s := (univ : Finset α)) (fun a => a ∈ R)
    rw [filter_mem_eq_inter, univ_inter, hRcard, card_univ] at hadd
    omega
  let eqv := Equiv.piEquivPiSubtypeProd (fun a : α => a ∈ R) (fun _ => Bool)
  let zR : {a : α // a ∈ R} → Bool := fun a => z (mem_map.mp a.2).choose
  have hzR_apply (j : β) : zR ⟨e j, mem_map_of_mem e (mem_univ j)⟩ = z j := by
    have hspec := (mem_map.mp (mem_map_of_mem e (mem_univ j))).choose_spec.2
    exact congrArg z (e.injective hspec)
  have hbij : #{x : α → Bool | (fun j => x (e j)) = z} =
      Fintype.card ({a : α // a ∉ R} → Bool) := by
    rw [← Finset.card_univ]
    refine Finset.card_nbij' (fun x => (eqv x).2) (fun g => eqv.symm (zR, g)) ?_ ?_ ?_ ?_
    · exact fun _ _ => mem_univ _
    · intro g _
      simp only [mem_coe, mem_filter, mem_univ, true_and]
      funext j
      have hmem : e j ∈ R := mem_map_of_mem e (mem_univ j)
      have h1 : eqv.symm (zR, g) (e j) = zR ⟨e j, hmem⟩ := by
        simp [eqv, hmem]
      rw [h1, hzR_apply]
    · intro x hx
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hx
      have hfst : (eqv x).1 = zR := by
        funext ⟨a, ha⟩
        obtain ⟨j, -, rfl⟩ := mem_map.mp ha
        have hxj : x (e j) = z j := congrFun hx j
        rw [hzR_apply]
        exact hxj
      rw [← hfst]
      exact eqv.symm_apply_apply x
    · intro g _
      exact congrArg Prod.snd (eqv.apply_symm_apply (zR, g))
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype, hcompl]

/-- Averaging `g (x ∘ e)` over uniform `x : α → Bool` equals averaging `g z` over uniform
`z : β → Bool` whenever `e : β ↪ α` is injective. -/
theorem sum_comp_emb {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : β ↪ α) (g : (β → Bool) → ℝ) :
    ∑ x : α → Bool, g (fun j => x (e j)) =
      2 ^ (Fintype.card α - Fintype.card β) * ∑ z : β → Bool, g z := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : α → Bool => fun j => x (e j))
    (t := (univ : Finset (β → Bool))) (fun _ _ => mem_univ _)]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  calc ∑ x ∈ univ.filter (fun x : α → Bool => (fun j => x (e j)) = z), g (fun j => x (e j))
      = ∑ _x ∈ univ.filter (fun x : α → Bool => (fun j => x (e j)) = z), g z :=
        sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ = (#(univ.filter (fun x : α → Bool => (fun j => x (e j)) = z)) : ℝ) * g z := by
        rw [sum_const, nsmul_eq_mul]
    _ = 2 ^ (Fintype.card α - Fintype.card β) * g z := by
        rw [card_filter_comp_eq e z]
        push_cast
        rfl

/-- Fiber cardinality of `restrictSubset`:
`|{x : BitString N | restrictSubset x S = z}| = 2 ^ (N - m)`. -/
theorem card_filter_restrictSubset_eq {N m : ℕ} (S : SizedSubset N m) (z : BitString m) :
    #{x : BitString N | restrictSubset x S = z} = 2 ^ (N - m) := by
  unfold restrictSubset
  simpa [Fintype.card_fin] using
    card_filter_comp_eq (S.1.orderEmbOfFin S.2).toEmbedding z

/-- Specialization of `sum_comp_emb` to `restrictSubset`. -/
theorem sum_restrictSubset {N m : ℕ} (S : SizedSubset N m) (g : BitString m → ℝ) :
    ∑ x : BitString N, g (restrictSubset x S) =
      2 ^ (N - m) * ∑ z : BitString m, g z := by
  have h := sum_comp_emb (S.1.orderEmbOfFin S.2).toEmbedding g
  simp only [Fintype.card_fin] at h
  exact h

/-! ### Proposition 2.1 -/

/-- General form of Proposition 2.1: for any probability distribution `μ` on `β → Bool` and any
coordinate map `idx : β → α`,
`∑_{x : α → Bool} μ(x ∘ idx) ≤ 2 ^ (|α| - |range(idx)|)`. -/
theorem sum_pmf_comp_le_two_pow_sub_card {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (μ : PMF (β → Bool)) (idx : β → α) :
    ∑ x : α → Bool, (μ (fun j => x (idx j))).toReal ≤
      (2 : ℝ) ^ (Fintype.card α - #(univ.image idx)) := by
  classical
  set S : Finset α := univ.image idx
  let eqv := Equiv.piEquivPiSubtypeProd (fun a : α => a ∈ S) (fun _ => Bool)
  let phi : ({a : α // a ∈ S} → Bool) → (β → Bool) :=
    fun y j => y ⟨idx j, mem_image_of_mem idx (mem_univ j)⟩
  have hphi_inj : Function.Injective phi := by
    intro y₁ y₂ h
    funext ⟨a, ha⟩
    obtain ⟨j, -, rfl⟩ := mem_image.mp ha
    exact congrFun h j
  have hcompl : #{a : α | a ∉ S} = Fintype.card α - #S := by
    have hadd := card_filter_add_card_filter_not (s := (univ : Finset α)) (fun a => a ∈ S)
    rw [filter_mem_eq_inter, univ_inter, card_univ] at hadd
    omega
  have hsum_eq : ∑ x : α → Bool, (μ (fun j => x (idx j))).toReal =
      (2 : ℝ) ^ (Fintype.card α - #S) * ∑ y : {a : α // a ∈ S} → Bool, (μ (phi y)).toReal := by
    rw [Fintype.sum_equiv eqv _ (fun p : ({a : α // a ∈ S} → Bool) × ({a : α // a ∉ S} → Bool) =>
        (μ (phi p.1)).toReal) (fun x => by congr 2)]
    rw [Fintype.sum_prod_type]
    simp_rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_subtype, hcompl, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    push_cast
    rfl
  have hsub_le_one : ∑ y : {a : α // a ∈ S} → Bool, (μ (phi y)).toReal ≤ 1 := by
    calc ∑ y : {a : α // a ∈ S} → Bool, (μ (phi y)).toReal
        = ∑ z ∈ univ.image phi, (μ z).toReal :=
          (Finset.sum_image (f := fun z => (μ z).toReal)
            fun _ _ _ _ h => hphi_inj h).symm
      _ ≤ ∑ z : β → Bool, (μ z).toReal :=
          sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
      _ = 1 := Cslib.Probability.PMF.sum_toReal μ
  rw [hsum_eq]
  exact mul_le_of_le_one_right (by positivity) hsub_le_one

/-- **Proposition 2.1** (`paper.md:73-77`): for a probability distribution `μ` on `{0, 1}^n` and
coordinates `idx : Fin n → Fin n`, `∑ x, μ(x ∘ idx) ≤ 2 ^ (n - |range(idx)|)`. -/
theorem proposition_2_1 {n : ℕ} (μ : PMF (BitString n)) (idx : Fin n → Fin n) :
    ∑ x : BitString n, (μ (fun j => x (idx j))).toReal ≤
      (2 : ℝ) ^ (n - #(univ.image idx)) := by
  simpa [Fintype.card_fin] using sum_pmf_comp_le_two_pow_sub_card μ idx

/-! ### Approximate degree in the `±1` convention -/

/-- The `ε`-approximate degree of a real-valued function `f : {0, 1}^n → ℝ`: the least degree `D`
of a multilinear polynomial `p ∈ lowDegree ℝ (Fin n) D` with `‖f - p‖_∞ ≤ ε`. -/
noncomputable def approxDegreeSign {n : ℕ} (ε : ℝ) (f : BitString n → ℝ) : ℕ :=
  sInf {D | ∃ p ∈ lowDegree ℝ (Fin n) D, ∀ x, |f x - p x| ≤ ε}

theorem approxDegreeSign_le_of_mem_lowDegree {n D : ℕ} {ε : ℝ} {f p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) D) (h : ∀ x, |f x - p x| ≤ ε) :
    approxDegreeSign ε f ≤ D :=
  Nat.sInf_le ⟨p, hp, h⟩

theorem exists_mem_lowDegree_approxDegreeSign {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (f : BitString n → ℝ) :
    ∃ p ∈ lowDegree ℝ (Fin n) (approxDegreeSign ε f), ∀ x, |f x - p x| ≤ ε :=
  Nat.sInf_mem (s := {D | ∃ p ∈ lowDegree ℝ (Fin n) D, ∀ x, |f x - p x| ≤ ε})
    ⟨n, f, by simpa [Fintype.card_fin] using mem_lowDegree_self f, fun x => by simpa using hε⟩

/-- If `D < approxDegreeSign ε f`, no polynomial of degree at most `D` approximates `f` within
`ε`. -/
theorem not_exists_mem_lowDegree_of_lt_approxDegreeSign {n D : ℕ} {ε : ℝ}
    {f : BitString n → ℝ} (hD : D < approxDegreeSign ε f) :
    ¬∃ p ∈ lowDegree ℝ (Fin n) D, ∀ x, |f x - p x| ≤ ε := by
  rintro ⟨p, hp, hfp⟩
  exact absurd (approxDegreeSign_le_of_mem_lowDegree hp hfp) (not_le.mpr hD)

/-- Sign-valued approximate degree at error `2 * ε` coincides with `0/1`-valued
`QueryComplexity.approxDegree ε`. -/
theorem approxDegreeSign_signVal_eq {n : ℕ} (ε : ℝ≥0) (f : BooleanFunction n) :
    approxDegreeSign (2 * (ε : ℝ)) (fun x => signVal (f x)) =
      QueryComplexity.approxDegree ε f := by
  unfold approxDegreeSign QueryComplexity.approxDegree
  congr 1
  ext D
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, hfp⟩
    refine ⟨(2⁻¹ : ℝ) • (1 - p),
      Submodule.smul_mem _ _ (one_sub_mem_lowDegree hp), fun x => ?_⟩
    have hx := hfp x
    rw [signVal_eq_one_sub_two_mul_bitVal] at hx
    have hdiff : ((2⁻¹ : ℝ) • (1 - p)) x - bitVal ℝ (f x) =
        (1 - 2 * bitVal ℝ (f x) - p x) / 2 := by
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
      ring
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · rintro ⟨q, hq, hfq⟩
    refine ⟨1 - (2 : ℝ) • q, one_sub_mem_lowDegree (Submodule.smul_mem _ _ hq), fun x => ?_⟩
    have hx := hfq x
    rw [signVal_eq_one_sub_two_mul_bitVal]
    have hdiff : 1 - 2 * bitVal ℝ (f x) - (1 - (2 : ℝ) • q) x =
        2 * (q x - bitVal ℝ (f x)) := by
      simp only [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

/-- The `m`-variable disjunction `OR_m(z)`: `false` (`+1`) iff `z = 0^m`, and `true` (`-1`)
otherwise. -/
abbrev orFun (m : ℕ) : BooleanFunction m :=
  threshold m 1

theorem orFun_eq_true_iff {m : ℕ} {z : BitString m} :
    orFun m z = true ↔ ∃ i : Fin m, z i = true := by
  simp [orFun, threshold_one_right]

theorem orFun_eq_false_iff {m : ℕ} {z : BitString m} :
    orFun m z = false ↔ z = 0 := by
  rw [orFun, threshold_one_right, decide_eq_false_iff_not, not_exists]
  constructor
  · intro h
    funext i
    exact Bool.eq_false_iff.mpr (h i)
  · intro h i
    simp [h, Bool.zero_eq_false]

theorem signVal_orFun_add_one {m : ℕ} (z : BitString m) :
    signVal (orFun m z) + 1 = if z = 0 then 2 else 0 := by
  by_cases hz : z = 0
  · rw [orFun_eq_false_iff.mpr hz, signVal_false]
    simp only [hz, ↓reduceIte]
    norm_num
  · have htrue : orFun m z = true :=
      Bool.eq_true_of_not_eq_false (mt orFun_eq_false_iff.mp hz)
    simp [hz, htrue, signVal_true]

/-- Nisan–Szegedy lower bound for `OR_m` in the `±1` convention: `m ≤ 6 * deg_{1/3}(OR_m)^2`. -/
theorem card_le_six_mul_approxDegreeSign_or_sq (m : ℕ) :
    m ≤ 6 * approxDegreeSign (1 / 3) (fun z => signVal (orFun m z)) ^ 2 := by
  have h16 : (1 / 3 : ℝ) = 2 * ((1 / 6 : ℝ≥0) : ℝ) := by norm_num
  rw [h16, approxDegreeSign_signVal_eq]
  have hmono : QueryComplexity.approxDegree (1 / 3) (orFun m) ≤
      QueryComplexity.approxDegree (1 / 6) (orFun m) :=
    QueryComplexity.approxDegree_antitone (NNReal.coe_le_coe.mp (by norm_num))
  exact (QueryComplexity.card_le_six_mul_approxDegree_threshold_one_right_sq (n := m)).trans
    (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hmono 2))

/-! ### Multiparty NOF nondeterministic protocols -/

section Protocols

universe u v

variable {ι : Type u} {X : ι → Type v}

/-- A multiparty NOF nondeterministic protocol: `guessBits` nondeterministic bits are written
on the shared blackboard, after which the players execute a deterministic NOF protocol of depth
at most `commBits`. -/
structure NondetProtocol (X : ι → Type v) : Type (max u v) where
  /-- Number of nondeterministic bits guessed at the start. -/
  guessBits : ℕ
  /-- Upper bound on deterministic communication bits after the guess. -/
  commBits : ℕ
  /-- Deterministic NOF protocol executed for each nondeterministic guess. -/
  proto : BitString guessBits → NOF.Protocol X Bool
  /-- Depth bound on every branch protocol. -/
  depth_le : ∀ w, (proto w).depth ≤ commBits

namespace NondetProtocol

/-- Total cost `c₁ + c₂` of a nondeterministic NOF protocol. -/
@[expose] def cost (P : NondetProtocol X) : ℕ :=
  P.guessBits + P.commBits

theorem cost_eq_add (P : NondetProtocol X) :
    P.cost = P.guessBits + P.commBits := rfl

/-- A nondeterministic NOF protocol solves `f` if on every `true` (`-1`) input at least one guess
causes the players to output `true`, and on every `false` (`+1`) input every guess causes them to
output `false`. -/
@[expose] def Solves (P : NondetProtocol X) (f : (∀ i, X i) → Bool) : Prop :=
  (∀ x, f x = true → ∃ w, (P.proto w).run x = true) ∧
    (∀ x, f x = false → ∀ w, (P.proto w).run x = false)

end NondetProtocol

/-- The nondeterministic NOF communication complexity `N(f)` of a Boolean function `f`. -/
noncomputable def nondetComplexity (f : (∀ i, X i) → Bool) : ℕ∞ :=
  ⨅ P : {P : NondetProtocol X // P.Solves f}, (P.1.cost : ℕ∞)

/-- The co-nondeterministic NOF communication complexity `N(-f)` of a Boolean function `f`. -/
@[expose] noncomputable def coNondetComplexity (f : (∀ i, X i) → Bool) : ℕ∞ :=
  nondetComplexity (fun x => !f x)

theorem coNondetComplexity_eq (f : (∀ i, X i) → Bool) :
    coNondetComplexity f = nondetComplexity (fun x => !f x) := rfl

theorem nondetComplexity_le_cost {f : (∀ i, X i) → Bool} {P : NondetProtocol X}
    (hP : P.Solves f) : nondetComplexity f ≤ P.cost :=
  ENat.iInf_subtype_natCast_le hP

theorem nondetComplexity_le_iff {f : (∀ i, X i) → Bool} {c : ℕ} :
    nondetComplexity f ≤ c ↔ ∃ P : NondetProtocol X, P.Solves f ∧ P.cost ≤ c :=
  ENat.iInf_subtype_natCast_le_natCast_iff

theorem le_nondetComplexity_iff {f : (∀ i, X i) → Bool} {c : ℕ∞} :
    c ≤ nondetComplexity f ↔ ∀ P : NondetProtocol X, P.Solves f → c ≤ P.cost :=
  ENat.le_iInf_subtype_natCast_iff

theorem coNondetComplexity_not (f : (∀ i, X i) → Bool) :
    coNondetComplexity (fun x => !f x) = nondetComplexity f := by
  simp [coNondetComplexity]

/-! ### Multiparty NOF Merlin–Arthur protocols -/

/-- A multiparty NOF Merlin–Arthur protocol: `guessBits` nondeterministic bits are written on the
shared blackboard, followed by a public-coin randomized NOF protocol of depth at most
`commBits`. -/
structure MAProtocol (X : ι → Type v) : Type (max u v) where
  /-- Number of nondeterministic bits sent by Merlin. -/
  guessBits : ℕ
  /-- Upper bound on randomized communication bits exchanged by the players. -/
  commBits : ℕ
  /-- Public-coin NOF protocol executed for each Merlin message. -/
  proto : BitString guessBits → NOF.PublicCoin X Bool
  /-- Support depth bound on every branch protocol. -/
  depth_le : ∀ w, (proto w).depth ≤ commBits

namespace MAProtocol

/-- Total cost `c₁ + c₂` of a Merlin–Arthur NOF protocol. -/
@[expose] def cost (P : MAProtocol X) : ℕ :=
  P.guessBits + P.commBits

theorem cost_eq_add (P : MAProtocol X) :
    P.cost = P.guessBits + P.commBits := rfl

/-- A Merlin–Arthur NOF protocol solves `f` with error `ε` if on every `true` (`-1`) input some
guess yields error at most `ε`, and on every `false` (`+1`) input every guess yields error at
most `ε`. -/
@[expose] def Solves (P : MAProtocol X) (ε : ℝ) (f : (∀ i, X i) → Bool) : Prop :=
  (∀ x, f x = true → ∃ w, (P.proto w).errorProb (fun _ b => b = true) x ≤ ε) ∧
    (∀ x, f x = false → ∀ w, (P.proto w).errorProb (fun _ b => b = false) x ≤ ε)

end MAProtocol

/-- The `ε`-error Merlin–Arthur NOF communication complexity `MA_ε(f)`. -/
noncomputable def maComplexity (ε : ℝ) (f : (∀ i, X i) → Bool) : ℕ∞ :=
  ⨅ P : {P : MAProtocol X // P.Solves ε f}, (P.1.cost : ℕ∞)

/-- The standard `(1/3)`-error Merlin–Arthur NOF communication complexity `MA(f) = MA_{1/3}(f)`. -/
noncomputable abbrev maComplexityStd (f : (∀ i, X i) → Bool) : ℕ∞ :=
  maComplexity (1 / 3) f

theorem maComplexity_le_cost {ε : ℝ} {f : (∀ i, X i) → Bool} {P : MAProtocol X}
    (hP : P.Solves ε f) : maComplexity ε f ≤ P.cost :=
  ENat.iInf_subtype_natCast_le hP

theorem maComplexity_le_iff {ε : ℝ} {f : (∀ i, X i) → Bool} {c : ℕ} :
    maComplexity ε f ≤ c ↔ ∃ P : MAProtocol X, P.Solves ε f ∧ P.cost ≤ c :=
  ENat.iInf_subtype_natCast_le_natCast_iff

theorem le_maComplexity_iff {ε : ℝ} {f : (∀ i, X i) → Bool} {c : ℕ∞} :
    c ≤ maComplexity ε f ↔ ∀ P : MAProtocol X, P.Solves ε f → c ≤ P.cost :=
  ENat.le_iInf_subtype_natCast_iff

/-- Every nondeterministic NOF protocol is a Merlin–Arthur protocol with any nonnegative error, so
`MA_ε(f) ≤ N(f)`. -/
theorem maComplexity_le_nondetComplexity {ε : ℝ} (hε : 0 ≤ ε) (f : (∀ i, X i) → Bool) :
    maComplexity ε f ≤ nondetComplexity f := by
  refine le_nondetComplexity_iff.mpr fun P hP => ?_
  let M : MAProtocol X :=
    { guessBits := P.guessBits
      commBits := P.commBits
      proto := fun w => PMF.pure (P.proto w)
      depth_le := fun w => by
        rw [NOF.PublicCoin.depth_pure]
        exact_mod_cast P.depth_le w }
  refine (maComplexity_le_cost (P := M) ⟨?_, ?_⟩).trans_eq rfl
  · intro x hx
    obtain ⟨w, hw⟩ := hP.1 x hx
    refine ⟨w, ?_⟩
    rw [show M.proto w = PMF.pure (P.proto w) from rfl, NOF.PublicCoin.errorProb_pure]
    simp [hw, hε]
  · intro x hx w
    have hw := hP.2 x hx w
    rw [show M.proto w = PMF.pure (P.proto w) from rfl, NOF.PublicCoin.errorProb_pure]
    simp [hw, hε]

/-- Every public-coin randomized NOF protocol is a Merlin–Arthur protocol with zero guess bits, so
`MA_ε(f) ≤ R_ε(f)`. -/
theorem maComplexity_le_randomized {ε : ℝ} (f : (∀ i, X i) → Bool) :
    maComplexity ε f ≤ NOF.PublicCoin.ecomplexityFun ε f := by
  refine NOF.PublicCoin.le_ecomplexity_iff.mpr fun μ hμ => ?_
  cases hdepth : μ.depth using ENat.recTopCoe with
  | top => exact le_top
  | coe c =>
    let M : MAProtocol X :=
      { guessBits := 0
        commBits := c
        proto := fun _ => μ
        depth_le := fun _ => hdepth.le }
    have hM : M.Solves ε f := by
      refine ⟨fun x hx => ⟨Fin.elim0, ?_⟩, fun x hx _ => ?_⟩
      · have h := hμ x trivial
        dsimp only [M, NOF.PublicCoin.errorProb, Cslib.Probability.PMF.errorProb] at h ⊢
        have hEq : {a : NOF.Protocol X Bool | ¬a.run x = true} =
            {a : NOF.Protocol X Bool | ¬f x = a.run x} := by
          ext a
          cases hrun : a.run x <;> simp [hx]
        rwa [hEq]
      · have h := hμ x trivial
        dsimp only [M, NOF.PublicCoin.errorProb, Cslib.Probability.PMF.errorProb] at h ⊢
        have hEq : {a : NOF.Protocol X Bool | ¬a.run x = false} =
            {a : NOF.Protocol X Bool | ¬f x = a.run x} := by
          ext a
          cases hrun : a.run x <;> simp [hx]
        rwa [hEq]
    exact (maComplexity_le_cost hM).trans (by simp [M, MAProtocol.cost])

/-! ### Pullback along product embeddings (subfunctions) -/

/-- Pull back a deterministic NOF protocol along coordinatewise input maps `g i : X i → Y i`. -/
def comapProtocol {Y : ι → Type*} (g : ∀ i, X i → Y i) :
    NOF.Protocol Y Bool → NOF.Protocol X Bool
  | .output z => .output z
  | .speak i send p₀ p₁ =>
      .speak i (fun v => send fun j => g j.1 (v j)) (comapProtocol g p₀) (comapProtocol g p₁)

@[simp] theorem run_comapProtocol {Y : ι → Type*} (g : ∀ i, X i → Y i)
    (p : NOF.Protocol Y Bool) (x : ∀ i, X i) :
    (comapProtocol g p).run x = p.run (fun i => g i (x i)) := by
  induction p with
  | output z => rfl
  | speak i send p₀ p₁ ih₀ ih₁ =>
    simp only [comapProtocol, NOF.Protocol.run_speak, ih₀, ih₁]
    rfl

@[simp] theorem depth_comapProtocol {Y : ι → Type*} (g : ∀ i, X i → Y i)
    (p : NOF.Protocol Y Bool) :
    (comapProtocol g p).depth = p.depth := by
  induction p with
  | output z => rfl
  | speak i send p₀ p₁ ih₀ ih₁ =>
    simp only [comapProtocol, NOF.Protocol.depth_speak, ih₀, ih₁]

/-- Subfunction monotonicity for nondeterministic NOF complexity: if `f` reduces to `F` by
coordinatewise local maps `g i`, then `N(f) ≤ N(F)`. -/
theorem nondetComplexity_comp_le {Y : ι → Type*} (g : ∀ i, X i → Y i)
    (F : (∀ i, Y i) → Bool) :
    nondetComplexity (fun x => F (fun i => g i (x i))) ≤ nondetComplexity F := by
  refine le_nondetComplexity_iff.mpr fun P hP => ?_
  let Q : NondetProtocol X :=
    { guessBits := P.guessBits
      commBits := P.commBits
      proto := fun w => comapProtocol g (P.proto w)
      depth_le := fun w => by
        rw [depth_comapProtocol]
        exact P.depth_le w }
  refine (nondetComplexity_le_cost (P := Q) ⟨?_, ?_⟩).trans_eq rfl
  · intro x hx
    obtain ⟨w, hw⟩ := hP.1 (fun i => g i (x i)) hx
    exact ⟨w, by simpa [Q] using hw⟩
  · intro x hx w
    simpa [Q] using hP.2 (fun i => g i (x i)) hx w

/-- Subfunction monotonicity for Merlin–Arthur NOF complexity: if `f` reduces to `F` by
coordinatewise local maps `g i`, then `MA_ε(f) ≤ MA_ε(F)`. -/
theorem maComplexity_comp_le {Y : ι → Type*} (ε : ℝ) (g : ∀ i, X i → Y i)
    (F : (∀ i, Y i) → Bool) :
    maComplexity ε (fun x => F (fun i => g i (x i))) ≤ maComplexity ε F := by
  refine le_maComplexity_iff.mpr fun P hP => ?_
  let Q : MAProtocol X :=
    { guessBits := P.guessBits
      commBits := P.commBits
      proto := fun w => (P.proto w).map (comapProtocol g)
      depth_le := fun w => by
        refine NOF.PublicCoin.depth_le_iff.mpr fun q hq => ?_
        obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
        rw [depth_comapProtocol]
        exact (NOF.PublicCoin.depth_le_depth hp).trans (P.depth_le w) }
  have herr (w : BitString P.guessBits) (b : Bool) (x : ∀ i, X i) :
      (Q.proto w).errorProb (fun _ out => out = b) x =
        (P.proto w).errorProb (fun _ out => out = b) (fun i => g i (x i)) := by
    simp only [Q, NOF.PublicCoin.errorProb, Cslib.Probability.PMF.errorProb,
      PMF.toOuterMeasure_map_apply]
    congr 2
    ext p
    simp [run_comapProtocol]
  refine (maComplexity_le_cost (P := Q) ⟨?_, ?_⟩).trans_eq rfl
  · intro x hx
    obtain ⟨w, hw⟩ := hP.1 (fun i => g i (x i)) hx
    exact ⟨w, by rwa [herr]⟩
  · intro x hx w
    rw [herr]
    exact hP.2 (fun i => g i (x i)) hx w

end Protocols

/-! ### Multiparty communication complexity classes (Babai–Frankl–Simon) -/

/-- A family of `k(n)`-party Boolean communication problems `F_n : ({0, 1}^n)^{k(n)} → Bool`. -/
abbrev CommFamily (k : ℕ → ℕ) : Type :=
  ∀ n : ℕ, (Fin (k n) → BitString n) → Bool

/-- A family `F` has polylogarithmic cost under a complexity measure `C` if there exists `c > 1`
such that `C(F_n) ≤ (log₂ n)^c` for all `n > c` (Section 2, `paper.md:95-96`). -/
@[expose] def HasPolyLogCost (k : ℕ → ℕ)
    (C : ∀ n, ((Fin (k n) → BitString n) → Bool) → ℕ∞) (F : CommFamily k) : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, c < (n : ℝ) →
    ∃ d : ℕ, C n (F n) ≤ d ∧ (d : ℝ) ≤ (Real.logb 2 n) ^ c

/-- The multiparty randomized communication complexity class `BPP_k^{cc}`. -/
@[expose] def BPPcc (k : ℕ → ℕ) : Set (CommFamily k) :=
  {F | HasPolyLogCost k (fun _ f => NOF.PublicCoin.ecomplexityFun (1 / 3) f) F}

/-- The multiparty nondeterministic communication complexity class `NP_k^{cc}`. -/
@[expose] def NPcc (k : ℕ → ℕ) : Set (CommFamily k) :=
  {F | HasPolyLogCost k (fun _ f => nondetComplexity f) F}

/-- The multiparty co-nondeterministic communication complexity class `coNP_k^{cc}`. -/
@[expose] def coNPcc (k : ℕ → ℕ) : Set (CommFamily k) :=
  {F | HasPolyLogCost k (fun _ f => coNondetComplexity f) F}

/-- The multiparty Merlin–Arthur communication complexity class `MA_k^{cc}`. -/
@[expose] def MAcc (k : ℕ → ℕ) : Set (CommFamily k) :=
  {F | HasPolyLogCost k (fun _ f => maComplexityStd f) F}

/-- `NP_k^{cc} ⊆ MA_k^{cc}`. -/
theorem NPcc_subset_MAcc (k : ℕ → ℕ) : NPcc k ⊆ MAcc k := by
  rintro F ⟨c, hc, hF⟩
  refine ⟨c, hc, fun n hn => ?_⟩
  obtain ⟨d, hd, hlog⟩ := hF n hn
  exact ⟨d, (maComplexity_le_nondetComplexity (by norm_num) (F n)).trans hd, hlog⟩

/-- `BPP_k^{cc} ⊆ MA_k^{cc}`. -/
theorem BPPcc_subset_MAcc (k : ℕ → ℕ) : BPPcc k ⊆ MAcc k := by
  rintro F ⟨c, hc, hF⟩
  refine ⟨c, hc, fun n hn => ?_⟩
  obtain ⟨d, hd, hlog⟩ := hF n hn
  exact ⟨d, (maComplexity_le_randomized (F n)).trans hd, hlog⟩

end Papers.toc_v006a010
