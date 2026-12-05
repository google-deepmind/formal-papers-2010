module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunxuan Ye, Prakash Narayan, "Secret Key
   and Private Key Constructions for Simple Multiterminal Source Models", arXiv:1008.2122 (v1),
   https://arxiv.org/abs/1008.2122. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1008_2122.Defs

import PaperLib.InformationTheory.Entropy.DistributedTesting.Typicality
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Empirical Types, Weak Typicality, Proposition 1, and Regular Fiber Partition

Formalization of Section II.C and Appendix A of Ye and Narayan (2010), together with a reusable
finite-fiber equicardinality partition helper for achievability proofs.

## Main declarations

- `Papers.arxiv_1008_2122.empiricalFreq`, `Papers.arxiv_1008_2122.empiricalJointFreq`,
  `Papers.arxiv_1008_2122.card_image_empiricalCounts_le`,
  `Papers.arxiv_1008_2122.card_image_empiricalJointCounts_le`,
  `Papers.arxiv_1008_2122.pmf_pi_const_eq_of_counts_eq`: empirical types, polynomial
  type-count bounds, and i.i.d. probability invariance on a type class.
- `Papers.arxiv_1008_2122.bitCondEntropyPMF`, `Papers.arxiv_1008_2122.weakTypicalSet`,
  `Papers.arxiv_1008_2122.weakJointTypicalSet`, `Papers.arxiv_1008_2122.weakCondTypicalSet`,
  `Papers.arxiv_1008_2122.weakCondTypicalSet_eq_empty_of_notMem`,
  `Papers.arxiv_1008_2122.condProb_ge_of_mem_weakJointTypicalSet`,
  `Papers.arxiv_1008_2122.condProb_le_of_mem_weakJointTypicalSet`: weakly typical sets and
  conditional probability bounds.
- `Papers.arxiv_1008_2122.prop1_marginal_typical_prob_ge`,
  `Papers.arxiv_1008_2122.prop1_joint_typical_prob_ge`,
  `Papers.arxiv_1008_2122.eventually_weakTypicalSet_prob_ge_one_sub_exp`,
  `Papers.arxiv_1008_2122.eventually_weakJointTypicalSet_prob_ge_one_sub_exp`: Proposition 1
  (eqs. (7) and (8)) and exponential tail bounds.
- `Papers.arxiv_1008_2122.regularFiberAssign`, `Papers.arxiv_1008_2122.regularFiberKeep`,
  `Papers.arxiv_1008_2122.regularFiberKeep_subset`,
  `Papers.arxiv_1008_2122.card_sdiff_regularFiberKeep_le`,
  `Papers.arxiv_1008_2122.card_filter_regularFiberAssign_eq`,
  `Papers.arxiv_1008_2122.sum_regularFiberAssign_eq_div`: regular-subset fiber partition.

## Source correspondence

In `paper-final.tex` (`arXiv:1008.2122v1`):
- Section II.C (`paper-final.tex:403-492`): empirical types, type-count polynomial bounds,
  weakly typical sets, conditional probability bounds, and Proposition 1 (eqs. `(7)`–`(8)`).
- Appendix A (`paper-final.tex:1510-1564`): proof of Proposition 1 via strong typicality and
  Pinsker's inequality.
-/

public section

noncomputable section

namespace Papers.arxiv_1008_2122

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set InformationTheory PaperLib.InformationTheory
  TauCeti.Probability

/-! ### Empirical frequencies and polynomial type-count bounds -/

section EmpiricalTypes

/-- Empirical frequency $P_{\mathbf{x}}(a) = \frac{1}{n} |\{i \in \mathrm{Fin}\,n : x_i = a\}|$
of symbol `a` in sequence `x : Fin n → X`. -/
def empiricalFreq {X : Type*} {n : ℕ} (x : Fin n → X) (a : X) : ℝ := by
  classical
  exact ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) / n

/-- Definitional unfolding of `empiricalFreq`. -/
lemma empiricalFreq_def {X : Type*} {n : ℕ} (x : Fin n → X) (a : X) :
    empiricalFreq x a = by
      classical
      exact ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) / n := by
  rw [empiricalFreq]

/-- Evaluation of `empiricalFreq` with an arbitrary `DecidableEq X` instance. -/
@[simp] theorem empiricalFreq_apply {X : Type*} [DecidableEq X] {n : ℕ}
    (x : Fin n → X) (a : X) :
    empiricalFreq x a = ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) / n := by
  rw [empiricalFreq_def]; congr 1; norm_cast; rw [Finset.filter_congr_decidable]

/-- Empirical frequency is always nonnegative. -/
theorem empiricalFreq_nonneg {X : Type*} {n : ℕ} (x : Fin n → X) (a : X) :
    0 ≤ empiricalFreq x a := by
  classical
  rw [empiricalFreq_apply]; positivity

/-- Empirical frequencies sum to `1` over a finite alphabet when `1 ≤ n`. -/
theorem empiricalFreq_sum_eq_one {X : Type*} [Fintype X] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → X) : ∑ a : X, empiricalFreq x a = 1 := by
  classical
  simp_rw [empiricalFreq_apply, ← Finset.sum_div]
  have hsum : (∑ a : X, (Finset.univ.filter fun i : Fin n ↦ x i = a).card) = n := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := x)
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset X))
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [Finset.card_fin] using h1.symm
  rw [← Nat.cast_sum, hsum, div_self (by exact_mod_cast (by omega : n ≠ 0) : (n : ℝ) ≠ 0)]

/-- Joint empirical frequency
$P_{\mathbf{x}\mathbf{y}}(a, b) = \frac{1}{n} |\{i : x_i = a,\, y_i = b\}|$
of pair `(a, b)` in `(x, y)`. -/
def empiricalJointFreq {X Y : Type*} {n : ℕ} (x : Fin n → X) (y : Fin n → Y)
    (a : X) (b : Y) : ℝ :=
  empiricalFreq (fun i ↦ (x i, y i)) (a, b)

/-- Definitional unfolding of `empiricalJointFreq`. -/
lemma empiricalJointFreq_def {X Y : Type*} {n : ℕ} (x : Fin n → X) (y : Fin n → Y)
    (a : X) (b : Y) :
    empiricalJointFreq x y a b = empiricalFreq (fun i ↦ (x i, y i)) (a, b) := by
  rw [empiricalJointFreq]

/-- Evaluation of `empiricalJointFreq` with arbitrary `DecidableEq` instances. -/
@[simp] theorem empiricalJointFreq_apply {X Y : Type*} [DecidableEq X] [DecidableEq Y] {n : ℕ}
    (x : Fin n → X) (y : Fin n → Y) (a : X) (b : Y) :
    empiricalJointFreq x y a b =
      ((Finset.univ.filter fun i : Fin n ↦ x i = a ∧ y i = b).card : ℝ) / n := by
  rw [empiricalJointFreq_def, empiricalFreq_apply]; congr 1

/-- First coordinate marginal of `empiricalJointFreq` equals `empiricalFreq x`. -/
theorem sum_empiricalJointFreq_snd {X Y : Type*} [Fintype Y] {n : ℕ}
    (x : Fin n → X) (y : Fin n → Y) (a : X) :
    ∑ b : Y, empiricalJointFreq x y a b = empiricalFreq x a := by
  classical
  simp_rw [empiricalJointFreq_apply, empiricalFreq_apply, ← Finset.sum_div]
  congr 1; norm_cast
  rw [Finset.card_eq_sum_card_fiberwise (f := y) (s := Finset.univ.filter fun i : Fin n ↦ x i = a)
    (t := (Finset.univ : Finset Y)) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; congr 1; ext i; simp

/-- Second coordinate marginal of `empiricalJointFreq` equals `empiricalFreq y`. -/
theorem sum_empiricalJointFreq_fst {X Y : Type*} [Fintype X] {n : ℕ}
    (x : Fin n → X) (y : Fin n → Y) (b : Y) :
    ∑ a : X, empiricalJointFreq x y a b = empiricalFreq y b := by
  classical
  simp_rw [empiricalJointFreq_apply, empiricalFreq_apply, ← Finset.sum_div]
  congr 1; norm_cast
  rw [Finset.card_eq_sum_card_fiberwise (f := x) (s := Finset.univ.filter fun i : Fin n ↦ y i = b)
    (t := (Finset.univ : Finset X)) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 1; ext i; simp [and_comm]

/-- The number of distinct empirical count profiles on `Fin n → X` is at most
`(n + 1) ^ Fintype.card X`. -/
theorem card_image_empiricalCounts_le (X : Type*) [Fintype X] [DecidableEq X] (n : ℕ) :
    (Finset.univ.image (fun x : Fin n → X ↦ fun a : X ↦
      (Finset.univ.filter fun i : Fin n ↦ x i = a).card)).card ≤ (n + 1) ^ Fintype.card X := by
  let S := Finset.univ.image (fun x : Fin n → X ↦ fun a : X ↦
    (Finset.univ.filter fun i : Fin n ↦ x i = a).card)
  have hle : ∀ f ∈ S, ∀ a : X, f a < n + 1 := fun f hf a ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
    exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin n))
  let Φ : ↥S → (X → Fin (n + 1)) := fun ⟨f, hf⟩ a ↦ ⟨f a, hle f hf a⟩
  have hΦ : Function.Injective Φ := fun ⟨f, hf⟩ ⟨g, hg⟩ hfg ↦
    Subtype.ext (funext fun a ↦ Fin.val_eq_of_eq (congrFun hfg a))
  simpa [Fintype.card_coe, Fintype.card_pi, Fintype.card_fin] using
    Fintype.card_le_of_injective Φ hΦ

/-- The number of distinct empirical frequency types on `Fin n → X` is at most
`(n + 1) ^ Fintype.card X`. -/
theorem card_image_empiricalFreq_le (X : Type*) [Fintype X] (n : ℕ) :
    (Finset.univ.image (fun x : Fin n → X ↦ empiricalFreq x)).card ≤
      (n + 1) ^ Fintype.card X := by
  classical
  have hsub : Finset.univ.image (fun x : Fin n → X ↦ empiricalFreq x) ⊆
      (Finset.univ.image (fun x : Fin n → X ↦ fun a : X ↦
        (Finset.univ.filter fun i : Fin n ↦ x i = a).card)).image
        (fun c a ↦ (c a : ℝ) / n) := fun f hf ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ x),
      funext fun a ↦ (empiricalFreq_apply x a).symm⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (card_image_empiricalCounts_le X n))

/-- The number of distinct joint empirical count profiles on `(Fin n → X) × (Fin n → Y)` is at
most `(n + 1) ^ (Fintype.card X * Fintype.card Y)`. -/
theorem card_image_empiricalJointCounts_le (X Y : Type*) [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (n : ℕ) :
    (Finset.univ.image (fun z : (Fin n → X) × (Fin n → Y) ↦ fun ab : X × Y ↦
      (Finset.univ.filter fun i : Fin n ↦ z.1 i = ab.1 ∧ z.2 i = ab.2).card)).card ≤
      (n + 1) ^ (Fintype.card X * Fintype.card Y) := by
  have hsub : Finset.univ.image (fun z : (Fin n → X) × (Fin n → Y) ↦ fun ab : X × Y ↦
        (Finset.univ.filter fun i : Fin n ↦ z.1 i = ab.1 ∧ z.2 i = ab.2).card) ⊆
      Finset.univ.image (fun w : Fin n → X × Y ↦ fun ab : X × Y ↦
        (Finset.univ.filter fun i : Fin n ↦ w i = ab).card) := fun f hf ↦ by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_image.mpr ⟨fun i ↦ (z.1 i, z.2 i), Finset.mem_univ _,
      funext fun ab ↦ by simp [Prod.ext_iff]⟩
  exact (Finset.card_le_card hsub).trans
    ((card_image_empiricalCounts_le (X × Y) n).trans_eq (by rw [Fintype.card_prod]))

/-- The number of distinct joint empirical frequency types on `(Fin n → X) × (Fin n → Y)` is at
most `(n + 1) ^ (Fintype.card X * Fintype.card Y)`. -/
theorem card_image_empiricalJointFreq_le (X Y : Type*) [Fintype X] [Fintype Y] (n : ℕ) :
    (Finset.univ.image (fun z : (Fin n → X) × (Fin n → Y) ↦
      empiricalJointFreq z.1 z.2)).card ≤ (n + 1) ^ (Fintype.card X * Fintype.card Y) := by
  classical
  have hsub : Finset.univ.image (fun z : (Fin n → X) × (Fin n → Y) ↦
      empiricalJointFreq z.1 z.2) ⊆
      (Finset.univ.image (fun z : (Fin n → X) × (Fin n → Y) ↦ fun ab : X × Y ↦
        (Finset.univ.filter fun i : Fin n ↦ z.1 i = ab.1 ∧ z.2 i = ab.2).card)).image
        (fun c a b ↦ (c (a, b) : ℝ) / n) := fun f hf ↦ by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ z),
      funext fun a ↦ funext fun b ↦ (empiricalJointFreq_apply z.1 z.2 a b).symm⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (card_image_empiricalJointCounts_le X Y n))

/-- Two `n`-sequences with identical empirical symbol counts have equal i.i.d. `PMF.pi`
probabilities under any `Q : PMF α`. -/
theorem pmf_pi_const_eq_of_counts_eq {α : Type*} [Finite α] [DecidableEq α]
    (Q : PMF α) {n : ℕ} {x y : Fin n → α}
    (h : ∀ a : α, (Finset.univ.filter fun i : Fin n ↦ x i = a).card =
      (Finset.univ.filter fun i : Fin n ↦ y i = a).card) :
    PMF.pi (fun _ : Fin n ↦ Q) x = PMF.pi (fun _ : Fin n ↦ Q) y := by
  let _ := Fintype.ofFinite α
  simp_rw [PMF.pi_apply]
  have hprod : ∀ z : Fin n → α, ∏ i : Fin n, Q (z i) =
      ∏ a : α, (Q a) ^ (Finset.univ.filter fun i : Fin n ↦ z i = a).card := fun z ↦ by
    rw [← Finset.prod_fiberwise (Finset.univ : Finset (Fin n)) z (fun i ↦ Q (z i))]
    exact Finset.prod_congr rfl fun a _ ↦ by
      rw [Finset.prod_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
        Finset.prod_const]
  rw [hprod x, hprod y]
  exact Finset.prod_congr rfl fun a _ ↦ by rw [h a]

end EmpiricalTypes

/-! ### Weakly typical sets and conditional probability bounds -/

section WeakTypicality

/-- Base-2 conditional Shannon entropy $H(X \mid Y) = H(X, Y) - H(Y)$ of a joint `PMF`. -/
def bitCondEntropyPMF {X Y : Type*} [Fintype X] [Fintype Y] (P : PMF (X × Y)) : ℝ :=
  pmfBitEntropy P - pmfBitEntropy (P.map Prod.snd)

/-- Definitional unfolding of `bitCondEntropyPMF`. -/
lemma bitCondEntropyPMF_def {X Y : Type*} [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    bitCondEntropyPMF P = pmfBitEntropy P - pmfBitEntropy (P.map Prod.snd) := by
  rw [bitCondEntropyPMF]

/-- Set $T_{X,\xi}^n$ of `n`-sequences whose `P^n`-probability lies in
$[2^{-n(H(X) + \xi)}, 2^{-n(H(X) - \xi)}]$. -/
def weakTypicalSet {X : Type*} [Fintype X] (P : PMF X) (n : ℕ) (ξ : ℝ) :
    Finset (Fin n → X) := by
  classical
  exact Finset.univ.filter fun x ↦
    (2 : ℝ) ^ (-(n : ℝ) * (pmfBitEntropy P + ξ)) ≤ (PMF.pi (fun _ : Fin n ↦ P) x).toReal ∧
      (PMF.pi (fun _ : Fin n ↦ P) x).toReal ≤ (2 : ℝ) ^ (-(n : ℝ) * (pmfBitEntropy P - ξ))

/-- Definitional unfolding of `weakTypicalSet`. -/
lemma weakTypicalSet_def {X : Type*} [Fintype X] (P : PMF X) (n : ℕ) (ξ : ℝ) :
    weakTypicalSet P n ξ = by
      classical exact Finset.univ.filter fun x ↦
        (2 : ℝ) ^ (-(n : ℝ) * (pmfBitEntropy P + ξ)) ≤ (PMF.pi (fun _ : Fin n ↦ P) x).toReal ∧
        (PMF.pi (fun _ : Fin n ↦ P) x).toReal ≤ (2 : ℝ) ^ (-(n : ℝ) * (pmfBitEntropy P - ξ)) := by
  rw [weakTypicalSet]

/-- Membership characterization for `weakTypicalSet`. -/
@[simp] theorem mem_weakTypicalSet_iff {X : Type*} [Fintype X] {P : PMF X} {n : ℕ} {ξ : ℝ}
    {x : Fin n → X} :
    x ∈ weakTypicalSet P n ξ ↔
      (2 : ℝ) ^ (-(n : ℝ) * (pmfBitEntropy P + ξ)) ≤ (PMF.pi (fun _ : Fin n ↦ P) x).toReal ∧
        (PMF.pi (fun _ : Fin n ↦ P) x).toReal ≤ (2 : ℝ) ^ (-(n : ℝ) * (pmfBitEntropy P - ξ)) := by
  classical
  rw [weakTypicalSet_def, Finset.mem_filter]; simp

/-- Set $T_{XY,\xi}^n$ of jointly typical sequence pairs `(x, y)`. -/
def weakJointTypicalSet {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (n : ℕ) (ξ : ℝ) : Finset ((Fin n → X) × (Fin n → Y)) := by
  classical
  exact Finset.univ.filter fun z ↦
    z.1 ∈ weakTypicalSet (P.map Prod.fst) n ξ ∧ z.2 ∈ weakTypicalSet (P.map Prod.snd) n ξ ∧
      (2 : ℝ) ^ (-(n : ℝ) * (pmfBitEntropy P + ξ)) ≤
        (PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (z.1 i, z.2 i))).toReal ∧
      (PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (z.1 i, z.2 i))).toReal ≤
        (2 : ℝ) ^ (-(n : ℝ) * (pmfBitEntropy P - ξ))

/-- Definitional unfolding of `weakJointTypicalSet`. -/
lemma weakJointTypicalSet_def {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (n : ℕ) (ξ : ℝ) :
    weakJointTypicalSet P n ξ = by
      classical exact Finset.univ.filter fun z ↦
        z.1 ∈ weakTypicalSet (P.map Prod.fst) n ξ ∧ z.2 ∈ weakTypicalSet (P.map Prod.snd) n ξ ∧
        (2 : ℝ) ^ (-(n : ℝ) * (pmfBitEntropy P + ξ)) ≤
          (PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (z.1 i, z.2 i))).toReal ∧
        (PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (z.1 i, z.2 i))).toReal ≤
          (2 : ℝ) ^ (-(n : ℝ) * (pmfBitEntropy P - ξ)) := by
  rw [weakJointTypicalSet]

/-- Membership characterization for `weakJointTypicalSet`. -/
@[simp] theorem mem_weakJointTypicalSet_iff {X Y : Type*} [Fintype X] [Fintype Y]
    {P : PMF (X × Y)} {n : ℕ} {ξ : ℝ} {x : Fin n → X} {y : Fin n → Y} :
    (x, y) ∈ weakJointTypicalSet P n ξ ↔
      x ∈ weakTypicalSet (P.map Prod.fst) n ξ ∧ y ∈ weakTypicalSet (P.map Prod.snd) n ξ ∧
        (2 : ℝ) ^ (-(n : ℝ) * (pmfBitEntropy P + ξ)) ≤
          (PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (x i, y i))).toReal ∧
        (PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (x i, y i))).toReal ≤
          (2 : ℝ) ^ (-(n : ℝ) * (pmfBitEntropy P - ξ)) := by
  classical
  rw [weakJointTypicalSet_def, Finset.mem_filter]; simp

/-- Conditionally typical fiber $T_{X|Y,\xi}^n(\mathbf{y}) = \{\mathbf{x} : (\mathbf{x},
\mathbf{y}) \in T_{XY,\xi}^n\}$. -/
def weakCondTypicalSet {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (n : ℕ) (ξ : ℝ) (y : Fin n → Y) : Finset (Fin n → X) := by
  classical exact Finset.univ.filter fun x ↦ (x, y) ∈ weakJointTypicalSet P n ξ

/-- Definitional unfolding of `weakCondTypicalSet`. -/
lemma weakCondTypicalSet_def {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (n : ℕ) (ξ : ℝ) (y : Fin n → Y) :
    weakCondTypicalSet P n ξ y = by
      classical exact Finset.univ.filter fun x ↦ (x, y) ∈ weakJointTypicalSet P n ξ := by
  rw [weakCondTypicalSet]

/-- Membership characterization for `weakCondTypicalSet`. -/
@[simp] theorem mem_weakCondTypicalSet_iff {X Y : Type*} [Fintype X] [Fintype Y]
    {P : PMF (X × Y)} {n : ℕ} {ξ : ℝ} {y : Fin n → Y} {x : Fin n → X} :
    x ∈ weakCondTypicalSet P n ξ y ↔ (x, y) ∈ weakJointTypicalSet P n ξ := by
  classical
  rw [weakCondTypicalSet_def, Finset.mem_filter]; simp

/-- If `y` is not marginally `Y`-typical, then $T_{X|Y,\xi}^n(\mathbf{y}) = \emptyset$. -/
theorem weakCondTypicalSet_eq_empty_of_notMem {X Y : Type*} [Fintype X] [Fintype Y]
    {P : PMF (X × Y)} {n : ℕ} {ξ : ℝ} {y : Fin n → Y}
    (hy : y ∉ weakTypicalSet (P.map Prod.snd) n ξ) :
    weakCondTypicalSet P n ξ y = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_weakCondTypicalSet_iff, mem_weakJointTypicalSet_iff] at hx
  exact hy hx.2.1

/-- Marginal positivity of `P_Y^n(y)` for every pair `(x, y) ∈ weakJointTypicalSet P n ξ`. -/
theorem pi_snd_pos_of_mem_weakJointTypicalSet {X Y : Type*} [Fintype X] [Fintype Y]
    {P : PMF (X × Y)} {n : ℕ} {ξ : ℝ} {x : Fin n → X} {y : Fin n → Y}
    (hxy : (x, y) ∈ weakJointTypicalSet P n ξ) :
    0 < (PMF.pi (fun _ : Fin n ↦ P.map Prod.snd) y).toReal := by
  simp only [mem_weakJointTypicalSet_iff, mem_weakTypicalSet_iff] at hxy
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two _) hxy.2.1.1

/-- Lower bound on joint probability in terms of conditional entropy and marginal `P_Y^n(y)`:
$2^{-n(H(X|Y) + 2\xi)} P_Y^n(\mathbf{y}) \le P_{XY}^n(\mathbf{x}, \mathbf{y})$. -/
theorem jointProb_ge_of_mem_weakJointTypicalSet {X Y : Type*} [Fintype X] [Fintype Y]
    {P : PMF (X × Y)} {n : ℕ} {ξ : ℝ} {x : Fin n → X} {y : Fin n → Y}
    (hxy : (x, y) ∈ weakJointTypicalSet P n ξ) :
    (2 : ℝ) ^ (-(n : ℝ) * (bitCondEntropyPMF P + 2 * ξ)) *
        (PMF.pi (fun _ : Fin n ↦ P.map Prod.snd) y).toReal ≤
      (PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (x i, y i))).toReal := by
  simp only [mem_weakJointTypicalSet_iff, mem_weakTypicalSet_iff] at hxy
  have hexp : (2 : ℝ) ^ (-(n : ℝ) * (bitCondEntropyPMF P + 2 * ξ)) *
      (2 : ℝ) ^ (-(n : ℝ) * (pmfBitEntropy (P.map Prod.snd) - ξ)) =
      (2 : ℝ) ^ (-(n : ℝ) * (pmfBitEntropy P + ξ)) := by
    rw [← Real.rpow_add zero_lt_two, bitCondEntropyPMF_def]; congr 1; ring
  exact (mul_le_mul_of_nonneg_left hxy.2.1.2 (Real.rpow_pos_of_pos zero_lt_two _).le).trans
    (hexp.symm ▸ hxy.2.2.1)

/-- Upper bound on joint probability in terms of conditional entropy and marginal `P_Y^n(y)`:
$P_{XY}^n(\mathbf{x}, \mathbf{y}) \le 2^{-n(H(X|Y) - 2\xi)} P_Y^n(\mathbf{y})$. -/
theorem jointProb_le_of_mem_weakJointTypicalSet {X Y : Type*} [Fintype X] [Fintype Y]
    {P : PMF (X × Y)} {n : ℕ} {ξ : ℝ} {x : Fin n → X} {y : Fin n → Y}
    (hxy : (x, y) ∈ weakJointTypicalSet P n ξ) :
    (PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (x i, y i))).toReal ≤
      (2 : ℝ) ^ (-(n : ℝ) * (bitCondEntropyPMF P - 2 * ξ)) *
        (PMF.pi (fun _ : Fin n ↦ P.map Prod.snd) y).toReal := by
  simp only [mem_weakJointTypicalSet_iff, mem_weakTypicalSet_iff] at hxy
  have hexp : (2 : ℝ) ^ (-(n : ℝ) * (bitCondEntropyPMF P - 2 * ξ)) *
      (2 : ℝ) ^ (-(n : ℝ) * (pmfBitEntropy (P.map Prod.snd) + ξ)) =
      (2 : ℝ) ^ (-(n : ℝ) * (pmfBitEntropy P - ξ)) := by
    rw [← Real.rpow_add zero_lt_two, bitCondEntropyPMF_def]; congr 1; ring
  exact hxy.2.2.2.trans (hexp ▸
    mul_le_mul_of_nonneg_left hxy.2.1.1 (Real.rpow_pos_of_pos zero_lt_two _).le)

/-- Conditional probability lower bound for `(x, y) ∈ weakJointTypicalSet P n ξ`:
$2^{-n(H(X|Y) + 2\xi)} \le P_{XY}^n(\mathbf{x}, \mathbf{y}) / P_Y^n(\mathbf{y})$. -/
theorem condProb_ge_of_mem_weakJointTypicalSet {X Y : Type*} [Fintype X] [Fintype Y]
    {P : PMF (X × Y)} {n : ℕ} {ξ : ℝ} {x : Fin n → X} {y : Fin n → Y}
    (hxy : (x, y) ∈ weakJointTypicalSet P n ξ) :
    (2 : ℝ) ^ (-(n : ℝ) * (bitCondEntropyPMF P + 2 * ξ)) ≤
      (PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (x i, y i))).toReal /
        (PMF.pi (fun _ : Fin n ↦ P.map Prod.snd) y).toReal :=
  (le_div_iff₀ (pi_snd_pos_of_mem_weakJointTypicalSet hxy)).mpr
    (jointProb_ge_of_mem_weakJointTypicalSet hxy)

/-- Conditional probability upper bound for `(x, y) ∈ weakJointTypicalSet P n ξ`:
$P_{XY}^n(\mathbf{x}, \mathbf{y}) / P_Y^n(\mathbf{y}) \le 2^{-n(H(X|Y) - 2\xi)}$. -/
theorem condProb_le_of_mem_weakJointTypicalSet {X Y : Type*} [Fintype X] [Fintype Y]
    {P : PMF (X × Y)} {n : ℕ} {ξ : ℝ} {x : Fin n → X} {y : Fin n → Y}
    (hxy : (x, y) ∈ weakJointTypicalSet P n ξ) :
    (PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (x i, y i))).toReal /
        (PMF.pi (fun _ : Fin n ↦ P.map Prod.snd) y).toReal ≤
      (2 : ℝ) ^ (-(n : ℝ) * (bitCondEntropyPMF P - 2 * ξ)) :=
  (div_le_iff₀ (pi_snd_pos_of_mem_weakJointTypicalSet hxy)).mpr
    (jointProb_le_of_mem_weakJointTypicalSet hxy)

/-- Cardinality upper bound $|T_{X,\xi}^n| \le 2^{n(H(X) + \xi)}$. -/
theorem card_weakTypicalSet_le {X : Type*} [Fintype X] (P : PMF X) (n : ℕ) (ξ : ℝ) :
    ((weakTypicalSet P n ξ).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (pmfBitEntropy P + ξ)) := by
  have h1 : ((weakTypicalSet P n ξ).card : ℝ) *
      (2 : ℝ) ^ (-(n : ℝ) * (pmfBitEntropy P + ξ)) ≤ 1 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun x hx ↦ (mem_weakTypicalSet_iff.mp hx).1).trans
      ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
        (PMF.sum_toReal_eq_one _))
  exact ((le_div_iff₀ (Real.rpow_pos_of_pos zero_lt_two _)).mpr h1).trans_eq <| by
    rw [one_div, ← Real.rpow_neg zero_lt_two.le, neg_mul, neg_neg]

end WeakTypicality

/-! ### Proposition 1 (Appendix A) and exponential tail bounds -/

section PropositionOne

private lemma pmf_nonempty_of_exists {α : Type*} (Q : PMF α) : Nonempty α := by
  by_contra h; rw [not_nonempty_iff] at h; simpa using Q.tsum_coe

private lemma pmf_eq_pure_of_subsingleton {α : Type*} [Subsingleton α] (Q : PMF α) :
    ∃ a₀ : α, Q = PMF.pure a₀ := by
  obtain ⟨a₀⟩ := pmf_nonempty_of_exists Q
  have ht := Q.tsum_coe
  rw [tsum_eq_single a₀ fun a ha ↦ absurd (Subsingleton.elim a a₀) ha] at ht
  exact ⟨a₀, by ext a; rw [Subsingleton.elim a a₀, ht, PMF.pure_apply_self]⟩

private lemma pmf_logb_inv_pos_of_two_le_card {α : Type*} [Fintype α] (Q : PMF α)
    (hQ : ∀ a : α, 0 < Q a) (hcard : 2 ≤ Fintype.card α) :
    (∀ a : α, 0 < Real.logb 2 (1 / (Q a).toReal)) ∧
      0 < ∑ a : α, Real.logb 2 (1 / (Q a).toReal) := by
  classical
  have _ : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hQpos : ∀ a : α, 0 < (Q a).toReal := fun a ↦
    ENNReal.toReal_pos (hQ a).ne' (Q.apply_ne_top a)
  have hlog : ∀ a : α, 0 < Real.logb 2 (1 / (Q a).toReal) := fun a ↦ by
    obtain ⟨b, hba⟩ := exists_ne a
    have hsum := PMF.sum_toReal_eq_one Q
    have hadd := Finset.add_sum_erase Finset.univ (fun x ↦ (Q x).toReal) (Finset.mem_univ a)
    have hle_b : (Q b).toReal ≤ ∑ x ∈ Finset.univ.erase a, (Q x).toReal :=
      Finset.single_le_sum (f := fun x ↦ (Q x).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)
    exact Real.logb_pos one_lt_two (one_lt_one_div (hQpos a) (by linarith [hQpos b]))
  exact ⟨hlog, Finset.sum_pos (fun a _ ↦ hlog a) Finset.univ_nonempty⟩

private lemma weakTypicalSet_eq_univ_of_card_le_one {α : Type*} [Fintype α] (Q : PMF α)
    (hcard : Fintype.card α ≤ 1) {ξ : ℝ} (hξ : 0 < ξ) (n : ℕ) :
    weakTypicalSet Q n ξ = Finset.univ := by
  have _ : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hcard
  obtain ⟨a₀, hQpure⟩ := pmf_eq_pure_of_subsingleton Q
  ext x
  simp only [mem_weakTypicalSet_iff, Finset.mem_univ, iff_true]
  rw [show x = fun _ ↦ a₀ from funext fun _ ↦ Subsingleton.elim _ _, hQpure, pmfBitEntropy_pure,
    zero_add, zero_sub, PMF.pi_apply]
  simp only [PMF.pure_apply_self, Finset.prod_const_one, ENNReal.toReal_one]
  exact ⟨Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by nlinarith),
    Real.one_le_rpow one_le_two (by nlinarith)⟩

private lemma empiricalFreq_eq_probToVec_empiricalMeasure {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {m n : ℕ} (hmn : m + 1 = n) (e : Fin n ≃ Fin (m + 1))
    (x : Fin n → α) (a : α) :
    empiricalFreq x a = probToVec (empiricalMeasureOfFintype (x ∘ e.symm)) a := by
  classical
  rw [empiricalFreq_apply, probToVec_apply, Measure.real,
    empiricalMeasureOfFintype_apply (measurableSet_singleton a), Fintype.card_fin]
  have hsum : ∑ i : Fin (m + 1), ({a} : Set α).indicator (1 : α → ℝ≥0∞) ((x ∘ e.symm) i) =
      ((Finset.univ.filter fun j : Fin n ↦ x j = a).card : ℝ≥0∞) := by
    dsimp only [Function.comp_def]
    rw [e.symm.sum_comp (fun j ↦ ({a} : Set α).indicator (1 : α → ℝ≥0∞) (x j))]
    trans ∑ j : Fin n, if x j = a then (1 : ℝ≥0∞) else 0
    · exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases h : x j = a <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
    · simp
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, hmn, mul_comm, ← div_eq_mul_inv]

private lemma prob_not_strongTypical_le {α : Type*} [Fintype α] [Nonempty α] (Q : PMF α)
    {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ x ∈ Finset.univ.filter
        (fun x : Fin n → α ↦ ¬ ∀ a : α, |empiricalFreq x a - (Q a).toReal| ≤ δ),
        (PMF.pi (fun _ : Fin n ↦ Q) x).toReal) ≤
      ((n + 1 : ℝ) ^ Fintype.card α) * (2 : ℝ) ^ (-(n : ℝ) * (δ ^ 2 / (2 * Real.log 2))) := by
  classical
  let m := n - 1
  have hmn : m + 1 = n := by omega
  let e : Fin n ≃ Fin (m + 1) := finCongr hmn.symm
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let μ : ProbabilityMeasure α := pmfToProb Q
  let mμ := Measure.pi fun _ : Fin (m + 1) ↦ (μ : Measure α)
  let Γ : Set (ProbabilityMeasure α) :=
    {τ : ProbabilityMeasure α | ∃ a : α, δ < |probToVec τ a - (Q a).toReal|}
  let S : Finset (Fin n → α) :=
    Finset.univ.filter fun x ↦ ¬ ∀ a : α, |empiricalFreq x a - (Q a).toReal| ≤ δ
  let S' : Finset (Fin (m + 1) → α) := S.image fun x ↦ x ∘ e.symm
  have hinj : Function.Injective (fun (x : Fin n → α) ↦ x ∘ e.symm) := fun _ _ h ↦
    funext fun i ↦ by simpa using congrFun h (e i)
  have hsum_eq : (∑ x ∈ S, (PMF.pi (fun _ : Fin n ↦ Q) x).toReal) =
      (mμ (S' : Set (Fin (m + 1) → α))).toReal := by
    rw [← sum_measure_singleton (μ := mμ) (s := S'),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top mμ _),
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsing : mμ {x ∘ e.symm} = ∏ j : Fin (m + 1), Q (x (e.symm j)) := by
      dsimp only [mμ, μ]; rw [Measure.pi_singleton]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [pmfToProb_def, PMF.toMeasure_apply_singleton Q _ (measurableSet_singleton _)]; rfl
    rw [hsing, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod]
    exact (e.symm.prod_comp fun i ↦ (Q (x i)).toReal).symm
  have hsub : (S' : Set (Fin (m + 1) → α)) ⊆ empiricalMeasureOfFintype ⁻¹' Γ := fun _ hx' ↦ by
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx')
    have hxP := (Finset.mem_filter.mp hxS).2; push Not at hxP
    obtain ⟨a, ha⟩ := hxP
    exact ⟨a, by rwa [← empiricalFreq_eq_probToVec_empiricalMeasure hmn e x a]⟩
  have hsInf : ENNReal.ofReal (2 * δ ^ 2) ≤ sInf (sanovRate μ '' Γ) := by
    refine le_sInf ?_
    rintro _ ⟨τ, ⟨a, ha⟩, rfl⟩
    have hμ : (μ : Measure α).real {a} = (Q a).toReal := by
      rw [← probToVec_apply, probToVec_pmfToProb]
    have ha' : δ < |(τ : Measure α).real {a} - (μ : Measure α).real {a}| := by
      simpa [probToVec_apply, hμ] using ha
    have hsq : δ ^ 2 ≤ ((τ : Measure α).real {a} - (μ : Measure α).real {a}) ^ 2 := by
      nlinarith [sq_abs ((τ : Measure α).real {a} - (μ : Measure α).real {a})]
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
      ((TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := (τ : Measure α))
        (ν := (μ : Measure α)) (measurableSet_singleton a)).trans_eq (sanovRate_def μ τ).symm)
  have hpi := (measure_mono hsub).trans (pi_preimage_empiricalMeasure_le μ m Γ)
  have hm2 : (m + 2 : ℝ≥0∞) = ENNReal.ofReal (n + 1 : ℝ) := by
    rw [← (by norm_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1), ENNReal.ofReal_natCast]
    exact_mod_cast (by omega : m + 2 = n + 1)
  have hbound : ((m + 2 : ℝ≥0∞) ^ Fintype.card α) *
        EReal.exp (-((m + 1 : ℝ) : EReal) * ((sInf (sanovRate μ '' Γ) : ℝ≥0∞) : EReal)) ≤
      ENNReal.ofReal (((n + 1 : ℝ) ^ Fintype.card α) * Real.exp (-(n : ℝ) * (2 * δ ^ 2))) := by
    rw [hm2, ← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    rw [← EReal.exp_coe]; refine EReal.exp_monotone ?_
    have h2 : ((2 * δ ^ 2 : ℝ) : EReal) = ((ENNReal.ofReal (2 * δ ^ 2) : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
    rw [show ((-(n : ℝ) * (2 * δ ^ 2) : ℝ) : EReal) =
        ((2 * δ ^ 2 : ℝ) : EReal) * (-((m + 1 : ℝ) : EReal)) by
      rw [(by exact_mod_cast hmn : (m + 1 : ℝ) = n), ← EReal.coe_neg, ← EReal.coe_mul, mul_comm],
      h2, mul_comm (-((m + 1 : ℝ) : EReal))]
    exact EReal.mul_le_mul_of_nonpos_right (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hsInf)
      (by rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.mpr (by linarith))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hpi.trans hbound)
  rw [ENNReal.toReal_ofReal (by positivity), ← hsum_eq] at hreal
  refine hreal.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos zero_lt_two, Real.exp_le_exp, mul_comm (Real.log 2),
    show (-(n : ℝ) * (δ ^ 2 / (2 * Real.log 2))) * Real.log 2 = -(n : ℝ) * (δ ^ 2 / 2) by
      field_simp [hlog2]]
  nlinarith [sq_nonneg δ]

private lemma typical_prob_ge_of_strongTypical_subset {α : Type*} [Fintype α] [Nonempty α]
    (Q : PMF α) {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) (T : Finset (Fin n → α))
    (hsub : ∀ x : Fin n → α, (∀ a : α, |empiricalFreq x a - (Q a).toReal| ≤ δ) → x ∈ T) :
    1 - ((n + 1 : ℝ) ^ Fintype.card α) * (2 : ℝ) ^ (-(n : ℝ) * (δ ^ 2 / (2 * Real.log 2))) ≤
      ∑ x ∈ T, (PMF.pi (fun _ : Fin n ↦ Q) x).toReal := by
  classical
  have hcompl : Tᶜ ⊆ Finset.univ.filter
      fun x : Fin n → α ↦ ¬ ∀ a : α, |empiricalFreq x a - (Q a).toReal| ≤ δ := fun x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_compl.mp hx) (hsub x h)⟩
  have hsum_compl : ∑ x ∈ T, (PMF.pi (fun _ : Fin n ↦ Q) x).toReal +
      ∑ x ∈ Tᶜ, (PMF.pi (fun _ : Fin n ↦ Q) x).toReal = 1 := by
    rw [Finset.sum_add_sum_compl]; exact PMF.sum_toReal_eq_one _
  have hle := (Finset.sum_le_sum_of_subset_of_nonneg hcompl
    fun _ _ _ ↦ ENNReal.toReal_nonneg).trans (prob_not_strongTypical_le Q hδ hn)
  linarith

private lemma logb_pi_add_mul_pmfBitEntropy {α : Type*} [Fintype α] (Q : PMF α)
    (hQ : ∀ a : α, 0 < Q a) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → α) :
    Real.logb 2 (PMF.pi (fun _ : Fin n ↦ Q) x).toReal + (n : ℝ) * pmfBitEntropy Q =
      -(n : ℝ) * ∑ a : α, (empiricalFreq x a - (Q a).toReal) *
        Real.logb 2 (1 / (Q a).toReal) := by
  classical
  have hQpos : ∀ a : α, 0 < (Q a).toReal := fun a ↦
    ENNReal.toReal_pos (hQ a).ne' (Q.apply_ne_top a)
  have hpi_log : Real.logb 2 (PMF.pi (fun _ : Fin n ↦ Q) x).toReal =
      -(n : ℝ) * ∑ a : α, empiricalFreq x a * Real.logb 2 (1 / (Q a).toReal) := by
    rw [PMF.pi_apply, ENNReal.toReal_prod, Real.logb,
      Real.log_prod (fun i _ ↦ (hQpos (x i)).ne')]
    have hfib : ∑ i : Fin n, Real.log (Q (x i)).toReal = ∑ a : α,
        ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) * Real.log (Q a).toReal := by
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) x
        (fun i ↦ Real.log (Q (x i)).toReal)]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
          Finset.sum_const, nsmul_eq_mul]
    rw [hfib, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [empiricalFreq_apply, Real.logb, one_div, Real.log_inv]; field_simp [hn0]
  have hent_eq : pmfBitEntropy Q = ∑ a : α, (Q a).toReal * Real.logb 2 (1 / (Q a).toReal) := by
    rw [pmfBitEntropy_eq_div_log_two, pmfShannonEntropyReal_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Real.negMulLog, Real.logb, one_div, Real.log_inv]; ring
  rw [hpi_log, hent_eq]; simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mem_weakTypicalSet_of_abs_le {α : Type*} [Fintype α] (Q : PMF α)
    (hQ : ∀ a : α, 0 < Q a) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → α)
    {ξ : ℝ} (hbound : ∑ a : α, |empiricalFreq x a - (Q a).toReal| *
      Real.logb 2 (1 / (Q a).toReal) ≤ ξ) :
    x ∈ weakTypicalSet Q n ξ := by
  have hQpos : ∀ a : α, 0 < (Q a).toReal := fun a ↦
    ENNReal.toReal_pos (hQ a).ne' (Q.apply_ne_top a)
  have hpx_pos : 0 < (PMF.pi (fun _ : Fin n ↦ Q) x).toReal := by
    rw [PMF.pi_apply, ENNReal.toReal_prod]; exact Finset.prod_pos fun i _ ↦ hQpos (x i)
  have hlog_nn : ∀ a : α, 0 ≤ Real.logb 2 (1 / (Q a).toReal) := fun a ↦
    Real.logb_nonneg one_lt_two (one_le_one_div (hQpos a)
      ((ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one Q a)).trans_eq ENNReal.toReal_one))
  have habs : |Real.logb 2 (PMF.pi (fun _ : Fin n ↦ Q) x).toReal + (n : ℝ) * pmfBitEntropy Q| ≤
      (n : ℝ) * ξ := by
    rw [logb_pi_add_mul_pmfBitEntropy Q hQ hn x, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_congr rfl fun a _ ↦ by
      rw [abs_mul, abs_of_nonneg (hlog_nn a)]).trans_le hbound)
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  have hpow : (2 : ℝ) ^ Real.logb 2 (PMF.pi (fun _ : Fin n ↦ Q) x).toReal =
      (PMF.pi (fun _ : Fin n ↦ Q) x).toReal := Real.rpow_logb zero_lt_two (by norm_num) hpx_pos
  rw [mem_weakTypicalSet_iff]
  exact ⟨hpow ▸ Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith),
    hpow ▸ Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)⟩

private lemma mem_weakTypicalSet_map_of_strong {α β : Type*} [Fintype α] [Fintype β]
    (P : PMF α) (hP : ∀ a : α, 0 < P a) {f : α → β} (hf : Function.Surjective f)
    {ξ δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ} (hn : 1 ≤ n)
    (hL : δ * ∑ a : α, Real.logb 2 (1 / (P a).toReal) ≤ ξ)
    (z : Fin n → α) (hz : ∀ a : α, |empiricalFreq z a - (P a).toReal| ≤ δ) :
    (f ∘ z) ∈ weakTypicalSet (P.map f) n ξ := by
  classical
  have hPpos : ∀ a : α, 0 < (P a).toReal := fun a ↦
    ENNReal.toReal_pos (hP a).ne' (P.apply_ne_top a)
  have hPf_pos : ∀ b : β, 0 < P.map f b := fun b ↦ by
    obtain ⟨a, rfl⟩ := hf b; rw [PMF.map_apply]
    exact lt_of_lt_of_le (hP a) ((by simp : P a ≤ if f a = f a then P a else 0).trans
      (le_tsum (fun a' ↦ if f a = f a' then P a' else 0) a))
  have hPf_toReal : ∀ b : β, 0 < (P.map f b).toReal := fun b ↦
    ENNReal.toReal_pos (hPf_pos b).ne' ((P.map f).apply_ne_top b)
  have hlog_nn : ∀ b : β, 0 ≤ Real.logb 2 (1 / (P.map f b).toReal) := fun b ↦
    Real.logb_nonneg one_lt_two (one_le_one_div (hPf_toReal b)
      ((ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ b)).trans_eq ENNReal.toReal_one))
  refine mem_weakTypicalSet_of_abs_le (P.map f) hPf_pos hn (f ∘ z) ?_
  have hmap : ∀ b : β, (P.map f b).toReal =
      ∑ a ∈ Finset.univ.filter (fun a ↦ f a = b), (P a).toReal := fun b ↦ by
    rw [PMF.map_apply, tsum_fintype, show ∑ a : α, (if b = f a then P a else 0) =
        ∑ a ∈ Finset.univ.filter (fun a ↦ f a = b), P a by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun a _ ↦ by simp [eq_comm],
      ENNReal.toReal_sum (fun _ _ ↦ P.apply_ne_top _)]
  have hfreq : ∀ b : β, empiricalFreq (f ∘ z) b =
      ∑ a ∈ Finset.univ.filter (fun a ↦ f a = b), empiricalFreq z a := fun b ↦ by
    simp_rw [empiricalFreq_apply, ← Finset.sum_div]; congr 1; norm_cast
    rw [Finset.card_eq_sum_card_fiberwise (f := z)
      (s := Finset.univ.filter fun i : Fin n ↦ (f ∘ z) i = b)
      (t := Finset.univ.filter fun a : α ↦ f a = b)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rw [h, (Finset.mem_filter.mp ha).2], h⟩⟩
  have hlog_le : ∀ b : β, ∀ a ∈ Finset.univ.filter (fun a : α ↦ f a = b),
      Real.logb 2 (1 / (P.map f b).toReal) ≤ Real.logb 2 (1 / (P a).toReal) := fun b a ha ↦ by
    have hfa : b = f a := (Finset.mem_filter.mp ha).2.symm
    have hle : (P a).toReal ≤ (P.map f b).toReal :=
      ENNReal.toReal_mono ((P.map f).apply_ne_top b) <| by
        rw [PMF.map_apply]
        exact (by simp [hfa] : P a ≤ if b = f a then P a else 0).trans
          (le_tsum (fun a' ↦ if b = f a' then P a' else 0) a)
    exact Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr (hPf_toReal b))
      (one_div_le_one_div_of_le (hPpos a) hle)
  calc
    ∑ b : β, |empiricalFreq (f ∘ z) b - (P.map f b).toReal| *
        Real.logb 2 (1 / (P.map f b).toReal)
      = ∑ b : β, |∑ a ∈ Finset.univ.filter (fun a ↦ f a = b),
          (empiricalFreq z a - (P a).toReal)| * Real.logb 2 (1 / (P.map f b).toReal) :=
        Finset.sum_congr rfl fun b _ ↦ by rw [hmap b, hfreq b, Finset.sum_sub_distrib]
    _ ≤ ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a ↦ f a = b),
          |empiricalFreq z a - (P a).toReal| * Real.logb 2 (1 / (P.map f b).toReal) :=
        Finset.sum_le_sum fun b _ ↦ by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hlog_nn b)
    _ ≤ ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a ↦ f a = b),
          δ * Real.logb 2 (1 / (P a).toReal) :=
        Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun a ha ↦
          mul_le_mul (hz a) (hlog_le b a ha) (hlog_nn b) hδ
    _ = δ * ∑ a : α, Real.logb 2 (1 / (P a).toReal) := by
        rw [Finset.sum_fiberwise (Finset.univ : Finset α) f
          (fun a ↦ δ * Real.logb 2 (1 / (P a).toReal)), Finset.mul_sum]
    _ ≤ ξ := hL

/-- **Proposition 1 (single-alphabet form, eq. (7))**: for any positive finite `PMF Q`,
$\xi > 0$, and $n \ge 1$, the `Q^n`-probability of `weakTypicalSet Q n ξ` is at least
$1 - (n + 1)^{|\alpha|} \cdot 2^{-n \xi^2 / (2 \ln 2 (\sum_a \log_2(1 / Q(a)))^2)}$. -/
theorem prop1_typical_prob_ge {α : Type*} [Fintype α] (Q : PMF α)
    (hQ : ∀ a : α, 0 < Q a) {ξ : ℝ} (hξ : 0 < ξ) {n : ℕ} (hn : 1 ≤ n) :
    1 - ((n + 1 : ℝ) ^ Fintype.card α) *
        (2 : ℝ) ^ (-(n : ℝ) * (ξ ^ 2 / (2 * Real.log 2 *
          (∑ a : α, Real.logb 2 (1 / (Q a).toReal)) ^ 2))) ≤
      ∑ x ∈ weakTypicalSet Q n ξ, (PMF.pi (fun _ : Fin n ↦ Q) x).toReal := by
  have _ : Nonempty α := pmf_nonempty_of_exists Q
  by_cases hcard : Fintype.card α ≤ 1
  · rw [weakTypicalSet_eq_univ_of_card_le_one Q hcard hξ n, PMF.sum_toReal_eq_one]
    exact sub_le_self _ (by positivity)
  · obtain ⟨hlog_pos, hL_pos⟩ := pmf_logb_inv_pos_of_two_le_card Q hQ (by omega)
    let L : ℝ := ∑ a : α, Real.logb 2 (1 / (Q a).toReal)
    let δ : ℝ := ξ / L
    have hmain := typical_prob_ge_of_strongTypical_subset Q (div_pos hξ hL_pos) hn
      (weakTypicalSet Q n ξ) fun x hx ↦ mem_weakTypicalSet_of_abs_le Q hQ hn x <| by
        calc
          ∑ a : α, |empiricalFreq x a - (Q a).toReal| * Real.logb 2 (1 / (Q a).toReal)
            ≤ ∑ a : α, δ * Real.logb 2 (1 / (Q a).toReal) :=
              Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hx a) (hlog_pos a).le
          _ = ξ := by rw [← Finset.mul_sum]; exact div_mul_cancel₀ ξ hL_pos.ne'
    rwa [show δ ^ 2 / (2 * Real.log 2) = ξ ^ 2 / (2 * Real.log 2 * L ^ 2) by
      dsimp only [δ]; ring] at hmain

/-- **Proposition 1 (eq. (7))**: marginal typicality probability lower bound for
$P_X = P_{XY} \circ \mathrm{fst}$. -/
theorem prop1_marginal_typical_prob_ge {X Y : Type*} [Fintype X]
    (P : PMF (X × Y)) (hP : ∀ z : X × Y, 0 < P z) {ξ : ℝ} (hξ : 0 < ξ) {n : ℕ} (hn : 1 ≤ n) :
    1 - ((n + 1 : ℝ) ^ Fintype.card X) *
        (2 : ℝ) ^ (-(n : ℝ) * (ξ ^ 2 / (2 * Real.log 2 *
          (∑ a : X, Real.logb 2 (1 / ((P.map Prod.fst) a).toReal)) ^ 2))) ≤
      ∑ x ∈ weakTypicalSet (P.map Prod.fst) n ξ,
        (PMF.pi (fun _ : Fin n ↦ P.map Prod.fst) x).toReal := by
  obtain ⟨⟨_, b₀⟩⟩ := pmf_nonempty_of_exists P
  refine prop1_typical_prob_ge (P.map Prod.fst) (fun a ↦ ?_) hξ hn
  rw [PMF.map_fst_apply]
  exact lt_of_lt_of_le (hP (a, b₀)) (le_tsum (fun b ↦ P (a, b)) b₀)

private lemma weakJointTypicalSet_sum_eq_one_of_card_le_one {X Y : Type*}
    [Fintype X] [Fintype Y] (P : PMF (X × Y)) (hcard : Fintype.card (X × Y) ≤ 1)
    {ξ : ℝ} (hξ : 0 < ξ) (n : ℕ) :
    ∑ z ∈ weakJointTypicalSet P n ξ,
        (PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (z.1 i, z.2 i))).toReal = 1 := by
  have _ : Subsingleton (X × Y) := Fintype.card_le_one_iff_subsingleton.mp hcard
  obtain ⟨z₀, hPpure⟩ := pmf_eq_pure_of_subsingleton P
  have hsubX : Subsingleton X :=
    ⟨fun a₁ a₂ ↦ (Prod.ext_iff.mp (Subsingleton.elim (a₁, z₀.2) (a₂, z₀.2))).1⟩
  have hsubY : Subsingleton Y :=
    ⟨fun b₁ b₂ ↦ (Prod.ext_iff.mp (Subsingleton.elim (z₀.1, b₁) (z₀.1, b₂))).2⟩
  have hXuniv := weakTypicalSet_eq_univ_of_card_le_one (P.map Prod.fst)
    (Fintype.card_le_one_iff_subsingleton.mpr hsubX) hξ n
  have hYuniv := weakTypicalSet_eq_univ_of_card_le_one (P.map Prod.snd)
    (Fintype.card_le_one_iff_subsingleton.mpr hsubY) hξ n
  have hWuniv : weakJointTypicalSet P n ξ = Finset.univ := by
    ext ⟨x, y⟩
    simp only [mem_weakJointTypicalSet_iff, hXuniv, hYuniv, Finset.mem_univ, true_and, iff_true]
    rw [show (fun i ↦ (x i, y i)) = fun _ ↦ z₀ from funext fun _ ↦ Subsingleton.elim _ _,
      hPpure, pmfBitEntropy_pure, zero_add, zero_sub, PMF.pi_apply]
    simp only [PMF.pure_apply_self, Finset.prod_const_one, ENNReal.toReal_one]
    exact ⟨Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by nlinarith),
      Real.one_le_rpow one_le_two (by nlinarith)⟩
  let e : (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) :=
    ⟨fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2), fun p i ↦ (p.1 i, p.2 i),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hWuniv, ← Finset.sum_equiv e (s := Finset.univ) (t := Finset.univ) (fun _ ↦ by simp)
    (fun _ _ ↦ rfl)]
  exact PMF.sum_toReal_eq_one _

/-- **Proposition 1 (eq. (8))**: joint typicality probability lower bound for
`weakJointTypicalSet P n ξ`. -/
theorem prop1_joint_typical_prob_ge {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (hP : ∀ z : X × Y, 0 < P z) {ξ : ℝ} (hξ : 0 < ξ) {n : ℕ} (hn : 1 ≤ n) :
    1 - ((n + 1 : ℝ) ^ (Fintype.card X * Fintype.card Y)) *
        (2 : ℝ) ^ (-(n : ℝ) * (ξ ^ 2 / (2 * Real.log 2 *
          (∑ z : X × Y, Real.logb 2 (1 / (P z).toReal)) ^ 2))) ≤
      ∑ z ∈ weakJointTypicalSet P n ξ,
        (PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (z.1 i, z.2 i))).toReal := by
  classical
  have _ : Nonempty (X × Y) := pmf_nonempty_of_exists P
  by_cases hcard : Fintype.card (X × Y) ≤ 1
  · rw [weakJointTypicalSet_sum_eq_one_of_card_le_one P hcard hξ n]
    exact sub_le_self _ (by positivity)
  · obtain ⟨hlog_pos, hL_pos⟩ := pmf_logb_inv_pos_of_two_le_card P hP (by omega)
    let e : (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) :=
      ⟨fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2), fun p i ↦ (p.1 i, p.2 i),
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    let T : Finset (Fin n → X × Y) := Finset.univ.filter fun z ↦ e z ∈ weakJointTypicalSet P n ξ
    have hsum_eq : ∑ z ∈ T, (PMF.pi (fun _ : Fin n ↦ P) z).toReal =
        ∑ p ∈ weakJointTypicalSet P n ξ,
          (PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (p.1 i, p.2 i))).toReal :=
      Finset.sum_equiv e (fun z ↦ by simp [T]) (fun _ _ ↦ rfl)
    rw [← hsum_eq, ← Fintype.card_prod]
    let L : ℝ := ∑ z : X × Y, Real.logb 2 (1 / (P z).toReal)
    let δ : ℝ := ξ / L
    have hδ_pos : 0 < δ := div_pos hξ hL_pos
    have hL_eq : δ * L = ξ := div_mul_cancel₀ ξ hL_pos.ne'
    obtain ⟨⟨a₀, b₀⟩⟩ := pmf_nonempty_of_exists P
    have hmain := typical_prob_ge_of_strongTypical_subset P hδ_pos hn T fun z hz ↦ by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [e]; rw [mem_weakJointTypicalSet_iff]
      have hxy : z ∈ weakTypicalSet P n ξ := mem_weakTypicalSet_of_abs_le P hP hn z <|
        (Finset.sum_le_sum fun ab _ ↦ mul_le_mul_of_nonneg_right (hz ab)
          (hlog_pos ab).le).trans_eq (by rw [← Finset.mul_sum]; exact hL_eq)
      rw [mem_weakTypicalSet_iff] at hxy
      exact ⟨mem_weakTypicalSet_map_of_strong (f := Prod.fst) P hP (fun a ↦ ⟨(a, b₀), rfl⟩)
          hδ_pos.le hn hL_eq.le z hz,
        mem_weakTypicalSet_map_of_strong (f := Prod.snd) P hP (fun b ↦ ⟨(a₀, b), rfl⟩)
          hδ_pos.le hn hL_eq.le z hz, hxy⟩
    rwa [show δ ^ 2 / (2 * Real.log 2) = ξ ^ 2 / (2 * Real.log 2 * L ^ 2) by
      dsimp only [δ]; ring] at hmain

private lemma eventually_pow_add_one_mul_rpow_two_le (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((n + 1 : ℝ) ^ d) * (2 : ℝ) ^ (-(n : ℝ) * r) ≤ (2 : ℝ) ^ (-(n : ℝ) * (r / 2)) := by
  have hc : 0 < (r / 2) * Real.log 2 := mul_pos (half_pos hr) (Real.log_pos (by norm_num))
  have ht : Filter.Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) * ((r / 2) * Real.log 2)) ^ d *
      Real.exp (-(((n : ℝ) + 1) * ((r / 2) * Real.log 2)))) Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
      ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const
        hc)
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ d) * (2 : ℝ) ^ (-(n : ℝ) * (r / 2)))
      Filter.atTop (nhds 0) := by
    have ht' := ht.mul_const ((((r / 2) * Real.log 2) ^ d * Real.exp (-((r / 2) * Real.log 2)))⁻¹)
    rw [zero_mul] at ht'
    refine ht'.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    have hexp : Real.exp (-(((n : ℝ) + 1) * ((r / 2) * Real.log 2))) =
        (2 : ℝ) ^ (-(n : ℝ) * (r / 2)) * Real.exp (-((r / 2) * Real.log 2)) := by
      rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_add]; congr 1; ring
    rw [mul_pow, hexp]
    field_simp [(pow_pos hc d).ne', (Real.exp_pos _).ne']
  filter_upwards [hdiv.eventually (ge_mem_nhds zero_lt_one)] with n hn
  rw [show (2 : ℝ) ^ (-(n : ℝ) * r) =
      (2 : ℝ) ^ (-(n : ℝ) * (r / 2)) * (2 : ℝ) ^ (-(n : ℝ) * (r / 2)) by
    rw [← Real.rpow_add zero_lt_two]; congr 1; ring, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hn
    (Real.rpow_pos_of_pos zero_lt_two _).le).trans_eq (one_mul _)

private lemma eventually_one_sub_exp_of_poly_exp {d : ℕ} {L ξ : ℝ} (hL : 0 < L) (hξ : 0 < ξ)
    {p : ℕ → ℝ} (hp : ∀ {n : ℕ}, 1 ≤ n →
      1 - ((n + 1 : ℝ) ^ d) * (2 : ℝ) ^ (-(n : ℝ) * (ξ ^ 2 / (2 * Real.log 2 * L ^ 2))) ≤ p n) :
    ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop, 1 - (2 : ℝ) ^ (-(n : ℝ) * c) ≤ p n := by
  let r : ℝ := ξ ^ 2 / (2 * Real.log 2 * L ^ 2)
  have hr_pos : 0 < r := div_pos (sq_pos_of_pos hξ)
    (mul_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (sq_pos_of_pos hL))
  refine ⟨r / 2, half_pos hr_pos, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1,
    eventually_pow_add_one_mul_rpow_two_le d hr_pos] with n hn htail
  have hprop := hp hn; linarith

/-- Convenience exponential-tail corollary of Proposition 1 (eq. (7)) for `weakTypicalSet`. -/
theorem eventually_weakTypicalSet_prob_ge_one_sub_exp {X : Type*} [Fintype X]
    (P : PMF X) (hP : ∀ a : X, 0 < P a) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop,
      1 - (2 : ℝ) ^ (-(n : ℝ) * c) ≤
        ∑ x ∈ weakTypicalSet P n ξ, (PMF.pi (fun _ : Fin n ↦ P) x).toReal := by
  by_cases hcard : Fintype.card X ≤ 1
  · refine ⟨1, one_pos, Filter.Eventually.of_forall fun n ↦ ?_⟩
    rw [weakTypicalSet_eq_univ_of_card_le_one P hcard hξ n, PMF.sum_toReal_eq_one]
    linarith [Real.rpow_pos_of_pos zero_lt_two (-(n : ℝ) * 1)]
  · obtain ⟨_, hL_pos⟩ := pmf_logb_inv_pos_of_two_le_card P hP (by omega)
    exact eventually_one_sub_exp_of_poly_exp hL_pos hξ fun hn ↦ prop1_typical_prob_ge P hP hξ hn

/-- Convenience exponential-tail corollary of Proposition 1 (eq. (8)) for
`weakJointTypicalSet`. -/
theorem eventually_weakJointTypicalSet_prob_ge_one_sub_exp {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (hP : ∀ z : X × Y, 0 < P z) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop,
      1 - (2 : ℝ) ^ (-(n : ℝ) * c) ≤
        ∑ z ∈ weakJointTypicalSet P n ξ,
          (PMF.pi (fun _ : Fin n ↦ P) (fun i ↦ (z.1 i, z.2 i))).toReal := by
  by_cases hcard : Fintype.card (X × Y) ≤ 1
  · refine ⟨1, one_pos, Filter.Eventually.of_forall fun n ↦ ?_⟩
    rw [weakJointTypicalSet_sum_eq_one_of_card_le_one P hcard hξ n]
    linarith [Real.rpow_pos_of_pos zero_lt_two (-(n : ℝ) * 1)]
  · obtain ⟨_, hL_pos⟩ := pmf_logb_inv_pos_of_two_le_card P hP (by omega)
    exact eventually_one_sub_exp_of_poly_exp hL_pos hξ fun hn ↦
      prop1_joint_typical_prob_ge P hP hξ hn

end PropositionOne

/-! ### Regular-subset finite fiber partition -/

section RegularFiberPartition

/-- Assigns each `x ∈ T` whose `key`-fiber index `idx` lies in the largest multiple of `M`
below `|(T ∩ key⁻¹(key x))|` to `some ⟨idx % M, _⟩`, discarding at most `M - 1` remainder
elements per fiber (`none`). -/
def regularFiberAssign {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    (T : Finset α) (key : α → κ) (M : ℕ) (x : α) : Option (Fin M) :=
  if hM : 0 < M then
    if hx : x ∈ T then
      let fib := T.filter fun y ↦ key y = key x
      let idx := (Fintype.equivFin ↥fib ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩).val
      if idx < (fib.card / M) * M then some ⟨idx % M, Nat.mod_lt _ hM⟩ else none
    else none
  else none

/-- Definitional unfolding of `regularFiberAssign`. -/
lemma regularFiberAssign_def {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    (T : Finset α) (key : α → κ) (M : ℕ) (x : α) :
    regularFiberAssign T key M x = if hM : 0 < M then if hx : x ∈ T then
        let fib := T.filter fun y ↦ key y = key x
        let idx := (Fintype.equivFin ↥fib ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩).val
        if idx < (fib.card / M) * M then some ⟨idx % M, Nat.mod_lt _ hM⟩ else none
      else none else none := by
  rw [regularFiberAssign]

/-- The subset of `T` retained by `regularFiberAssign`. -/
def regularFiberKeep {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    (T : Finset α) (key : α → κ) (M : ℕ) : Finset α :=
  T.filter fun x ↦ (regularFiberAssign T key M x).isSome

/-- Definitional unfolding of `regularFiberKeep`. -/
lemma regularFiberKeep_def {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    (T : Finset α) (key : α → κ) (M : ℕ) :
    regularFiberKeep T key M = T.filter fun x ↦ (regularFiberAssign T key M x).isSome := by
  rw [regularFiberKeep]

/-- Membership characterization for `regularFiberKeep`. -/
@[simp] theorem mem_regularFiberKeep_iff {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    {T : Finset α} {key : α → κ} {M : ℕ} {x : α} :
    x ∈ regularFiberKeep T key M ↔ x ∈ T ∧ (regularFiberAssign T key M x).isSome := by
  rw [regularFiberKeep_def, Finset.mem_filter]

/-- `regularFiberKeep T key M` is a subset of `T`. -/
theorem regularFiberKeep_subset {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    (T : Finset α) (key : α → κ) (M : ℕ) :
    regularFiberKeep T key M ⊆ T := by
  rw [regularFiberKeep_def]; exact Finset.filter_subset _ _

private lemma equivFin_val_congr {α : Type*}
    {s t : Finset α} (hst : s = t) {x : α} (hxs : x ∈ s) (hxt : x ∈ t) :
    (Fintype.equivFin ↥s ⟨x, hxs⟩).val = (Fintype.equivFin ↥t ⟨x, hxt⟩).val := by
  subst hst; rfl

private lemma regularFiberAssign_on_fiber {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    {T : Finset α} {key : α → κ} {M : ℕ} (hM : 0 < M)
    {c : κ} {x : α} (hx : x ∈ T.filter fun y ↦ key y = c) :
    regularFiberAssign T key M x =
      let fib := T.filter fun y ↦ key y = c
      let idx := (Fintype.equivFin ↥fib ⟨x, hx⟩).val
      if idx < (fib.card / M) * M then some ⟨idx % M, Nat.mod_lt _ hM⟩ else none := by
  have hxT : x ∈ T := (Finset.mem_filter.mp hx).1
  have hfib_eq : (T.filter fun y ↦ key y = key x) = T.filter fun y ↦ key y = c := by
    ext y; simp [(Finset.mem_filter.mp hx).2]
  have hcard : (T.filter fun y ↦ key y = key x).card = (T.filter fun y ↦ key y = c).card :=
    congrArg Finset.card hfib_eq
  rw [regularFiberAssign_def]; split_ifs; dsimp only
  rw [equivFin_val_congr hfib_eq (Finset.mem_filter.mpr ⟨hxT, rfl⟩) hx, hcard]

/-- Within each fiber `T.filter (fun x ↦ key x = c)`, each bin `j : Fin M` receives exactly
`(T.filter (fun x ↦ key x = c)).card / M` elements. -/
theorem card_filter_regularFiberAssign_eq {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    (T : Finset α) (key : α → κ) {M : ℕ} (hM : 1 ≤ M) (c : κ) (j : Fin M) :
    ((T.filter fun x ↦ key x = c).filter fun x ↦
        regularFiberAssign T key M x = some j).card =
      (T.filter fun x ↦ key x = c).card / M := by
  set fib := T.filter fun x ↦ key x = c
  let q := fib.card / M
  let B := fib.filter fun x ↦ regularFiberAssign T key M x = some j
  have hqM : q * M ≤ fib.card := Nat.div_mul_le_self _ _
  have hcard_fib : Fintype.card ↥fib = fib.card := Fintype.card_coe fib
  have hlt_mul : ∀ t : Fin q, t.val * M + j.val < q * M := fun t ↦
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
      (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right M t.isLt)
  let toFun : Fin q → ↥B := fun t ↦
    let idxFin : Fin (Fintype.card ↥fib) :=
      ⟨t.val * M + j.val, (hlt_mul t).trans_le (hqM.trans_eq hcard_fib.symm)⟩
    let y : ↥fib := (Fintype.equivFin ↥fib).symm idxFin
    ⟨y.1, Finset.mem_filter.mpr ⟨y.2, by
      rw [regularFiberAssign_on_fiber (by omega : 0 < M) y.2]; dsimp only
      have hidx : (Fintype.equivFin ↥fib y).val = t.val * M + j.val :=
        congrArg Fin.val ((Fintype.equivFin ↥fib).apply_symm_apply idxFin)
      rw [hidx, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hlt_mul t)))]
      congr 1; ext; simp [Nat.add_mod, Nat.mod_eq_of_lt j.isLt]⟩⟩
  have hbij : Function.Bijective toFun := by
    refine ⟨fun t₁ t₂ ht ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hsub : (Fintype.equivFin ↥fib).symm
            ⟨t₁.val * M + j.val, (hlt_mul t₁).trans_le (hqM.trans_eq hcard_fib.symm)⟩ =
          (Fintype.equivFin ↥fib).symm
            ⟨t₂.val * M + j.val, (hlt_mul t₂).trans_le (hqM.trans_eq hcard_fib.symm)⟩ :=
        Subtype.ext (congrArg Subtype.val ht : (toFun t₁).1 = (toFun t₂).1)
      exact Fin.ext (Nat.mul_right_cancel (by omega : 0 < M)
        (add_right_cancel (congrArg Fin.val ((Fintype.equivFin ↥fib).symm.injective hsub))))
    · have hxfib : x ∈ fib := (Finset.mem_filter.mp hx).1
      have hxAssign : regularFiberAssign T key M x = some j := (Finset.mem_filter.mp hx).2
      rw [regularFiberAssign_on_fiber (by omega : 0 < M) hxfib] at hxAssign
      dsimp only at hxAssign; split_ifs at hxAssign with hlt
      · let k := (Fintype.equivFin ↥fib ⟨x, hxfib⟩).val
        have hk_mod : k % M = j.val := congrArg Fin.val (Option.some.inj hxAssign)
        refine ⟨⟨k / M, (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr hlt⟩, Subtype.ext ?_⟩
        have hdiv : (k / M) * M + j.val = k := by
          rw [← hk_mod, mul_comm]; exact Nat.div_add_mod k M
        dsimp only [toFun]
        rw [show (⟨(k / M) * M + j.val,
              hdiv.symm ▸ (Fintype.equivFin ↥fib ⟨x, hxfib⟩).isLt⟩ :
            Fin (Fintype.card ↥fib)) = Fintype.equivFin ↥fib ⟨x, hxfib⟩ from Fin.ext hdiv,
          (Fintype.equivFin ↥fib).symm_apply_apply]
  simpa [Fintype.card_fin, Fintype.card_coe] using (Fintype.card_of_bijective hbij).symm

private lemma card_fiber_inter_regularFiberKeep {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    (T : Finset α) (key : α → κ) {M : ℕ} (hM : 1 ≤ M) (c : κ) :
    ((T.filter fun x ↦ key x = c) ∩ regularFiberKeep T key M).card =
      M * ((T.filter fun x ↦ key x = c).card / M) := by
  set fib := T.filter fun x ↦ key x = c
  have hkeep_eq : fib ∩ regularFiberKeep T key M = Finset.univ.biUnion fun j : Fin M ↦
      fib.filter fun x ↦ regularFiberAssign T key M x = some j := by
    ext x; simp only [Finset.mem_inter, mem_regularFiberKeep_iff, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨hf, _, hs⟩ ↦ let ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs; ⟨j, hf, hj⟩,
      fun ⟨_, hf, hj⟩ ↦ ⟨hf, (Finset.mem_filter.mp hf).1, by simp [hj]⟩⟩
  have hdisj : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint
      (fun j : Fin M ↦ fib.filter fun x ↦ regularFiberAssign T key M x = some j) := by
    intro j₁ _ j₂ _ hne; refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rw [Finset.mem_filter] at hx₁ hx₂; exact hne (Option.some.inj (hx₁.2.symm.trans hx₂.2))
  rw [hkeep_eq, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl fun j _ ↦ card_filter_regularFiberAssign_eq T key hM c j,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Every fiber `T.filter (fun x ↦ key x = c)` loses at most `M - 1` (hence at most `M`)
elements when restricted to `regularFiberKeep T key M`, so `(T \ regularFiberKeep T key M).card ≤
Fintype.card κ * M`. -/
theorem card_sdiff_regularFiberKeep_le {α κ : Type*} [DecidableEq α] [Fintype κ] [DecidableEq κ]
    (T : Finset α) (key : α → κ) {M : ℕ} (hM : 1 ≤ M) :
    (T \ regularFiberKeep T key M).card ≤ Fintype.card κ * M := by
  have hpart : T \ regularFiberKeep T key M = Finset.univ.biUnion fun c : κ ↦
      (T.filter fun x ↦ key x = c) \ regularFiberKeep T key M := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_filter]
    exact ⟨fun ⟨hxT, hnx⟩ ↦ ⟨key x, ⟨hxT, rfl⟩, hnx⟩, fun ⟨_, ⟨hxT, _⟩, hnx⟩ ↦ ⟨hxT, hnx⟩⟩
  rw [hpart]
  refine (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun c _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]))
  set fib := T.filter fun x ↦ key x = c
  have := Finset.card_sdiff_add_card_inter fib (regularFiberKeep T key M)
  have hkeep_eq := card_fiber_inter_regularFiberKeep T key hM c
  change (fib ∩ regularFiberKeep T key M).card = M * (fib.card / M) at hkeep_eq
  have := Nat.mod_lt fib.card (by omega : 0 < M)
  have := Nat.div_add_mod fib.card M
  omega

/-- On `regularFiberKeep T key M`, for any projection `proj : κ → σ`, value `s : σ`,
weight `w : α → ℝ` constant on each `key`-fiber within `T`, and bin `j : Fin M`, summing `w` over
bin `j` inside `proj ⁻¹' {s}` equals `1 / M` of the sum over all bins inside `proj ⁻¹' {s}`. -/
theorem sum_regularFiberAssign_eq_div {α κ σ : Type*} [DecidableEq α] [DecidableEq κ]
    [DecidableEq σ] {T : Finset α} {key : α → κ} {M : ℕ} (hM : 1 ≤ M)
    (proj : κ → σ) (s : σ) {w : α → ℝ}
    (hw : ∀ x ∈ T, ∀ y ∈ T, key x = key y → w x = w y) (j : Fin M) :
    (M : ℝ) * ∑ x ∈ regularFiberKeep T key M,
        (if proj (key x) = s ∧ regularFiberAssign T key M x = some j then w x else 0) =
      ∑ x ∈ regularFiberKeep T key M, (if proj (key x) = s then w x else 0) := by
  have hmaps : ∀ x ∈ regularFiberKeep T key M, key x ∈ (regularFiberKeep T key M).image key :=
    fun x hx ↦ Finset.mem_image_of_mem key hx
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
      (fun x ↦ if proj (key x) = s ∧ regularFiberAssign T key M x = some j then w x else 0),
    ← Finset.sum_fiberwise_of_maps_to hmaps
      (fun x ↦ if proj (key x) = s then w x else 0), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  set fib := T.filter fun x ↦ key x = c
  have hfib_eq : (regularFiberKeep T key M).filter (fun x ↦ key x = c) =
      fib ∩ regularFiberKeep T key M := by
    ext x; simp only [Finset.mem_filter, Finset.mem_inter, mem_regularFiberKeep_iff, fib]; tauto
  rw [hfib_eq]
  by_cases hc : proj c = s
  · rcases (fib ∩ regularFiberKeep T key M).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · simp [hemp]
    · have hconst : ∀ x ∈ fib ∩ regularFiberKeep T key M, proj (key x) = s ∧ w x = w x₀ :=
        fun x hx ↦ by
          have hxfib := (Finset.mem_inter.mp hx).1
          have hx₀fib := (Finset.mem_inter.mp hx₀).1
          exact ⟨(Finset.mem_filter.mp hxfib).2.symm ▸ hc,
            hw x (Finset.mem_filter.mp hxfib).1 x₀ (Finset.mem_filter.mp hx₀fib).1
              ((Finset.mem_filter.mp hxfib).2.trans (Finset.mem_filter.mp hx₀fib).2.symm)⟩
      have hbin_eq : (fib ∩ regularFiberKeep T key M).filter
          (fun x ↦ regularFiberAssign T key M x = some j) =
          fib.filter (fun x ↦ regularFiberAssign T key M x = some j) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_inter, mem_regularFiberKeep_iff]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩,
          fun ⟨h1, h3⟩ ↦ ⟨⟨h1, (Finset.mem_filter.mp h1).1, by simp [h3]⟩, h3⟩⟩
      have h1 : (∑ x ∈ fib ∩ regularFiberKeep T key M,
            if proj (key x) = s ∧ regularFiberAssign T key M x = some j then w x else 0) =
          ∑ x ∈ fib ∩ regularFiberKeep T key M,
            if regularFiberAssign T key M x = some j then w x₀ else 0 :=
        Finset.sum_congr rfl fun x hx ↦ by obtain ⟨hp, hw_eq⟩ := hconst x hx; simp [hp, hw_eq]
      have h2 : (∑ x ∈ fib ∩ regularFiberKeep T key M, if proj (key x) = s then w x else 0) =
          ∑ _x ∈ fib ∩ regularFiberKeep T key M, w x₀ :=
        Finset.sum_congr rfl fun x hx ↦ by
          obtain ⟨hp, hw_eq⟩ := hconst x hx
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp)), hw_eq]
      rw [h1, ← Finset.sum_filter, hbin_eq, Finset.sum_const, nsmul_eq_mul,
        card_filter_regularFiberAssign_eq T key hM c j, h2, Finset.sum_const, nsmul_eq_mul,
        card_fiber_inter_regularFiberKeep T key hM c, Nat.cast_mul]; ring
  · rw [Finset.sum_eq_zero fun x hx ↦ by
        simp [(Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2, hc],
      Finset.sum_eq_zero fun x hx ↦ by
        simp [(Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2, hc], mul_zero]

end RegularFiberPartition

end Papers.arxiv_1008_2122

end
