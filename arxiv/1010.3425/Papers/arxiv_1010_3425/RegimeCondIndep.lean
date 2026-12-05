module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: A. Philip Dawid and Vanessa Didelez,
"Identifying the consequences of dynamic treatment strategies: A decision-theoretic overview",
Statistics Surveys 4 (2010), 184-231, DOI: 10.1214/10-SS081, arXiv:1010.3425 (v1),
https://arxiv.org/abs/1010.3425. Original paper copyright (c) 2010 A. Philip Dawid and
Vanessa Didelez, licensed under Creative Commons Attribution 3.0 Unported (CC BY 3.0)
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Probability.GraphicalModel.BayesianNetwork

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Decision-Theoretic Two-Regime Lift and Dawid's Semi-Graphoid

Formalization of Dawid's decision-theoretic conditional independence across observational and
interventional regimes via equal-weight binary mixtures on `Option V` from `arXiv:1010.3425v1`
(Sections 1.1, 3, and 5.2), proved under standard Lean axioms.

## Main declarations

- **Two-regime lift and Dawid semi-graphoid**: `regimeOptionSpace`, `regimeOptionPiEquiv`,
  `twoRegimeDist`, `isProbDist_twoRegimeDist`, `dawidCondIndep`, `isSemiGraphoid_dawidCondIndep`.
- **Regime conditional independence predicates and bridges**: `WithinRegimeCondIndep`,
  `AllRegimesCondIndep`, `CrossRegimeIndep`, `JointRegimeCondIndep`,
  `configCondIndep_iff_indicator_cylinderMarginal`, `crossRegimeIndep_iff_eq_of_pos`,
  `crossRegimeIndep_iff_mul_eq`, `crossRegimeIndep_iff_dawidCondIndep`,
  `allRegimesCondIndep_iff_dawidCondIndep`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:language}`, `\label{sec:regimes}`: `regimeOptionSpace`, `twoRegimeDist`,
  `dawidCondIndep`, `isSemiGraphoid_dawidCondIndep`, `WithinRegimeCondIndep`,
  `AllRegimesCondIndep`.
- `\label{def:expgen}`, `\label{eq:as}`: `CrossRegimeIndep`,
  `JointRegimeCondIndep`, `crossRegimeIndep_iff_eq_of_pos`, `crossRegimeIndep_iff_mul_eq`,
  `crossRegimeIndep_iff_dawidCondIndep`, `allRegimesCondIndep_iff_dawidCondIndep`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph MeasureTheory ProbabilityTheory Relation TauCeti.Probability
open scoped BigOperators ENNReal

/-! ### 1. Two-Regime Lift on `Option V` and Dawid's Semi-Graphoid -/
section TwoRegimeLift
universe u
variable {V : Type*} {α : V → Type u} {S : Type*}
/-- Coordinate state space on `Option V` extending `α` by `ULift.{u} Bool` at `none`. -/
def regimeOptionSpace (α : V → Type u) : Option V → Type u
  | none => ULift.{u} Bool
  | some v => α v
/-- Evaluation of `regimeOptionSpace` at the regime node `none`. -/
@[simp, grind =] lemma regimeOptionSpace_none (α : V → Type u) :
    regimeOptionSpace α none = ULift.{u} Bool := rfl
/-- Evaluation of `regimeOptionSpace` at a domain variable `some v`. -/
@[simp, grind =] lemma regimeOptionSpace_some (α : V → Type u) (v : V) :
    regimeOptionSpace α (some v) = α v := rfl
/-- Finite state-space instance on `regimeOptionSpace α u` when every `α v` is finite. -/
instance instFintypeRegimeOptionSpace [∀ v, Fintype (α v)] :
    ∀ u : Option V, Fintype (regimeOptionSpace α u)
  | none => inferInstanceAs (Fintype (ULift.{u} Bool))
  | some v => inferInstanceAs (Fintype (α v))
/-- Nonemptiness instance on `regimeOptionSpace α u` when every `α v` is nonempty. -/
instance instNonemptyRegimeOptionSpace [∀ v, Nonempty (α v)] :
    ∀ u : Option V, Nonempty (regimeOptionSpace α u)
  | none => ⟨⟨false⟩⟩
  | some v => inferInstanceAs (Nonempty (α v))
/-- Canonical equivalence splitting a configuration on `Option V` into its boolean regime bit at
`none` and its domain configuration on `V`. -/
def regimeOptionPiEquiv (α : V → Type u) :
    (∀ u : Option V, regimeOptionSpace α u) ≃ Bool × (∀ v : V, α v) where
  toFun w := ((w none).down, fun v ↦ w (some v))
  invFun q | none => ULift.up q.1 | some v => q.2 v
  left_inv w := funext fun u ↦ by cases u <;> rfl
  right_inv _ := rfl
/-- Forward evaluation of `regimeOptionPiEquiv`. -/
@[simp, grind =] lemma regimeOptionPiEquiv_apply (α : V → Type u)
    (w : ∀ u : Option V, regimeOptionSpace α u) :
    regimeOptionPiEquiv α w = ((w none).down, fun v ↦ w (some v)) := rfl
/-- Inverse evaluation of `regimeOptionPiEquiv` at `none`. -/
@[simp, grind =] lemma regimeOptionPiEquiv_symm_none (α : V → Type u) (q : Bool × (∀ v : V, α v)) :
    (regimeOptionPiEquiv α).symm q none = ULift.up q.1 := rfl
/-- Inverse evaluation of `regimeOptionPiEquiv` at `some v`. -/
@[simp, grind =] lemma regimeOptionPiEquiv_symm_some (α : V → Type u) (q : Bool × (∀ v : V, α v))
    (v : V) : (regimeOptionPiEquiv α).symm q (some v) = q.2 v := rfl
/-- Finite product-space instance on `∀ u : Option V, regimeOptionSpace α u` induced from
`Fintype (∀ v, α v)`. -/
noncomputable instance (priority := 900) instFintypePiRegimeOptionSpace [Fintype (∀ v, α v)] :
    Fintype (∀ u : Option V, regimeOptionSpace α u) :=
  Fintype.ofEquiv (Bool × ∀ v, α v) (regimeOptionPiEquiv α).symm
/-- Equal-weight two-regime joint distribution on `Option V` placing mass `1 / 2` on `s₀` when
`w none` is `false` and mass `1 / 2` on `s₁` when `w none` is `true`. -/
noncomputable def twoRegimeDist (p : S → (∀ v, α v) → ℝ) (s₀ s₁ : S)
    (w : ∀ u : Option V, regimeOptionSpace α u) : ℝ :=
  (1 / 2 : ℝ) * p (if (w none).down then s₁ else s₀) (fun v ↦ w (some v))
/-- Definitional unfolding of `twoRegimeDist`. -/
lemma twoRegimeDist_def (p : S → (∀ v, α v) → ℝ) (s₀ s₁ : S) : twoRegimeDist p s₀ s₁ =
    fun w ↦ (1 / 2 : ℝ) * p (if (w none).down then s₁ else s₀) (fun v ↦ w (some v)) := rfl
/-- Pointwise evaluation of `twoRegimeDist`. -/
@[simp, grind =] lemma twoRegimeDist_apply (p : S → (∀ v, α v) → ℝ) (s₀ s₁ : S)
    (w : ∀ u : Option V, regimeOptionSpace α u) : twoRegimeDist p s₀ s₁ w =
      (1 / 2 : ℝ) * p (if (w none).down then s₁ else s₀) (fun v ↦ w (some v)) := rfl
/-- When every `p s` is a probability distribution on `∀ v, α v`, `twoRegimeDist p s₀ s₁` is a
probability distribution on `∀ u : Option V, regimeOptionSpace α u`. -/
theorem isProbDist_twoRegimeDist [Fintype (∀ v, α v)]
    [Fintype (∀ u : Option V, regimeOptionSpace α u)]
    {p : S → (∀ v, α v) → ℝ} (hp : ∀ s, IsProbDist (p s)) (s₀ s₁ : S) :
    IsProbDist (twoRegimeDist p s₀ s₁) := by
  rw [isProbDist_iff]; refine ⟨fun _ ↦ mul_nonneg (by norm_num) ((hp _).nonneg _), ?_⟩
  rw [← (regimeOptionPiEquiv α).symm.sum_comp (twoRegimeDist p s₀ s₁),
    Fintype.sum_prod_type, Fintype.sum_bool]
  have h₁ : (∑ x : ∀ v, α v,
      twoRegimeDist p s₀ s₁ ((regimeOptionPiEquiv α).symm (true, x))) = 1 / 2 := by
    simp only [twoRegimeDist_apply, regimeOptionPiEquiv_symm_none, regimeOptionPiEquiv_symm_some,
      ↓reduceIte, ← Finset.mul_sum]
    change (1 / 2 : ℝ) * ∑ x : ∀ v, α v, p s₁ x = 1 / 2; rw [(hp s₁).sum_eq_one, mul_one]
  have h₀ : (∑ x : ∀ v, α v,
      twoRegimeDist p s₀ s₁ ((regimeOptionPiEquiv α).symm (false, x))) = 1 / 2 := by
    simp only [twoRegimeDist_apply, regimeOptionPiEquiv_symm_none, regimeOptionPiEquiv_symm_some,
      Bool.false_eq_true, ↓reduceIte, ← Finset.mul_sum]
    change (1 / 2 : ℝ) * ∑ x : ∀ v, α v, p s₀ x = 1 / 2; rw [(hp s₀).sum_eq_one, mul_one]
  linarith
/-- Dawid's decision-theoretic conditional independence relation on `Set (Option V)`, requiring
discrete conditional independence under `twoRegimeDist p s₀ s₁` for all `s₀, s₁ : S`. -/
def dawidCondIndep [Fintype (∀ v, α v)] {p : S → (∀ v, α v) → ℝ}
    (hp : ∀ s, IsProbDist (p s)) (X Y Z : Set (Option V)) : Prop :=
  ∀ s₀ s₁ : S, configCondIndep (isProbDist_twoRegimeDist hp s₀ s₁) X Y Z
/-- Definitional unfolding of `dawidCondIndep`. -/
lemma dawidCondIndep_def [Fintype (∀ v, α v)] {p : S → (∀ v, α v) → ℝ}
    (hp : ∀ s, IsProbDist (p s)) (X Y Z : Set (Option V)) : dawidCondIndep hp X Y Z =
      ∀ s₀ s₁ : S, configCondIndep (isProbDist_twoRegimeDist hp s₀ s₁) X Y Z := rfl
/-- Pairwise two-regime characterization of `dawidCondIndep`. -/
@[simp, grind =] lemma dawidCondIndep_iff [Fintype (∀ v, α v)] {p : S → (∀ v, α v) → ℝ}
    {hp : ∀ s, IsProbDist (p s)} {X Y Z : Set (Option V)} : dawidCondIndep hp X Y Z ↔
      ∀ s₀ s₁ : S, configCondIndep (isProbDist_twoRegimeDist hp s₀ s₁) X Y Z := Iff.rfl
/-- Dawid's regime-extended conditional independence `dawidCondIndep hp` satisfies the five
semi-graphoid axioms on `Option V`. -/
theorem isSemiGraphoid_dawidCondIndep [Fintype (∀ v, α v)] {p : S → (∀ v, α v) → ℝ}
    (hp : ∀ s, IsProbDist (p s)) : IsSemiGraphoid (dawidCondIndep hp) :=
  IsSemiGraphoid.forall fun s₀ ↦ IsSemiGraphoid.forall fun s₁ ↦
    isSemiGraphoid_configCondIndep (isProbDist_twoRegimeDist hp s₀ s₁)
end TwoRegimeLift

/-! ### 2. Named Regime Conditional Independence Predicates and Bridges -/
section RegimePredicates
variable {V : Type*} {α : V → Type*} {S : Type*}
/-- Within-regime conditional independence $A \perp B \mid (C ; \sigma = s)$ at regime `s : S`. -/
def WithinRegimeCondIndep [Fintype (∀ v, α v)] {p : S → (∀ v, α v) → ℝ}
    (hp : ∀ s, IsProbDist (p s)) (s : S) (A B C : Set V) : Prop := configCondIndep (hp s) A B C
/-- Definitional unfolding of `WithinRegimeCondIndep`. -/
lemma withinRegimeCondIndep_def [Fintype (∀ v, α v)] {p : S → (∀ v, α v) → ℝ}
    (hp : ∀ s, IsProbDist (p s)) (s : S) (A B C : Set V) :
    WithinRegimeCondIndep hp s A B C = configCondIndep (hp s) A B C := rfl
/-- Characterization of `WithinRegimeCondIndep` via `configCondIndep (hp s)`. -/
@[simp, grind =] lemma withinRegimeCondIndep_iff [Fintype (∀ v, α v)] {p : S → (∀ v, α v) → ℝ}
    {hp : ∀ s, IsProbDist (p s)} {s : S} {A B C : Set V} :
    WithinRegimeCondIndep hp s A B C ↔ configCondIndep (hp s) A B C := Iff.rfl
/-- Uniform within-regime conditional independence $A \perp B \mid (C ; \sigma)$ across all `s`. -/
def AllRegimesCondIndep [Fintype (∀ v, α v)] {p : S → (∀ v, α v) → ℝ}
    (hp : ∀ s, IsProbDist (p s)) (A B C : Set V) : Prop := ∀ s : S, configCondIndep (hp s) A B C
/-- Definitional unfolding of `AllRegimesCondIndep`. -/
lemma allRegimesCondIndep_def [Fintype (∀ v, α v)] {p : S → (∀ v, α v) → ℝ}
    (hp : ∀ s, IsProbDist (p s)) (A B C : Set V) :
    AllRegimesCondIndep hp A B C = ∀ s : S, configCondIndep (hp s) A B C := rfl
/-- Universal regime quantification characterization of `AllRegimesCondIndep`. -/
@[simp, grind =] lemma allRegimesCondIndep_iff [Fintype (∀ v, α v)] {p : S → (∀ v, α v) → ℝ}
    {hp : ∀ s, IsProbDist (p s)} {A B C : Set V} :
    AllRegimesCondIndep hp A B C ↔ ∀ s : S, configCondIndep (hp s) A B C := Iff.rfl
/-- `AllRegimesCondIndep hp` forms a semi-graphoid on `V`. -/
theorem isSemiGraphoid_allRegimesCondIndep [Fintype (∀ v, α v)] {p : S → (∀ v, α v) → ℝ}
    (hp : ∀ s, IsProbDist (p s)) : IsSemiGraphoid (AllRegimesCondIndep hp) :=
  IsSemiGraphoid.forall fun s ↦ isSemiGraphoid_configCondIndep (hp s)
/-- Symmetry of `AllRegimesCondIndep` in its first two vertex-set arguments. -/
@[symm] theorem AllRegimesCondIndep.symm [Fintype (∀ v, α v)] {p : S → (∀ v, α v) → ℝ}
    {hp : ∀ s, IsProbDist (p s)} {A B C : Set V} (h : AllRegimesCondIndep hp A B C) :
    AllRegimesCondIndep hp B A C := (isSemiGraphoid_allRegimesCondIndep hp).symm h
/-- Cross-regime conditional independence $A \perp \sigma \mid C$: there exists a common
specification `q` depending only on `A ∪ C` matching `p(A, C ; s) / p(C ; s)` whenever
`p(C ; s) > 0`. -/
def CrossRegimeIndep [Fintype V] [∀ v, Fintype (α v)] (p : S → (∀ v, α v) → ℝ)
    (A C : Set V) : Prop :=
  ∃ q : (∀ v, α v) → ℝ, DependsOn q (A ∪ C) ∧ ∀ (s : S) (x : ∀ v, α v),
    0 < cylinderMarginal (p s) C x →
      cylinderMarginal (p s) (A ∪ C) x / cylinderMarginal (p s) C x = q x
/-- Definitional unfolding of `CrossRegimeIndep`. -/
lemma crossRegimeIndep_def [Fintype V] [∀ v, Fintype (α v)] (p : S → (∀ v, α v) → ℝ)
    (A C : Set V) : CrossRegimeIndep p A C = (∃ q : (∀ v, α v) → ℝ, DependsOn q (A ∪ C) ∧
      ∀ (s : S) (x : ∀ v, α v), 0 < cylinderMarginal (p s) C x →
        cylinderMarginal (p s) (A ∪ C) x / cylinderMarginal (p s) C x = q x) := rfl
/-- Existential common-kernel characterization of `CrossRegimeIndep`. -/
@[simp, grind =] lemma crossRegimeIndep_iff [Fintype V] [∀ v, Fintype (α v)]
    {p : S → (∀ v, α v) → ℝ} {A C : Set V} : CrossRegimeIndep p A C ↔
      ∃ q : (∀ v, α v) → ℝ, DependsOn q (A ∪ C) ∧ ∀ (s : S) (x : ∀ v, α v),
        0 < cylinderMarginal (p s) C x →
          cylinderMarginal (p s) (A ∪ C) x / cylinderMarginal (p s) C x = q x := Iff.rfl
/-- Joint variable-and-regime conditional independence $A \perp (B, \sigma) \mid C$: there exists
a common specification `q` depending only on `A ∪ C` matching `p(A, B, C ; s) / p(B, C ; s)`
whenever `p(B, C ; s) > 0`. -/
def JointRegimeCondIndep [Fintype V] [∀ v, Fintype (α v)] (p : S → (∀ v, α v) → ℝ)
    (A B C : Set V) : Prop :=
  ∃ q : (∀ v, α v) → ℝ, DependsOn q (A ∪ C) ∧ ∀ (s : S) (x : ∀ v, α v),
    0 < cylinderMarginal (p s) (B ∪ C) x →
      cylinderMarginal (p s) (A ∪ B ∪ C) x / cylinderMarginal (p s) (B ∪ C) x = q x
/-- Definitional unfolding of `JointRegimeCondIndep`. -/
lemma jointRegimeCondIndep_def [Fintype V] [∀ v, Fintype (α v)] (p : S → (∀ v, α v) → ℝ)
    (A B C : Set V) : JointRegimeCondIndep p A B C = (∃ q : (∀ v, α v) → ℝ, DependsOn q (A ∪ C) ∧
      ∀ (s : S) (x : ∀ v, α v), 0 < cylinderMarginal (p s) (B ∪ C) x →
        cylinderMarginal (p s) (A ∪ B ∪ C) x / cylinderMarginal (p s) (B ∪ C) x = q x) := rfl
/-- Existential common-kernel characterization of `JointRegimeCondIndep`. -/
@[simp, grind =] lemma jointRegimeCondIndep_iff [Fintype V] [∀ v, Fintype (α v)]
    {p : S → (∀ v, α v) → ℝ} {A B C : Set V} : JointRegimeCondIndep p A B C ↔
      ∃ q : (∀ v, α v) → ℝ, DependsOn q (A ∪ C) ∧ ∀ (s : S) (x : ∀ v, α v),
        0 < cylinderMarginal (p s) (B ∪ C) x →
          cylinderMarginal (p s) (A ∪ B ∪ C) x / cylinderMarginal (p s) (B ∪ C) x = q x := Iff.rfl
end RegimePredicates

section CylinderHelpers
private lemma inter_indicator_one_apply {X : Type*} (E F : Set X) (x : X) :
    (E ∩ F).indicator (fun _ ↦ (1 : ℝ)) x =
      E.indicator (fun _ ↦ (1 : ℝ)) x * F.indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hE : x ∈ E <;> by_cases hF : x ∈ F <;> simp [hE, hF]

variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)] {S : Type*}
private lemma cylinderMarginal_twoRegimeDist_aux (p : S → (∀ v, α v) → ℝ) (s₀ s₁ : S)
    (φ : (∀ u : Option V, regimeOptionSpace α u) → ℝ) (U : Set (Option V)) [Decidable (none ∈ U)]
    (w : ∀ u : Option V, regimeOptionSpace α u) :
    cylinderMarginal (fun w' ↦ twoRegimeDist p s₀ s₁ w' * φ w') U w =
      (if none ∈ U → false = (w none).down then (1 / 2 : ℝ) * cylinderMarginal
          (fun y ↦ p s₀ y * φ ((regimeOptionPiEquiv α).symm (false, y)))
          (Option.some ⁻¹' U) (fun v ↦ w (some v)) else 0) +
      (if none ∈ U → true = (w none).down then (1 / 2 : ℝ) * cylinderMarginal
          (fun y ↦ p s₁ y * φ ((regimeOptionPiEquiv α).symm (true, y)))
          (Option.some ⁻¹' U) (fun v ↦ w (some v)) else 0) := by
  classical
  set xw : ∀ v, α v := fun v ↦ w (some v)
  have hlhs := cylinderMarginal_eq_sum (fun w' ↦ twoRegimeDist p s₀ s₁ w' * φ w') U w
  have hr₀ := cylinderMarginal_eq_sum
    (fun y ↦ p s₀ y * φ ((regimeOptionPiEquiv α).symm (false, y))) (Option.some ⁻¹' U) xw
  have hr₁ := cylinderMarginal_eq_sum
    (fun y ↦ p s₁ y * φ ((regimeOptionPiEquiv α).symm (true, y))) (Option.some ⁻¹' U) xw
  have hsum := ((regimeOptionPiEquiv α).symm.sum_comp fun w' ↦
    if ∀ u ∈ U, w' u = w u then twoRegimeDist p s₀ s₁ w' * φ w' else 0).symm
  have hcond : ∀ (b : Bool) (y : ∀ v, α v),
      (∀ u ∈ U, (regimeOptionPiEquiv α).symm (b, y) u = w u) ↔
        (none ∈ U → b = (w none).down) ∧ ∀ v ∈ Option.some ⁻¹' U, y v = xw v := fun b y ↦
    ⟨fun h ↦ ⟨fun hn ↦ congrArg ULift.down (h none hn), fun v hv ↦ h (some v) hv⟩,
      fun ⟨hn, hs⟩ u hu ↦ by cases u; exacts [congrArg ULift.up (hn hu), hs _ hu]⟩
  have hbranch : ∀ b : Bool,
      (∑ y : ∀ v, α v, if (none ∈ U → b = (w none).down) ∧ ∀ v ∈ Option.some ⁻¹' U, y v = xw v then
          twoRegimeDist p s₀ s₁ ((regimeOptionPiEquiv α).symm (b, y)) *
            φ ((regimeOptionPiEquiv α).symm (b, y)) else 0) =
      if none ∈ U → b = (w none).down then (1 / 2 : ℝ) * ∑ y : ∀ v, α v,
        if ∀ v ∈ Option.some ⁻¹' U, y v = xw v then
          p (if b then s₁ else s₀) y * φ ((regimeOptionPiEquiv α).symm (b, y)) else 0 else 0 :=
    fun b ↦ by
      by_cases hb : none ∈ U → b = (w none).down
      · rw [ite_eq_left hb, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : ∀ v ∈ Option.some ⁻¹' U, y v = xw v
        · rw [ite_eq_left ⟨hb, hy⟩, ite_eq_left hy]; simp only [twoRegimeDist_apply,
            regimeOptionPiEquiv_symm_none, regimeOptionPiEquiv_symm_some, mul_assoc]; rfl
        · rw [ite_eq_right fun h ↦ hy h.2, ite_eq_right hy, mul_zero]
      · rw [ite_eq_right hb]; exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hb h.1
  refine hlhs.trans (hsum.trans ?_)
  rw [Fintype.sum_prod_type]; simp_rw [hcond]; rw [Fintype.sum_bool, add_comm, hbranch, hbranch]
  have hf : (if none ∈ U → false = (w none).down then (1 / 2 : ℝ) * ∑ y, if ∀ v ∈ Option.some ⁻¹' U,
        y v = xw v then p (if false then s₁ else s₀) y * φ ((regimeOptionPiEquiv α).symm (false, y))
        else 0 else 0) =
      if none ∈ U → false = (w none).down then (1 / 2 : ℝ) * cylinderMarginal
        (fun y ↦ p s₀ y * φ ((regimeOptionPiEquiv α).symm (false, y))) (Option.some ⁻¹' U) xw
      else 0 := ite_congr rfl (fun _ ↦ by simp only [Bool.false_eq_true, ↓reduceIte, ← hr₀])
      (fun _ ↦ rfl)
  have ht : (if none ∈ U → true = (w none).down then (1 / 2 : ℝ) * ∑ y, if ∀ v ∈ Option.some ⁻¹' U,
        y v = xw v then p (if true then s₁ else s₀) y * φ ((regimeOptionPiEquiv α).symm (true, y))
        else 0 else 0) =
      if none ∈ U → true = (w none).down then (1 / 2 : ℝ) * cylinderMarginal
        (fun y ↦ p s₁ y * φ ((regimeOptionPiEquiv α).symm (true, y))) (Option.some ⁻¹' U) xw
      else 0 := ite_congr rfl (fun _ ↦ by simp only [↓reduceIte, ← hr₁]) (fun _ ↦ rfl)
  exact congrArg₂ (· + ·) hf ht
private lemma cylinderMarginal_twoRegimeDist_weighted (p : S → (∀ v, α v) → ℝ) (s₀ s₁ : S)
    (φ : (∀ u : Option V, regimeOptionSpace α u) → ℝ) (T : Set V)
    (w : ∀ u : Option V, regimeOptionSpace α u) :
    cylinderMarginal (fun w' ↦ twoRegimeDist p s₀ s₁ w' * φ w') (Option.some '' T) w =
      (1 / 2 : ℝ) * cylinderMarginal
        (fun y ↦ p s₀ y * φ ((regimeOptionPiEquiv α).symm (false, y))) T (fun v ↦ w (some v)) +
      (1 / 2 : ℝ) * cylinderMarginal
        (fun y ↦ p s₁ y * φ ((regimeOptionPiEquiv α).symm (true, y))) T (fun v ↦ w (some v)) := by
  classical
  rw [cylinderMarginal_twoRegimeDist_aux, Set.preimage_image_eq T (Option.some_injective V)]; simp
private lemma cylinderMarginal_twoRegimeDist_insert_none_weighted (p : S → (∀ v, α v) → ℝ)
    (s₀ s₁ : S) (φ : (∀ u : Option V, regimeOptionSpace α u) → ℝ) (T : Set V)
    (w : ∀ u : Option V, regimeOptionSpace α u) :
    cylinderMarginal (fun w' ↦ twoRegimeDist p s₀ s₁ w' * φ w') ({none} ∪ Option.some '' T) w =
      (1 / 2 : ℝ) * cylinderMarginal
        (fun y ↦ p (if (w none).down then s₁ else s₀) y *
          φ ((regimeOptionPiEquiv α).symm ((w none).down, y))) T (fun v ↦ w (some v)) := by
  classical
  rw [cylinderMarginal_twoRegimeDist_aux]
  have hpre : Option.some ⁻¹' (({none} : Set (Option V)) ∪ Option.some '' T) = T := by ext v; simp
  rw [hpre]; cases (w none).down <;> simp
private lemma cylinderMarginal_twoRegimeDist_some (p : S → (∀ v, α v) → ℝ) (s₀ s₁ : S)
    (T : Set V) (w : ∀ u : Option V, regimeOptionSpace α u) :
    cylinderMarginal (twoRegimeDist p s₀ s₁) (Option.some '' T) w =
      (1 / 2 : ℝ) * cylinderMarginal (p s₀) T (fun v ↦ w (some v)) +
      (1 / 2 : ℝ) * cylinderMarginal (p s₁) T (fun v ↦ w (some v)) := by
  simpa only [mul_one] using cylinderMarginal_twoRegimeDist_weighted p s₀ s₁ (fun _ ↦ 1) T w
private lemma cylinderMarginal_twoRegimeDist_insert_none (p : S → (∀ v, α v) → ℝ) (s₀ s₁ : S)
    (T : Set V) (w : ∀ u : Option V, regimeOptionSpace α u) :
    cylinderMarginal (twoRegimeDist p s₀ s₁) ({none} ∪ Option.some '' T) w =
      (1 / 2 : ℝ) *
        cylinderMarginal (p (if (w none).down then s₁ else s₀)) T (fun v ↦ w (some v)) := by
  simpa only [mul_one] using
    cylinderMarginal_twoRegimeDist_insert_none_weighted p s₀ s₁ (fun _ ↦ 1) T w

private lemma blockSigma_coord_eq_comap_local {W : Type*} [Finite W] {β : W → Type*}
    [∀ w, Finite (β w)] (T : Set W) :
    @blockSigma (∀ w, β w) W β (fun _ ↦ ⊤) (fun w x ↦ x w) T =
      MeasurableSpace.comap (T.domRestrict (π := β)) ⊤ := by
  let _ : ∀ w, MeasurableSpace (β w) := fun _ ↦ ⊤
  have _ : ∀ w, MeasurableSingletonClass (β w) := fun _ ↦ inferInstance
  have _ : ∀ w : T, Finite (β w) := fun _ ↦ inferInstance
  have _ : MeasurableSingletonClass (∀ w : T, β w) := inferInstance
  have _ : DiscreteMeasurableSpace (∀ w : T, β w) := inferInstance
  have hpi : (inferInstance : MeasurableSpace (∀ w : T, β w)) = ⊤ :=
    le_antisymm le_top fun s _ ↦ DiscreteMeasurableSpace.forall_measurableSet s
  rw [blockSigma_eq_comap_restrict, hpi]; rfl
private lemma measurableSet_blockSigma_iff_dependsOn {W : Type*} [Finite W] {β : W → Type*}
    [∀ w, Finite (β w)] {T : Set W} {E : Set (∀ w, β w)} :
    MeasurableSet[@blockSigma (∀ w, β w) W β (fun _ ↦ ⊤) (fun w x ↦ x w) T] E ↔
      DependsOn (E.indicator fun _ ↦ (1 : ℝ)) T := by
  rw [blockSigma_coord_eq_comap_local]; let _ : MeasurableSpace (∀ w : T, β w) := ⊤
  refine ⟨fun ⟨U, _, hU⟩ x y hxy ↦ ?_, fun hdep ↦ ?_⟩
  · have hmem : x ∈ E ↔ y ∈ E := by
      rw [← hU]; simp only [Set.mem_preimage]
      rw [show T.domRestrict x = T.domRestrict y from funext fun w ↦ hxy w.1 w.2]
    by_cases hx : x ∈ E
    exacts [by rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx)],
      by rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx)]]
  · classical
    rcases isEmpty_or_nonempty (∀ w, β w) with _ | hne
    · exact ⟨∅, trivial, Subsingleton.elim _ _⟩
    · let lift : (∀ w : T, β w) → (∀ w, β w) :=
        fun z w ↦ if hw : w ∈ T then z ⟨w, hw⟩ else hne.some w
      refine ⟨lift ⁻¹' E, trivial, Set.ext fun x ↦ ?_⟩; simp only [Set.mem_preimage]
      have heq := hdep (x := lift (T.domRestrict x)) (y := x) fun w hw ↦ by simp [lift, hw]
      by_cases hl : lift (T.domRestrict x) ∈ E <;> by_cases hx : x ∈ E <;>
        simp_all [Set.indicator_of_mem, Set.indicator_of_notMem]
private lemma condExp_configMeasure_ae_eq_local {W : Type*} [Fintype W] {β : W → Type*}
    [∀ w, Fintype (β w)] [Fintype (∀ w, β w)] {p : (∀ w, β w) → ℝ} (hp : IsProbDist p)
    (T : Set W) (f : (∀ w, β w) → ℝ) :
    (configMeasure hp)[f | @blockSigma (∀ w, β w) W β (fun _ ↦ ⊤) (fun w x ↦ x w) T] =ᵐ[
      configMeasure hp]
      fun x ↦ cylinderMarginal (fun y ↦ p y * f y) T x / cylinderMarginal p T x := by
  let _ : MeasurableSpace (∀ w, β w) := ⊤; let _ : MeasurableSpace (∀ w : T, β w) := ⊤
  have hprob : IsProbabilityMeasure (configMeasure hp) := by
    rw [configMeasure_def]; exact PMF.toMeasure.isProbabilityMeasure _
  set g := fun x ↦ cylinderMarginal (fun y ↦ p y * f y) T x / cylinderMarginal p T x
  have hg_meas : Measurable[MeasurableSpace.comap (T.domRestrict (π := β)) ⊤] g := by
    classical
    let lift : (∀ w : T, β w) → (∀ w, β w) :=
      fun z w ↦ if hw : w ∈ T then z ⟨w, hw⟩ else hp.nonempty.some w
    have hfac : g = (g ∘ lift) ∘ T.domRestrict := funext fun x ↦ by
      have hT : ∀ w ∈ T, lift (T.domRestrict x) w = x w := fun w hw ↦ by simp [lift, hw]
      simp only [Function.comp_apply, g, dependsOn_cylinderMarginal _ T hT]
    rw [hfac]; exact fun U _ ↦ ⟨(g ∘ lift) ⁻¹' U, trivial, rfl⟩
  rw [blockSigma_coord_eq_comap_local]
  have hmeas_res : Measurable (T.domRestrict (π := β)) := fun _ _ ↦ trivial
  have hfin : IsFiniteMeasure ((configMeasure hp).trim hmeas_res.comap_le) := inferInstance
  have _ : SigmaFinite ((configMeasure hp).trim hmeas_res.comap_le) := hfin.toSigmaFinite
  have _ : Countable (∀ w : T, β w) := inferInstance
  refine (TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq
    (μ := configMeasure hp) (X := T.domRestrict (π := β)) hmeas_res Integrable.of_finite
    Integrable.of_finite hg_meas.stronglyMeasurable.aestronglyMeasurable fun z ↦ ?_).symm
  classical
  let xz : ∀ w, β w := fun w ↦ if hw : w ∈ T then z ⟨w, hw⟩ else hp.nonempty.some w
  have hxz : ∀ y : ∀ w, β w, T.domRestrict y = z ↔ ∀ w ∈ T, y w = xz w := fun y ↦ by
    simp only [funext_iff, Set.domRestrict_apply, Subtype.forall]
    exact forall₂_congr fun w hw ↦ by simp [xz, hw]
  have hint : ∀ h : (∀ w, β w) → ℝ, ∫ y in T.domRestrict ⁻¹' {z}, h y ∂(configMeasure hp) =
      cylinderMarginal (fun y ↦ p y * h y) T xz := fun h ↦ by
    rw [← integral_indicator (s := T.domRestrict ⁻¹' {z}) trivial, cylinderMarginal_eq_sum,
      configMeasure_def, PMF.integral_eq_sum]
    refine (congrArg (fun i : Fintype (∀ w, β w) ↦ @Finset.sum _ ℝ _ (@Finset.univ _ i) _)
      (Subsingleton.elim _ Pi.instFintype)).trans (Finset.sum_congr rfl fun y _ ↦ ?_)
    rw [hp.toReal_toPMF_apply, smul_eq_mul]; by_cases hy : T.domRestrict y = z
    exacts [by rw [Set.indicator_of_mem (hy : y ∈ T.domRestrict ⁻¹' {z}),
        ite_eq_left ((hxz y).mp hy)],
      by rw [Set.indicator_of_notMem (hy : y ∉ T.domRestrict ⁻¹' {z}), mul_zero,
        ite_eq_right (mt (hxz y).mpr hy)]]
  rw [hint g, hint f]
  have hsub : cylinderMarginal (fun y ↦ p y * g y) T xz = g xz * cylinderMarginal p T xz := by
    rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs with hy
    exacts [by rw [show g y = g xz by simp only [g, dependsOn_cylinderMarginal _ T hy], mul_comm],
      by simp]
  rw [hsub]; dsimp only [g]; by_cases h0 : cylinderMarginal p T xz = 0
  · have hpf0 : cylinderMarginal (fun y ↦ p y * f y) T xz = 0 := by
      rw [cylinderMarginal_eq_sum] at h0 ⊢
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by
        split_ifs; exacts [hp.nonneg y, le_rfl]).mp h0
      refine Finset.sum_eq_zero fun y hy ↦ ?_; have hy0 := hall0 y hy
      split_ifs at hy0 ⊢; exacts [by simp [hy0], rfl]
    rw [h0, hpf0, div_zero, zero_mul]
  · exact div_mul_cancel₀ _ h0
/-- Indicator `cylinderMarginal` characterization of `configCondIndep` over finite discrete
product spaces. -/
theorem configCondIndep_iff_indicator_cylinderMarginal
    {W : Type*} [Fintype W] {β : W → Type*} [∀ w, Fintype (β w)] [Fintype (∀ w, β w)]
    {p : (∀ w, β w) → ℝ} (hp : IsProbDist p) (A B C : Set W) :
    configCondIndep hp A B C ↔ ∀ (t₁ t₂ : Set (∀ w, β w)),
      DependsOn (t₁.indicator fun _ ↦ (1 : ℝ)) A → DependsOn (t₂.indicator fun _ ↦ (1 : ℝ)) B →
      ∀ x : ∀ w, β w,
        cylinderMarginal (fun y ↦ p y * (t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) y) C x *
          cylinderMarginal p C x =
        cylinderMarginal (fun y ↦ p y * t₁.indicator (fun _ ↦ (1 : ℝ)) y) C x *
          cylinderMarginal (fun y ↦ p y * t₂.indicator (fun _ ↦ (1 : ℝ)) y) C x := by
  let _ : MeasurableSpace (∀ w, β w) := ⊤; let _ : ∀ w, MeasurableSpace (β w) := fun _ ↦ ⊤
  rw [configCondIndep_iff, blockCondIndep_iff, subsigmaCondIndep_iff]
  have hae_pos : ∀ (f g : (∀ w, β w) → ℝ),
      (f =ᵐ[configMeasure hp] g) ↔ ∀ x, 0 < p x → f x = g x := fun f g ↦ by
    rw [Filter.EventuallyEq, ae_iff, configMeasure_def,
      PMF.toMeasure_apply_eq_zero_iff hp.toPMF trivial, Set.disjoint_left]
    simp only [PMF.mem_support_iff, hp.toPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le,
      Set.mem_ofPred_eq, not_not]
  have hzero_le : ∀ (t : Set (∀ w, β w)) (x : ∀ w, β w),
      cylinderMarginal (fun y ↦ p y * t.indicator (fun _ ↦ (1 : ℝ)) y) C x ≤
        cylinderMarginal p C x := fun t x ↦ by
    classical
    rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]; refine Finset.sum_le_sum fun y _ ↦ ?_
    split_ifs; exacts [by by_cases hy : y ∈ t <;> simp [hy, hp.nonneg y], le_rfl]
  have hzero_nn : ∀ (t : Set (∀ w, β w)) (x : ∀ w, β w),
      0 ≤ cylinderMarginal (fun y ↦ p y * t.indicator (fun _ ↦ (1 : ℝ)) y) C x := fun t x ↦
    cylinderMarginal_nonneg (fun y ↦ by by_cases hy : y ∈ t <;> simp [hy, hp.nonneg y]) C x
  refine ⟨fun hCI t₁ t₂ ht₁ ht₂ x ↦ ?_, fun hmul t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  · have hae := (condExp_configMeasure_ae_eq_local hp C _).symm.trans
      ((hCI (measurableSet_blockSigma_iff_dependsOn.mpr ht₁)
        (measurableSet_blockSigma_iff_dependsOn.mpr ht₂)).trans
        (Filter.EventuallyEq.mul (condExp_configMeasure_ae_eq_local hp C _)
          (condExp_configMeasure_ae_eq_local hp C _)))
    by_cases hC0 : cylinderMarginal p C x = 0
    · rw [hC0, le_antisymm ((hzero_le t₁ x).trans_eq hC0) (hzero_nn t₁ x), mul_zero, zero_mul]
    · obtain ⟨y₀, hy₀C, hy₀_pos⟩ : ∃ y₀ : ∀ w, β w, (∀ w ∈ C, y₀ w = x w) ∧ 0 < p y₀ := by
        classical
        by_contra! hall; apply hC0; rw [cylinderMarginal_eq_sum]
        exact Finset.sum_eq_zero fun y _ ↦ by
          split_ifs with hy; exacts [le_antisymm (hall y hy) (hp.nonneg y), rfl]
      have heq := (hae_pos _ _).mp hae y₀ hy₀_pos; dsimp only [Pi.mul_apply] at heq
      rw [dependsOn_cylinderMarginal (fun y ↦ p y * (t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) y) C hy₀C,
        dependsOn_cylinderMarginal (fun y ↦ p y * t₁.indicator (fun _ ↦ (1 : ℝ)) y) C hy₀C,
        dependsOn_cylinderMarginal (fun y ↦ p y * t₂.indicator (fun _ ↦ (1 : ℝ)) y) C hy₀C,
        dependsOn_cylinderMarginal p C hy₀C] at heq
      field_simp [hC0] at heq; linarith
  · refine (condExp_configMeasure_ae_eq_local hp C _).trans
      (((hae_pos _ _).mpr fun x hpx ↦ ?_).trans
        (Filter.EventuallyEq.mul (condExp_configMeasure_ae_eq_local hp C _)
          (condExp_configMeasure_ae_eq_local hp C _)).symm)
    have hC_pos : 0 < cylinderMarginal p C x :=
      hpx.trans_le (cylinderMarginal_univ p x ▸ cylinderMarginal_mono_subset hp.nonneg
        (Set.subset_univ _) x)
    dsimp only [Pi.mul_apply]
    have hmx := hmul t₁ t₂ (measurableSet_blockSigma_iff_dependsOn.mp ht₁)
      (measurableSet_blockSigma_iff_dependsOn.mp ht₂) x
    field_simp [hC_pos.ne']; linarith
end CylinderHelpers

section RegimeBridges
/-- Cross-regime independence holds iff pairwise conditional probabilities agree across all
regimes `s₀, s₁ : S` whenever both conditioning marginals are strictly positive. -/
theorem crossRegimeIndep_iff_eq_of_pos {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] {S : Type*} {p : S → (∀ v, α v) → ℝ} {A C : Set V} :
    CrossRegimeIndep p A C ↔ ∀ (s₀ s₁ : S) (x : ∀ v, α v),
      0 < cylinderMarginal (p s₀) C x → 0 < cylinderMarginal (p s₁) C x →
        cylinderMarginal (p s₀) (A ∪ C) x / cylinderMarginal (p s₀) C x =
          cylinderMarginal (p s₁) (A ∪ C) x / cylinderMarginal (p s₁) C x := by
  refine ⟨fun ⟨q, _, hq⟩ s₀ s₁ x h₀ h₁ ↦ (hq s₀ x h₀).trans (hq s₁ x h₁).symm, fun heq ↦ ?_⟩
  classical
  let q : (∀ v, α v) → ℝ := fun x ↦
    if h : ∃ s : S, 0 < cylinderMarginal (p s) C x then
      cylinderMarginal (p h.choose) (A ∪ C) x / cylinderMarginal (p h.choose) C x else 0
  refine ⟨q, fun x y hxy ↦ ?_, fun s x hs ↦ ?_⟩
  · have hC : ∀ v ∈ C, x v = y v := fun v hv ↦ hxy v (.inr hv)
    have hex : (∃ s : S, 0 < cylinderMarginal (p s) C x) ↔
        ∃ s : S, 0 < cylinderMarginal (p s) C y :=
      exists_congr fun s ↦ by rw [dependsOn_cylinderMarginal (p s) C hC]
    by_cases hx : ∃ s : S, 0 < cylinderMarginal (p s) C x
    · have hy : ∃ s : S, 0 < cylinderMarginal (p s) C y := hex.mp hx
      dsimp only [q]; rw [dite_eq_left hx, dite_eq_left hy]
      have hy_pos_x : 0 < cylinderMarginal (p hy.choose) C x := by
        rw [dependsOn_cylinderMarginal (p hy.choose) C hC]; exact hy.choose_spec
      rw [heq hx.choose hy.choose x hx.choose_spec hy_pos_x,
        dependsOn_cylinderMarginal (p hy.choose) (A ∪ C) hxy,
        dependsOn_cylinderMarginal (p hy.choose) C hC]
    · dsimp only [q]; rw [dite_eq_right hx, dite_eq_right (mt hex.mpr hx)]
  · have hx : ∃ s' : S, 0 < cylinderMarginal (p s') C x := ⟨s, hs⟩
    dsimp only [q]; rw [dite_eq_left hx]; exact heq s hx.choose x hs hx.choose_spec
/-- Cross-regime independence holds for probability distributions `p` iff the cross-multiplied
cylinder marginal identity holds for all `s₀, s₁ : S` and `x`. -/
theorem crossRegimeIndep_iff_mul_eq {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] {S : Type*} {p : S → (∀ v, α v) → ℝ}
    (hp : ∀ s, IsProbDist (p s)) {A C : Set V} :
    CrossRegimeIndep p A C ↔ ∀ (s₀ s₁ : S) (x : ∀ v, α v),
      cylinderMarginal (p s₀) (A ∪ C) x * cylinderMarginal (p s₁) C x =
        cylinderMarginal (p s₁) (A ∪ C) x * cylinderMarginal (p s₀) C x := by
  rw [crossRegimeIndep_iff_eq_of_pos]
  refine ⟨fun h s₀ s₁ x ↦ ?_, fun h s₀ s₁ x h₀ h₁ ↦ (div_eq_div_iff h₀.ne' h₁.ne').mpr (h s₀ s₁ x)⟩
  by_cases h₀ : cylinderMarginal (p s₀) C x = 0
  · rw [h₀, le_antisymm ((cylinderMarginal_mono_subset (hp s₀).nonneg Set.subset_union_right
      x).trans_eq h₀) (cylinderMarginal_nonneg (hp s₀).nonneg _ _), mul_zero, zero_mul]
  · by_cases h₁ : cylinderMarginal (p s₁) C x = 0
    · rw [h₁, le_antisymm ((cylinderMarginal_mono_subset (hp s₁).nonneg Set.subset_union_right
        x).trans_eq h₁) (cylinderMarginal_nonneg (hp s₁).nonneg _ _), mul_zero, zero_mul]
    · exact (div_eq_div_iff h₀ h₁).mp (h s₀ s₁ x
        (lt_of_le_of_ne (cylinderMarginal_nonneg (hp s₀).nonneg _ _) (Ne.symm h₀))
        (lt_of_le_of_ne (cylinderMarginal_nonneg (hp s₁).nonneg _ _) (Ne.symm h₁)))
/-- Bridge from `CrossRegimeIndep p A C` ($A \perp \sigma \mid C$) to Dawid's two-regime
conditional independence `dawidCondIndep hp (Option.some '' A) {none} (Option.some '' C)`. -/
theorem crossRegimeIndep_iff_dawidCondIndep {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] {S : Type*} {p : S → (∀ v, α v) → ℝ}
    (hp : ∀ s, IsProbDist (p s)) {A C : Set V} :
    CrossRegimeIndep p A C ↔
      dawidCondIndep hp (Option.some '' A) {none} (Option.some '' C) := by
  rw [crossRegimeIndep_iff_mul_eq hp, dawidCondIndep_iff]
  have hdisj : Disjoint (Option.some '' A) ({none} : Set (Option V)) := by simp
  have huAC : Option.some '' A ∪ Option.some '' C = Option.some '' (A ∪ C) :=
    (Set.image_union Option.some A C).symm
  have huAnC : Option.some '' A ∪ {none} ∪ Option.some '' C =
      {none} ∪ Option.some '' (A ∪ C) := by rw [Set.union_assoc, Set.union_left_comm, huAC]
  refine ⟨fun hmul s₀ s₁ ↦ ?_, fun hdaw s₀ s₁ x ↦ ?_⟩
  · rw [configCondIndep_iff_cylinderMarginal_of_disjoint
      (isProbDist_twoRegimeDist hp s₀ s₁) hdisj]; intro w
    rw [huAnC, huAC, cylinderMarginal_twoRegimeDist_insert_none,
      cylinderMarginal_twoRegimeDist_some, cylinderMarginal_twoRegimeDist_some,
      cylinderMarginal_twoRegimeDist_insert_none]
    cases (w none).down
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hmul s₀ s₁ (fun v ↦ w (some v))]
    · simp only [↓reduceIte]; linarith [hmul s₁ s₀ (fun v ↦ w (some v))]
  · have hw := (configCondIndep_iff_cylinderMarginal_of_disjoint
      (isProbDist_twoRegimeDist hp s₀ s₁) hdisj).mp (hdaw s₀ s₁)
      ((regimeOptionPiEquiv α).symm (false, x))
    rw [huAnC, huAC, cylinderMarginal_twoRegimeDist_insert_none,
      cylinderMarginal_twoRegimeDist_some, cylinderMarginal_twoRegimeDist_some,
      cylinderMarginal_twoRegimeDist_insert_none] at hw
    simp only [regimeOptionPiEquiv_symm_none, regimeOptionPiEquiv_symm_some,
      Bool.false_eq_true, ↓reduceIte] at hw
    change ((1 / 2 : ℝ) * cylinderMarginal (p s₀) (A ∪ C) x) *
      ((1 / 2 : ℝ) * cylinderMarginal (p s₀) C x + (1 / 2 : ℝ) * cylinderMarginal (p s₁) C x) =
      ((1 / 2 : ℝ) * cylinderMarginal (p s₀) (A ∪ C) x +
        (1 / 2 : ℝ) * cylinderMarginal (p s₁) (A ∪ C) x) *
      ((1 / 2 : ℝ) * cylinderMarginal (p s₀) C x) at hw
    linarith
/-- Bridge from `AllRegimesCondIndep hp A B C` ($A \perp B \mid (C ; \sigma)$) to Dawid's
two-regime conditional independence
`dawidCondIndep hp (Option.some '' A) (Option.some '' B) ({none} ∪ Option.some '' C)`. -/
theorem allRegimesCondIndep_iff_dawidCondIndep {V : Type*} [Finite V] {α : V → Type*}
    [∀ v, Finite (α v)] [Fintype (∀ v, α v)] {S : Type*} {p : S → (∀ v, α v) → ℝ}
    (hp : ∀ s, IsProbDist (p s)) {A B C : Set V} :
    AllRegimesCondIndep hp A B C ↔
      dawidCondIndep hp (Option.some '' A) (Option.some '' B) ({none} ∪ Option.some '' C) := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : ∀ v, Fintype (α v) := fun v ↦ Fintype.ofFinite (α v)
  rw [allRegimesCondIndep_iff, dawidCondIndep_iff]
  refine ⟨fun hall s₀ s₁ ↦ ?_, fun hdaw s ↦ ?_⟩
  · rw [configCondIndep_iff_indicator_cylinderMarginal (isProbDist_twoRegimeDist hp s₀ s₁)]
    intro T₁ T₂ hT₁ hT₂ w; set sb := if (w none).down then s₁ else s₀
    let t₁ : Set (∀ v, α v) := {y | (regimeOptionPiEquiv α).symm (false, y) ∈ T₁}
    let t₂ : Set (∀ v, α v) := {y | (regimeOptionPiEquiv α).symm (false, y) ∈ T₂}
    have ht₁_eq : ∀ (c : Bool) (y : ∀ v, α v),
        T₁.indicator (fun _ ↦ (1 : ℝ)) ((regimeOptionPiEquiv α).symm (c, y)) =
          t₁.indicator (fun _ ↦ (1 : ℝ)) y := fun c y ↦
      hT₁ (x := (regimeOptionPiEquiv α).symm (c, y))
        (y := (regimeOptionPiEquiv α).symm (false, y)) (by simp)
    have ht₂_eq : ∀ (c : Bool) (y : ∀ v, α v),
        T₂.indicator (fun _ ↦ (1 : ℝ)) ((regimeOptionPiEquiv α).symm (c, y)) =
          t₂.indicator (fun _ ↦ (1 : ℝ)) y := fun c y ↦
      hT₂ (x := (regimeOptionPiEquiv α).symm (c, y))
        (y := (regimeOptionPiEquiv α).symm (false, y)) (by simp)
    have ht₁₂_eq : ∀ (c : Bool) (y : ∀ v, α v),
        (T₁ ∩ T₂).indicator (fun _ ↦ (1 : ℝ)) ((regimeOptionPiEquiv α).symm (c, y)) =
          (t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) y := fun c y ↦ by
      rw [inter_indicator_one_apply, inter_indicator_one_apply, ht₁_eq c y, ht₂_eq c y]
    have hs := (configCondIndep_iff_indicator_cylinderMarginal (hp sb) A B C).mp (hall sb) t₁ t₂
      (fun _ _ hxy ↦ hT₁ (by simpa using hxy)) (fun _ _ hxy ↦ hT₂ (by simpa using hxy))
      (fun v ↦ w (some v))
    rw [cylinderMarginal_twoRegimeDist_insert_none_weighted,
      cylinderMarginal_twoRegimeDist_insert_none,
      cylinderMarginal_twoRegimeDist_insert_none_weighted,
      cylinderMarginal_twoRegimeDist_insert_none_weighted]; simp_rw [ht₁₂_eq, ht₁_eq, ht₂_eq]
    change ((1 / 2 : ℝ) * cylinderMarginal
        (fun y ↦ p sb y * (t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) y) C (fun v ↦ w (some v))) *
      ((1 / 2 : ℝ) * cylinderMarginal (p sb) C (fun v ↦ w (some v))) =
      ((1 / 2 : ℝ) * cylinderMarginal
        (fun y ↦ p sb y * t₁.indicator (fun _ ↦ (1 : ℝ)) y) C (fun v ↦ w (some v))) *
      ((1 / 2 : ℝ) * cylinderMarginal
        (fun y ↦ p sb y * t₂.indicator (fun _ ↦ (1 : ℝ)) y) C (fun v ↦ w (some v)))
    linarith
  · rw [configCondIndep_iff_indicator_cylinderMarginal (hp s)]; intro t₁ t₂ ht₁ ht₂ x
    let T₁ : Set (∀ u, regimeOptionSpace α u) := {w | (fun v ↦ w (some v)) ∈ t₁}
    let T₂ : Set (∀ u, regimeOptionSpace α u) := {w | (fun v ↦ w (some v)) ∈ t₂}
    have hmul := (configCondIndep_iff_indicator_cylinderMarginal
      (isProbDist_twoRegimeDist hp s s) _ _ _).mp (hdaw s s) T₁ T₂
      (fun w₁ w₂ hw ↦ ht₁ (x := fun v ↦ w₁ (some v)) (y := fun v ↦ w₂ (some v))
        fun v hv ↦ hw (some v) ⟨v, hv, rfl⟩)
      (fun w₁ w₂ hw ↦ ht₂ (x := fun v ↦ w₁ (some v)) (y := fun v ↦ w₂ (some v))
        fun v hv ↦ hw (some v) ⟨v, hv, rfl⟩)
      ((regimeOptionPiEquiv α).symm (false, x))
    rw [cylinderMarginal_twoRegimeDist_insert_none_weighted,
      cylinderMarginal_twoRegimeDist_insert_none,
      cylinderMarginal_twoRegimeDist_insert_none_weighted,
      cylinderMarginal_twoRegimeDist_insert_none_weighted] at hmul
    simp only [regimeOptionPiEquiv_symm_none, regimeOptionPiEquiv_symm_some,
      Bool.false_eq_true, ↓reduceIte] at hmul
    change ((1 / 2 : ℝ) *
        cylinderMarginal (fun y ↦ p s y * (t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) y) C x) *
      ((1 / 2 : ℝ) * cylinderMarginal (p s) C x) =
      ((1 / 2 : ℝ) * cylinderMarginal (fun y ↦ p s y * t₁.indicator (fun _ ↦ (1 : ℝ)) y) C x) *
      ((1 / 2 : ℝ) * cylinderMarginal (fun y ↦ p s y * t₂.indicator (fun _ ↦ (1 : ℝ)) y) C x)
      at hmul
    linarith


end RegimeBridges

end Papers.arxiv_1010_3425
