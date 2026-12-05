module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Kellam Meyer, "Cryptographic
   Implications for Artificially Mediated Games", arXiv:1001.0054,
   https://arxiv.org/abs/1001.0054. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
public import CslibFrontier.GameTheory.Bimatrix.ZeroSum
public import Papers.arxiv_1001_0054.Defs
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Polytope Geometry of Correlated and Nash Equilibria (`arXiv:1001.0054`, Section III)

This module formalizes the geometric claims of Section III of Thomas Kellam Meyer, *Cryptographic
Implications for Artificially Mediated Games* (`arXiv:1001.0054`, `paper.md:40`):

## Main results

* `Papers.arxiv_1001_0054.convex_correlatedEquilibria`,
  `Papers.arxiv_1001_0054.isHPolytope_correlatedEquilibria`,
  `Papers.arxiv_1001_0054.isPolytope_correlatedEquilibria`: the set `Ω` of correlated equilibria
  of any finite normal-form game is a compact convex polytope.
* `Papers.arxiv_1001_0054.isFixedPt_nashMap_iff_isMixedNash` and
  `Papers.arxiv_1001_0054.exists_isMixedNash`: fixed-point characterization and existence of
  mixed Nash equilibria (`Ξ`), recalled from `CslibFrontier.GameTheory.Strategic.Nash`.
* `Papers.arxiv_1001_0054.not_convex_nashEquilibria_chickenGame`,
  `Papers.arxiv_1001_0054.not_isPolytope_nashEquilibria_chickenGame`,
  `Papers.arxiv_1001_0054.not_convex_equilibriumStrategies_chickenGame`,
  `Papers.arxiv_1001_0054.not_isPolytope_equilibriumStrategies_chickenGame`: disproofs (under
  standard Lean axioms) of the general claim in `paper.md:40` that `Ξ` (and its projections `E_i`)
  always define convex polytopes without Nash's solvability hypothesis.
* `Papers.arxiv_1001_0054.isHPolytope_equilibriumStrategies_of_isSolvable`,
  `Papers.arxiv_1001_0054.isPolytope_equilibriumStrategies_of_isSolvable`,
  `Papers.arxiv_1001_0054.convex_equilibriumStrategies_of_isSolvable`,
  `Papers.arxiv_1001_0054.isPolytope_nashEquilibria_of_isSolvable`: **Nash's Solvable Games
  Theorem** ([4], 1951; `paper.md:40`) — in any solvable finite game, every player's equilibrium
  strategy set `E_i = {π_i(ℓ) : ℓ ∈ Ξ}` and the full Nash set `Ξ = ∏_i E_i` are compact convex
  polytopes.
* `Papers.arxiv_1001_0054.isSolvable_bimatrix_of_isZeroSum` and
  `Papers.arxiv_1001_0054.matchingPennies_isSolvable`: non-vacuity witnesses showing every
  two-player zero-sum game (in particular Matching Pennies) is solvable.
-/

public section

namespace Papers.arxiv_1001_0054

open Cslib.GameTheory Cslib.Polyhedra
open Finset Function

section SimplexHelpers

private theorem isBounded_setOf_isMixedStrategy {α : Type*} [Fintype α] :
    Bornology.IsBounded {w : α → ℝ | IsMixedStrategy w} := by
  refine Metric.isBounded_closedBall (x := (0 : α → ℝ)) (r := 1) |>.subset fun w hw => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => ?_
  have hnn : 0 ≤ w a := hw.nonneg a
  have hle : w a ≤ 1 := by
    rw [← hw.sum_eq_one]
    exact Finset.single_le_sum (fun b _ => hw.nonneg b) (Finset.mem_univ a)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle

private noncomputable def negProjAffine {α : Type*} (a : α) : (α → ℝ) →ᵃ[ℝ] ℝ :=
  (-LinearMap.proj (R := ℝ) (φ := fun _ : α => ℝ) a).toAffineMap

private noncomputable def sumSubOneAffine (α : Type*) [Fintype α] : (α → ℝ) →ᵃ[ℝ] ℝ :=
  (∑ a : α, LinearMap.proj (R := ℝ) (φ := fun _ : α => ℝ) a).toAffineMap -
    AffineMap.const ℝ (α → ℝ) 1

private noncomputable def oneSubSumAffine (α : Type*) [Fintype α] : (α → ℝ) →ᵃ[ℝ] ℝ :=
  (-(∑ a : α, LinearMap.proj (R := ℝ) (φ := fun _ : α => ℝ) a)).toAffineMap +
    AffineMap.const ℝ (α → ℝ) 1

private theorem isMixedStrategy_iff_affine {α : Type*} [Fintype α] (w : α → ℝ) :
    IsMixedStrategy w ↔
      (∀ a : α, negProjAffine a w ≤ 0) ∧
        sumSubOneAffine α w ≤ 0 ∧ oneSubSumAffine α w ≤ 0 := by
  rw [isMixedStrategy_iff]
  simp only [negProjAffine, sumSubOneAffine, oneSubSumAffine, FunLike.coe_sub, FunLike.coe_add,
    Pi.sub_apply, Pi.add_apply, LinearMap.coe_toAffineMap, LinearMap.neg_apply, LinearMap.sum_apply,
    LinearMap.proj_apply, AffineMap.const_apply, neg_nonpos, sub_nonpos]
  constructor
  · rintro ⟨hnn, hsum⟩
    exact ⟨hnn, hsum.le, by linarith⟩
  · rintro ⟨hnn, hle, hge⟩
    exact ⟨hnn, le_antisymm hle (by linarith)⟩

end SimplexHelpers

section CorrelatedPolytope

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]

/-- **Convexity of `Ω`** (`paper.md:40`): the set of correlated equilibria of any finite normal-form
game is convex, recalled from `Cslib.GameTheory.CostGame.convex_correlatedEquilibriumPolytope`. -/
theorem convex_correlatedEquilibria (G : NormalFormGame ι S) :
    Convex ℝ (correlatedEquilibria G) := by
  rw [correlatedEquilibria_eq_toCostGame]
  exact G.toCostGame.convex_correlatedEquilibriumPolytope

/-- **H-polytope characterization of `Ω`** (`paper.md:40`): the correlated equilibrium set
`correlatedEquilibria G` is a bounded intersection of finitely many closed affine half-spaces. -/
theorem isHPolytope_correlatedEquilibria (G : NormalFormGame ι S) :
    IsHPolytope (correlatedEquilibria G) := by
  refine ⟨isBounded_setOf_isMixedStrategy.subset fun _ hw =>
    (mem_correlatedEquilibria_iff.1 hw).1, ?_⟩
  let ceAff : (Σ i : ι, S i → S i) → ((∀ j, S j) → ℝ) →ᵃ[ℝ] ℝ := fun p =>
    (∑ s : ∀ j, S j,
      (G.payoff p.1 (update s p.1 (p.2 (s p.1))) - G.payoff p.1 s) •
        LinearMap.proj (R := ℝ) (φ := fun _ : ∀ j, S j => ℝ) s).toAffineMap
  let L : Set (((∀ j, S j) → ℝ) →ᵃ[ℝ] ℝ) :=
    Set.range (negProjAffine (α := ∀ j, S j)) ∪
      ({sumSubOneAffine (∀ j, S j), oneSubSumAffine (∀ j, S j)} ∪ Set.range ceAff)
  refine ⟨L, (Set.finite_range _).union
    (((Set.finite_singleton _).insert _).union (Set.finite_range _)), ?_⟩
  ext w
  rw [mem_correlatedEquilibria_iff]
  simp only [L, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hw, hce⟩ ℓ (⟨s, rfl⟩ | (rfl | rfl) | ⟨⟨i, δ⟩, rfl⟩)
    · exact ((isMixedStrategy_iff_affine w).1 hw).1 s
    · exact ((isMixedStrategy_iff_affine w).1 hw).2.1
    · exact ((isMixedStrategy_iff_affine w).1 hw).2.2
    · simp only [ceAff, LinearMap.coe_toAffineMap, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, sub_nonpos]
      simpa only [mul_comm] using hce i δ
  · intro hL
    have hw : IsMixedStrategy w := (isMixedStrategy_iff_affine w).2
      ⟨fun s => hL _ (Or.inl ⟨s, rfl⟩),
        hL _ (Or.inr (Or.inl (Or.inl rfl))),
        hL _ (Or.inr (Or.inl (Or.inr rfl)))⟩
    refine ⟨hw, fun i δ => ?_⟩
    have h := hL _ (Or.inr (Or.inr ⟨⟨i, δ⟩, rfl⟩))
    simp only [ceAff, LinearMap.coe_toAffineMap, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, sub_nonpos] at h
    simpa only [mul_comm] using h

/-- **Polytopality of `Ω`** (`paper.md:40`): the set of correlated equilibria of any finite
normal-form game is a compact convex polytope (`Cslib.Polyhedra.IsPolytope`). -/
theorem isPolytope_correlatedEquilibria (G : NormalFormGame ι S) :
    IsPolytope (correlatedEquilibria G) :=
  isPolytope_iff_isHPolytope.2 (isHPolytope_correlatedEquilibria G)

end CorrelatedPolytope

section NashFixedPoints

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]

/-- **Fixed-point characterization of `Ξ`** (`paper.md:40`): a mixed strategy profile `p` is a
mixed Nash equilibrium of `G` iff it is a fixed point of Nash's continuous map
`G.toCostGame.nashMap`, recalled from `CslibFrontier.GameTheory.Strategic.Nash`. -/
theorem isFixedPt_nashMap_iff_isMixedNash (G : NormalFormGame ι S) {p : ∀ j, S j → ℝ}
    (hp : ∀ i, IsMixedStrategy (p i)) :
    IsFixedPt G.toCostGame.nashMap p ↔ IsMixedNash G p := by
  rw [isMixedNash_toCostGame_iff]
  exact G.toCostGame.isFixedPt_nashMap_iff hp

/-- **Nash's existence theorem**: every finite normal-form game with nonempty strategy sets admits
at least one mixed Nash equilibrium, recalled from `CslibFrontier.GameTheory.Strategic.Nash`. -/
theorem exists_isMixedNash [∀ j, Nonempty (S j)] (G : NormalFormGame ι S) :
    ∃ p, IsMixedNash G p := by
  simpa only [isMixedNash_toCostGame_iff] using G.toCostGame.exists_isMixedNash

end NashFixedPoints

section NashDisproof

/-- **Formalization Note disproof (`paper.md:40`)**: the set `Ξ` of mixed Nash equilibria of a
general finite normal-form game need NOT be convex — witnessed by the `2 × 2` Chicken game, where
`p₁ = (![0, 1], ![1, 0])` and `p₂ = (![1, 0], ![0, 1])` are Nash equilibria but their convex
combination `(1 / 4) • p₁ + (3 / 4) • p₂` is not. -/
theorem not_convex_nashEquilibria_chickenGame :
    ¬ Convex ℝ (nashEquilibria (bimatrixToNormalForm BimatrixGame.chickenGame)) := by
  intro hconv
  let G := bimatrixToNormalForm BimatrixGame.chickenGame
  let p₁ := BimatrixGame.profile (![(0 : ℝ), 1]) (![(1 : ℝ), 0])
  let p₂ := BimatrixGame.profile (![(1 : ℝ), 0]) (![(0 : ℝ), 1])
  have hp₁ : p₁ ∈ nashEquilibria G := by
    rw [mem_nashEquilibria_iff, isMixedNash_bimatrixToNormalForm_iff,
      BimatrixGame.chickenGame_isNash_iff]
    exact Or.inl ⟨rfl, rfl⟩
  have hp₂ : p₂ ∈ nashEquilibria G := by
    rw [mem_nashEquilibria_iff, isMixedNash_bimatrixToNormalForm_iff,
      BimatrixGame.chickenGame_isNash_iff]
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hcomb : (1 / 4 : ℝ) • p₁ + (3 / 4 : ℝ) • p₂ ∈ nashEquilibria G :=
    hconv hp₁ hp₂ (by norm_num) (by norm_num) (by norm_num)
  let q := (1 / 4 : ℝ) • p₁ + (3 / 4 : ℝ) • p₂
  have hq_eq : q = BimatrixGame.profile (fun i => q false (ULift.up i))
      (fun j => q true (ULift.up j)) := BimatrixGame.eq_profile q
  have hNash : BimatrixGame.chickenGame.IsNash (fun i => q false (ULift.up i))
      (fun j => q true (ULift.up j)) := by
    rw [← isMixedNash_bimatrixToNormalForm_iff, ← hq_eq]
    exact mem_nashEquilibria_iff.1 hcomb
  have hq0 : q false (ULift.up 0) = 3 / 4 := by
    simp only [q, p₁, p₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, BimatrixGame.profile_false,
      Matrix.cons_val_zero]
    norm_num
  rcases BimatrixGame.chickenGame_isNash_iff.1 hNash with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ <;>
    have h0 := congrFun hx 0 <;>
    norm_num [hq0] at h0

/-- **Formalization Note disproof (`paper.md:40`)**: the set `Ξ` of mixed Nash equilibria of a
general finite normal-form game does NOT in general define a convex polytope. -/
theorem not_isPolytope_nashEquilibria_chickenGame :
    ¬ IsPolytope (nashEquilibria (bimatrixToNormalForm BimatrixGame.chickenGame)) :=
  fun hpoly => not_convex_nashEquilibria_chickenGame hpoly.convex

/-- **Formalization Note disproof (`paper.md:40`)**: without Nash's solvability hypothesis, the
projected equilibrium strategy set `E_i = {π_i(ℓ) : ℓ ∈ Ξ}` need not be convex either (witnessed by
row-player equilibrium strategies in the `2 × 2` Chicken game). -/
theorem not_convex_equilibriumStrategies_chickenGame :
    ¬ Convex ℝ (equilibriumStrategies (bimatrixToNormalForm BimatrixGame.chickenGame) false) := by
  intro hconv
  let G := bimatrixToNormalForm BimatrixGame.chickenGame
  let p₁ := BimatrixGame.profile (![(0 : ℝ), 1]) (![(1 : ℝ), 0])
  let p₂ := BimatrixGame.profile (![(1 : ℝ), 0]) (![(0 : ℝ), 1])
  have hx₁ : p₁ false ∈ equilibriumStrategies G false :=
    mem_equilibriumStrategies_iff.2 ⟨p₁, (isMixedNash_bimatrixToNormalForm_iff).2
      (BimatrixGame.chickenGame_isNash_iff.2 (Or.inl ⟨rfl, rfl⟩)), rfl⟩
  have hx₂ : p₂ false ∈ equilibriumStrategies G false :=
    mem_equilibriumStrategies_iff.2 ⟨p₂, (isMixedNash_bimatrixToNormalForm_iff).2
      (BimatrixGame.chickenGame_isNash_iff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl⟩
  obtain ⟨r, hr, hreq⟩ := mem_equilibriumStrategies_iff.1
    (hconv hx₁ hx₂ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num))
  have hr_eq : r = BimatrixGame.profile (fun i => r false (ULift.up i))
      (fun j => r true (ULift.up j)) := BimatrixGame.eq_profile r
  have hNash : BimatrixGame.chickenGame.IsNash (fun i => r false (ULift.up i))
      (fun j => r true (ULift.up j)) := by
    rw [← isMixedNash_bimatrixToNormalForm_iff, ← hr_eq]
    exact hr
  have hr0 : r false (ULift.up 0) = 3 / 4 := by
    have h0 := congrFun hreq (ULift.up 0)
    simp only [p₁, p₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, BimatrixGame.profile_false,
      Matrix.cons_val_zero] at h0
    linarith
  rcases BimatrixGame.chickenGame_isNash_iff.1 hNash with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ <;>
    have h0 := congrFun hx 0 <;>
    norm_num [hr0] at h0

/-- **Formalization Note disproof (`paper.md:40`)**: without Nash's solvability hypothesis, `E_i`
is not in general a convex polytope. -/
theorem not_isPolytope_equilibriumStrategies_chickenGame :
    ¬ IsPolytope (equilibriumStrategies (bimatrixToNormalForm BimatrixGame.chickenGame) false) :=
  fun hpoly => not_convex_equilibriumStrategies_chickenGame hpoly.convex

end NashDisproof

section SolvableGames

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]

/-- In a solvable game, fixing any mixed Nash equilibrium `q`, a strategy `x` belongs to player
`i`'s equilibrium strategy set `E_i` iff replacing `q i` by `x` yields a mixed Nash equilibrium. -/
theorem mem_equilibriumStrategies_iff_update_isMixedNash {G : NormalFormGame ι S}
    (hSolv : IsSolvable G) {q : ∀ j, S j → ℝ} (hq : IsMixedNash G q) (i : ι) (x : S i → ℝ) :
    x ∈ equilibriumStrategies G i ↔ IsMixedNash G (update q i x) := by
  rw [mem_equilibriumStrategies_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (isSolvable_iff.1 hSolv) hq hp i
  · intro hupd
    exact ⟨update q i x, hupd, update_self i x q⟩

/-- In a solvable finite game with nonempty strategy sets, the set `Ξ` of mixed Nash equilibria
factors as the Cartesian product `∏_i E_i` of the individual players' equilibrium strategy sets. -/
theorem nashEquilibria_eq_pi_equilibriumStrategies_of_isSolvable [∀ j, Nonempty (S j)]
    {G : NormalFormGame ι S} (hSolv : IsSolvable G) :
    nashEquilibria G = Set.univ.pi (equilibriumStrategies G) := by
  ext p
  simp only [mem_nashEquilibria_iff, Set.mem_univ_pi]
  constructor
  · intro hp i
    exact mem_equilibriumStrategies_iff.2 ⟨p, hp, rfl⟩
  · intro hpi
    obtain ⟨q₀, hq₀⟩ := exists_isMixedNash G
    suffices hpiece : ∀ s : Finset ι, IsMixedNash G (s.piecewise p q₀) by
      simpa only [Finset.piecewise_univ] using hpiece Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.piecewise_empty] using hq₀
    | @insert i s hi ih =>
      obtain ⟨r, hr, hreq⟩ := mem_equilibriumStrategies_iff.1 (hpi i)
      have hupd : (insert i s).piecewise p q₀ = update (s.piecewise p q₀) i (r i) := by
        funext j
        by_cases hji : j = i
        · subst hji
          simp [hreq]
        · simp [Finset.piecewise, hji]
      rw [hupd]
      exact (isSolvable_iff.1 hSolv) ih hr i

omit [∀ j, Fintype (S j)] in
private theorem productWeight_update_eq (q : ∀ j, S j → ℝ) (i : ι) (x : S i → ℝ)
    (s : ∀ j, S j) :
    productWeight (update q i x) s =
      x (s i) * ∏ m ∈ Finset.univ.erase i, q m (s m) := by
  rw [productWeight_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), update_self]
  congr 1
  exact Finset.prod_congr rfl fun m hm => by rw [update_of_ne (Finset.ne_of_mem_erase hm)]

/-- **Nash's Solvable Games Theorem — H-polytope form** ([4], 1951, Section 5; `paper.md:40`): in
any solvable finite game with nonempty strategy sets, each player's equilibrium strategy set
`E_i = {π_i(ℓ) : ℓ ∈ Ξ}` is a bounded intersection of finitely many closed affine half-spaces. -/
theorem isHPolytope_equilibriumStrategies_of_isSolvable [∀ j, Nonempty (S j)]
    {G : NormalFormGame ι S} (hSolv : IsSolvable G) (i : ι) :
    IsHPolytope (equilibriumStrategies G i) := by
  obtain ⟨q, hq⟩ := exists_isMixedNash G
  have hq_mix : ∀ k, IsMixedStrategy (q k) := (isMixedNash_iff G).1 hq |>.1
  refine ⟨isBounded_setOf_isMixedStrategy.subset fun x hx => ?_, ?_⟩
  · rcases mem_equilibriumStrategies_iff.1 hx with ⟨p, hp, rfl⟩
    exact ((isMixedNash_iff G).1 hp).1 i
  · let otherW : (∀ j, S j) → ℝ := fun s => ∏ m ∈ Finset.univ.erase i, q m (s m)
    let brAff : (Σ k : ι, S k) → (S i → ℝ) →ᵃ[ℝ] ℝ := fun ka =>
      (∑ s : ∀ j, S j,
        (otherW s * (G.payoff ka.1 (update s ka.1 ka.2) - G.payoff ka.1 s)) •
          LinearMap.proj (R := ℝ) (φ := fun _ : S i => ℝ) (s i)).toAffineMap
    let L : Set ((S i → ℝ) →ᵃ[ℝ] ℝ) :=
      Set.range (negProjAffine (α := S i)) ∪
        ({sumSubOneAffine (S i), oneSubSumAffine (S i)} ∪ Set.range brAff)
    refine ⟨L, (Set.finite_range _).union
      (((Set.finite_singleton _).insert _).union (Set.finite_range _)), ?_⟩
    ext x
    rw [mem_equilibriumStrategies_iff_update_isMixedNash hSolv hq i x, isMixedNash_iff]
    simp only [L, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
      Set.mem_ofPred_eq]
    have hbr_eval : ∀ (k : ι) (a : S k),
        brAff ⟨k, a⟩ x =
          mixedDeviationPayoff G (update q i x) k a - mixedExpectedPayoff G (update q i x) k := by
      intro k a
      rw [mixedDeviationPayoff_eq_sum, mixedExpectedPayoff_eq_sum, ← Finset.sum_sub_distrib]
      simp only [brAff, otherW, LinearMap.coe_toAffineMap, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [productWeight_update_eq]
      ring
    constructor
    · rintro ⟨hmix, hbr⟩ ℓ (⟨a, rfl⟩ | (rfl | rfl) | ⟨⟨k, a⟩, rfl⟩)
      · have hx : IsMixedStrategy x := by simpa only [update_self] using hmix i
        exact ((isMixedStrategy_iff_affine x).1 hx).1 a
      · have hx : IsMixedStrategy x := by simpa only [update_self] using hmix i
        exact ((isMixedStrategy_iff_affine x).1 hx).2.1
      · have hx : IsMixedStrategy x := by simpa only [update_self] using hmix i
        exact ((isMixedStrategy_iff_affine x).1 hx).2.2
      · rw [hbr_eval k a, sub_nonpos]
        exact hbr k a
    · intro hL
      have hx : IsMixedStrategy x := (isMixedStrategy_iff_affine x).2
        ⟨fun a => hL _ (Or.inl ⟨a, rfl⟩),
          hL _ (Or.inr (Or.inl (Or.inl rfl))),
          hL _ (Or.inr (Or.inl (Or.inr rfl)))⟩
      refine ⟨fun k => ?_, fun k a => ?_⟩
      · by_cases hki : k = i
        · subst hki; simpa only [update_self] using hx
        · rw [update_of_ne hki]; exact hq_mix k
      · have h := hL _ (Or.inr (Or.inr ⟨⟨k, a⟩, rfl⟩))
        rwa [hbr_eval k a, sub_nonpos] at h

/-- **Nash's Solvable Games Theorem** ([4], 1951, Section 5; `paper.md:40`): in any solvable finite
game with nonempty strategy sets, the equilibrium strategy set `E_i` of every player `i` is a
compact convex polytope (`Cslib.Polyhedra.IsPolytope`) in the mixed strategy space `S i → ℝ`. -/
theorem isPolytope_equilibriumStrategies_of_isSolvable [∀ j, Nonempty (S j)]
    {G : NormalFormGame ι S} (hSolv : IsSolvable G) (i : ι) :
    IsPolytope (equilibriumStrategies G i) :=
  isPolytope_iff_isHPolytope.2 (isHPolytope_equilibriumStrategies_of_isSolvable hSolv i)

/-- **Convexity of `E_i` in a solvable game** ([4], 1951; `paper.md:40`). -/
theorem convex_equilibriumStrategies_of_isSolvable [∀ j, Nonempty (S j)]
    {G : NormalFormGame ι S} (hSolv : IsSolvable G) (i : ι) :
    Convex ℝ (equilibriumStrategies G i) :=
  (isPolytope_equilibriumStrategies_of_isSolvable hSolv i).convex

/-- **Polytopality of `Ξ` in a solvable game** (sharp repair of `paper.md:40`): when `G` is
solvable, the full set `Ξ` of mixed Nash equilibria is a compact convex polytope. -/
theorem isPolytope_nashEquilibria_of_isSolvable [∀ j, Nonempty (S j)]
    {G : NormalFormGame ι S} (hSolv : IsSolvable G) :
    IsPolytope (nashEquilibria G) := by
  rw [nashEquilibria_eq_pi_equilibriumStrategies_of_isSolvable hSolv]
  exact IsPolytope.pi fun i => isPolytope_equilibriumStrategies_of_isSolvable hSolv i

/-- **Zero-sum games are solvable**: every two-player zero-sum bimatrix game satisfies Nash's
solvability condition via `Cslib.GameTheory.BimatrixGame.IsZeroSum.isNash_exchange`. -/
theorem isSolvable_bimatrix_of_isZeroSum {M N : Type*} [Fintype M] [Fintype N]
    {G : BimatrixGame M N} (hG : G.IsZeroSum) :
    IsSolvable (bimatrixToNormalForm G) := by
  rw [isSolvable_iff]
  intro p q hp hq b
  have hp_eq := BimatrixGame.eq_profile p
  have hq_eq := BimatrixGame.eq_profile q
  rw [hp_eq] at hp ⊢
  rw [hq_eq] at hq ⊢
  have hpN := isMixedNash_bimatrixToNormalForm_iff.1 hp
  have hqN := isMixedNash_bimatrixToNormalForm_iff.1 hq
  cases b
  · have hupd : update (BimatrixGame.profile (fun i => p false (ULift.up i))
        (fun j => p true (ULift.up j))) false
        (BimatrixGame.profile (fun i => q false (ULift.up i))
          (fun j => q true (ULift.up j)) false) =
        BimatrixGame.profile (fun i => q false (ULift.up i)) (fun j => p true (ULift.up j)) := by
      funext c a; cases c <;> rfl
    rw [hupd, isMixedNash_bimatrixToNormalForm_iff]
    exact hG.isNash_exchange hqN hpN
  · have hupd : update (BimatrixGame.profile (fun i => p false (ULift.up i))
        (fun j => p true (ULift.up j))) true
        (BimatrixGame.profile (fun i => q false (ULift.up i))
          (fun j => q true (ULift.up j)) true) =
        BimatrixGame.profile (fun i => p false (ULift.up i)) (fun j => q true (ULift.up j)) := by
      funext c a; cases c <;> rfl
    rw [hupd, isMixedNash_bimatrixToNormalForm_iff]
    exact hG.isNash_exchange hpN hqN

/-- Matching Pennies as a two-player zero-sum bimatrix game, serving as a non-degenerate witness of
a solvable game. -/
def matchingPennies : BimatrixGame (Fin 2) (Fin 2) :=
  BimatrixGame.zeroSum (Matrix.of fun i j => if i = j then 1 else -1)

/-- **Non-vacuity witness for Nash's Solvable Games Theorem**: Matching Pennies is a non-degenerate
solvable finite game, so its equilibrium strategy sets `E_i` and Nash set `Ξ` are compact convex
polytopes. -/
theorem matchingPennies_isSolvable :
    IsSolvable (bimatrixToNormalForm matchingPennies) ∧
      IsPolytope (nashEquilibria (bimatrixToNormalForm matchingPennies)) := by
  have hSolv : IsSolvable (bimatrixToNormalForm matchingPennies) :=
    isSolvable_bimatrix_of_isZeroSum (BimatrixGame.isZeroSum_zeroSum _)
  exact ⟨hSolv, isPolytope_nashEquilibria_of_isSolvable hSolv⟩

end SolvableGames

end Papers.arxiv_1001_0054
