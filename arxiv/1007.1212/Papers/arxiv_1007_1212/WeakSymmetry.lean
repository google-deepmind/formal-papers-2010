module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Nadjafikhah, Fatemeh Ahangari, Saeed
   Dodangeh, "Group Analysis via Weak Symmetries For Benjamin-Bona-Mahony Equation",
   arXiv:1007.1212, https://arxiv.org/abs/1007.1212. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1007_1212.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Strong and Weak Symmetry Groups, Similarity Reductions, and Exact Transformations for BBM

This module formalizes Section 3 ("On the weak symmetry method") and Section 5
("More discussions") of Nadjafikhah, Ahangari, and Dodangeh (`arXiv:1007.1212`) in Lean with
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1007_1212.OneParamPointGroup`, `Papers.arxiv_1007_1212.IsGroupInvariantOn`,
  `Papers.arxiv_1007_1212.IsGraphTransformOf`, `Papers.arxiv_1007_1212.PreservesBBMSolutions`,
  `Papers.arxiv_1007_1212.AdmitsBBMSimilarityReduction`,
  `Papers.arxiv_1007_1212.IsStrongBBMSymmetry`, `Papers.arxiv_1007_1212.IsWeakBBMSymmetry`:
  one-parameter point transformation groups on `ℝ × ℝ × ℝ`, graph transformations, and
  Olver-Rosenau strong vs. weak symmetry predicates for the BBM equation.
* `Papers.arxiv_1007_1212.shiftGroup`, `Papers.arxiv_1007_1212.bbmResidual_shiftGroup_ansatz`,
  `Papers.arxiv_1007_1212.isStrongBBMSymmetry_shiftGroup`: the translation group
  `(x, t, u) ↦ (x + λ, t + λ, u)`, its autonomous ODE reduction `w''' + w w' = 0`, and its strong
  symmetry property.
* `Papers.arxiv_1007_1212.scalingWeakGroup`,
  `Papers.arxiv_1007_1212.bbmResidual_scalingWeakGroup_ansatz`,
  `Papers.arxiv_1007_1212.isWeakBBMSymmetry_scalingWeakGroup`: the scaling group
  `(x, t, u) ↦ (e^λ x, t, e^λ u)`, its compatible parametric ODE reduction `x (w^2 + w') + w = 0`,
  and failure to preserve the solitary-wave solution `bbmSoliton`.
* `Papers.arxiv_1007_1212.parabolicWeakGroup`,
  `Papers.arxiv_1007_1212.bbmResidual_parabolicWeakGroup_ansatz`,
  `Papers.arxiv_1007_1212.parabolicWeakGroup_ansatz_incompatible`,
  `Papers.arxiv_1007_1212.parabolicWeakGroup_printed_sign_counterexample`: the parabolic group
  `(x, t, u) ↦ (x + 2 λ t + λ^2, t + λ, u + 8 λ t + 4 λ^2)`, its exact substitution identity
  with `t`-coefficient `8 + 2 w''' - 2 w'`, incompatibility on every nonempty open set, and
  counterexample to the paper's printed sign `8 - 2 w''' - 2 w'`.
* `Papers.arxiv_1007_1212.isBBMSolution_spatialShift`,
  `Papers.arxiv_1007_1212.isBBMSolution_galileanShift`,
  `Papers.arxiv_1007_1212.isBBMSolution_scalingShiftRepair`,
  `Papers.arxiv_1007_1212.printed_third_transform_counterexample`,
  `Papers.arxiv_1007_1212.isBBMSolutionOn_rational_repair`,
  `Papers.arxiv_1007_1212.printed_rational_example_counterexample`: Section 5 solution
  transformations, sharp repair of the third scaling-shift transformation, exact rational
  solution `(x - α ε + c) / (t - ε) - 1`, and counterexamples to the paper's printed third
  formula and printed rational example.

## Source correspondence

* Section 3, Definitions (strong and weak symmetry groups, `Ma-0901.tex:126–143`):
  `OneParamPointGroup`, `IsGroupInvariantOn`, `IsGraphTransformOf`, `PreservesBBMSolutions`,
  `AdmitsBBMSimilarityReduction`, `IsStrongBBMSymmetry` (`Ma-0901.tex:126–138`),
  `IsWeakBBMSymmetry` (`Ma-0901.tex:140–143`).
* Section 3.1 (`Ma-0901.tex:156–161`): `shiftGroup`, `bbmResidual_shiftGroup_ansatz`,
  `isStrongBBMSymmetry_shiftGroup`.
* Section 3.2 (`Ma-0901.tex:162–168`): `scalingWeakGroup`, `bbmResidual_scalingWeakGroup_ansatz`,
  `isWeakBBMSymmetry_scalingWeakGroup`.
* Section 3.3 (`Ma-0901.tex:169–178`): `parabolicWeakGroup`,
  `bbmResidual_parabolicWeakGroup_ansatz`, `parabolicWeakGroup_ansatz_incompatible`,
  `parabolicWeakGroup_printed_sign_counterexample`.
* Section 5, Theorem (`Ma-0901.tex:375–382`) and examples (`Ma-0901.tex:384–396`):
  `isBBMSolution_spatialShift`, `isBBMSolution_galileanShift`, `isBBMSolution_scalingShiftRepair`,
  `printed_third_transform_counterexample`, `isBBMSolutionOn_rational_repair`,
  `printed_rational_example_counterexample`.
-/

public section

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Papers.arxiv_1007_1212

/-! ### Private definitional bridges and affine partial-derivative lemmas -/

private theorem bbmResidual_eq (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    bbmResidual u p = partialT u p + partialX u p + u p * partialX u p - partialXXT u p :=
  rfl

private theorem sechSq_eq (r : ℝ) : sechSq r = 1 / Real.cosh r ^ 2 :=
  rfl

private theorem bbmSoliton_eq (p : ℝ × ℝ) :
    bbmSoliton p = sechSq ((p.1 - (4 / 3 : ℝ) * p.2) / 4) :=
  rfl

private theorem partialX_affine (f : ℝ × ℝ → ℝ) (a b c d : ℝ) {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun x ↦ f (x, c * p.2 + d)) (a * p.1 + b)) :
    partialX (fun q ↦ f (a * q.1 + b, c * q.2 + d)) p =
      a * partialX f (a * p.1 + b, c * p.2 + d) := by
  have hlin : HasDerivAt (fun x ↦ a * x + b) a p.1 := by
    simpa using ((hasDerivAt_id p.1).const_mul a).add_const b
  have hcomp := hf.hasDerivAt.comp p.1 hlin
  rw [hasDerivAt_partialX_eq hcomp, partialX_def]
  ring

private theorem partialT_affine (f : ℝ × ℝ → ℝ) (a b c d : ℝ) {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun t ↦ f (a * p.1 + b, t)) (c * p.2 + d)) :
    partialT (fun q ↦ f (a * q.1 + b, c * q.2 + d)) p =
      c * partialT f (a * p.1 + b, c * p.2 + d) := by
  have hlin : HasDerivAt (fun t ↦ c * t + d) c p.2 := by
    simpa using ((hasDerivAt_id p.2).const_mul c).add_const d
  have hcomp := hf.hasDerivAt.comp p.2 hlin
  rw [hasDerivAt_partialT_eq hcomp, partialT_def]
  ring

private theorem partialXX_affine (f : ℝ × ℝ → ℝ) (a b c d : ℝ) {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f (a * p.1 + b, c * p.2 + d)) :
    partialXX (fun q ↦ f (a * q.1 + b, c * q.2 + d)) p =
      a ^ 2 * partialXX f (a * p.1 + b, c * p.2 + d) := by
  have hmap : ContinuousAt (fun q : ℝ × ℝ ↦ (a * q.1 + b, c * q.2 + d)) p :=
    ((continuous_const.mul continuous_fst).add continuous_const).prodMk
      ((continuous_const.mul continuous_snd).add continuous_const) |>.continuousAt
  have hev : partialX (fun q ↦ f (a * q.1 + b, c * q.2 + d)) =ᶠ[𝓝 p]
      fun q ↦ a * partialX f (a * q.1 + b, c * q.2 + d) := by
    filter_upwards [hmap.eventually (hf.eventually (by simp))] with q hq
    exact partialX_affine f a b c d
      (differentiableAt_fst_slice (hq.differentiableAt two_ne_zero))
  have hf1 : ContDiffAt ℝ (1 + 1) f (a * p.1 + b, c * p.2 + d) := by
    convert hf using 1; norm_num
  rw [partialXX_apply, partialX_congr_nhds hev, partialX_const_mul,
    partialX_affine (partialX f) a b c d
      (differentiableAt_fst_slice ((partialX_contDiffAt hf1).differentiableAt one_ne_zero)),
    partialXX_apply]
  ring

private theorem partialXXT_affine (f : ℝ × ℝ → ℝ) (a b c d : ℝ) {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 3 f (a * p.1 + b, c * p.2 + d)) :
    partialXXT (fun q ↦ f (a * q.1 + b, c * q.2 + d)) p =
      a ^ 2 * c * partialXXT f (a * p.1 + b, c * p.2 + d) := by
  have hmap : ContinuousAt (fun q : ℝ × ℝ ↦ (a * q.1 + b, c * q.2 + d)) p :=
    ((continuous_const.mul continuous_fst).add continuous_const).prodMk
      ((continuous_const.mul continuous_snd).add continuous_const) |>.continuousAt
  have hev : partialXX (fun q ↦ f (a * q.1 + b, c * q.2 + d)) =ᶠ[𝓝 p]
      fun q ↦ a ^ 2 * partialXX f (a * q.1 + b, c * q.2 + d) := by
    filter_upwards [hmap.eventually (hf.eventually (by simp))] with q hq
    exact partialXX_affine f a b c d (hq.of_le (by norm_num))
  have hf2 : ContDiffAt ℝ 1 (partialXX f) (a * p.1 + b, c * p.2 + d) := by
    rw [partialXX_def]
    exact partialX_contDiffAt (partialX_contDiffAt_of_le hf (by norm_num))
  rw [partialXXT_apply, partialT_congr_nhds hev, partialT_const_mul,
    partialT_affine (partialXX f) a b c d
      (differentiableAt_snd_slice (hf2.differentiableAt one_ne_zero)),
    partialXXT_apply]
  ring

private theorem bbmResidual_shift (f : ℝ × ℝ → ℝ) (b d : ℝ) {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 3 f (p.1 - b, p.2 - d)) :
    bbmResidual (fun q ↦ f (q.1 - b, q.2 - d)) p = bbmResidual f (p.1 - b, p.2 - d) := by
  have hq : (fun q : ℝ × ℝ ↦ f (q.1 - b, q.2 - d)) =
      fun q ↦ f (1 * q.1 + (-b), 1 * q.2 + (-d)) := by
    ext q; ring_nf
  have hf' : ContDiffAt ℝ 3 f (1 * p.1 + (-b), 1 * p.2 + (-d)) := by
    convert hf using 2 <;> ring
  have hd : DifferentiableAt ℝ f (1 * p.1 + (-b), 1 * p.2 + (-d)) :=
    hf'.differentiableAt three_ne_zero
  rw [hq, bbmResidual_eq,
    partialT_affine f 1 (-b) 1 (-d) (differentiableAt_snd_slice hd),
    partialX_affine f 1 (-b) 1 (-d) (differentiableAt_fst_slice hd),
    partialXXT_affine f 1 (-b) 1 (-d) hf', bbmResidual_eq]
  have hpt : (1 * p.1 + (-b), 1 * p.2 + (-d)) = (p.1 - b, p.2 - d) := by
    ext <;> dsimp <;> ring
  rw [hpt]
  ring

private theorem bbmResidual_affine_scale (f : ℝ × ℝ → ℝ) (a b : ℝ) {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 3 f (p.1 - b, a * p.2)) :
    bbmResidual (fun q ↦ a * f (q.1 - b, a * q.2) + a - 1) p =
      a ^ 2 * bbmResidual f (p.1 - b, a * p.2) := by
  have hf' : ContDiffAt ℝ 3 f (1 * p.1 + (-b), a * p.2 + 0) := by
    convert hf using 2 <;> ring
  have hd : DifferentiableAt ℝ f (1 * p.1 + (-b), a * p.2 + 0) :=
    hf'.differentiableAt three_ne_zero
  have hpt : (1 * p.1 + (-b), a * p.2 + 0) = (p.1 - b, a * p.2) := by
    ext <;> dsimp <;> ring
  have hsplit : (fun q : ℝ × ℝ ↦ a * f (q.1 - b, a * q.2) + a - 1) =
      fun q ↦ a * f (1 * q.1 + (-b), a * q.2 + 0) + (a - 1) := by
    ext q; ring_nf
  have haddX : partialX (fun q ↦ a * f (q.1 - b, a * q.2) + a - 1) p =
      a * partialX f (p.1 - b, a * p.2) := by
    have hdiff1 : DifferentiableAt ℝ (fun x ↦ a * f (1 * x + (-b), a * p.2 + 0)) p.1 :=
      ((differentiableAt_fst_slice hd).comp p.1
        ((differentiableAt_id.const_mul 1).add_const (-b))).const_mul a
    rw [hsplit, partialX_add hdiff1 (differentiableAt_const _), partialX_const, add_zero,
      partialX_const_mul, partialX_affine f 1 (-b) a 0 (differentiableAt_fst_slice hd), hpt]
    ring
  have haddT : partialT (fun q ↦ a * f (q.1 - b, a * q.2) + a - 1) p =
      a ^ 2 * partialT f (p.1 - b, a * p.2) := by
    have hdiff1 : DifferentiableAt ℝ (fun t ↦ a * f (1 * p.1 + (-b), a * t + 0)) p.2 :=
      ((differentiableAt_snd_slice hd).comp p.2
        ((differentiableAt_id.const_mul a).add_const 0)).const_mul a
    rw [hsplit, partialT_add hdiff1 (differentiableAt_const _), partialT_const, add_zero,
      partialT_const_mul, partialT_affine f 1 (-b) a 0 (differentiableAt_snd_slice hd), hpt]
    ring
  have hmap : ContinuousAt (fun q : ℝ × ℝ ↦ (1 * q.1 + (-b), a * q.2 + 0)) p :=
    ((continuous_const.mul continuous_fst).add continuous_const).prodMk
      ((continuous_const.mul continuous_snd).add continuous_const) |>.continuousAt
  have hevX : partialX (fun q ↦ a * f (q.1 - b, a * q.2) + a - 1) =ᶠ[𝓝 p]
      fun q ↦ a * partialX (fun r ↦ f (1 * r.1 + (-b), a * r.2 + 0)) q := by
    filter_upwards [hmap.eventually (hf'.eventually (by simp))] with q hq
    have hdq : DifferentiableAt ℝ f (1 * q.1 + (-b), a * q.2 + 0) :=
      hq.differentiableAt three_ne_zero
    have hdiffq : DifferentiableAt ℝ (fun x ↦ a * f (1 * x + (-b), a * q.2 + 0)) q.1 :=
      ((differentiableAt_fst_slice hdq).comp q.1
        ((differentiableAt_id.const_mul 1).add_const (-b))).const_mul a
    rw [hsplit, partialX_add hdiffq (differentiableAt_const _), partialX_const, add_zero,
      partialX_const_mul]
  have hevXX : partialXX (fun q ↦ a * f (q.1 - b, a * q.2) + a - 1) =ᶠ[𝓝 p]
      fun q ↦ a * partialXX (fun r ↦ f (1 * r.1 + (-b), a * r.2 + 0)) q := by
    filter_upwards [hevX.eventually_nhds] with q hq
    rw [partialXX_apply, partialX_congr_nhds hq, partialX_const_mul, partialXX_apply]
  have haddXXT : partialXXT (fun q ↦ a * f (q.1 - b, a * q.2) + a - 1) p =
      a ^ 2 * partialXXT f (p.1 - b, a * p.2) := by
    rw [partialXXT_apply, partialT_congr_nhds hevXX, partialT_const_mul,
      ← partialXXT_apply, partialXXT_affine f 1 (-b) a 0 hf', hpt]
    ring
  rw [bbmResidual_eq, haddT, haddX, haddXXT, bbmResidual_eq]
  ring

/-! ### Section 3: One-parameter point groups, strong and weak BBM symmetries -/

/-- A one-parameter group of point transformations acting on `(x, t, u) ∈ ℝ × ℝ × ℝ`. -/
structure OneParamPointGroup where
  /-- Action `(λ, (x, t, u)) ↦ G_λ(x, t, u)`. -/
  act : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- Identity law at parameter `λ = 0`. -/
  act_zero : ∀ p, act 0 p = p
  /-- Group composition law `G_{a + b} = G_a ∘ G_b`. -/
  act_add : ∀ a b p, act (a + b) p = act a (act b p)

/-- Identity action of a `OneParamPointGroup` at `λ = 0`. -/
@[simp]
theorem OneParamPointGroup.act_zero_apply (G : OneParamPointGroup) (p : ℝ × ℝ × ℝ) :
    G.act 0 p = p :=
  G.act_zero p

/-- Composition law of a `OneParamPointGroup`. -/
theorem OneParamPointGroup.act_add_apply (G : OneParamPointGroup) (a b : ℝ) (p : ℝ × ℝ × ℝ) :
    G.act (a + b) p = G.act a (G.act b p) :=
  G.act_add a b p

/-- A function `u : ℝ × ℝ → ℝ` is `G`-invariant on `Ω` if whenever `p ∈ Ω` and the transformed
spacetime point `(q.1, q.2.1)` belongs to `Ω`, the transformed dependent value equals `u`. -/
@[expose] def IsGroupInvariantOn (G : OneParamPointGroup) (u : ℝ × ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ lam : ℝ, ∀ p ∈ Ω,
    let q := G.act lam (p.1, p.2, u p)
    (q.1, q.2.1) ∈ Ω → u (q.1, q.2.1) = q.2.2

/-- Definitional characterization of `IsGroupInvariantOn`. -/
theorem isGroupInvariantOn_iff (G : OneParamPointGroup) (u : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsGroupInvariantOn G u Ω ↔
      ∀ lam : ℝ, ∀ p ∈ Ω,
        ((G.act lam (p.1, p.2, u p)).1, (G.act lam (p.1, p.2, u p)).2.1) ∈ Ω →
          u ((G.act lam (p.1, p.2, u p)).1, (G.act lam (p.1, p.2, u p)).2.1) =
            (G.act lam (p.1, p.2, u p)).2.2 :=
  by rfl

/-- `uTilde` on `Ω'` is the graph transform of `u` on `Ω` under `Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ` via a
`C³` pullback bijection `τ : ℝ × ℝ → ℝ × ℝ` sending `Ω'` onto `Ω`. -/
@[expose] def IsGraphTransformOf (Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (u uTilde : ℝ × ℝ → ℝ)
    (Ω Ω' : Set (ℝ × ℝ)) : Prop :=
  ∃ τ : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ 3 τ Ω' ∧ Set.BijOn τ Ω' Ω ∧
    ∀ p ∈ Ω', Ψ ((τ p).1, (τ p).2, u (τ p)) = (p.1, p.2, uTilde p)

/-- Definitional characterization of `IsGraphTransformOf`. -/
theorem isGraphTransformOf_iff (Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (u uTilde : ℝ × ℝ → ℝ)
    (Ω Ω' : Set (ℝ × ℝ)) :
    IsGraphTransformOf Ψ u uTilde Ω Ω' ↔
      ∃ τ : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ 3 τ Ω' ∧ Set.BijOn τ Ω' Ω ∧
        ∀ p ∈ Ω', Ψ ((τ p).1, (τ p).2, u (τ p)) = (p.1, p.2, uTilde p) :=
  Iff.rfl

/-- Property (a) of a symmetry group for the BBM equation: every group element `G.act lam`
transforms any global BBM solution `u` (via global graph transform) into a global BBM solution. -/
@[expose] def PreservesBBMSolutions (G : OneParamPointGroup) : Prop :=
  ∀ (lam : ℝ) (u uTilde : ℝ × ℝ → ℝ),
    IsBBMSolution u →
    IsGraphTransformOf (G.act lam) u uTilde Set.univ Set.univ →
    IsBBMSolution uTilde

/-- Property (b) of a symmetry group for the BBM equation: `G` admits a non-degenerate
differential-invariant similarity ansatz `u(x, t) = α(x, t) w(r(x, t)) + β(x, t)` reducing the
BBM PDE on a nonempty open domain `Ω` to a compatible third-order ODE in `w(r)`. -/
@[expose] def AdmitsBBMSimilarityReduction (G : OneParamPointGroup) : Prop :=
  ∃ (Ω : Set (ℝ × ℝ)) (r α β : ℝ × ℝ → ℝ) (Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ),
    IsOpen Ω ∧ Ω.Nonempty ∧
    ContDiffOn ℝ 3 r Ω ∧ ContDiffOn ℝ 3 α Ω ∧ ContDiffOn ℝ 3 β Ω ∧
    (∃ p ∈ Ω, partialX r p ≠ 0 ∨ partialT r p ≠ 0) ∧
    (∀ p ∈ Ω, α p ≠ 0) ∧
    (∀ w : ℝ → ℝ, ContDiff ℝ 3 w →
      IsGroupInvariantOn G (fun p ↦ α p * w (r p) + β p) Ω) ∧
    (∀ w : ℝ → ℝ, ContDiff ℝ 3 w → ∀ p ∈ Ω,
      bbmResidual (fun q ↦ α q * w (r q) + β q) p = 0 ↔
        Φ p.1 p.2 (w (r p)) (deriv w (r p)) (deriv (deriv (deriv w)) (r p)) = 0) ∧
    (∃ w : ℝ → ℝ, ContDiff ℝ 3 w ∧
      ∀ p ∈ Ω, Φ p.1 p.2 (w (r p)) (deriv w (r p)) (deriv (deriv (deriv w)) (r p)) = 0)

/-- Strong symmetry group of the BBM equation (Section 3, Definition, properties (a) and (b)). -/
@[expose] def IsStrongBBMSymmetry (G : OneParamPointGroup) : Prop :=
  PreservesBBMSolutions G ∧ AdmitsBBMSimilarityReduction G

/-- Weak symmetry group of the BBM equation (Section 3, Definition: property (b) holds while
solution-preservation property (a) fails). -/
@[expose] def IsWeakBBMSymmetry (G : OneParamPointGroup) : Prop :=
  AdmitsBBMSimilarityReduction G ∧ ¬ PreservesBBMSolutions G

/-! ### Subsection 3.1: Translation group `(x, t, u) ↦ (x + λ, t + λ, u)` -/

/-- The one-parameter diagonal translation group `(x, t, u) ↦ (x + λ, t + λ, u)` of
Subsection 3.1. -/
@[expose] def shiftGroup : OneParamPointGroup where
  act lam p := (p.1 + lam, p.2.1 + lam, p.2.2)
  act_zero p := by simp
  act_add a b p := by
    ext <;> dsimp <;> ring

/-- Evaluation of `shiftGroup.act`. -/
@[simp]
theorem shiftGroup_act_apply (lam : ℝ) (p : ℝ × ℝ × ℝ) :
    shiftGroup.act lam p = (p.1 + lam, p.2.1 + lam, p.2.2) :=
  rfl

/-- `r(x, t) = x - t` is an invariant independent variable of `shiftGroup`. -/
theorem shiftGroup_invariant_coord (lam x t u : ℝ) :
    (shiftGroup.act lam (x, t, u)).1 - (shiftGroup.act lam (x, t, u)).2.1 = x - t := by
  simp only [shiftGroup_act_apply]
  ring

/-- `w = u` is an invariant dependent variable of `shiftGroup`. -/
theorem shiftGroup_invariant_dep (lam x t u : ℝ) :
    (shiftGroup.act lam (x, t, u)).2.2 = u :=
  rfl

/-- Every similarity profile `u(x, t) = w(x - t)` is `shiftGroup`-invariant on any `Ω`. -/
theorem isGroupInvariantOn_shiftGroup (w : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsGroupInvariantOn shiftGroup (fun p ↦ w (p.1 - p.2)) Ω := by
  intro lam p _ q _
  dsimp only [q, shiftGroup_act_apply]
  congr 1
  ring

/-- Exact similarity reduction for `shiftGroup` (Subsection 3.1): substituting `r = x - t` and
`w = u` into the BBM equation yields the autonomous ODE `w''' + w w' = 0` with no parametric
variables. -/
theorem bbmResidual_shiftGroup_ansatz {w : ℝ → ℝ} (hw : ContDiff ℝ 3 w) (p : ℝ × ℝ) :
    bbmResidual (fun q ↦ w (q.1 - q.2)) p =
      deriv (deriv (deriv w)) (p.1 - p.2) + w (p.1 - p.2) * deriv w (p.1 - p.2) := by
  have htw : (fun q : ℝ × ℝ ↦ w (q.1 - q.2)) = fun q ↦ w (q.1 - 1 * q.2) := by
    ext q; ring_nf
  have hd : Differentiable ℝ w := hw.differentiable three_ne_zero
  rw [bbmResidual_eq, htw, partialT_travelingWave 1 (hd _), partialX_travelingWave 1 (hd _),
    partialXXT_travelingWave 1 hw.contDiffAt]
  simp only [one_mul]
  ring

/-- Shifting any global BBM solution by `(λ, λ)` yields a global BBM solution. -/
theorem isBBMSolution_shift {u : ℝ × ℝ → ℝ} (hu : IsBBMSolution u) (lam : ℝ) :
    IsBBMSolution (fun p ↦ u (p.1 - lam, p.2 - lam)) := by
  refine ⟨hu.1.comp
    ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)), ?_⟩
  intro p
  rw [bbmResidual_shift u lam lam hu.1.contDiffAt]
  exact hu.2 (p.1 - lam, p.2 - lam)

/-- `shiftGroup` preserves global BBM solutions (property (a)). -/
theorem preservesBBMSolutions_shiftGroup : PreservesBBMSolutions shiftGroup := by
  intro lam u uTilde hu ⟨τ, _, _, hτ⟩
  have heq : uTilde = fun p ↦ u (p.1 - lam, p.2 - lam) := by
    ext p
    have hp := hτ p (Set.mem_univ p)
    simp only [shiftGroup_act_apply, Prod.mk.injEq] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    have hτ1 : (τ p).1 = p.1 - lam := by linarith
    have hτ2 : (τ p).2 = p.2 - lam := by linarith
    have hτp : τ p = (p.1 - lam, p.2 - lam) := Prod.ext hτ1 hτ2
    rw [← h3, hτp]
  rw [heq]
  exact isBBMSolution_shift hu lam

/-- `shiftGroup` is a strong symmetry group of the BBM equation. -/
theorem isStrongBBMSymmetry_shiftGroup : IsStrongBBMSymmetry shiftGroup := by
  refine ⟨preservesBBMSolutions_shiftGroup, ?_⟩
  refine ⟨Set.univ, fun p ↦ p.1 - p.2, fun _ ↦ 1, fun _ ↦ 0,
    fun _ _ w0 w1 w3 ↦ w3 + w0 * w1, isOpen_univ, Set.univ_nonempty,
    (contDiff_fst.sub contDiff_snd).contDiffOn, contDiffOn_const, contDiffOn_const,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(0, 0), Set.mem_univ _, Or.inl ?_⟩
    rw [partialX_def]
    have h1 : (fun x : ℝ ↦ x - (0 : ℝ)) = id := by ext x; simp
    rw [h1, deriv_id]
    exact one_ne_zero
  · intro _ _; exact one_ne_zero
  · intro w _
    have hsimp : (fun p : ℝ × ℝ ↦ (1 : ℝ) * w (p.1 - p.2) + 0) = fun p ↦ w (p.1 - p.2) := by
      ext p; ring
    rw [hsimp]
    exact isGroupInvariantOn_shiftGroup w Set.univ
  · intro w hw p _
    have hsimp : (fun q : ℝ × ℝ ↦ (1 : ℝ) * w (q.1 - q.2) + 0) = fun q ↦ w (q.1 - q.2) := by
      ext q; ring
    rw [hsimp, bbmResidual_shiftGroup_ansatz hw p]
  · refine ⟨fun _ ↦ 0, contDiff_const, fun p _ ↦ ?_⟩
    simp

/-! ### Subsection 3.2: Scaling group `(x, t, u) ↦ (e^λ x, t, e^λ u)` -/

/-- The one-parameter scaling group `(x, t, u) ↦ (e^λ x, t, e^λ u)` of Subsection 3.2
(written in exponential group parameterization `e^λ > 0`). -/
@[expose] def scalingWeakGroup : OneParamPointGroup where
  act lam p := (Real.exp lam * p.1, p.2.1, Real.exp lam * p.2.2)
  act_zero p := by simp
  act_add a b p := by
    ext <;> dsimp <;> rw [Real.exp_add] <;> ring

/-- Evaluation of `scalingWeakGroup.act`. -/
@[simp]
theorem scalingWeakGroup_act_apply (lam : ℝ) (p : ℝ × ℝ × ℝ) :
    scalingWeakGroup.act lam p = (Real.exp lam * p.1, p.2.1, Real.exp lam * p.2.2) :=
  rfl

/-- `r(x, t) = t` is an invariant independent variable of `scalingWeakGroup`. -/
theorem scalingWeakGroup_invariant_coord (lam x t u : ℝ) :
    (scalingWeakGroup.act lam (x, t, u)).2.1 = t :=
  rfl

/-- `w = u / x` (`x ≠ 0`) is an invariant dependent variable of `scalingWeakGroup`, with
nonzero transformed spatial coordinate. -/
theorem scalingWeakGroup_invariant_ratio {lam x t u : ℝ} (hx : x ≠ 0) :
    (scalingWeakGroup.act lam (x, t, u)).2.2 / (scalingWeakGroup.act lam (x, t, u)).1 = u / x ∧
      (scalingWeakGroup.act lam (x, t, u)).1 ≠ 0 := by
  dsimp only [scalingWeakGroup_act_apply]
  exact ⟨mul_div_mul_left u x (Real.exp_ne_zero lam), mul_ne_zero (Real.exp_ne_zero lam) hx⟩

/-- Every similarity profile `u(x, t) = x * w(t)` is `scalingWeakGroup`-invariant on any `Ω`. -/
theorem isGroupInvariantOn_scalingWeakGroup (w : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsGroupInvariantOn scalingWeakGroup (fun p ↦ p.1 * w p.2) Ω := by
  intro lam p _ q _
  dsimp only [q, scalingWeakGroup_act_apply]
  ring

/-- Exact similarity reduction for `scalingWeakGroup` (Subsection 3.2): substituting `r = t` and
`w = u / x` (`u(x, t) = x w(t)`) into the BBM equation gives `x (w^2 + w_r) + w = 0`, which has
`x` as a parametric variable and admits the compatible solution `w = 0`. -/
theorem bbmResidual_scalingWeakGroup_ansatz {w : ℝ → ℝ} (hw : ContDiff ℝ 3 w) (p : ℝ × ℝ) :
    bbmResidual (fun q ↦ q.1 * w q.2) p = p.1 * (w p.2 ^ 2 + deriv w p.2) + w p.2 := by
  have hdx : ∀ q : ℝ × ℝ, partialX (fun r ↦ r.1 * w r.2) q = w q.2 := by
    intro q
    rw [partialX_def]
    have hd : HasDerivAt (fun x : ℝ ↦ x * w q.2) (1 * w q.2) q.1 :=
      (hasDerivAt_id q.1).mul_const (w q.2)
    rw [hd.deriv, one_mul]
  have hdt : partialT (fun r ↦ r.1 * w r.2) p = p.1 * deriv w p.2 := by
    rw [partialT_def]
    have hd : HasDerivAt (fun t : ℝ ↦ p.1 * w t) (p.1 * deriv w p.2) p.2 :=
      ((hw.differentiable three_ne_zero p.2).hasDerivAt).const_mul p.1
    rw [hd.deriv]
  have hdxx : ∀ q : ℝ × ℝ, partialXX (fun r ↦ r.1 * w r.2) q = 0 := by
    intro q
    have hfn : partialX (fun r ↦ r.1 * w r.2) = fun r ↦ w r.2 := funext hdx
    rw [partialXX_apply, hfn, partialX_def]
    dsimp only
    exact deriv_const q.1 (w q.2)
  have hdxxt : partialXXT (fun r ↦ r.1 * w r.2) p = 0 := by
    have hfn : partialXX (fun r ↦ r.1 * w r.2) = fun _ ↦ 0 := funext hdxx
    rw [partialXXT_apply, hfn, partialT_const]
  rw [bbmResidual_eq, hdt, hdx, hdxxt]
  ring

/-- Rescaling the solitary-wave solution `bbmSoliton` via `scalingWeakGroup.act (Real.log 2)`
produces `uTilde(x, t) = 2 * bbmSoliton (x / 2, t)`, whose BBM residual is strictly positive at
`(1, 0)`. -/
theorem bbmResidual_scalingWeakGroup_soliton_ne_zero :
    bbmResidual (fun p ↦ 2 * bbmSoliton (p.1 / 2, p.2)) (1, 0) ≠ 0 := by
  let F : ℝ → ℝ := fun r ↦ 2 * sechSq ((1 / 8 : ℝ) * r)
  have hF : ContDiff ℝ (⊤ : ℕ∞ω) F :=
    contDiff_const.mul (sechSq_contDiff.comp (contDiff_const.mul contDiff_id))
  have hEq : (fun p : ℝ × ℝ ↦ 2 * bbmSoliton (p.1 / 2, p.2)) =
      fun q ↦ F (q.1 - (8 / 3 : ℝ) * q.2) := by
    ext q
    simp only [bbmSoliton_eq, F]
    congr 2
    ring
  have hd1 : ∀ r, deriv F r = (1 / 4 : ℝ) * deriv sechSq ((1 / 8 : ℝ) * r) := by
    intro r
    dsimp [F]
    rw [deriv_const_mul_field,
      deriv_comp_mul_left (sechSq_contDiff.differentiable (by simp)) (1 / 8 : ℝ) r]
    ring
  have hcd1 : ContDiff ℝ (⊤ : ℕ∞ω) (deriv sechSq) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ deriv_contDiffAt sechSq_contDiff.contDiffAt
  have hd2 : ∀ r, deriv (deriv F) r = (1 / 32 : ℝ) * deriv (deriv sechSq) ((1 / 8 : ℝ) * r) := by
    intro r
    have hfn : deriv F = fun y ↦ (1 / 4 : ℝ) * deriv sechSq ((1 / 8 : ℝ) * y) := funext hd1
    rw [hfn, deriv_const_mul_field,
      deriv_comp_mul_left (hcd1.differentiable (by simp)) (1 / 8 : ℝ) r]
    ring
  have hcd2 : ContDiff ℝ (⊤ : ℕ∞ω) (deriv (deriv sechSq)) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ deriv_contDiffAt hcd1.contDiffAt
  have hd3 : ∀ r, deriv (deriv (deriv F)) r =
      (1 / 256 : ℝ) * deriv (deriv (deriv sechSq)) ((1 / 8 : ℝ) * r) := by
    intro r
    have hfn : deriv (deriv F) = fun y ↦ (1 / 32 : ℝ) * deriv (deriv sechSq) ((1 / 8 : ℝ) * y) :=
      funext hd2
    rw [hfn, deriv_const_mul_field,
      deriv_comp_mul_left (hcd2.differentiable (by simp)) (1 / 8 : ℝ) r]
    ring
  have hpt : (1 : ℝ) - (8 / 3 : ℝ) * (0 : ℝ) = 1 := by ring
  have hres : bbmResidual (fun p ↦ 2 * bbmSoliton (p.1 / 2, p.2)) (1, 0) =
      (3 / 4 : ℝ) * Real.tanh (1 / 8) ^ 3 * sechSq (1 / 8) := by
    have hsol12 : bbmSoliton (1 / 2, 0) = sechSq (1 / 8) := by
      rw [bbmSoliton_eq]
      congr 1
      ring
    rw [bbmResidual_eq, hEq,
      partialT_travelingWave (8 / 3 : ℝ) ((hF.of_le le_top).differentiable three_ne_zero _),
      partialX_travelingWave (8 / 3 : ℝ) ((hF.of_le le_top).differentiable three_ne_zero _),
      partialXXT_travelingWave (8 / 3 : ℝ) (hF.of_le le_top).contDiffAt,
      hpt, hd1 1, hd3 1, deriv_sechSq, deriv3_sechSq]
    dsimp [F]
    have h18 : (1 / 8 : ℝ) * 1 = 1 / 8 := mul_one _
    rw [h18, hsol12]
    calc -(8 / 3) * ((1 / 4) * (-2 * Real.tanh (1 / 8) * sechSq (1 / 8))) +
            (1 / 4) * (-2 * Real.tanh (1 / 8) * sechSq (1 / 8)) +
            2 * sechSq (1 / 8) * ((1 / 4) * (-2 * Real.tanh (1 / 8) * sechSq (1 / 8))) -
            -(8 / 3) * ((1 / 256) *
              ((-8 + 24 * sechSq (1 / 8)) * Real.tanh (1 / 8) * sechSq (1 / 8)))
        = (3 / 4) * (1 - sechSq (1 / 8)) * Real.tanh (1 / 8) * sechSq (1 / 8) := by ring
      _ = (3 / 4) * Real.tanh (1 / 8) ^ 3 * sechSq (1 / 8) := by
          rw [sechSq_eq_one_sub_tanh_sq (1 / 8)]; ring
  rw [hres]
  have htanh : 0 < Real.tanh (1 / 8 : ℝ) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)
  have hsech : 0 < sechSq (1 / 8 : ℝ) := by
    rw [sechSq_eq]
    exact div_pos zero_lt_one (sq_pos_of_pos (Real.cosh_pos _))
  exact ne_of_gt (mul_pos (mul_pos (by norm_num) (pow_pos htanh 3)) hsech)

/-- `scalingWeakGroup` does NOT preserve global BBM solutions (property (a) fails). -/
theorem not_preservesBBMSolutions_scalingWeakGroup :
    ¬ PreservesBBMSolutions scalingWeakGroup := by
  intro hpres
  let uTilde : ℝ × ℝ → ℝ := fun p ↦ 2 * bbmSoliton (p.1 / 2, p.2)
  have hgraph : IsGraphTransformOf (scalingWeakGroup.act (Real.log 2))
      bbmSoliton uTilde Set.univ Set.univ := by
    refine ⟨fun p ↦ (p.1 / 2, p.2), ?_, ?_, ?_⟩
    · exact ((contDiff_fst.div_const 2).prodMk contDiff_snd).contDiffOn
    · refine Set.bijOn_univ.mpr ⟨fun p q h ↦ ?_, fun p ↦ ⟨(2 * p.1, p.2), ?_⟩⟩
      · simp only [Prod.mk.injEq] at h
        exact Prod.ext (by linarith [h.1]) h.2
      · ext <;> simp
    · intro p _
      simp only [scalingWeakGroup_act_apply, Real.exp_log two_pos, uTilde]
      ext <;> simp; ring
  have hsol := hpres (Real.log 2) bbmSoliton uTilde bbmSoliton_isBBMSolution hgraph
  exact bbmResidual_scalingWeakGroup_soliton_ne_zero (hsol.2 (1, 0))

/-- `scalingWeakGroup` is a weak symmetry group of the BBM equation (Section 3.2). -/
theorem isWeakBBMSymmetry_scalingWeakGroup : IsWeakBBMSymmetry scalingWeakGroup := by
  refine ⟨?_, not_preservesBBMSolutions_scalingWeakGroup⟩
  let Ω : Set (ℝ × ℝ) := {p | p.1 ≠ 0}
  refine ⟨Ω, fun p ↦ p.2, fun p ↦ p.1, fun _ ↦ 0,
    fun x _ w0 w1 _ ↦ x * (w0 ^ 2 + w1) + w0,
    isOpen_ne.preimage continuous_fst, ⟨(1, 0), one_ne_zero⟩,
    contDiff_snd.contDiffOn, contDiff_fst.contDiffOn, contDiffOn_const,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(1, 0), one_ne_zero, Or.inr ?_⟩
    rw [partialT_def]
    have hid : (fun t : ℝ ↦ ((1, 0).1, t).2) = id := rfl
    rw [hid, deriv_id]
    exact one_ne_zero
  · intro p hp; exact hp
  · intro w _
    have hsimp : (fun p : ℝ × ℝ ↦ p.1 * w p.2 + 0) = fun p ↦ p.1 * w p.2 := by
      ext p; ring
    rw [hsimp]
    exact isGroupInvariantOn_scalingWeakGroup w Ω
  · intro w hw p _
    have hsimp : (fun q : ℝ × ℝ ↦ q.1 * w q.2 + 0) = fun q ↦ q.1 * w q.2 := by
      ext q; ring
    rw [hsimp, bbmResidual_scalingWeakGroup_ansatz hw p]
  · refine ⟨fun _ ↦ 0, contDiff_const, fun p _ ↦ ?_⟩
    simp

/-! ### Subsection 3.3: Parabolic group `(x + 2 λ t + λ^2, t + λ, u + 8 λ t + 4 λ^2)` -/

/-- The one-parameter parabolic transformation group
`(x, t, u) ↦ (x + 2 λ t + λ^2, t + λ, u + 8 λ t + 4 λ^2)` of Subsection 3.3. -/
@[expose] def parabolicWeakGroup : OneParamPointGroup where
  act lam p :=
    (p.1 + 2 * lam * p.2.1 + lam ^ 2, p.2.1 + lam, p.2.2 + 8 * lam * p.2.1 + 4 * lam ^ 2)
  act_zero p := by
    ext <;> dsimp <;> ring
  act_add a b p := by
    ext <;> dsimp <;> ring

/-- Evaluation of `parabolicWeakGroup.act`. -/
@[simp]
theorem parabolicWeakGroup_act_apply (lam : ℝ) (p : ℝ × ℝ × ℝ) :
    parabolicWeakGroup.act lam p =
      (p.1 + 2 * lam * p.2.1 + lam ^ 2, p.2.1 + lam, p.2.2 + 8 * lam * p.2.1 + 4 * lam ^ 2) :=
  rfl

/-- `r(x, t) = x - t^2` is an exact invariant independent variable of `parabolicWeakGroup`. -/
theorem parabolicWeakGroup_invariant_coord (lam x t u : ℝ) :
    let q := parabolicWeakGroup.act lam (x, t, u)
    q.1 - q.2.1 ^ 2 = x - t ^ 2 := by
  dsimp [parabolicWeakGroup]
  ring

/-- `w = u - 4 t^2` is an exact invariant dependent variable of `parabolicWeakGroup`. -/
theorem parabolicWeakGroup_invariant_dep (lam x t u : ℝ) :
    let q := parabolicWeakGroup.act lam (x, t, u)
    q.2.2 - 4 * q.2.1 ^ 2 = u - 4 * t ^ 2 := by
  dsimp [parabolicWeakGroup]
  ring

/-- Every similarity profile `u(x, t) = w(x - t^2) + 4 t^2` is `parabolicWeakGroup`-invariant
on any `Ω`. -/
theorem isGroupInvariantOn_parabolicWeakGroup (w : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsGroupInvariantOn parabolicWeakGroup (fun p ↦ w (p.1 - p.2 ^ 2) + 4 * p.2 ^ 2) Ω := by
  intro lam p _ q _
  dsimp only [q, parabolicWeakGroup_act_apply]
  have hr : (p.1 + 2 * lam * p.2 + lam ^ 2) - (p.2 + lam) ^ 2 = p.1 - p.2 ^ 2 := by ring
  rw [hr]
  ring

/-- Exact BBM substitution identity for `parabolicWeakGroup` (Subsection 3.3): substituting
`u(x, t) = w(x - t^2) + 4 t^2` into `bbmResidual u (x, t)` produces
`w w' + w' + (8 + 2 w''' - 2 w') t + 4 w' t^2`. -/
theorem bbmResidual_parabolicWeakGroup_ansatz {w : ℝ → ℝ} (hw : ContDiff ℝ 3 w) (p : ℝ × ℝ) :
    bbmResidual (fun q ↦ w (q.1 - q.2 ^ 2) + 4 * q.2 ^ 2) p =
      w (p.1 - p.2 ^ 2) * deriv w (p.1 - p.2 ^ 2) + deriv w (p.1 - p.2 ^ 2) +
        (8 + 2 * deriv (deriv (deriv w)) (p.1 - p.2 ^ 2) - 2 * deriv w (p.1 - p.2 ^ 2)) * p.2 +
        4 * deriv w (p.1 - p.2 ^ 2) * p.2 ^ 2 := by
  have hd : Differentiable ℝ w := hw.differentiable three_ne_zero
  have hcd1 : ContDiff ℝ 2 (deriv w) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ deriv_contDiffAt hw.contDiffAt
  have hcd2 : ContDiff ℝ 1 (deriv (deriv w)) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ deriv_contDiffAt hcd1.contDiffAt
  have hdx : ∀ q : ℝ × ℝ,
      partialX (fun s ↦ w (s.1 - s.2 ^ 2) + 4 * s.2 ^ 2) q = deriv w (q.1 - q.2 ^ 2) := by
    intro q
    have hinner : HasDerivAt (fun x : ℝ ↦ x - q.2 ^ 2) 1 q.1 := by
      simpa using (hasDerivAt_id q.1).sub_const (q.2 ^ 2)
    have hcomp := ((hd (q.1 - q.2 ^ 2)).hasDerivAt.comp q.1 hinner).add_const (4 * q.2 ^ 2)
    rw [hasDerivAt_partialX_eq hcomp, mul_one]
  have hdt : partialT (fun s ↦ w (s.1 - s.2 ^ 2) + 4 * s.2 ^ 2) p =
      -2 * p.2 * deriv w (p.1 - p.2 ^ 2) + 8 * p.2 := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * p.2) p.2 := by
      convert (hasDerivAt_id p.2).mul (hasDerivAt_id p.2) using 1
      · ext t; simp [sq]
      · simp only [id_eq]; ring
    have hinner : HasDerivAt (fun t : ℝ ↦ p.1 - t ^ 2) (-(2 * p.2)) p.2 := by
      convert (hasDerivAt_const p.2 p.1).sub hsq using 1
      ring
    have hterm2 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2) (4 * (2 * p.2)) p.2 :=
      hsq.const_mul 4
    have htot := ((hd (p.1 - p.2 ^ 2)).hasDerivAt.comp p.2 hinner).add hterm2
    rw [hasDerivAt_partialT_eq htot]
    ring
  have hdxx : ∀ q : ℝ × ℝ,
      partialXX (fun s ↦ w (s.1 - s.2 ^ 2) + 4 * s.2 ^ 2) q =
        deriv (deriv w) (q.1 - q.2 ^ 2) := by
    intro q
    have hfn : partialX (fun s ↦ w (s.1 - s.2 ^ 2) + 4 * s.2 ^ 2) =
        fun s ↦ deriv w (s.1 - s.2 ^ 2) := funext hdx
    rw [partialXX_apply, hfn]
    have hinner : HasDerivAt (fun x : ℝ ↦ x - q.2 ^ 2) 1 q.1 := by
      simpa using (hasDerivAt_id q.1).sub_const (q.2 ^ 2)
    have hcomp := (hcd1.differentiable two_ne_zero (q.1 - q.2 ^ 2)).hasDerivAt.comp q.1 hinner
    rw [hasDerivAt_partialX_eq hcomp, mul_one]
  have hdxxt : partialXXT (fun s ↦ w (s.1 - s.2 ^ 2) + 4 * s.2 ^ 2) p =
      -2 * p.2 * deriv (deriv (deriv w)) (p.1 - p.2 ^ 2) := by
    have hfn : partialXX (fun s ↦ w (s.1 - s.2 ^ 2) + 4 * s.2 ^ 2) =
        fun s ↦ deriv (deriv w) (s.1 - s.2 ^ 2) := funext hdxx
    rw [partialXXT_apply, hfn]
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * p.2) p.2 := by
      convert (hasDerivAt_id p.2).mul (hasDerivAt_id p.2) using 1
      · ext t; simp [sq]
      · simp only [id_eq]; ring
    have hinner : HasDerivAt (fun t : ℝ ↦ p.1 - t ^ 2) (-(2 * p.2)) p.2 := by
      convert (hasDerivAt_const p.2 p.1).sub hsq using 1
      ring
    have hcomp := (hcd2.differentiable one_ne_zero (p.1 - p.2 ^ 2)).hasDerivAt.comp p.2 hinner
    rw [hasDerivAt_partialT_eq hcomp]
    ring
  rw [bbmResidual_eq, hdt, hdx, hdxxt]
  ring

/-- Incompatibility of the `parabolicWeakGroup` reduced equation (Subsection 3.3): no `C³`
function `w : ℝ → ℝ` makes `u(x, t) = w(x - t^2) + 4 t^2` solve the BBM equation on any
nonempty open set `Ω ⊆ ℝ × ℝ`. -/
theorem parabolicWeakGroup_ansatz_incompatible {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) {w : ℝ → ℝ} (hw : ContDiff ℝ 3 w) :
    ¬ ∀ p ∈ Ω, bbmResidual (fun q ↦ w (q.1 - q.2 ^ 2) + 4 * q.2 ^ 2) p = 0 := by
  intro hsol
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ p₀ hp₀
  have hquad_zero : ∀ {r t₀ : ℝ} {δ' : ℝ}, 0 < δ' →
      (∀ s : ℝ, |s| < δ' → (r + (t₀ + s) ^ 2, t₀ + s) ∈ Ω) →
      deriv w r = 0 := by
    intro r t₀ δ' hδ' hmem
    let ε := δ' / 3
    have hε : 0 < ε := by positivity
    have hp0 : (r + (t₀ + 0) ^ 2, t₀ + 0) ∈ Ω :=
      hmem 0 (by simpa [abs_zero] using hδ')
    have hp1 : (r + (t₀ + ε) ^ 2, t₀ + ε) ∈ Ω :=
      hmem ε (by rw [abs_of_pos hε]; dsimp [ε]; linarith)
    have hp2 : (r + (t₀ + 2 * ε) ^ 2, t₀ + 2 * ε) ∈ Ω :=
      hmem (2 * ε) (by rw [abs_of_pos (by linarith)]; dsimp [ε]; linarith)
    have he0 := hsol _ hp0
    have he1 := hsol _ hp1
    have he2 := hsol _ hp2
    rw [bbmResidual_parabolicWeakGroup_ansatz hw] at he0 he1 he2
    have hr0 : r + (t₀ + 0) ^ 2 - (t₀ + 0) ^ 2 = r := by ring
    have hr1 : r + (t₀ + ε) ^ 2 - (t₀ + ε) ^ 2 = r := by ring
    have hr2 : r + (t₀ + 2 * ε) ^ 2 - (t₀ + 2 * ε) ^ 2 = r := by ring
    rw [hr0] at he0
    rw [hr1] at he1
    rw [hr2] at he2
    have hdiff : (w r * deriv w r + deriv w r +
          (8 + 2 * deriv (deriv (deriv w)) r - 2 * deriv w r) * (t₀ + 2 * ε) +
          4 * deriv w r * (t₀ + 2 * ε) ^ 2) -
        2 * (w r * deriv w r + deriv w r +
          (8 + 2 * deriv (deriv (deriv w)) r - 2 * deriv w r) * (t₀ + ε) +
          4 * deriv w r * (t₀ + ε) ^ 2) +
        (w r * deriv w r + deriv w r +
          (8 + 2 * deriv (deriv (deriv w)) r - 2 * deriv w r) * (t₀ + 0) +
          4 * deriv w r * (t₀ + 0) ^ 2) = 0 := by
      linarith
    have hfac : (w r * deriv w r + deriv w r +
          (8 + 2 * deriv (deriv (deriv w)) r - 2 * deriv w r) * (t₀ + 2 * ε) +
          4 * deriv w r * (t₀ + 2 * ε) ^ 2) -
        2 * (w r * deriv w r + deriv w r +
          (8 + 2 * deriv (deriv (deriv w)) r - 2 * deriv w r) * (t₀ + ε) +
          4 * deriv w r * (t₀ + ε) ^ 2) +
        (w r * deriv w r + deriv w r +
          (8 + 2 * deriv (deriv (deriv w)) r - 2 * deriv w r) * (t₀ + 0) +
          4 * deriv w r * (t₀ + 0) ^ 2) = 8 * ε ^ 2 * deriv w r := by
      ring
    rw [hfac] at hdiff
    have h8ε : 8 * ε ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp hdiff).resolve_left h8ε
  let r₀ := p₀.1 - p₀.2 ^ 2
  let η := min 1 (δ / (4 * (|p₀.2| + 1) + 4))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hshift_mem : ∀ h s : ℝ, |h| < δ / 2 → |s| < η →
      (r₀ + h + (p₀.2 + s) ^ 2, p₀.2 + s) ∈ Ω := by
    intro h s hh hs
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hs1 : |s| < 1 := lt_of_lt_of_le hs (min_le_left _ _)
    have hs2 : |s| < δ / (4 * (|p₀.2| + 1) + 4) := lt_of_lt_of_le hs (min_le_right _ _)
    have hden : 4 ≤ 4 * (|p₀.2| + 1) + 4 := by
      have : 0 ≤ |p₀.2| := abs_nonneg _
      linarith
    have hs_quarter : |s| < δ / 4 :=
      lt_of_lt_of_le hs2 (div_le_div_of_nonneg_left hδ.le (by norm_num) hden)
    constructor
    · rw [Real.dist_eq]
      have hdx : (r₀ + h + (p₀.2 + s) ^ 2) - p₀.1 = h + (2 * p₀.2 * s + s ^ 2) := by
        dsimp [r₀]; ring
      rw [hdx]
      have hsq : |s ^ 2| ≤ |s| := by
        rw [abs_pow, sq]
        exact mul_le_of_le_one_left (abs_nonneg s) hs1.le
      have h2ps : |2 * p₀.2 * s + s ^ 2| < δ / 2 := by
        calc |2 * p₀.2 * s + s ^ 2| ≤ |2 * p₀.2 * s| + |s ^ 2| := abs_add_le _ _
          _ ≤ 2 * |p₀.2| * |s| + |s| := by
                rw [abs_mul, abs_mul, Nat.abs_ofNat]
                linarith
          _ = (2 * |p₀.2| + 1) * |s| := by ring
          _ ≤ (2 * (|p₀.2| + 1) + 2) * |s| := by
                gcongr <;> linarith
          _ < (2 * (|p₀.2| + 1) + 2) * (δ / (4 * (|p₀.2| + 1) + 4)) := by
                gcongr
          _ = δ / 2 := by
                have hne0 : 2 * (|p₀.2| + 1) + 2 ≠ 0 := by positivity
                calc (2 * (|p₀.2| + 1) + 2) * (δ / (4 * (|p₀.2| + 1) + 4))
                    = (2 * (|p₀.2| + 1) + 2) * δ / (2 * (2 * (|p₀.2| + 1) + 2)) := by ring
                  _ = δ / 2 := by field_simp [hne0]
      calc |h + (2 * p₀.2 * s + s ^ 2)| ≤ |h| + |2 * p₀.2 * s + s ^ 2| := abs_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add hh h2ps
        _ = δ := add_halves δ
    · rw [Real.dist_eq]
      have hdt : (p₀.2 + s) - p₀.2 = s := by ring
      rw [hdt]
      linarith
  have hnear : ∀ h : ℝ, |h| < δ / 2 → deriv w (r₀ + h) = 0 :=
    fun h hh ↦ hquad_zero (r := r₀ + h) (t₀ := p₀.2) hη fun s hs ↦ hshift_mem h s hh hs
  have hev1 : deriv w =ᶠ[𝓝 r₀] fun _ ↦ 0 := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Metric.ball r₀ (δ / 2), Metric.ball_mem_nhds r₀ (by linarith), fun r hr ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hr
    have hshift : r₀ + (r - r₀) = r := by ring
    rw [← hshift]
    exact hnear (r - r₀) hr
  have hd1_r0 : deriv w r₀ = 0 := hev1.self_of_nhds
  have hev2 : deriv (deriv w) =ᶠ[𝓝 r₀] fun _ ↦ 0 := by
    filter_upwards [hev1.eventually_nhds] with r hr
    rw [Filter.EventuallyEq.deriv_eq hr, deriv_const]
  have hd3_r0 : deriv (deriv (deriv w)) r₀ = 0 := by
    rw [hev2.deriv_eq, deriv_const]
  have hp_plus : (r₀ + 0 + (p₀.2 + η / 2) ^ 2, p₀.2 + η / 2) ∈ Ω :=
    hshift_mem 0 (η / 2) (by simpa [abs_zero] using half_pos hδ)
      (by rw [abs_of_pos (half_pos hη)]; linarith)
  have hp_minus : (r₀ + 0 + (p₀.2 + (-η / 2)) ^ 2, p₀.2 + (-η / 2)) ∈ Ω :=
    hshift_mem 0 (-η / 2) (by simpa [abs_zero] using half_pos hδ)
      (by
        rw [abs_div, abs_neg, abs_of_pos hη, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith)
  have he_plus := hsol _ hp_plus
  have he_minus := hsol _ hp_minus
  rw [bbmResidual_parabolicWeakGroup_ansatz hw] at he_plus he_minus
  have hr_plus : r₀ + 0 + (p₀.2 + η / 2) ^ 2 - (p₀.2 + η / 2) ^ 2 = r₀ := by ring
  have hr_minus : r₀ + 0 + (p₀.2 + (-η / 2)) ^ 2 - (p₀.2 + (-η / 2)) ^ 2 = r₀ := by ring
  rw [hr_plus, hd1_r0, hd3_r0] at he_plus
  rw [hr_minus, hd1_r0, hd3_r0] at he_minus
  linarith

/-- Counterexample to the paper's printed `t`-coefficient sign in Subsection 3.3
(`8 - 2 w''' - 2 w'` vs. the true `8 + 2 w''' - 2 w'`): for `w(r) = r^3 / 6` at `(1, 1)`, the
exact BBM residual is `10`, whereas the paper's printed formula gives `6 ≠ 10`. -/
theorem parabolicWeakGroup_printed_sign_counterexample :
    let w : ℝ → ℝ := fun r ↦ r ^ 3 / 6
    bbmResidual (fun q ↦ w (q.1 - q.2 ^ 2) + 4 * q.2 ^ 2) (1, 1) = 10 ∧
      w (1 - 1 ^ 2) * deriv w (1 - 1 ^ 2) + deriv w (1 - 1 ^ 2) +
        (8 - 2 * deriv (deriv (deriv w)) (1 - 1 ^ 2) - 2 * deriv w (1 - 1 ^ 2)) * 1 +
        4 * deriv w (1 - 1 ^ 2) * 1 ^ 2 = 6 := by
  dsimp only
  let w : ℝ → ℝ := fun r ↦ r ^ 3 / 6
  have hw : ContDiff ℝ 3 w := (contDiff_id.pow 3).div_const 6
  have hd1 : deriv w = fun r ↦ r ^ 2 / 2 := by
    ext r
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
      convert (hasDerivAt_id r).mul (hasDerivAt_id r) using 1
      · ext x; simp [sq]
      · simp only [id_eq]; ring
    have hcube : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * r ^ 2) r := by
      convert (hasDerivAt_id r).mul hsq using 1
      · ext x; simp [pow_succ']
      · simp [sq]; ring
    have h := hcube.div_const 6
    rw [h.deriv]
    ring
  have hd2 : deriv (deriv w) = fun r ↦ r := by
    ext r
    rw [hd1]
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * r) r := by
      convert (hasDerivAt_id r).mul (hasDerivAt_id r) using 1
      · ext y; simp [sq]
      · simp only [id_eq]; ring
    have h := hsq.div_const 2
    rw [h.deriv]
    ring
  have hd3 : deriv (deriv (deriv w)) = fun _ ↦ 1 := by
    ext r
    rw [hd2]
    exact deriv_id r
  rw [bbmResidual_parabolicWeakGroup_ansatz hw (1, 1), hd3, hd1]
  dsimp [w]
  constructor <;> norm_num

/-! ### Section 5: Solution transformations, sharp repair, and rational solutions -/

/-- Section 5, Transformation 1: spatial translation `u(x, t) = f(x - ε, t)` preserves global
BBM solutions for all `ε : ℝ`. -/
theorem isBBMSolution_spatialShift {f : ℝ × ℝ → ℝ} (hf : IsBBMSolution f) (ε : ℝ) :
    IsBBMSolution (fun p ↦ f (p.1 - ε, p.2)) := by
  have heq : (fun p : ℝ × ℝ ↦ f (p.1 - ε, p.2)) = fun p ↦ f (p.1 - ε, p.2 - 0) := by
    ext p; ring_nf
  rw [heq]
  refine ⟨hf.1.comp
    ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)), ?_⟩
  intro p
  rw [bbmResidual_shift f ε 0 hf.1.contDiffAt]
  exact hf.2 (p.1 - ε, p.2 - 0)

/-- Section 5, Transformation 2: oblique spacetime translation `u(x, t) = f(x - α ε, t - ε)`
preserves global BBM solutions for all `ε α : ℝ`. -/
theorem isBBMSolution_galileanShift {f : ℝ × ℝ → ℝ} (hf : IsBBMSolution f) (ε α : ℝ) :
    IsBBMSolution (fun p ↦ f (p.1 - α * ε, p.2 - ε)) := by
  refine ⟨hf.1.comp
    ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)), ?_⟩
  intro p
  rw [bbmResidual_shift f (α * ε) ε hf.1.contDiffAt]
  exact hf.2 (p.1 - α * ε, p.2 - ε)

/-- Section 5, sharp repair of Transformation 3: for every global BBM solution `f` and all
`ε α : ℝ`, the time-rescaled affine transform
`u(x, t) = e^{-ε} f(x - α ε, e^{-ε} t) + e^{-ε} - 1` is again a global BBM solution. -/
theorem isBBMSolution_scalingShiftRepair {f : ℝ × ℝ → ℝ} (hf : IsBBMSolution f) (ε α : ℝ) :
    IsBBMSolution (fun p ↦
      Real.exp (-ε) * f (p.1 - α * ε, Real.exp (-ε) * p.2) + Real.exp (-ε) - 1) := by
  let a := Real.exp (-ε)
  have hcd : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ a * f (p.1 - α * ε, a * p.2) + a - 1) :=
    ((contDiff_const.mul
      (hf.1.comp
        ((contDiff_fst.sub contDiff_const).prodMk (contDiff_const.mul contDiff_snd)))).add
      contDiff_const).sub contDiff_const
  refine ⟨hcd, fun p ↦ ?_⟩
  rw [bbmResidual_affine_scale f a (α * ε) hf.1.contDiffAt,
    hf.2 (p.1 - α * ε, a * p.2), mul_zero]

/-- Counterexample to the paper's printed third formula in Section 5,
`u(x, t) = exp((u(x, t) + 1) ε) f(x - α ε, exp(-ε t) t)`: for every `ε > 0` and every `α : ℝ`,
taking the constant BBM solution `f ≡ 1 / ε` yields no function `u : ℝ × ℝ → ℝ` (and hence no
BBM solution) satisfying the implicit identity, since at `(0, 0)` the right-hand side satisfies
`exp((u(0, 0) + 1) ε) / ε ≥ u(0, 0) + 1 + 1 / ε > u(0, 0)`. -/
theorem printed_third_transform_counterexample (ε : ℝ) (hε : 0 < ε) (α : ℝ) :
    let f : ℝ × ℝ → ℝ := fun _ ↦ 1 / ε
    IsBBMSolution f ∧
      ¬ ∃ u : ℝ × ℝ → ℝ,
        ∀ x t : ℝ, u (x, t) =
          Real.exp ((u (x, t) + 1) * ε) * f (x - α * ε, Real.exp (-ε * t) * t) := by
  dsimp only
  refine ⟨isBBMSolution_const (1 / ε), ?_⟩
  rintro ⟨u, hu⟩
  have h00 := hu 0 0
  have hinv : 0 < 1 / ε := div_pos zero_lt_one hε
  have h1 : (u (0, 0) + 1) * ε + 1 ≤ Real.exp ((u (0, 0) + 1) * ε) := by
    linarith [Real.add_one_le_exp ((u (0, 0) + 1) * ε)]
  have hexp := mul_le_mul_of_nonneg_right h1 hinv.le
  have hid : ((u (0, 0) + 1) * ε + 1) * (1 / ε) = u (0, 0) + 1 + 1 / ε := by
    calc ((u (0, 0) + 1) * ε + 1) * (1 / ε)
        = (u (0, 0) + 1) * (ε / ε) + 1 / ε := by ring
      _ = u (0, 0) + 1 + 1 / ε := by rw [div_self hε.ne', mul_one]
  linarith

/-- Section 5 example (constant solutions): transforming `f = c` under the spatial shift,
oblique shift, and repaired scaling-shift yields global constant BBM solutions. -/
theorem isBBMSolution_section5_const_examples (c ε α : ℝ) :
    IsBBMSolution (fun p : ℝ × ℝ ↦ (fun _ : ℝ × ℝ ↦ c) (p.1 - ε, p.2)) ∧
      IsBBMSolution (fun p : ℝ × ℝ ↦ (fun _ : ℝ × ℝ ↦ c) (p.1 - α * ε, p.2 - ε)) ∧
      IsBBMSolution (fun p : ℝ × ℝ ↦
        Real.exp (-ε) * (fun _ : ℝ × ℝ ↦ c) (p.1 - α * ε, Real.exp (-ε) * p.2) +
          Real.exp (-ε) - 1) :=
  ⟨isBBMSolution_spatialShift (isBBMSolution_const c) ε,
    isBBMSolution_galileanShift (isBBMSolution_const c) ε α,
    isBBMSolution_scalingShiftRepair (isBBMSolution_const c) ε α⟩

/-- Section 5 rational example (sharp repair): on `Ω = {p : ℝ × ℝ | p.2 ≠ ε}`, the shifted
rational function `u(x, t) = (x - α ε + c) / (t - ε) - 1` is an exact `C³` BBM solution for all
`ε α c : ℝ`. -/
theorem isBBMSolutionOn_rational_repair (ε α c : ℝ) :
    IsBBMSolutionOn (fun p : ℝ × ℝ ↦ (p.1 - α * ε + c) / (p.2 - ε) - 1)
      {p : ℝ × ℝ | p.2 ≠ ε} := by
  let Ω : Set (ℝ × ℝ) := {p | p.2 ≠ ε}
  let u : ℝ × ℝ → ℝ := fun p ↦ (p.1 - α * ε + c) / (p.2 - ε) - 1
  have hΩ : IsOpen Ω := isOpen_ne.preimage continuous_snd
  have hcd : ContDiffOn ℝ 3 u Ω :=
    (((contDiff_fst.sub contDiff_const).add contDiff_const).contDiffOn.div
      (contDiff_snd.sub contDiff_const).contDiffOn fun _ hp ↦ sub_ne_zero.mpr hp).sub
      contDiffOn_const
  have hdx : ∀ q : ℝ × ℝ, q.2 ≠ ε → partialX u q = 1 / (q.2 - ε) := by
    intro q _
    have hd : HasDerivAt (fun x : ℝ ↦ (x - α * ε + c) / (q.2 - ε) - 1)
        (1 / (q.2 - ε)) q.1 := by
      simpa using
        ((((hasDerivAt_id q.1).sub_const (α * ε)).add_const c).div_const (q.2 - ε)).sub_const 1
    exact hasDerivAt_partialX_eq hd
  refine ⟨hΩ, hcd, fun p hp ↦ ?_⟩
  have hdt : partialT u p = -(p.1 - α * ε + c) / (p.2 - ε) ^ 2 := by
    have hinv : HasDerivAt (fun t : ℝ ↦ (t - ε)⁻¹) (-1 / (p.2 - ε) ^ 2) p.2 :=
      ((hasDerivAt_id p.2).sub_const ε).inv (sub_ne_zero.mpr hp)
    have hd : HasDerivAt (fun t : ℝ ↦ (p.1 - α * ε + c) / (t - ε) - 1)
        ((p.1 - α * ε + c) * (-1 / (p.2 - ε) ^ 2)) p.2 := by
      simpa only [div_eq_mul_inv] using (hinv.const_mul (p.1 - α * ε + c)).sub_const 1
    rw [hasDerivAt_partialT_eq hd]
    ring
  have hdxx : ∀ q : ℝ × ℝ, q.2 ≠ ε → partialXX u q = 0 := by
    intro q hq
    have hev : partialX u =ᶠ[𝓝 q] fun r ↦ 1 / (r.2 - ε) := by
      filter_upwards [hΩ.mem_nhds hq] with r hr
      exact hdx r hr
    rw [partialXX_apply, partialX_congr_nhds hev, partialX_def]
    dsimp only
    exact deriv_const q.1 (1 / (q.2 - ε))
  have hdxxt : partialXXT u p = 0 := by
    have hev : partialXX u =ᶠ[𝓝 p] fun _ ↦ 0 := by
      filter_upwards [hΩ.mem_nhds hp] with q hq
      exact hdxx q hq
    rw [partialXXT_apply, partialT_congr_nhds hev, partialT_const]
  have hne : p.2 - ε ≠ 0 := sub_ne_zero.mpr hp
  rw [bbmResidual_eq, hdt, hdx p hp, hdxxt]
  field_simp [hne]
  ring

/-- Counterexample to the paper's printed rational formula in Section 5,
`u(x, t) = ((t - ε)(x - α ε) + (x - α ε)^2 + c(x - α ε)) / ((t - ε)(x - α ε + c))`: at
`c = 0, ε = 0, α = 0`, at `(x, t) = (1, 1)` the BBM residual equals `2 ≠ 0`. -/
theorem printed_rational_example_counterexample :
    let u : ℝ × ℝ → ℝ := fun p ↦
      ((p.2 - 0) * (p.1 - 0 * 0) + (p.1 - 0 * 0) ^ 2 + 0 * (p.1 - 0 * 0)) /
        ((p.2 - 0) * (p.1 - 0 * 0 + 0))
    bbmResidual u (1, 1) = 2 ∧ ¬ IsBBMSolutionOn u {p : ℝ × ℝ | p.2 ≠ 0 ∧ p.1 ≠ 0} := by
  dsimp only
  let u : ℝ × ℝ → ℝ := fun p ↦
    ((p.2 - 0) * (p.1 - 0 * 0) + (p.1 - 0 * 0) ^ 2 + 0 * (p.1 - 0 * 0)) /
      ((p.2 - 0) * (p.1 - 0 * 0 + 0))
  let v : ℝ × ℝ → ℝ := fun p ↦ 1 + p.1 / p.2
  let Ω : Set (ℝ × ℝ) := {p | p.2 ≠ 0 ∧ p.1 ≠ 0}
  have hΩ : IsOpen Ω :=
    (isOpen_ne.preimage continuous_snd).inter (isOpen_ne.preimage continuous_fst)
  have heq_on : ∀ q ∈ Ω, u q = v q := by
    intro q ⟨ht, hx⟩
    dsimp [u, v]
    field_simp [ht, hx]
    ring
  have hdx_v : ∀ q ∈ Ω, partialX v q = 1 / q.2 := by
    intro q _
    have hd : HasDerivAt (fun x : ℝ ↦ 1 + x / q.2) (1 / q.2) q.1 := by
      simpa using ((hasDerivAt_id q.1).div_const q.2).const_add 1
    exact hasDerivAt_partialX_eq hd
  have hdt_v : partialT v (1, 1) = -1 := by
    have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-1 / (1 : ℝ) ^ 2) 1 :=
      (hasDerivAt_id (1 : ℝ)).inv one_ne_zero
    have hd : HasDerivAt (fun t : ℝ ↦ 1 + 1 / t) (1 * (-1 / (1 : ℝ) ^ 2)) 1 := by
      simpa only [div_eq_mul_inv] using (hinv.const_mul (1 : ℝ)).const_add 1
    rw [hasDerivAt_partialT_eq hd]
    norm_num
  have hdxx_v : ∀ q ∈ Ω, partialXX v q = 0 := by
    intro q hq
    have hev : partialX v =ᶠ[𝓝 q] fun r ↦ 1 / r.2 := by
      filter_upwards [hΩ.mem_nhds hq] with r hr
      exact hdx_v r hr
    rw [partialXX_apply, partialX_congr_nhds hev, partialX_def]
    dsimp only
    exact deriv_const q.1 (1 / q.2)
  have hdxxt_v : partialXXT v (1, 1) = 0 := by
    have hev : partialXX v =ᶠ[𝓝 (1, 1)] fun _ ↦ 0 := by
      filter_upwards [hΩ.mem_nhds ⟨one_ne_zero, one_ne_zero⟩] with q hq
      exact hdxx_v q hq
    rw [partialXXT_apply, partialT_congr_nhds hev, partialT_const]
  have hev_uv : u =ᶠ[𝓝 (1, 1)] v := by
    filter_upwards [hΩ.mem_nhds ⟨one_ne_zero, one_ne_zero⟩] with q hq
    exact heq_on q hq
  have hdx_u : partialX u (1, 1) = 1 := by
    rw [partialX_congr_nhds hev_uv, hdx_v (1, 1) ⟨one_ne_zero, one_ne_zero⟩]
    norm_num
  have hdt_u : partialT u (1, 1) = -1 := by
    rw [partialT_congr_nhds hev_uv, hdt_v]
  have hdxxt_u : partialXXT u (1, 1) = 0 := by
    have hev_x : partialX u =ᶠ[𝓝 (1, 1)] partialX v := partialX_eventuallyEq hev_uv
    have hev_xx : partialXX u =ᶠ[𝓝 (1, 1)] partialXX v := by
      filter_upwards [hev_x.eventually_nhds] with q hq
      rw [partialXX_apply, partialX_congr_nhds hq, partialXX_apply]
    rw [partialXXT_apply, partialT_congr_nhds hev_xx, ← partialXXT_apply, hdxxt_v]
  have hu11 : u (1, 1) = 2 := by
    dsimp [u]
    norm_num
  have hres : bbmResidual u (1, 1) = 2 := by
    rw [bbmResidual_eq, hdt_u, hdx_u, hu11, hdxxt_u]
    norm_num
  refine ⟨hres, fun hsol ↦ ?_⟩
  have h0 := hsol.2.2 (1, 1) ⟨one_ne_zero, one_ne_zero⟩
  change bbmResidual u (1, 1) = 0 at h0
  linarith

end Papers.arxiv_1007_1212
end
end
