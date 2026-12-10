module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir V. Kisil, "Covariant Transform", arXiv:1011.3947v2, https://arxiv.org/abs/1011.3947v2
(published in J. Phys.: Conf. Ser. 284 (2011), 012038, DOI: 10.1088/1742-6596/284/1/012038).
Original paper copyright (c) 2010 Vladimir V. Kisil, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
public import TauCeti.MeasureTheory.Function.Lp.Precomposition

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Papers.arxiv_1011_3947.Core
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Affine Group `Aff`, Left Haar Measure, and Isometric `Lᵖ(ℝ)` Representation

This module formalizes the `ax + b` group `Aff`, its left Haar measure `a⁻² da db`, and its
isometric `Lᵖ(ℝ)` representation `ρ_p` (`1 ≤ p ≤ ∞`) from Vladimir V. Kisil, *Covariant Transform*
(`arXiv:1011.3947v2`, Example 7, eqs. (4)–(5)).

Calderón orthogonality and admissible wavelet isometry on `Aff` (Example 6, eq. (3) and Example 7)
live in `Papers/arxiv-1011.3947/AffineCalderon.lean`; the Littlewood–Paley covariant transform,
Hardy maximal transform, shift-invariant norm, and affine Lie algebra generators (Examples 11, 12,
and 25) live in `Papers/arxiv-1011.3947/AffineOperators.lean`; the Cauchy fiducial functionals,
Poisson jump limit, and Hardy subspace splitting/irreducibility (Example 7) live in
`Papers/arxiv-1011.3947/AffineHardy.lean` and `Papers/arxiv-1011.3947/AffineHardySplitting.lean`;
and non-admissibility, Cauchy–Riemann identities, and Hardy boundary pairings (Examples 7, 25
Part 2, and 31) live in `Papers/arxiv-1011.3947/AffinePDEAndPairing.lean`.

## Main declarations

* `Papers.«arxiv-1011.3947».Aff`: the `ax + b` group `{(a, b) ∈ ℝ × ℝ | 0 < a}`
  with `(a, b) * (a', b') = (a * a', a * b' + b)`, topological group structure, embedding into
  `TauCeti.AffineGroup ℝ`, actions on `ℝ` and `UpperHalfPlane`, and left Haar measure `affHaar`
  (`a⁻² da db`).
* `Papers.«arxiv-1011.3947».affineActionFn`,
  `Papers.«arxiv-1011.3947».affineFnPerm`,
  `Papers.«arxiv-1011.3947».affineLpRep`: the isometric representation
  `[ρ_p(g) f](x) = a^{1/p} f(a x + b)` (`g⁻¹ = (a, b)`) on functions and `Lp ℂ p volume` for
  `1 ≤ p ≤ ∞`, strong continuity for `p < ∞`, and its `L²` Fourier transform `fourier_affineLpRep`.

## Source correspondence

* Example 7 (Eqs. (4)–(5), `covariant-transfrom.tex:237-253`):
  `Aff`, `affHaar`, `affineActionFn`, `affineLpRep`, `affineLpLinearIsometry`,
  `fourier_affineLpRep`.
-/

public section

namespace Papers.arxiv_1011_3947

open MeasureTheory Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace FourierTransform SchwartzMap

/-! ### The Concrete Affine Group `Aff`, Actions, and Left Haar Measure -/

section AffineGroup

/-- The concrete affine (`ax + b`) group `{(a, b) ∈ ℝ × ℝ | 0 < a}` with group law
`(a, b) * (a', b') = (a * a', a * b' + b)`. -/
@[ext]
structure Aff where
  /-- Underlying `(a, b)` coordinates in `ℝ × ℝ`. -/
  val : ℝ × ℝ
  /-- Positivity of the dilation coordinate `a`. -/
  ha : 0 < val.1

namespace Aff

/-- The dilation coordinate `a > 0` of `g : Aff`. -/
@[expose] def a (g : Aff) : ℝ := g.val.1

/-- The translation coordinate `b : ℝ` of `g : Aff`. -/
@[expose] def b (g : Aff) : ℝ := g.val.2

/-- Constructor from `(a, b)` coordinates and `0 < a`. -/
@[expose] def mkPair (a b : ℝ) (ha : 0 < a) : Aff := ⟨(a, b), ha⟩

theorem a_def (g : Aff) : g.a = g.val.1 := by rfl
theorem b_def (g : Aff) : g.b = g.val.2 := by rfl

@[simp, grind =] theorem a_mk (p : ℝ × ℝ) (hp : 0 < p.1) : (⟨p, hp⟩ : Aff).a = p.1 := by rfl
@[simp, grind =] theorem b_mk (p : ℝ × ℝ) (hp : 0 < p.1) : (⟨p, hp⟩ : Aff).b = p.2 := by rfl
@[simp, grind =] theorem a_mkPair (a b : ℝ) (ha : 0 < a) : (mkPair a b ha).a = a := by rfl
@[simp, grind =] theorem b_mkPair (a b : ℝ) (ha : 0 < a) : (mkPair a b ha).b = b := by rfl

/-- The dilation coordinate `g.a` is strictly positive. -/
theorem a_pos (g : Aff) : 0 < g.a := g.ha
theorem a_ne_zero (g : Aff) : g.a ≠ 0 := g.a_pos.ne'

/-- Extensionality in terms of the coordinates `a` and `b`. -/
theorem ext_ab {g₁ g₂ : Aff} (ha : g₁.a = g₂.a) (hb : g₁.b = g₂.b) : g₁ = g₂ :=
  Aff.ext (Prod.ext ha hb)

noncomputable instance : Mul Aff where
  mul g₁ g₂ := ⟨(g₁.a * g₂.a, g₁.a * g₂.b + g₁.b), mul_pos g₁.a_pos g₂.a_pos⟩
instance : One Aff where one := ⟨(1, 0), one_pos⟩
noncomputable instance : Inv Aff where
  inv g := ⟨(g.a⁻¹, -g.b * g.a⁻¹), inv_pos.mpr g.a_pos⟩

@[simp, grind =] theorem a_one : (1 : Aff).a = 1 := by rfl
@[simp, grind =] theorem b_one : (1 : Aff).b = 0 := by rfl
@[simp, grind =] theorem a_mul (g₁ g₂ : Aff) : (g₁ * g₂).a = g₁.a * g₂.a := by rfl
@[simp, grind =] theorem b_mul (g₁ g₂ : Aff) : (g₁ * g₂).b = g₁.a * g₂.b + g₁.b := by rfl
@[simp, grind =] theorem a_inv (g : Aff) : g⁻¹.a = g.a⁻¹ := by rfl
@[simp, grind =] theorem b_inv (g : Aff) : g⁻¹.b = -g.b * g.a⁻¹ := by rfl

noncomputable instance : Group Aff where
  mul_assoc g₁ g₂ g₃ := ext_ab
    (by rw [a_mul, a_mul, a_mul, a_mul, mul_assoc])
    (by rw [b_mul, b_mul, a_mul, b_mul, b_mul]; ring)
  one_mul g := ext_ab (by rw [a_mul, a_one, one_mul])
    (by rw [b_mul, a_one, b_one, one_mul, add_zero])
  mul_one g := ext_ab (by rw [a_mul, a_one, mul_one]) (by rw [b_mul, b_one, mul_zero, zero_add])
  inv_mul_cancel g := ext_ab
    (by rw [a_mul, a_inv, a_one, inv_mul_cancel₀ g.a_ne_zero])
    (by rw [b_mul, a_inv, b_inv, b_one]; field_simp [g.a_ne_zero]; ring)

theorem val_injective : Function.Injective Aff.val := fun _ _ h ↦ Aff.ext h

instance : TopologicalSpace Aff := .induced Aff.val inferInstance

theorem isEmbedding_val : IsEmbedding Aff.val := val_injective.isEmbedding_induced

theorem range_val : Set.range Aff.val = { p : ℝ × ℝ | 0 < p.1 } := by
  ext p
  exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.ha, fun hp ↦ ⟨⟨p, hp⟩, rfl⟩⟩

theorem isOpenEmbedding_val : IsOpenEmbedding Aff.val :=
  ⟨isEmbedding_val, by rw [range_val]; exact isOpen_lt continuous_const continuous_fst⟩

@[fun_prop] theorem continuous_val : Continuous Aff.val := isEmbedding_val.continuous
@[fun_prop] theorem continuous_a : Continuous Aff.a := continuous_fst.comp continuous_val
@[fun_prop] theorem continuous_b : Continuous Aff.b := continuous_snd.comp continuous_val

instance : T2Space Aff := isEmbedding_val.t2Space
instance : FirstCountableTopology Aff := isEmbedding_val.firstCountableTopology

instance : ContinuousMul Aff where
  continuous_mul := by
    rw [isEmbedding_val.continuous_iff]
    refine Continuous.prodMk
      ((continuous_a.comp continuous_fst).mul (continuous_a.comp continuous_snd))
      (((continuous_a.comp continuous_fst).mul (continuous_b.comp continuous_snd)).add
        (continuous_b.comp continuous_fst))

instance : ContinuousInv Aff where
  continuous_inv := by
    rw [isEmbedding_val.continuous_iff]
    refine Continuous.prodMk (continuous_a.inv₀ fun g ↦ g.a_ne_zero)
      (continuous_b.neg.mul (continuous_a.inv₀ fun g ↦ g.a_ne_zero))

instance : IsTopologicalGroup Aff where

instance : MeasurableSpace Aff := .comap Aff.val inferInstance

instance : BorelSpace Aff := ⟨by
  change MeasurableSpace.comap Aff.val inferInstance = borel Aff
  rw [BorelSpace.measurable_eq (α := ℝ × ℝ), borel_comap]⟩

theorem measurableEmbedding_val : MeasurableEmbedding Aff.val :=
  isOpenEmbedding_val.measurableEmbedding

@[fun_prop]
theorem measurable_val : Measurable Aff.val := measurableEmbedding_val.measurable

@[fun_prop]
theorem measurable_a : Measurable Aff.a := measurable_fst.comp measurable_val

@[fun_prop]
theorem measurable_b : Measurable Aff.b := measurable_snd.comp measurable_val

/-- Group homomorphism embedding `Aff` into `TauCeti.AffineGroup ℝ`. -/
noncomputable def affToTauCeti : Aff →* TauCeti.AffineGroup ℝ where
  toFun g := ⟨Multiplicative.ofAdd g.b, Units.mk0 g.a g.a_ne_zero⟩
  map_one' := SemidirectProduct.ext rfl (Units.ext rfl)
  map_mul' g₁ g₂ := SemidirectProduct.ext
    (Multiplicative.ext (by simp [TauCeti.affineAction_apply_toAdd, add_comm]))
    (Units.ext rfl)

theorem affToTauCeti_def (g : Aff) :
    affToTauCeti g = ⟨Multiplicative.ofAdd g.b, Units.mk0 g.a g.a_ne_zero⟩ := by rfl

@[simp, grind =]
theorem affToTauCeti_left (g : Aff) : (affToTauCeti g).left = Multiplicative.ofAdd g.b := by rfl

@[simp, grind =]
theorem affToTauCeti_right (g : Aff) : ((affToTauCeti g).right : ℝ) = g.a := by rfl

/-- `affToTauCeti` is injective. -/
theorem affToTauCeti_injective : Function.Injective affToTauCeti := by
  intro g₁ g₂ h
  exact ext_ab
    (congrArg (fun x : TauCeti.AffineGroup ℝ ↦ (x.right : ℝ)) h)
    (congrArg (fun x : TauCeti.AffineGroup ℝ ↦ x.left.toAdd) h)

instance : SMul Aff ℝ where
  smul g x := g.a * x + g.b

@[simp, grind =]
theorem smul_real_def (g : Aff) (x : ℝ) : g • x = g.a * x + g.b := by rfl

/-- Standard affine action of `Aff` on `ℝ` via `(a, b) • x = a * x + b`. -/
instance : MulAction Aff ℝ where
  one_smul x := by
    change (1 : Aff).a * x + (1 : Aff).b = x
    rw [a_one, b_one, one_mul, add_zero]
  mul_smul g₁ g₂ x := by
    change (g₁ * g₂).a * x + (g₁ * g₂).b = g₁.a * (g₂.a * x + g₂.b) + g₁.b
    rw [a_mul, b_mul]
    ring

/-- The action of `Aff` on `ℝ` agrees with `TauCeti.AffineGroup ℝ` along `affToTauCeti`. -/
theorem affToTauCeti_smul_real (g : Aff) (x : ℝ) : (affToTauCeti g) • x = g • x := by
  rw [TauCeti.AffineGroup.smul_def, smul_real_def, affToTauCeti_left, affToTauCeti_right,
    toAdd_ofAdd, add_comm]

instance : SMul Aff UpperHalfPlane where
  smul g z := UpperHalfPlane.mk (g.a * (z : ℂ) + g.b) (by
    simpa [mul_pos_iff] using mul_pos g.a_pos z.im_pos)

@[simp, grind =]
theorem coe_smul_upperHalfPlane (g : Aff) (z : UpperHalfPlane) :
    ((g • z : UpperHalfPlane) : ℂ) = g.a * (z : ℂ) + g.b := by rfl

/-- Action of `Aff` on the upper half-plane via `(a, b) • z = a * z + b`. -/
instance : MulAction Aff UpperHalfPlane where
  one_smul z := UpperHalfPlane.ext (by
    change ((1 : Aff).a : ℂ) * (z : ℂ) + ((1 : Aff).b : ℂ) = z
    rw [a_one, b_one, ofReal_one, ofReal_zero, one_mul, add_zero])
  mul_smul g₁ g₂ z := UpperHalfPlane.ext (by
    change ((g₁ * g₂).a : ℂ) * (z : ℂ) + ((g₁ * g₂).b : ℂ) =
      (g₁.a : ℂ) * ((g₂.a : ℂ) * (z : ℂ) + (g₂.b : ℂ)) + (g₁.b : ℂ)
    rw [a_mul, b_mul, ofReal_mul, ofReal_add, ofReal_mul]
    ring)

/-- Orbit of `UpperHalfPlane.I` identifies `Aff` with `UpperHalfPlane` via
`(a, b) • i = b + i a`. -/
theorem smul_upperHalfPlane_I (g : Aff) :
    ((g • UpperHalfPlane.I : UpperHalfPlane) : ℂ) = g.b + g.a * Complex.I := by
  simp only [coe_smul_upperHalfPlane, UpperHalfPlane.coe_I]
  ring

end Aff

end AffineGroup

section HaarMeasure

/-- Left Haar measure `a⁻² da db` on `Aff`. -/
noncomputable def affHaar : Measure Aff :=
  (volume.comap Aff.val).withDensity fun g ↦ ENNReal.ofReal (g.a ^ 2)⁻¹

theorem affHaar_def :
    affHaar = (volume.comap Aff.val).withDensity fun g ↦ ENNReal.ofReal (g.a ^ 2)⁻¹ := by rfl

private lemma measurable_affHaarDensity :
    Measurable fun g : Aff ↦ ENNReal.ofReal (g.a ^ 2)⁻¹ :=
  ENNReal.measurable_ofReal.comp ((Aff.measurable_a.pow_const 2).inv)

private lemma measurable_extend_aff {f : Aff → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun p : ℝ × ℝ ↦ if hp : 0 < p.1 then f ⟨p, hp⟩ else 0) := by
  have hcomp : (fun p : ℝ × ℝ ↦ if hp : 0 < p.1 then f ⟨p, hp⟩ else 0) =
      Function.extend Aff.val f (fun _ ↦ 0) := by
    ext p
    by_cases hp : 0 < p.1
    · simpa [hp] using (Aff.val_injective.extend_apply f (fun _ ↦ 0) ⟨p, hp⟩).symm
    · have hnot : p ∉ Set.range Aff.val := by rw [Aff.range_val]; exact hp
      simp [hp, Function.extend_apply' _ _ _ hnot]
  rw [hcomp]
  exact Aff.measurableEmbedding_val.measurable_extend hf measurable_const

private lemma lintegral_affHaar_eq {f : Aff → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂affHaar =
      ∫⁻ p in { p : ℝ × ℝ | 0 < p.1 }, ENNReal.ofReal (p.1 ^ 2)⁻¹ *
        (if hp : 0 < p.1 then f ⟨p, hp⟩ else 0) ∂volume := by
  have hmp : MeasurePreserving Aff.val (volume.comap Aff.val)
      (volume.restrict (Set.range Aff.val)) :=
    ⟨Aff.measurable_val, by rw [Aff.measurableEmbedding_val.map_comap]⟩
  rw [affHaar_def, lintegral_withDensity_eq_lintegral_mul _ measurable_affHaarDensity hf]
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (p.1 ^ 2)⁻¹ *
    (if hp : 0 < p.1 then f ⟨p, hp⟩ else 0)
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.comp ((measurable_fst.pow_const 2).inv)).mul
      (measurable_extend_aff hf)
  have hcomp_eq : (fun g : Aff ↦ ENNReal.ofReal (g.a ^ 2)⁻¹ * f g) = fun g ↦ F (Aff.val g) := by
    ext g
    dsimp only [F]
    simp only [g.ha, ↓reduceDIte]
    rfl
  simp_rw [Pi.mul_apply]
  rw [hcomp_eq, hmp.lintegral_comp hF_meas, Aff.range_val]

/-- The map `p ↦ (a₀ * p.1, a₀ * p.2 + b₀)` on `ℝ × ℝ` rescales Lebesgue measure by `a₀⁻²`. -/
private lemma map_affineProd_volume (g₀ : Aff) :
    Measure.map (fun p : ℝ × ℝ ↦ (g₀.a * p.1, g₀.a * p.2 + g₀.b)) (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (g₀.a ^ 2)⁻¹ • (volume : Measure (ℝ × ℝ)) := by
  have hm₁ : Measurable (fun x : ℝ ↦ g₀.a * x) := measurable_const_mul g₀.a
  have hm₂ : Measurable (fun y : ℝ ↦ g₀.a * y + g₀.b) :=
    (measurable_const_mul g₀.a).add measurable_const
  have hmap₁ : Measure.map (fun x : ℝ ↦ g₀.a * x) (volume : Measure ℝ) =
      ENNReal.ofReal g₀.a⁻¹ • (volume : Measure ℝ) := by
    simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr g₀.a_pos)] using
      Measure.map_addHaar_smul (volume : Measure ℝ) g₀.a_ne_zero
  have hmap₂ : Measure.map (fun y : ℝ ↦ g₀.a * y + g₀.b) (volume : Measure ℝ) =
      ENNReal.ofReal g₀.a⁻¹ • (volume : Measure ℝ) := by
    have hcomp : (fun y : ℝ ↦ g₀.a * y + g₀.b) = (· + g₀.b) ∘ (fun y : ℝ ↦ g₀.a * y) := by rfl
    rw [hcomp, ← Measure.map_map (measurable_add_const g₀.b) hm₁,
      hmap₁, Measure.map_smul _ (measurable_add_const g₀.b).aemeasurable, map_add_right_eq_self]
  rw [Measure.volume_eq_prod ℝ ℝ,
    show (fun p : ℝ × ℝ ↦ (g₀.a * p.1, g₀.a * p.2 + g₀.b)) =
      Prod.map (fun x : ℝ ↦ g₀.a * x) (fun y : ℝ ↦ g₀.a * y + g₀.b) from rfl,
    ← Measure.map_prod_map volume volume hm₁ hm₂, hmap₁, hmap₂, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr g₀.a_pos.le)]
  congr 2; ring

/-- `affHaar` is left-invariant under multiplication by any `g₀ : Aff`. -/
instance : Measure.IsMulLeftInvariant affHaar where
  map_mul_left_eq_self g₀ := by
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    rw [lintegral_map hf (measurable_const_mul g₀)]
    have hcomp : (fun g : Aff ↦ f (g₀ * g)) = f ∘ (g₀ * ·) := by rfl
    rw [hcomp, lintegral_affHaar_eq (hf.comp (measurable_const_mul g₀)), lintegral_affHaar_eq hf]
    let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (g₀.a * p.1, g₀.a * p.2 + g₀.b)
    let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (p.1 ^ 2)⁻¹ *
      (if hp : 0 < p.1 then f ⟨p, hp⟩ else 0)
    have hT_meas : Measurable T :=
      (measurable_const.mul measurable_fst).prodMk
        ((measurable_const.mul measurable_snd).add measurable_const)
    have hF_meas : Measurable F :=
      (ENNReal.measurable_ofReal.comp ((measurable_fst.pow_const 2).inv)).mul
        (measurable_extend_aff hf)
    have hpre : T ⁻¹' { p : ℝ × ℝ | 0 < p.1 } = { p : ℝ × ℝ | 0 < p.1 } := by
      ext p; simp [T, mul_pos_iff_of_pos_left g₀.a_pos]
    have hset : MeasurableSet { p : ℝ × ℝ | 0 < p.1 } :=
      measurableSet_lt measurable_const measurable_fst
    have hmap : ∫⁻ p in { p : ℝ × ℝ | 0 < p.1 }, F (T p) ∂volume =
        ENNReal.ofReal (g₀.a ^ 2)⁻¹ * ∫⁻ p in { p : ℝ × ℝ | 0 < p.1 }, F p ∂volume := by
      conv_lhs => rw [← hpre]
      rw [← setLIntegral_map hset hF_meas hT_meas, map_affineProd_volume g₀,
        Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    have hscale : ∫⁻ p in { p : ℝ × ℝ | 0 < p.1 }, F (T p) ∂volume =
        ENNReal.ofReal (g₀.a ^ 2)⁻¹ * ∫⁻ p in { p : ℝ × ℝ | 0 < p.1 },
          ENNReal.ofReal (p.1 ^ 2)⁻¹ *
            (if hp : 0 < p.1 then (f ∘ (g₀ * ·)) ⟨p, hp⟩ else 0) ∂volume := by
      have hmul_fn : (fun p : ℝ × ℝ ↦ F (T p)) = fun p : ℝ × ℝ ↦
          ENNReal.ofReal (g₀.a ^ 2)⁻¹ * (ENNReal.ofReal (p.1 ^ 2)⁻¹ *
            if hp : 0 < p.1 then (f ∘ (g₀ * ·)) ⟨p, hp⟩ else 0) := by
        funext p
        by_cases hp : 0 < p.1
        · have hp' : 0 < (T p).1 := mul_pos g₀.a_pos hp
          have hmul_eq : (g₀ * ⟨p, hp⟩ : Aff) = ⟨T p, hp'⟩ :=
            Aff.ext_ab (Aff.a_mul _ _) (Aff.b_mul _ _)
          simp only [F, T, Function.comp_apply, hp, hp', ↓reduceDIte, hmul_eq]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg g₀.a))]
          congr 2; ring
        · have hp' : ¬ 0 < (T p).1 := by simp [T, mul_pos_iff_of_pos_left g₀.a_pos, hp]
          simp [F, hp, hp']
      have hset_congr : ∫⁻ p in { p : ℝ × ℝ | 0 < p.1 }, F (T p) ∂volume =
          ∫⁻ p in { p : ℝ × ℝ | 0 < p.1 }, ENNReal.ofReal (g₀.a ^ 2)⁻¹ *
            (ENNReal.ofReal (p.1 ^ 2)⁻¹ *
              if hp : 0 < p.1 then (f ∘ (g₀ * ·)) ⟨p, hp⟩ else 0) ∂volume :=
        setLIntegral_congr_fun hset fun p _ ↦ congrFun hmul_fn p
      rw [hset_congr]
      exact lintegral_const_mul (ENNReal.ofReal (g₀.a ^ 2)⁻¹) ((ENNReal.measurable_ofReal.comp
        ((measurable_fst.pow_const 2).inv)).mul
        (measurable_extend_aff (hf.comp (measurable_const_mul g₀))))
    rw [hscale] at hmap
    have hrhs : ∫⁻ p in { p : ℝ × ℝ | 0 < p.1 },
        ENNReal.ofReal (p.1 ^ 2)⁻¹ * (if hp : 0 < p.1 then f ⟨p, hp⟩ else 0) ∂volume =
        ∫⁻ p in { p : ℝ × ℝ | 0 < p.1 }, F p ∂volume := by rfl
    rw [hrhs]
    have hne0 : ENNReal.ofReal (g₀.a ^ 2)⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos g₀.a_pos 2))).ne'
    exact (ENNReal.mul_right_inj hne0 ENNReal.ofReal_ne_top).mp hmap

/-- Left-invariance of the Bochner integral with respect to `affHaar`. -/
theorem affHaar_integral_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g₀ : Aff) (φ : Aff → E) :
    ∫ g, φ (g₀ * g) ∂affHaar = ∫ g, φ g ∂affHaar :=
  integral_mul_left_eq_self (μ := affHaar) φ g₀

/-- Left-invariance of the Lebesgue integral with respect to `affHaar`. -/
theorem affHaar_lintegral_mul_left (g₀ : Aff) (φ : Aff → ℝ≥0∞) :
    ∫⁻ g, φ (g₀ * g) ∂affHaar = ∫⁻ g, φ g ∂affHaar :=
  lintegral_mul_left_eq_self (μ := affHaar) φ g₀

/-- Explicit Fubini product form of `affHaar` integration over `a ∈ (0, ∞)` and `b ∈ ℝ`. -/
theorem affHaar_lintegral_eq_prod {f : Aff → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂affHaar =
      ∫⁻ a in Set.Ioi (0 : ℝ), ∫⁻ b : ℝ, ENNReal.ofReal (a ^ 2)⁻¹ *
        (if ha : 0 < a then f ⟨(a, b), ha⟩ else 0) ∂volume ∂volume := by
  rw [lintegral_affHaar_eq hf]
  have hprod : { p : ℝ × ℝ | 0 < p.1 } = Set.Ioi (0 : ℝ) ×ˢ Set.univ := by ext p; simp
  have hmeas : AEMeasurable
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 ^ 2)⁻¹ * if hp : 0 < p.1 then f ⟨p, hp⟩ else 0)
      ((volume.restrict (Set.Ioi 0)).prod volume) :=
    ((ENNReal.measurable_ofReal.comp ((measurable_fst.pow_const 2).inv)).mul
      (measurable_extend_aff hf)).aemeasurable
  rw [hprod, Measure.volume_eq_prod ℝ ℝ, ← Measure.restrict_prod_eq_prod_univ,
    lintegral_prod _ hmeas]

end HaarMeasure

/-! ### Isometric Representation of `Aff` on `Lᵖ(ℝ)` (`1 ≤ p ≤ ∞`) -/

section LpRepresentation

/-- Pointwise affine action `[ρ_p(g) f](x) = a^{1/p} f(a x + b)` where `g⁻¹ = (a, b)`.
At `p = ∞`, `ENNReal.toReal ∞ = 0` and `1 / 0 = 0`, so `a^{1/p} = 1`. -/
noncomputable def affineActionFn (p : ℝ≥0∞) (g : Aff) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((g⁻¹.a ^ (1 / p.toReal) : ℝ) : ℂ) * f (g⁻¹.a * x + g⁻¹.b)

theorem affineActionFn_def (p : ℝ≥0∞) (g : Aff) (f : ℝ → ℂ) :
    affineActionFn p g f =
      fun x ↦ ((g⁻¹.a ^ (1 / p.toReal) : ℝ) : ℂ) * f (g⁻¹.a * x + g⁻¹.b) := by rfl

@[simp, grind =]
theorem affineActionFn_apply (p : ℝ≥0∞) (g : Aff) (f : ℝ → ℂ) (x : ℝ) :
    affineActionFn p g f x =
      ((g⁻¹.a ^ (1 / p.toReal) : ℝ) : ℂ) * f (g⁻¹.a * x + g⁻¹.b) := by rfl

@[simp, grind =]
theorem affineActionFn_one (p : ℝ≥0∞) (f : ℝ → ℂ) : affineActionFn p 1 f = f := by
  ext x
  rw [affineActionFn_apply, inv_one, Aff.a_one, Aff.b_one, Real.one_rpow, ofReal_one, one_mul,
    one_mul, add_zero]

/-- Group action law for `affineActionFn p`. -/
theorem affineActionFn_mul (p : ℝ≥0∞) (g₁ g₂ : Aff) (f : ℝ → ℂ) :
    affineActionFn p (g₁ * g₂) f = affineActionFn p g₁ (affineActionFn p g₂ f) := by
  ext x
  rw [affineActionFn_apply, affineActionFn_apply, affineActionFn_apply, mul_inv_rev,
    Aff.a_mul, Aff.b_mul, Real.mul_rpow g₂⁻¹.a_pos.le g₁⁻¹.a_pos.le, ofReal_mul]
  ring_nf

/-- Group homomorphism `Aff →* Equiv.Perm (ℝ → ℂ)` induced by `affineActionFn p`. -/
noncomputable def affineFnPerm (p : ℝ≥0∞) : Aff →* Equiv.Perm (ℝ → ℂ) where
  toFun g :=
    { toFun := affineActionFn p g
      invFun := affineActionFn p g⁻¹
      left_inv f := by rw [← affineActionFn_mul, inv_mul_cancel, affineActionFn_one]
      right_inv f := by rw [← affineActionFn_mul, mul_inv_cancel, affineActionFn_one] }
  map_one' := by ext f x; dsimp; exact congrFun (affineActionFn_one p f) x
  map_mul' g₁ g₂ := by ext f x; dsimp; exact congrFun (affineActionFn_mul p g₁ g₂ f) x

@[simp, grind =]
theorem affineFnPerm_apply (p : ℝ≥0∞) (g : Aff) (f : ℝ → ℂ) :
    affineFnPerm p g f = affineActionFn p g f := by rfl

lemma map_affine_real_volume (g : Aff) :
    Measure.map (fun x : ℝ ↦ g⁻¹.a * x + g⁻¹.b) (volume : Measure ℝ) =
      ENNReal.ofReal g.a • (volume : Measure ℝ) := by
  have hcomp : (fun x : ℝ ↦ g⁻¹.a * x + g⁻¹.b) = (· + g⁻¹.b) ∘ (fun x : ℝ ↦ g⁻¹.a * x) := by rfl
  have hsmul : Measure.map (fun x : ℝ ↦ g⁻¹.a * x) (volume : Measure ℝ) =
      ENNReal.ofReal g.a • (volume : Measure ℝ) := by
    have hm := Measure.map_addHaar_smul (volume : Measure ℝ) g⁻¹.a_ne_zero
    have hmul : (fun x : ℝ ↦ g⁻¹.a • x) = fun x : ℝ ↦ g⁻¹.a * x := by rfl
    rw [hmul] at hm
    conv_rhs at hm => rw [Module.finrank_self, pow_one, Aff.a_inv, inv_inv, abs_of_pos g.a_pos]
    exact hm
  rw [hcomp, ← Measure.map_map (measurable_add_const g⁻¹.b) (measurable_const_mul g⁻¹.a),
    hsmul, Measure.map_smul _ (measurable_add_const g⁻¹.b).aemeasurable, map_add_right_eq_self]

private lemma toReal_one_div_eq (p : ℝ≥0∞) : (1 / p).toReal = 1 / p.toReal := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  rcases eq_or_ne p ∞ with rfl | hpTop
  · simp
  simp

/-- `affineActionFn p g` preserves the `Lᵖ` seminorm for every `p : ℝ≥0∞`. -/
theorem eLpNorm_affineActionFn (p : ℝ≥0∞) (g : Aff) (f : ℝ → ℂ) :
    eLpNorm (affineActionFn p g f) p (volume : Measure ℝ) = eLpNorm f p (volume : Measure ℝ) := by
  have hφ : MeasurableEmbedding (fun x : ℝ ↦ g⁻¹.a * x + g⁻¹.b) :=
    ((Homeomorph.mulLeft₀ g⁻¹.a g⁻¹.a_ne_zero).trans
      (Homeomorph.addRight g⁻¹.b)).measurableEmbedding
  have hc : (fun x ↦ ((g⁻¹.a ^ (1 / p.toReal) : ℝ) : ℂ) * f (g⁻¹.a * x + g⁻¹.b)) =
      (g⁻¹.a ^ (1 / p.toReal) : ℝ) • (f ∘ fun x : ℝ ↦ g⁻¹.a * x + g⁻¹.b) := by rfl
  rw [affineActionFn_def, hc, eLpNorm_const_smul, ← hφ.eLpNorm_map_measure,
    map_affine_real_volume g, eLpNorm_smul_measure_of_ne_zero
    (ENNReal.ofReal_pos.mpr g.a_pos).ne', smul_eq_mul, ← mul_assoc]
  have hnorm : ‖(g⁻¹.a ^ (1 / p.toReal) : ℝ)‖ₑ = ENNReal.ofReal (g⁻¹.a ^ (1 / p.toReal)) := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.rpow_pos_of_pos g⁻¹.a_pos _)]
  have hexp : (ENNReal.ofReal g.a) ^ (1 / p).toReal = ENNReal.ofReal (g.a ^ (1 / p.toReal)) := by
    rw [toReal_one_div_eq, ← ENNReal.ofReal_rpow_of_pos g.a_pos]
  rw [hnorm, hexp, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos g⁻¹.a_pos _).le,
    ← Real.mul_rpow g⁻¹.a_pos.le g.a_pos.le, Aff.a_inv, inv_mul_cancel₀ g.a_ne_zero,
    Real.one_rpow, ENNReal.ofReal_one, one_mul]

/-- `affineActionFn p g f` lies in `Lᵖ(ℝ)` iff `f` lies in `Lᵖ(ℝ)`. -/
theorem memLp_affineActionFn_iff (p : ℝ≥0∞) (g : Aff) {f : ℝ → ℂ} :
    MemLp (affineActionFn p g f) p (volume : Measure ℝ) ↔ MemLp f p (volume : Measure ℝ) := by
  rw [memLp_iff, memLp_iff, eLpNorm_affineActionFn]

/-- Continuous linear map on `Lp ℂ p volume` implementing `affineActionFn p g` for `1 ≤ p`. -/
@[expose] noncomputable def affineLpCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Aff) :
    Lp ℂ p (volume : Measure ℝ) →L[ℂ] Lp ℂ p (volume : Measure ℝ) :=
  ((g⁻¹.a ^ (1 / p.toReal) : ℝ) : ℂ) •
    Lp.compOfMapLeSmul ℂ
      ((measurable_const_mul g⁻¹.a).add measurable_const :
        Measurable fun x : ℝ ↦ g⁻¹.a * x + g⁻¹.b)
      ENNReal.ofReal_ne_top
      (map_affine_real_volume g).le

theorem affineLpCLM_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Aff) :
    affineLpCLM p g = ((g⁻¹.a ^ (1 / p.toReal) : ℝ) : ℂ) •
      Lp.compOfMapLeSmul ℂ
        ((measurable_const_mul g⁻¹.a).add measurable_const :
          Measurable fun x : ℝ ↦ g⁻¹.a * x + g⁻¹.b)
        ENNReal.ofReal_ne_top
        (map_affine_real_volume g).le := by rfl

/-- The unitary / isometric representation `ρ_p : Aff →* (Lp ℂ p volume →L[ℂ] Lp ℂ p volume)`
for `1 ≤ p ≤ ∞`. -/
@[expose] noncomputable def affineLpRep (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Representation ℂ Aff (Lp ℂ p (volume : Measure ℝ)) where
  toFun g := (affineLpCLM p g).toLinearMap
  map_one' := by
    ext1 f; apply Lp.ext
    let base1 : Lp ℂ p (volume : Measure ℝ) := Lp.compOfMapLeSmul ℂ
      ((measurable_const_mul (1 : Aff)⁻¹.a).add measurable_const :
        Measurable fun x : ℝ ↦ (1 : Aff)⁻¹.a * x + (1 : Aff)⁻¹.b)
      ENNReal.ofReal_ne_top (map_affine_real_volume 1).le f
    filter_upwards [Lp.coeFn_smul (((1⁻¹ : Aff).a ^ (1 / p.toReal) : ℝ) : ℂ) base1,
      Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ)
        ((measurable_const_mul (1 : Aff)⁻¹.a).add measurable_const :
          Measurable fun x : ℝ ↦ (1 : Aff)⁻¹.a * x + (1 : Aff)⁻¹.b)
        ENNReal.ofReal_ne_top (map_affine_real_volume 1).le f] with x hx₁ hx₂
    change ((affineLpCLM p 1 f : Lp ℂ p volume) : ℝ → ℂ) x = (f : ℝ → ℂ) x
    rw [affineLpCLM_def, smul_apply, hx₁, Pi.smul_apply, hx₂, Function.comp_apply, Pi.add_apply,
      smul_eq_mul, inv_one, Aff.a_one, Aff.b_one, Real.one_rpow, ofReal_one, one_mul, one_mul,
      add_zero]
  map_mul' g₁ g₂ := by
    ext1 f; apply Lp.ext
    have hqmp₁ : QuasiMeasurePreserving (fun x : ℝ ↦ g₁⁻¹.a * x + g₁⁻¹.b) volume volume :=
      QuasiMeasurePreserving.of_map_le_smul ((measurable_const_mul _).add measurable_const)
        (map_affine_real_volume g₁).le
    let b12 : Lp ℂ p (volume : Measure ℝ) := Lp.compOfMapLeSmul ℂ
      ((measurable_const_mul (g₁ * g₂)⁻¹.a).add measurable_const :
        Measurable fun x : ℝ ↦ (g₁ * g₂)⁻¹.a * x + (g₁ * g₂)⁻¹.b)
      ENNReal.ofReal_ne_top (map_affine_real_volume (g₁ * g₂)).le f
    let b2 : Lp ℂ p (volume : Measure ℝ) := Lp.compOfMapLeSmul ℂ
      ((measurable_const_mul g₂⁻¹.a).add measurable_const :
        Measurable fun x : ℝ ↦ g₂⁻¹.a * x + g₂⁻¹.b)
      ENNReal.ofReal_ne_top (map_affine_real_volume g₂).le f
    let b1 : Lp ℂ p (volume : Measure ℝ) := Lp.compOfMapLeSmul ℂ
      ((measurable_const_mul g₁⁻¹.a).add measurable_const :
        Measurable fun x : ℝ ↦ g₁⁻¹.a * x + g₁⁻¹.b)
      ENNReal.ofReal_ne_top (map_affine_real_volume g₁).le (affineLpCLM p g₂ f)
    filter_upwards [
      Lp.coeFn_smul (((g₁ * g₂)⁻¹.a ^ (1 / p.toReal) : ℝ) : ℂ) b12,
      Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ)
        ((measurable_const_mul (g₁ * g₂)⁻¹.a).add measurable_const :
          Measurable fun x : ℝ ↦ (g₁ * g₂)⁻¹.a * x + (g₁ * g₂)⁻¹.b)
        ENNReal.ofReal_ne_top (map_affine_real_volume (g₁ * g₂)).le f,
      Lp.coeFn_smul ((g₁⁻¹.a ^ (1 / p.toReal) : ℝ) : ℂ) b1,
      Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ)
        ((measurable_const_mul g₁⁻¹.a).add measurable_const :
          Measurable fun x : ℝ ↦ g₁⁻¹.a * x + g₁⁻¹.b)
        ENNReal.ofReal_ne_top (map_affine_real_volume g₁).le (affineLpCLM p g₂ f),
      hqmp₁.ae_eq_comp (Lp.coeFn_smul ((g₂⁻¹.a ^ (1 / p.toReal) : ℝ) : ℂ) b2),
      hqmp₁.ae_eq_comp (Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ)
        ((measurable_const_mul g₂⁻¹.a).add measurable_const :
          Measurable fun x : ℝ ↦ g₂⁻¹.a * x + g₂⁻¹.b)
        ENNReal.ofReal_ne_top (map_affine_real_volume g₂).le f)] with x h₁ h₂ h₃ h₄ h₅ h₆
    change ((affineLpCLM p (g₁ * g₂) f : Lp ℂ p volume) : ℝ → ℂ) x =
      ((affineLpCLM p g₁ (affineLpCLM p g₂ f) : Lp ℂ p volume) : ℝ → ℂ) x
    dsimp only [Function.comp_def, Pi.add_apply] at h₂ h₄ h₅ h₆
    rw [affineLpCLM_def, smul_apply, h₁, Pi.smul_apply, h₂,
      affineLpCLM_def, smul_apply, h₃, Pi.smul_apply, h₄,
      affineLpCLM_def, smul_apply, h₅, Pi.smul_apply, h₆]
    simp only [smul_eq_mul, mul_inv_rev, Aff.a_mul, Aff.b_mul,
      Real.mul_rpow g₂⁻¹.a_pos.le g₁⁻¹.a_pos.le, ofReal_mul]
    ring_nf

@[simp, grind =]
theorem affineLpRep_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Aff)
    (f : Lp ℂ p (volume : Measure ℝ)) :
    affineLpRep p g f = affineLpCLM p g f := by rfl

theorem affineLpRep_coeFn (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Aff) (f : Lp ℂ p (volume : Measure ℝ)) :
    (affineLpRep p g f : ℝ → ℂ) =ᵐ[volume] affineActionFn p g f := by
  rw [affineLpRep_apply, affineLpCLM_def]
  let b1 : Lp ℂ p (volume : Measure ℝ) := Lp.compOfMapLeSmul ℂ
    ((measurable_const_mul g⁻¹.a).add measurable_const :
      Measurable fun x : ℝ ↦ g⁻¹.a * x + g⁻¹.b)
    ENNReal.ofReal_ne_top (map_affine_real_volume g).le f
  filter_upwards [Lp.coeFn_smul ((g⁻¹.a ^ (1 / p.toReal) : ℝ) : ℂ) b1,
    Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ)
      ((measurable_const_mul g⁻¹.a).add measurable_const :
        Measurable fun x : ℝ ↦ g⁻¹.a * x + g⁻¹.b)
      ENNReal.ofReal_ne_top (map_affine_real_volume g).le f] with x hx₁ hx₂
  rw [smul_apply, hx₁, Pi.smul_apply, hx₂, Function.comp_apply, Pi.add_apply, smul_eq_mul,
    affineActionFn_apply]

theorem affineLpRep_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Aff) {f : ℝ → ℂ}
    (hf : MemLp f p (volume : Measure ℝ)) :
    affineLpRep p g (hf.toLp f) =
      ((memLp_affineActionFn_iff p g).2 hf).toLp (affineActionFn p g f) := by
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ g⁻¹.a * x + g⁻¹.b) volume volume :=
    QuasiMeasurePreserving.of_map_le_smul ((measurable_const_mul _).add measurable_const)
      (map_affine_real_volume g).le
  apply Lp.ext
  filter_upwards [affineLpRep_coeFn p g (hf.toLp f), hqmp.ae_eq_comp hf.coeFn_toLp,
    ((memLp_affineActionFn_iff p g).2 hf).coeFn_toLp] with x hx₁ hx₂ hx₃
  dsimp only [Function.comp_def] at hx₂
  rw [hx₁, affineActionFn_apply, hx₂, hx₃, affineActionFn_apply]

/-- `affineLpRep p g` preserves the `Lᵖ` norm for every `1 ≤ p ≤ ∞`. -/
theorem affineLpRep_norm (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Aff) (f : Lp ℂ p (volume : Measure ℝ)) :
    ‖affineLpRep p g f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (affineLpRep_coeFn p g f),
    eLpNorm_affineActionFn]

/-- `affineLpRep p g` bundled as a linear isometry `Lp ℂ p volume →ₗᵢ[ℂ] Lp ℂ p volume`. -/
noncomputable def affineLpLinearIsometry (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Aff) :
    Lp ℂ p (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ p (volume : Measure ℝ) where
  toLinearMap := affineLpRep p g
  norm_map' := affineLpRep_norm p g

/-- `affineLpRep 2 g` preserves the `L²(ℝ)` inner product (unitarity). -/
theorem affineLpRep_inner (g : Aff) (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪affineLpRep 2 g f₁, affineLpRep 2 g f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ :=
  (affineLpLinearIsometry 2 g).inner_map_map f₁ f₂

/-- Strong continuity on compactly supported continuous functions for `1 ≤ p < ∞`. -/
private lemma continuousAt_affineLpRep_of_hasCompactSupport {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {φ : ℝ → ℂ} (hφc : Continuous φ) (hφs : HasCompactSupport φ)
    (hφm : MemLp φ p (volume : Measure ℝ)) (g₀ : Aff) :
    ContinuousAt (fun g : Aff ↦ affineLpRep p g (hφm.toLp φ)) g₀ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpReal : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  obtain ⟨R, hR⟩ := hφs.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := (max R 0 + |g₀⁻¹.b| + 1) / (g₀⁻¹.a / 2)
  have hM0 : 0 < M := by positivity [g₀⁻¹.a_pos]
  have hsupp : ∀ g : Aff, g₀⁻¹.a / 2 < g⁻¹.a → |g⁻¹.b - g₀⁻¹.b| < 1 →
      ∀ x : ℝ, M < |x| → φ (g⁻¹.a * x + g⁻¹.b) = 0 := by
    intro g ha hb x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hle : |g⁻¹.a * x + g⁻¹.b| ≤ max R 0 :=
      (mem_closedBall_zero_iff.mp (hR hmem)).trans (le_max_left R 0)
    have hbd : g⁻¹.a * |x| ≤ max R 0 + |g⁻¹.b| := by
      calc g⁻¹.a * |x| = |g⁻¹.a * x| := by rw [abs_mul, abs_of_pos g⁻¹.a_pos]
        _ = |(g⁻¹.a * x + g⁻¹.b) - g⁻¹.b| := by ring_nf
        _ ≤ |g⁻¹.a * x + g⁻¹.b| + |g⁻¹.b| := abs_sub _ _
        _ ≤ max R 0 + |g⁻¹.b| := by linarith
    have hb_bd : |g⁻¹.b| ≤ |g₀⁻¹.b| + 1 := by
      have := abs_sub_abs_le_abs_sub g⁻¹.b g₀⁻¹.b; linarith
    have hmul : (g₀⁻¹.a / 2) * |x| < g⁻¹.a * |x| :=
      mul_lt_mul_of_pos_right ha (lt_trans hM0 hx)
    have hMeq : (g₀⁻¹.a / 2) * M = max R 0 + |g₀⁻¹.b| + 1 := by
      simp only [M]
      rw [mul_div_cancel₀ _ (half_pos g₀⁻¹.a_pos).ne']
    have hlt : (g₀⁻¹.a / 2) * M < (g₀⁻¹.a / 2) * |x| :=
      mul_lt_mul_of_pos_left hx (half_pos g₀⁻¹.a_pos)
    linarith
  obtain ⟨C, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖φ x‖ ≤ C := by
    by_cases hne : (tsupport φ).Nonempty
    · obtain ⟨x₀, _, hx₀⟩ := hφs.exists_isMaxOn hne hφc.norm.continuousOn
      refine ⟨max (‖φ x₀‖) 0, le_max_right _ _, fun x ↦ ?_⟩
      by_cases hx : x ∈ tsupport φ
      · exact (hx₀ hx).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, le_rfl, fun x ↦ ?_⟩
      have : x ∉ tsupport φ := by simp [hne]
      rw [image_eq_zero_of_notMem_tsupport this, norm_zero]
  let B : ℝ := (2 * ((2 * g₀⁻¹.a) ^ (1 / p.toReal) * C)) ^ p.toReal
  let bound : ℝ → ℝ := (Set.Icc (-M) M).indicator (fun _ ↦ B)
  let F : Aff → ℝ → ℝ := fun g x ↦ ‖affineActionFn p g φ x - affineActionFn p g₀ φ x‖ ^ p.toReal
  have ha_cont : Continuous (fun g : Aff ↦ g⁻¹.a) := Aff.continuous_a.comp continuous_inv
  have hb_cont : Continuous (fun g : Aff ↦ g⁻¹.b) := Aff.continuous_b.comp continuous_inv
  have hev_nhd : ∀ᶠ g in 𝓝 g₀,
      g₀⁻¹.a / 2 < g⁻¹.a ∧ g⁻¹.a < 2 * g₀⁻¹.a ∧ |g⁻¹.b - g₀⁻¹.b| < 1 := by
    have h1 : ∀ᶠ g in 𝓝 g₀, g₀⁻¹.a / 2 < g⁻¹.a :=
      (ha_cont.tendsto g₀).eventually (eventually_gt_nhds (half_lt_self g₀⁻¹.a_pos))
    have h2 : ∀ᶠ g in 𝓝 g₀, g⁻¹.a < 2 * g₀⁻¹.a :=
      (ha_cont.tendsto g₀).eventually (eventually_lt_nhds (lt_two_mul_self g₀⁻¹.a_pos))
    have h3 : ∀ᶠ g in 𝓝 g₀, |g⁻¹.b - g₀⁻¹.b| < 1 := by
      have ht : Tendsto (fun g : Aff ↦ |g⁻¹.b - g₀⁻¹.b|) (𝓝 g₀) (𝓝 0) := by
        have hcont : Continuous fun g : Aff ↦ |g⁻¹.b - g₀⁻¹.b| :=
          (hb_cont.sub continuous_const).abs
        have h0 : |g₀⁻¹.b - g₀⁻¹.b| = 0 := by rw [sub_self, abs_zero]
        exact h0 ▸ hcont.continuousAt.tendsto
      exact ht.eventually (eventually_lt_nhds zero_lt_one)
    exact h1.and (h2.and h3)
  have hF_meas : ∀ᶠ g in 𝓝 g₀, AEStronglyMeasurable (F g) volume :=
    Eventually.of_forall fun g ↦ (Continuous.aestronglyMeasurable (by
      have h1 : Continuous (affineActionFn p g φ) :=
        continuous_const.mul (hφc.comp ((continuous_const.mul continuous_id).add continuous_const))
      have h2 : Continuous (affineActionFn p g₀ φ) :=
        continuous_const.mul (hφc.comp ((continuous_const.mul continuous_id).add continuous_const))
      exact ((h1.sub h2).norm).rpow_const fun _ ↦ Or.inr hpReal.le))
  have hF_bound : ∀ᶠ g in 𝓝 g₀, ∀ᵐ x ∂volume, ‖F g x‖ ≤ bound x := by
    refine hev_nhd.mono fun g ⟨ha1, ha2, hb1⟩ ↦ Eventually.of_forall fun x ↦ ?_
    have hFn : 0 ≤ F g x := Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.norm_of_nonneg hFn]
    dsimp only [bound]
    by_cases hxI : x ∈ Set.Icc (-M) M
    · rw [Set.indicator_of_mem hxI]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hpReal.le
      have hc1 : g⁻¹.a ^ (1 / p.toReal) ≤ (2 * g₀⁻¹.a) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow g⁻¹.a_pos.le ha2.le (by positivity)
      have hc0 : g₀⁻¹.a ^ (1 / p.toReal) ≤ (2 * g₀⁻¹.a) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow g₀⁻¹.a_pos.le (lt_two_mul_self g₀⁻¹.a_pos).le (by positivity)
      calc ‖affineActionFn p g φ x - affineActionFn p g₀ φ x‖
          ≤ ‖affineActionFn p g φ x‖ + ‖affineActionFn p g₀ φ x‖ := norm_sub_le _ _
        _ = g⁻¹.a ^ (1 / p.toReal) * ‖φ (g⁻¹.a * x + g⁻¹.b)‖ +
            g₀⁻¹.a ^ (1 / p.toReal) * ‖φ (g₀⁻¹.a * x + g₀⁻¹.b)‖ := by
            rw [affineActionFn_apply, affineActionFn_apply, norm_mul, norm_mul,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (Real.rpow_pos_of_pos g⁻¹.a_pos _),
              abs_of_pos (Real.rpow_pos_of_pos g₀⁻¹.a_pos _)]
        _ ≤ (2 * g₀⁻¹.a) ^ (1 / p.toReal) * C + (2 * g₀⁻¹.a) ^ (1 / p.toReal) * C :=
            add_le_add
              (mul_le_mul hc1 (hC.2 _) (norm_nonneg _) (Real.rpow_pos_of_pos (mul_pos two_pos
                g₀⁻¹.a_pos) _).le)
              (mul_le_mul hc0 (hC.2 _) (norm_nonneg _) (Real.rpow_pos_of_pos (mul_pos two_pos
                g₀⁻¹.a_pos) _).le)
        _ = 2 * ((2 * g₀⁻¹.a) ^ (1 / p.toReal) * C) := by ring
    · have hxM : M < |x| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hxI
        rcases hxI with h | h
        · exact lt_of_lt_of_le (by linarith) (neg_le_abs x)
        · exact lt_of_lt_of_le h (le_abs_self x)
      rw [Set.indicator_of_notMem hxI]
      have h1 := hsupp g ha1 hb1 x hxM
      have h2 := hsupp g₀ (half_lt_self g₀⁻¹.a_pos) (by simp) x hxM
      dsimp only [F]
      rw [affineActionFn_apply, affineActionFn_apply, h1, h2, mul_zero, mul_zero, sub_self,
        norm_zero, Real.zero_rpow hpReal.ne']
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun g ↦ F g x) (𝓝 g₀) (𝓝 0) := by
    refine Eventually.of_forall fun x ↦ ?_
    have hcont_g : Continuous fun g : Aff ↦ affineActionFn p g φ x := by
      refine (Complex.continuous_ofReal.comp ((ha_cont.rpow_const
        fun g ↦ Or.inl g⁻¹.a_ne_zero))).mul ?_
      exact hφc.comp ((ha_cont.mul continuous_const).add hb_cont)
    have htend : Tendsto (fun g ↦ F g x) (𝓝 g₀) (𝓝 (F g₀ x)) := by
      have hcf : Continuous fun g : Aff ↦ F g x :=
        ((hcont_g.sub continuous_const).norm).rpow_const fun _ ↦ Or.inr hpReal.le
      exact hcf.continuousAt.tendsto
    simpa [F, hpReal.ne'] using htend
  have hint_lim : Tendsto (fun g ↦ ∫ x : ℝ, F g x) (𝓝 g₀) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hbound_int
      hF_lim
  rw [ContinuousAt, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have heLp_eq : (fun g ↦ eLpNorm
      (⇑(affineLpRep p g (hφm.toLp φ)) - ⇑(affineLpRep p g₀ (hφm.toLp φ))) p volume) =
      fun g ↦ (ENNReal.ofReal (∫ x : ℝ, F g x)) ^ (1 / p.toReal) := by
    ext g
    have hdiff_ae : (⇑(affineLpRep p g (hφm.toLp φ)) -
        ⇑(affineLpRep p g₀ (hφm.toLp φ)) : ℝ → ℂ) =ᵐ[volume]
        fun x ↦ affineActionFn p g φ x - affineActionFn p g₀ φ x := by
      have h1 := affineLpRep_toLp p g hφm
      have h2 := affineLpRep_toLp p g₀ hφm
      filter_upwards [h1 ▸ ((memLp_affineActionFn_iff p g).2 hφm).coeFn_toLp,
        h2 ▸ ((memLp_affineActionFn_iff p g₀).2 hφm).coeFn_toLp] with x hgx hg0x
      rw [Pi.sub_apply, hgx, hg0x]
    have hmem_diff :
        MemLp (fun x ↦ affineActionFn p g φ x - affineActionFn p g₀ φ x) p volume :=
      ((memLp_affineActionFn_iff p g).2 hφm).sub ((memLp_affineActionFn_iff p g₀).2 hφm)
    have hint_F : Integrable (F g) volume := hmem_diff.integrable_norm_rpow hp0 hp
    rw [eLpNorm_congr_ae hdiff_ae,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmem_diff.aestronglyMeasurable]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal hint_F
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun x ↦ ?_
    dsimp only [F]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpReal.le]
  rw [heLp_eq]
  have hzero : (0 : ℝ≥0∞) ^ (1 / p.toReal) = 0 := ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpReal)
  have hcont_rpow : Continuous (fun t : ℝ≥0∞ ↦ t ^ (1 / p.toReal)) := ENNReal.continuous_rpow_const
  have hrpow : Tendsto (fun t : ℝ≥0∞ ↦ t ^ (1 / p.toReal)) (𝓝 0) (𝓝 0) := by
    convert (hcont_rpow.continuousAt (x := (0 : ℝ≥0∞))).tendsto
    exact hzero.symm
  have hof : Tendsto (fun g ↦ ENNReal.ofReal (∫ x : ℝ, F g x)) (𝓝 g₀) (𝓝 0) :=
    ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp hint_lim
  exact hrpow.comp hof

/-- Strong continuity of `affineLpRep p` for every `1 ≤ p < ∞`. -/
theorem continuous_affineLpRep_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp ℂ p (volume : Measure ℝ)) : Continuous (fun g : Aff ↦ affineLpRep p g f) := by
  rw [continuous_iff_continuousAt]; intro g₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hε3 : ENNReal.ofReal (ε / 3) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨φ, hφs, hfφ, hφc, hφm⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le hp hε3
  have hdist_f : ‖f - hφm.toLp φ‖ ≤ ε / 3 := by
    rw [Lp.norm_def]
    have hae : ⇑(f - hφm.toLp φ) =ᵐ[volume] (f : ℝ → ℂ) - φ := by
      filter_upwards [Lp.coeFn_sub f (hφm.toLp φ), hφm.coeFn_toLp] with x hx₁ hx₂
      rw [hx₁, Pi.sub_apply, Pi.sub_apply, hx₂]
    rw [eLpNorm_congr_ae hae]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hfφ
  have hcont_φ := continuousAt_affineLpRep_of_hasCompactSupport hp hφc hφs hφm g₀
  have hlim_φ : ∀ᶠ g in 𝓝 g₀,
      dist (affineLpRep p g (hφm.toLp φ)) (affineLpRep p g₀ (hφm.toLp φ)) < ε / 3 :=
    Metric.tendsto_nhds.mp hcont_φ.tendsto (ε / 3) (by linarith)
  refine hlim_φ.mono fun g hg ↦ ?_
  have h1 : ‖affineLpRep p g f - affineLpRep p g (hφm.toLp φ)‖ ≤ ε / 3 := by
    rw [← map_sub, affineLpRep_norm]; exact hdist_f
  have h3 : ‖affineLpRep p g₀ (hφm.toLp φ) - affineLpRep p g₀ f‖ ≤ ε / 3 := by
    rw [← map_sub, affineLpRep_norm, norm_sub_rev]; exact hdist_f
  calc dist (affineLpRep p g f) (affineLpRep p g₀ f)
      = ‖affineLpRep p g f - affineLpRep p g₀ f‖ := dist_eq_norm _ _
    _ = ‖(affineLpRep p g f - affineLpRep p g (hφm.toLp φ)) +
          (affineLpRep p g (hφm.toLp φ) - affineLpRep p g₀ (hφm.toLp φ)) +
          (affineLpRep p g₀ (hφm.toLp φ) - affineLpRep p g₀ f)‖ := by congr 1; abel
    _ ≤ ‖affineLpRep p g f - affineLpRep p g (hφm.toLp φ)‖ +
          ‖affineLpRep p g (hφm.toLp φ) - affineLpRep p g₀ (hφm.toLp φ)‖ +
          ‖affineLpRep p g₀ (hφm.toLp φ) - affineLpRep p g₀ f‖ := norm_add₃_le
    _ < ε / 3 + ε / 3 + ε / 3 := by rw [dist_eq_norm] at hg; linarith
    _ = ε := by ring

private lemma memLp_fourierModulation (b : ℝ) :
    MemLp (fun ξ : ℝ ↦ cexp (-2 * Real.pi * I * b * ξ)) ∞ (volume : Measure ℝ) := by
  refine memLp_top_of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
    (Eventually.of_forall fun ξ ↦ ?_)
  have hre : (-2 * (Real.pi : ℂ) * I * (b : ℂ) * (ξ : ℂ) : ℂ) =
      (((-2 * Real.pi * b * ξ : ℝ) : ℂ) * I) := by push_cast; ring
  rw [hre, Complex.norm_exp_ofReal_mul_I]

private lemma fourier_affineActionFn_schwartz (g : Aff) (φ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ affineActionFn 2 g (⇑φ) x) ξ =
      ((g.a ^ (1 / 2 : ℝ) : ℝ) : ℂ) * cexp (-2 * Real.pi * I * g.b * ξ) *
        𝓕 (fun y : ℝ ↦ φ y) (g.a * ξ) := by
  simp only [Real.fourier_eq', RCLike.inner_apply, conj_trivial, affineActionFn_def, smul_eq_mul,
    ENNReal.toReal_ofNat]
  have hmul : (fun x : ℝ ↦ cexp ((-2 * Real.pi * (ξ * x) : ℝ) * I) *
      (((g⁻¹.a ^ (1 / 2 : ℝ) : ℝ) : ℂ) * φ (g⁻¹.a * x + g⁻¹.b))) =
      fun x : ℝ ↦ ((g⁻¹.a ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        (cexp ((-2 * Real.pi * (ξ * x) : ℝ) * I) * φ (g⁻¹.a * x + g⁻¹.b)) := by ext x; ring
  rw [hmul, integral_const_mul]
  have hcov : ∫ x : ℝ, cexp ((-2 * Real.pi * (ξ * x) : ℝ) * I) * φ (g⁻¹.a * x + g⁻¹.b) =
      g.a • ∫ y : ℝ, cexp ((-2 * Real.pi * (ξ * (g.a * y + g.b)) : ℝ) * I) * φ y := by
    have hid : (fun y : ℝ ↦ cexp ((-2 * Real.pi * (ξ * (g.a * y + g.b)) : ℝ) * I) * φ y) =
        fun y : ℝ ↦ cexp ((-2 * Real.pi * (ξ * (g.a * y + g.b)) : ℝ) * I) *
          φ (g⁻¹.a * (g.a * y + g.b) + g⁻¹.b) := by
      ext y; congr 2; simp only [Aff.a_inv, Aff.b_inv]; field_simp [g.a_ne_zero]; ring
    rw [hid]
    have h1 := Measure.integral_comp_mul_left
      (fun x : ℝ ↦ cexp ((-2 * Real.pi * (ξ * (x + g.b)) : ℝ) * I) *
        φ (g⁻¹.a * (x + g.b) + g⁻¹.b)) g.a
    have h2 : ∫ x : ℝ, cexp ((-2 * Real.pi * (ξ * (x + g.b)) : ℝ) * I) *
        φ (g⁻¹.a * (x + g.b) + g⁻¹.b) =
        ∫ x : ℝ, cexp ((-2 * Real.pi * (ξ * x) : ℝ) * I) * φ (g⁻¹.a * x + g⁻¹.b) := by
      have htr := integral_add_right_eq_self (μ := volume)
        (fun x : ℝ ↦ cexp ((-2 * Real.pi * (ξ * x) : ℝ) * I) * φ (g⁻¹.a * x + g⁻¹.b)) g.b
      simpa [add_comm] using htr
    rw [h2, abs_of_pos (inv_pos.mpr g.a_pos)] at h1
    rw [h1, smul_smul, mul_inv_cancel₀ g.a_ne_zero, one_smul]
  rw [hcov, real_smul]
  have hinner : (fun y : ℝ ↦ cexp ((-2 * Real.pi * (ξ * (g.a * y + g.b)) : ℝ) * I) * φ y) =
      fun y : ℝ ↦ cexp (-2 * Real.pi * I * g.b * ξ) *
        (cexp ((-2 * Real.pi * (g.a * ξ * y) : ℝ) * I) * φ y) := by
    ext y; conv_rhs => rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hinner, integral_const_mul]
  have hsqrt : ((g⁻¹.a ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (g.a : ℂ) = ((g.a ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← ofReal_mul, Aff.a_inv, Real.inv_rpow g.a_pos.le, ← Real.rpow_neg g.a_pos.le]
    conv_lhs => arg 1; arg 2; rw [← Real.rpow_one g.a]
    rw [← Real.rpow_add g.a_pos]; norm_num
  rw [← mul_assoc, ← mul_assoc, hsqrt]

/-- **Fourier transform of the `L²(ℝ)` affine representation**:
`𝓕 (affineLpRep 2 g f) ξ = a^{1/2} e^{-2π i b ξ} (𝓕 f)(a ξ)` almost everywhere. -/
theorem fourier_affineLpRep (g : Aff) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ((𝓕 (affineLpRep 2 g f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] fun ξ ↦
      ((g.a ^ (1 / 2 : ℝ) : ℝ) : ℂ) * cexp (-2 * Real.pi * I * g.b * ξ) *
        ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) (g.a * ξ) := by
  let g₀ : Aff := ⟨(g.a⁻¹, 0), inv_pos.mpr g.a_pos⟩
  let m : Lp ℂ ∞ (volume : Measure ℝ) :=
    (memLp_fourierModulation g.b).toLp (fun ξ ↦ cexp (-2 * Real.pi * I * g.b * ξ))
  let T₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure ℝ))) ∘L (affineLpCLM 2 g)
  let T₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL volume ∞ 2 2 m) ∘L
      (affineLpCLM 2 g₀) ∘L (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure ℝ)))
  have hT : T₁ = T₂ := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    refine DenseRange.induction_on
      (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
        ENNReal.ofNat_ne_top) x
      (isClosed_eq T₁.continuous T₂.continuous) fun φ ↦ ?_
    have hψm : MemLp (affineActionFn 2 g ⇑φ) 2 (volume : Measure ℝ) :=
      (memLp_affineActionFn_iff 2 g).2 (φ.memLp 2)
    have hψi : Integrable (affineActionFn 2 g ⇑φ) (volume : Measure ℝ) := by
      have hfn : affineActionFn 2 g ⇑φ =
          fun x ↦ ((g⁻¹.a ^ (1 / 2 : ℝ) : ℝ) : ℂ) * φ (g⁻¹.a * (x + g⁻¹.b * g.a)) := by
        ext x; rw [affineActionFn_apply, mul_add]
        congr 2; rw [Aff.a_inv, Aff.b_inv]; field_simp [g.a_ne_zero]
      have hcomp2 : Integrable (fun x ↦ φ (g⁻¹.a * (x + g⁻¹.b * g.a))) :=
        ((φ.integrable (μ := volume)).comp_mul_left' g⁻¹.a_ne_zero).comp_add_right (g⁻¹.b * g.a)
      rw [hfn]; exact hcomp2.const_mul _
    apply Lp.ext
    have hqmp0 : QuasiMeasurePreserving (fun ξ : ℝ ↦ g₀⁻¹.a * ξ + g₀⁻¹.b) volume volume :=
      QuasiMeasurePreserving.of_map_le_smul ((measurable_const_mul _).add measurable_const)
        (map_affine_real_volume g₀).le
    have htoLp_eq : SchwartzMap.toLpCLM ℝ ℂ 2 volume φ = (φ.memLp 2).toLp ⇑φ :=
      SchwartzMap.toLpCLM_apply
    have hfourier_sch : 𝓕 (SchwartzMap.toLpCLM ℝ ℂ 2 volume φ) = (𝓕 φ).toLp 2 := by
      rw [htoLp_eq]; exact SchwartzMap.toLp_fourier_eq φ
    have hT₁_ae : (T₁ (SchwartzMap.toLpCLM ℝ ℂ 2 volume φ) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ 𝓕 (affineActionFn 2 g ⇑φ) ξ := by
      have h1 : T₁ (SchwartzMap.toLpCLM ℝ ℂ 2 volume φ) =
          𝓕 (((memLp_affineActionFn_iff 2 g).2 (φ.memLp 2)).toLp (affineActionFn 2 g ⇑φ)) := by
        rw [ContinuousLinearMap.comp_apply, FourierTransform.fourierCLM_apply, htoLp_eq,
          ← affineLpRep_apply, affineLpRep_toLp 2 g (φ.memLp 2)]
      exact (congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℝ → ℂ)) h1) ▸ hψi.coeFn_fourier_toLp hψm
    have hR1_ae : (T₂ (SchwartzMap.toLpCLM ℝ ℂ 2 volume φ) : ℝ → ℂ) =ᵐ[volume]
        fun ξ ↦ (m : ℝ → ℂ) ξ *
          (affineLpRep 2 g₀ (𝓕 (SchwartzMap.toLpCLM ℝ ℂ 2 volume φ)) : ℝ → ℂ) ξ := by
      have h2 : T₂ (SchwartzMap.toLpCLM ℝ ℂ 2 volume φ) =
          (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holder 2 m
            (affineLpRep 2 g₀ (𝓕 (SchwartzMap.toLpCLM ℝ ℂ 2 volume φ))) := by rfl
      simpa only [h2, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder
          (r := 2) m (affineLpRep 2 g₀ (𝓕 (SchwartzMap.toLpCLM ℝ ℂ 2 volume φ)))
    filter_upwards [hT₁_ae, hR1_ae, (memLp_fourierModulation g.b).coeFn_toLp,
      affineLpRep_coeFn 2 g₀ (𝓕 (SchwartzMap.toLpCLM ℝ ℂ 2 volume φ)),
      hqmp0.ae_eq_comp ((congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℝ → ℂ)) hfourier_sch) ▸
        ((𝓕 φ).coeFn_toLp 2 (μ := volume)))] with ξ hL hR hm hR2 hF
    rw [hL, hR, hm, hR2, affineActionFn_apply]
    have hg0a : g₀⁻¹.a = g.a := by rw [Aff.a_inv]; simp [g₀]
    have hg0b : g₀⁻¹.b = 0 := by rw [Aff.b_inv]; simp [g₀]
    dsimp only [Function.comp_def] at hF
    rw [hg0a, hg0b, add_zero] at hF ⊢
    rw [hF, SchwartzMap.fourier_coe, fourier_affineActionFn_schwartz g φ ξ]
    simp only [ENNReal.toReal_ofNat, one_div]; ring
  have hTf := congrArg (fun T : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume ↦ T f) hT
  have hT₁f : T₁ f = 𝓕 (affineLpRep 2 g f) := by
    rw [ContinuousLinearMap.comp_apply, FourierTransform.fourierCLM_apply, affineLpRep_apply]
  have hT₂f : T₂ f = (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holder 2 m
      (affineLpRep 2 g₀ (𝓕 f)) := by rfl
  rw [hT₁f, hT₂f] at hTf
  have hg0a : g₀⁻¹.a = g.a := by rw [Aff.a_inv]; simp [g₀]
  have hg0b : g₀⁻¹.b = 0 := by rw [Aff.b_inv]; simp [g₀]
  have h1_ae : ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holder 2 m
        (affineLpRep 2 g₀ (𝓕 f)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (m : ℝ → ℂ) ξ * (affineLpRep 2 g₀ (𝓕 f) : ℝ → ℂ) ξ := by
    simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder
        (r := 2) m (affineLpRep 2 g₀ (𝓕 f))
  filter_upwards [(congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℝ → ℂ)) hTf) ▸ h1_ae,
    (memLp_fourierModulation g.b).coeFn_toLp, affineLpRep_coeFn 2 g₀ (𝓕 f)] with ξ h1 h2 h3
  rw [h1, h2, h3, affineActionFn_apply, hg0a, hg0b, add_zero]
  simp only [ENNReal.toReal_ofNat, one_div]; ring

end LpRepresentation

end Papers.arxiv_1011_3947
