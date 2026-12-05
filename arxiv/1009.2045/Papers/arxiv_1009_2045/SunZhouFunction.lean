module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Bailey, "An asymptotic equivalence
   between two frame perturbation theorems", arXiv:1009.2045 (v1),
   https://arxiv.org/abs/1009.2045. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Sinc
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Properties of the Sun–Zhou Perturbation Function $D_d$ and Root $x_d$

This module formalizes Propositions 1 and 2 and Corollary 1 of Section 2 of
B. A. Bailey, *"An asymptotic equivalence between two frame perturbation theorems"*
(`arXiv:1009.2045v1`), under standard Lean axioms, establishing:

1. **Auxiliary functions and perturbation radii**: `sunZhouF`, `sunZhouG`, `sunZhouD`, and
   `baileyRadius` ($\omega_d = \frac{1}{\pi d} \ln(1 + A / B)$).
2. **Derivative sign estimates for $f$ and $g$** (Proposition 1): $f'(x) + g'(x) > 0$ and
   $g'(x) < 0$ on $(0, \pi / 4)$, and $f''(x) > 0$ on $(0, \Delta)$ for some $\Delta \in (0, 1/4)$.
3. **Positivity, strict monotonicity, and strict convexity of $D_d$** (Proposition 2):
   $D_d(x) > 0$, $D_d'(x) > 0$, and $D_d''(x) > 0$ on $(0, 1 / 4)$ for every $d > 0$.
4. **Existence, uniqueness, and vanishing limit of $x_d$** (Corollary 1): unique
   root $x_d = \mathrm{sunZhouRoot}\; d\; (A / B) \in (0, 1 / 4]$ solving $D_d(x_d) = A / B$ for
   $d \ge 1$ and $0 < A \le B$, with $\lim_{d \to \infty} x_d = 0$.

## Main declarations

* `Papers.arxiv_1009_2045.sunZhouF`, `Papers.arxiv_1009_2045.sunZhouG`,
  `Papers.arxiv_1009_2045.sunZhouD`, `Papers.arxiv_1009_2045.baileyRadius`: auxiliary functions
  $f$, $g$, $D_d$, and the explicit perturbation radius $\omega_d$.
* `Papers.arxiv_1009_2045.deriv_sunZhouF_add_deriv_sunZhouG_pos`,
  `Papers.arxiv_1009_2045.deriv_sunZhouG_neg`,
  `Papers.arxiv_1009_2045.exists_delta_deriv_deriv_sunZhouF_pos`,
  `Papers.arxiv_1009_2045.sunZhouF_sunZhouG_deriv_props`: derivative sign properties of $f$ and
  $g$ on $(0, \pi / 4)$ and near $0$.
* `Papers.arxiv_1009_2045.sunZhouD_pos`, `Papers.arxiv_1009_2045.deriv_sunZhouD_pos`,
  `Papers.arxiv_1009_2045.deriv_deriv_sunZhouD_pos`,
  `Papers.arxiv_1009_2045.strictMonoOn_sunZhouD`,
  `Papers.arxiv_1009_2045.strictConvexOn_sunZhouD`: positivity, strict monotonicity, and strict
  convexity of $D_d$ on $[0, 1 / 4]$.
* `Papers.arxiv_1009_2045.existsUnique_sunZhouRoot`, `Papers.arxiv_1009_2045.sunZhouRoot`,
  `Papers.arxiv_1009_2045.tendsto_sunZhouRoot_zero`,
  `Papers.arxiv_1009_2045.tendsto_zero_of_sunZhouD_eq`: existence, uniqueness, and $d \to \infty$
  vanishing of the root $x_d$.

## Source correspondence

* `main.tex`:
  - Theorem 3 (`main.tex:186–193`, auxiliary function $D_d$ and root $x_d$): `sunZhouD`,
    `sunZhouRoot`, `existsUnique_sunZhouRoot`.
  - Proposition 1 (`main.tex:207–219`): `deriv_sunZhouF_add_deriv_sunZhouG_pos`,
    `deriv_sunZhouG_neg`, `exists_delta_deriv_deriv_sunZhouF_pos`,
    `sunZhouF_sunZhouG_deriv_props`.
  - Proposition 2 (`main.tex:232–236`): `sunZhouD_pos`, `deriv_sunZhouD_pos`,
    `deriv_deriv_sunZhouD_pos`, `deriv_deriv_sunZhouD_pos_of_le_quarter`,
    `strictMonoOn_sunZhouD`, `strictConvexOn_sunZhouD`.
  - Corollary 1 (`main.tex:251–253`, $\lim_{d \to \infty} x_d = 0$):
    `tendsto_sunZhouRoot_zero`, `tendsto_zero_of_sunZhouD_eq`.

## Formalization notes

For all $d \ge 1$ and $0 < A \le B$, `one_le_sunZhouD_one_quarter` gives $A / B \le 1 \le D_d(1/4)$,
with equality $D_1(1/4) = 1$ at $d = 1$ (`sunZhouD_one_one_quarter`), so `sunZhouRoot 1 1 = 1 / 4`
(`sunZhouRoot_one_one`), while `sunZhouRoot d (A / B) < 1 / 4` for all $d \ge 2$ or $A < B$.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1009_2045

/-! ### Core functions, evaluations, continuity, and differentiability -/

/-- The auxiliary function $f(x) = 1 - \cos x + \sin x + \mathrm{sinc}\, x$ appearing as the base
of the leading term in $D_d(x / \pi)$. -/
@[expose] noncomputable def sunZhouF (x : ℝ) : ℝ :=
  1 - Real.cos x + Real.sin x + Real.sinc x

/-- The auxiliary function $g(x) = \mathrm{sinc}\, x$ appearing as the base of the subtracted term
in $D_d(x / \pi)$. -/
@[expose] noncomputable def sunZhouG (x : ℝ) : ℝ :=
  Real.sinc x

/-- The Sun–Zhou perturbation function
$D_d(x) = (1 - \cos(\pi x) + \sin(\pi x) + \mathrm{sinc}(\pi x))^d - \mathrm{sinc}(\pi x)^d$. -/
@[expose] noncomputable def sunZhouD (d : ℕ) (x : ℝ) : ℝ :=
  (1 - Real.cos (Real.pi * x) + Real.sin (Real.pi * x) + Real.sinc (Real.pi * x)) ^ d -
    Real.sinc (Real.pi * x) ^ d

/-- The explicit $d$-dimensional frame perturbation radius
$\omega_d = \frac{1}{\pi d} \ln(1 + A / B)$. -/
@[expose] noncomputable def baileyRadius (d : ℕ) (A B : ℝ) : ℝ :=
  (1 / (Real.pi * (d : ℝ))) * Real.log (1 + A / B)

/-- Definitional equation for `sunZhouF`. -/
@[grind =]
theorem sunZhouF_def (x : ℝ) :
    sunZhouF x = 1 - Real.cos x + Real.sin x + Real.sinc x :=
  rfl

/-- Definitional equation for `sunZhouG`. -/
@[grind =]
theorem sunZhouG_def (x : ℝ) : sunZhouG x = Real.sinc x :=
  rfl

/-- Definitional equation for `sunZhouD`. -/
@[grind =]
theorem sunZhouD_def (d : ℕ) (x : ℝ) :
    sunZhouD d x =
      (1 - Real.cos (Real.pi * x) + Real.sin (Real.pi * x) + Real.sinc (Real.pi * x)) ^ d -
        Real.sinc (Real.pi * x) ^ d :=
  rfl

/-- Definitional equation for `baileyRadius`. -/
@[grind =]
theorem baileyRadius_def (d : ℕ) (A B : ℝ) :
    baileyRadius d A B = (1 / (Real.pi * (d : ℝ))) * Real.log (1 + A / B) :=
  rfl

/-- Representation of `sunZhouD` as $f(\pi x)^d - g(\pi x)^d$. -/
theorem sunZhouD_eq_sunZhouF_sub_sunZhouG (d : ℕ) (x : ℝ) :
    sunZhouD d x = sunZhouF (Real.pi * x) ^ d - sunZhouG (Real.pi * x) ^ d :=
  rfl

/-- Away from $x = 0$, `sunZhouD d x` coincides with the quotient expression in terms of
$\sin(\pi x) / (\pi x)$. -/
theorem sunZhouD_eq_div {x : ℝ} (hx : x ≠ 0) (d : ℕ) :
    sunZhouD d x =
      (1 - Real.cos (Real.pi * x) + Real.sin (Real.pi * x) +
          Real.sin (Real.pi * x) / (Real.pi * x)) ^ d -
        (Real.sin (Real.pi * x) / (Real.pi * x)) ^ d := by
  have hpi : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
  rw [sunZhouD_def, Real.sinc_of_ne_zero hpi]

/-- Evaluation `sunZhouF 0 = 1`. -/
@[simp, grind =]
theorem sunZhouF_zero : sunZhouF 0 = 1 := by
  simp [sunZhouF]

/-- Evaluation `sunZhouG 0 = 1`. -/
@[simp, grind =]
theorem sunZhouG_zero : sunZhouG 0 = 1 := by
  simp [sunZhouG]

/-- Evaluation `sunZhouD d 0 = 0` for every $d$. -/
@[simp, grind =]
theorem sunZhouD_zero (d : ℕ) : sunZhouD d 0 = 0 := by
  simp [sunZhouD]

/-- At $d = 1$ and $x = 1 / 4$, $D_1(1 / 4) = 1$. -/
theorem sunZhouD_one_one_quarter : sunZhouD 1 (1 / 4) = 1 := by
  rw [sunZhouD_def, show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  ring

private lemma one_add_pow_sub_pow_ge_one {s : ℝ} (hs : 0 ≤ s) :
    ∀ {d : ℕ}, 1 ≤ d → 1 ≤ (1 + s) ^ d - s ^ d
  | 0, hd => absurd hd (by omega)
  | 1, _ => by ring_nf; rfl
  | k + 2, _ => by
    have ih : 1 ≤ (1 + s) ^ (k + 1) - s ^ (k + 1) :=
      one_add_pow_sub_pow_ge_one hs (Nat.succ_pos k)
    have hpow : 0 ≤ s ^ (k + 1) := pow_nonneg hs (k + 1)
    have hid : (1 + s) ^ (k + 2) - s ^ (k + 2) =
        ((1 + s) ^ (k + 1) - s ^ (k + 1)) * (1 + s) + s ^ (k + 1) := by ring
    rw [hid]
    nlinarith

/-- For every $d \ge 1$, $1 \le D_d(1 / 4)$. -/
theorem one_le_sunZhouD_one_quarter {d : ℕ} (hd : 1 ≤ d) : 1 ≤ sunZhouD d (1 / 4) := by
  have hs : 0 < Real.sinc (Real.pi / 4) := by
    apply Real.sinc_pos
    rw [abs_of_pos (by positivity [Real.pi_pos])]
    linarith [Real.pi_pos]
  rw [sunZhouD_def, show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have hbase : 1 - √2 / 2 + √2 / 2 + Real.sinc (Real.pi / 4) = 1 + Real.sinc (Real.pi / 4) := by
    ring
  rw [hbase]
  exact one_add_pow_sub_pow_ge_one hs.le hd

/-- For every $d \ge 2$, $1 < D_d(1 / 4)$. -/
theorem one_lt_sunZhouD_one_quarter {d : ℕ} (hd : 2 ≤ d) : 1 < sunZhouD d (1 / 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := Nat.exists_eq_add_of_le' hd
  have hs : 0 < Real.sinc (Real.pi / 4) := by
    apply Real.sinc_pos
    rw [abs_of_pos (by positivity [Real.pi_pos])]
    linarith [Real.pi_pos]
  have ih : 1 ≤ (1 + Real.sinc (Real.pi / 4)) ^ (k + 1) - Real.sinc (Real.pi / 4) ^ (k + 1) :=
    one_add_pow_sub_pow_ge_one hs.le (Nat.succ_pos k)
  have hpow : 0 < Real.sinc (Real.pi / 4) ^ (k + 1) := pow_pos hs (k + 1)
  rw [sunZhouD_def, show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have hid :
      (1 - √2 / 2 + √2 / 2 + Real.sinc (Real.pi / 4)) ^ (k + 2) -
          Real.sinc (Real.pi / 4) ^ (k + 2) =
        ((1 + Real.sinc (Real.pi / 4)) ^ (k + 1) - Real.sinc (Real.pi / 4) ^ (k + 1)) *
          (1 + Real.sinc (Real.pi / 4)) + Real.sinc (Real.pi / 4) ^ (k + 1) := by
    ring
  rw [hid]
  nlinarith

/-- Continuity of `sunZhouF` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_sunZhouF : Continuous sunZhouF := by
  unfold sunZhouF
  fun_prop

/-- Continuity of `sunZhouG` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_sunZhouG : Continuous sunZhouG :=
  Real.continuous_sinc

/-- Continuity of `sunZhouD d` on $\mathbb{R}$ for every $d$. -/
@[fun_prop]
theorem continuous_sunZhouD (d : ℕ) : Continuous (sunZhouD d) := by
  unfold sunZhouD
  fun_prop

/-- Derivative formula for `sunZhouG` at `x ≠ 0`. -/
theorem hasDerivAt_sunZhouG {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt sunZhouG ((x * Real.cos x - Real.sin x) / x ^ 2) x :=
  Real.hasDerivAt_sinc_of_ne_zero hx

/-- Derivative formula for `sunZhouF` at `x ≠ 0`. -/
theorem hasDerivAt_sunZhouF {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt sunZhouF
      (Real.sin x + Real.cos x + (x * Real.cos x - Real.sin x) / x ^ 2) x := by
  unfold sunZhouF
  have h1 : HasDerivAt (fun t ↦ 1 - Real.cos t + Real.sin t) (Real.sin x + Real.cos x) x := by
    convert ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).add
      (Real.hasDerivAt_sin x) using 1
    ring
  exact h1.add (Real.hasDerivAt_sinc_of_ne_zero hx)

private lemma hasDerivAt_deriv_sunZhouG {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv sunZhouG)
      (((2 - x ^ 2) * Real.sin x - 2 * x * Real.cos x) / x ^ 3) x := by
  have heq : deriv sunZhouG =ᶠ[𝓝 x] fun t ↦ (t * Real.cos t - Real.sin t) / t ^ 2 := by
    filter_upwards [eventually_ne_nhds hx] with t ht
    exact (hasDerivAt_sunZhouG ht).deriv
  have hnum : HasDerivAt (fun t ↦ t * Real.cos t - Real.sin t) (-x * Real.sin x) x := by
    have hmul : HasDerivAt (fun t ↦ t * Real.cos t) (1 * Real.cos x + x * -Real.sin x) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cos x)
    convert hmul.sub (Real.hasDerivAt_sin x) using 1
    ring
  have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    convert hasDerivAt_pow 2 x using 1
    ring
  have hquot : HasDerivAt (fun t ↦ (t * Real.cos t - Real.sin t) / t ^ 2)
      (((2 - x ^ 2) * Real.sin x - 2 * x * Real.cos x) / x ^ 3) x := by
    convert hnum.div hden (pow_ne_zero 2 hx) using 1
    field_simp [hx]
    ring
  exact hquot.congr_of_eventuallyEq heq

private lemma hasDerivAt_deriv_sunZhouF {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv sunZhouF)
      (Real.cos x - Real.sin x + deriv (deriv sunZhouG) x) x := by
  have heq : deriv sunZhouF =ᶠ[𝓝 x] fun t ↦ Real.sin t + Real.cos t + deriv sunZhouG t := by
    filter_upwards [eventually_ne_nhds hx] with t ht
    rw [(hasDerivAt_sunZhouF ht).deriv, (hasDerivAt_sunZhouG ht).deriv]
  have htrig : HasDerivAt (fun t ↦ Real.sin t + Real.cos t) (Real.cos x - Real.sin x) x :=
    (Real.hasDerivAt_sin x).add (Real.hasDerivAt_cos x)
  exact (htrig.add (hasDerivAt_deriv_sunZhouG hx).differentiableAt.hasDerivAt).congr_of_eventuallyEq
    heq

/-- Derivative formula for `sunZhouD d` at `x ≠ 0`. -/
theorem hasDerivAt_sunZhouD (d : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (sunZhouD d)
      ((d : ℝ) * Real.pi *
        (sunZhouF (Real.pi * x) ^ (d - 1) * deriv sunZhouF (Real.pi * x) -
          sunZhouG (Real.pi * x) ^ (d - 1) * deriv sunZhouG (Real.pi * x))) x := by
  have hpi : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
  have hmul : HasDerivAt (fun t ↦ Real.pi * t) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hf : HasDerivAt (fun t ↦ sunZhouF (Real.pi * t) ^ d)
      ((d : ℝ) * sunZhouF (Real.pi * x) ^ (d - 1) *
        (deriv sunZhouF (Real.pi * x) * Real.pi)) x :=
    ((hasDerivAt_sunZhouF hpi).differentiableAt.hasDerivAt.comp x hmul).pow d
  have hg : HasDerivAt (fun t ↦ sunZhouG (Real.pi * t) ^ d)
      ((d : ℝ) * sunZhouG (Real.pi * x) ^ (d - 1) *
        (deriv sunZhouG (Real.pi * x) * Real.pi)) x :=
    ((hasDerivAt_sunZhouG hpi).differentiableAt.hasDerivAt.comp x hmul).pow d
  have hsub : HasDerivAt (fun t ↦ sunZhouF (Real.pi * t) ^ d - sunZhouG (Real.pi * t) ^ d)
      ((d : ℝ) * sunZhouF (Real.pi * x) ^ (d - 1) * (deriv sunZhouF (Real.pi * x) * Real.pi) -
        (d : ℝ) * sunZhouG (Real.pi * x) ^ (d - 1) * (deriv sunZhouG (Real.pi * x) * Real.pi)) x :=
    hf.sub hg
  have hfun : sunZhouD d = fun t ↦ sunZhouF (Real.pi * t) ^ d - sunZhouG (Real.pi * t) ^ d := rfl
  rw [hfun]
  convert hsub using 1
  ring

private lemma hasDerivAt_deriv_sunZhouD (d : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv (sunZhouD d))
      ((d : ℝ) * Real.pi ^ 2 *
        (((d - 1 : ℕ) : ℝ) *
            (sunZhouF (Real.pi * x) ^ (d - 2) * deriv sunZhouF (Real.pi * x) ^ 2 -
              sunZhouG (Real.pi * x) ^ (d - 2) * deriv sunZhouG (Real.pi * x) ^ 2) +
          (sunZhouF (Real.pi * x) ^ (d - 1) * deriv (deriv sunZhouF) (Real.pi * x) -
            sunZhouG (Real.pi * x) ^ (d - 1) * deriv (deriv sunZhouG) (Real.pi * x)))) x := by
  have hpi : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
  have heq : deriv (sunZhouD d) =ᶠ[𝓝 x] fun t ↦
      (d : ℝ) * Real.pi *
        (sunZhouF (Real.pi * t) ^ (d - 1) * deriv sunZhouF (Real.pi * t) -
          sunZhouG (Real.pi * t) ^ (d - 1) * deriv sunZhouG (Real.pi * t)) := by
    filter_upwards [eventually_ne_nhds hx] with t ht
    exact (hasDerivAt_sunZhouD d ht).deriv
  have hmul : HasDerivAt (fun t ↦ Real.pi * t) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hf1 : HasDerivAt (fun t ↦ sunZhouF (Real.pi * t) ^ (d - 1))
      (((d - 1 : ℕ) : ℝ) * sunZhouF (Real.pi * x) ^ (d - 2) *
        (deriv sunZhouF (Real.pi * x) * Real.pi)) x :=
    ((hasDerivAt_sunZhouF hpi).differentiableAt.hasDerivAt.comp x hmul).pow (d - 1)
  have hf2 : HasDerivAt (fun t ↦ deriv sunZhouF (Real.pi * t))
      (deriv (deriv sunZhouF) (Real.pi * x) * Real.pi) x :=
    (hasDerivAt_deriv_sunZhouF hpi).differentiableAt.hasDerivAt.comp x hmul
  have hg1 : HasDerivAt (fun t ↦ sunZhouG (Real.pi * t) ^ (d - 1))
      (((d - 1 : ℕ) : ℝ) * sunZhouG (Real.pi * x) ^ (d - 2) *
        (deriv sunZhouG (Real.pi * x) * Real.pi)) x :=
    ((hasDerivAt_sunZhouG hpi).differentiableAt.hasDerivAt.comp x hmul).pow (d - 1)
  have hg2 : HasDerivAt (fun t ↦ deriv sunZhouG (Real.pi * t))
      (deriv (deriv sunZhouG) (Real.pi * x) * Real.pi) x :=
    (hasDerivAt_deriv_sunZhouG hpi).differentiableAt.hasDerivAt.comp x hmul
  have hcomb : HasDerivAt
      (fun t ↦ (d : ℝ) * Real.pi *
        (sunZhouF (Real.pi * t) ^ (d - 1) * deriv sunZhouF (Real.pi * t) -
          sunZhouG (Real.pi * t) ^ (d - 1) * deriv sunZhouG (Real.pi * t)))
      ((d : ℝ) * Real.pi ^ 2 *
        (((d - 1 : ℕ) : ℝ) *
            (sunZhouF (Real.pi * x) ^ (d - 2) * deriv sunZhouF (Real.pi * x) ^ 2 -
              sunZhouG (Real.pi * x) ^ (d - 2) * deriv sunZhouG (Real.pi * x) ^ 2) +
          (sunZhouF (Real.pi * x) ^ (d - 1) * deriv (deriv sunZhouF) (Real.pi * x) -
            sunZhouG (Real.pi * x) ^ (d - 1) * deriv (deriv sunZhouG) (Real.pi * x)))) x := by
    convert ((hf1.mul hf2).sub (hg1.mul hg2)).const_mul ((d : ℝ) * Real.pi) using 1
    ring
  exact hcomb.congr_of_eventuallyEq heq

/-- Differentiability of `sunZhouF` at every nonzero real number. -/
theorem differentiableAt_sunZhouF {x : ℝ} (hx : x ≠ 0) : DifferentiableAt ℝ sunZhouF x :=
  (hasDerivAt_sunZhouF hx).differentiableAt

/-- Differentiability of `deriv sunZhouF` at every nonzero real number. -/
theorem differentiableAt_deriv_sunZhouF {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (deriv sunZhouF) x :=
  (hasDerivAt_deriv_sunZhouF hx).differentiableAt

/-- Differentiability of `sunZhouG` at every nonzero real number. -/
theorem differentiableAt_sunZhouG {x : ℝ} (hx : x ≠ 0) : DifferentiableAt ℝ sunZhouG x :=
  (hasDerivAt_sunZhouG hx).differentiableAt

/-- Differentiability of `deriv sunZhouG` at every nonzero real number. -/
theorem differentiableAt_deriv_sunZhouG {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (deriv sunZhouG) x :=
  (hasDerivAt_deriv_sunZhouG hx).differentiableAt

/-- Differentiability of `sunZhouD d` at every nonzero real number. -/
theorem differentiableAt_sunZhouD (d : ℕ) {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (sunZhouD d) x :=
  (hasDerivAt_sunZhouD d hx).differentiableAt

/-- Differentiability of `deriv (sunZhouD d)` at every nonzero real number. -/
theorem differentiableAt_deriv_sunZhouD (d : ℕ) {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (deriv (sunZhouD d)) x :=
  (hasDerivAt_deriv_sunZhouD d hx).differentiableAt

/-! ### Derivative sign estimates for $f$ and $g$ -/

private lemma sin_lt_cos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 4)) :
    Real.sin x < Real.cos x := by
  have h1 : Real.sin x < Real.sin (Real.pi / 4) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos, hx.1])
      (by linarith [Real.pi_pos]) hx.2
  have h2 : Real.cos (Real.pi / 4) < Real.cos x :=
    Real.strictAntiOn_cos ⟨hx.1.le, by linarith [Real.pi_pos, hx.2]⟩
      ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx.2
  rw [Real.sin_pi_div_four] at h1
  rw [Real.cos_pi_div_four] at h2
  exact h1.trans h2

/-- On $(0, \pi / 4)$, the sum of derivatives $f'(x) + g'(x)$ is strictly positive. -/
theorem deriv_sunZhouF_add_deriv_sunZhouG_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 4)) :
    0 < deriv sunZhouF x + deriv sunZhouG x := by
  let φ : ℝ → ℝ := fun t ↦
    t ^ 2 * Real.sin t + t ^ 2 * Real.cos t + 2 * t * Real.cos t - 2 * Real.sin t
  have hφ_cont : ContinuousOn φ (Set.Icc 0 (Real.pi / 4)) := by
    dsimp [φ]
    fun_prop
  have hφ_deriv : ∀ t ∈ interior (Set.Icc 0 (Real.pi / 4)), 0 < deriv φ t := by
    intro t ht
    rw [interior_Icc] at ht
    have hd : HasDerivAt φ (t * (t * (Real.cos t - Real.sin t) + 2 * Real.cos t)) t := by
      have ht2 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
        convert hasDerivAt_pow 2 t using 1
        ring
      have h2t : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      convert (((ht2.mul (Real.hasDerivAt_sin t)).add (ht2.mul (Real.hasDerivAt_cos t))).add
        (h2t.mul (Real.hasDerivAt_cos t))).sub ((Real.hasDerivAt_sin t).const_mul 2) using 1
      ring
    rw [hd.deriv]
    have hdiff : 0 < Real.cos t - Real.sin t := sub_pos.mpr (sin_lt_cos_of_mem_Ioo ht)
    have hcos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], by linarith [Real.pi_pos, ht.2]⟩
    positivity [ht.1]
  have hmono : StrictMonoOn φ (Set.Icc 0 (Real.pi / 4)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 4)) hφ_cont hφ_deriv
  have hφ_pos : 0 < φ x := by
    have h0 : φ 0 < φ x :=
      hmono ⟨le_rfl, by positivity [Real.pi_pos]⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    simpa [φ] using h0
  have hx0 : x ≠ 0 := hx.1.ne'
  have hrel : φ x = x ^ 2 * (deriv sunZhouF x + deriv sunZhouG x) := by
    rw [(hasDerivAt_sunZhouF hx0).deriv, (hasDerivAt_sunZhouG hx0).deriv]
    dsimp [φ]
    field_simp [hx0]
    ring
  rw [hrel] at hφ_pos
  exact pos_of_mul_pos_right hφ_pos (sq_nonneg x)

/-- On $(0, \pi / 4)$, $g'(x) < 0$. -/
theorem deriv_sunZhouG_neg {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 4)) :
    deriv sunZhouG x < 0 :=
  Real.deriv_sinc_neg_of_mem_Ioo ⟨hx.1, by linarith [Real.pi_pos, hx.2]⟩

/-- Lower bound $-x / 3 \le g'(x)$ for $0 < x$. -/
theorem neg_div_three_le_deriv_sunZhouG {x : ℝ} (hx : 0 < x) :
    -x / 3 ≤ deriv sunZhouG x := by
  let ψ : ℝ → ℝ := fun t ↦ t * Real.cos t - Real.sin t + t ^ 3 / 3
  have hψ_mono : MonotoneOn ψ (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [ψ]; fun_prop)
    · intro t _
      dsimp [ψ]
      fun_prop
    · intro t ht
      rw [interior_Ici] at ht
      have hd : HasDerivAt ψ (t * (t - Real.sin t)) t := by
        have ht3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (t ^ 2) t := by
          convert (hasDerivAt_pow 3 t).div_const (3 : ℝ) using 1
          ring
        have hmul : HasDerivAt (fun u : ℝ ↦ u * Real.cos u) (1 * Real.cos t + t * -Real.sin t) t :=
          (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
        convert (hmul.sub (Real.hasDerivAt_sin t)).add ht3 using 1
        ring
      rw [hd.deriv]
      exact mul_nonneg ht.le (sub_nonneg.mpr (Real.sin_le ht.le))
  have hψ_nonneg : 0 ≤ ψ x := by
    have h0 : ψ 0 ≤ ψ x := hψ_mono Set.self_mem_Ici hx.le hx.le
    simpa [ψ] using h0
  rw [(hasDerivAt_sunZhouG hx.ne').deriv, le_div_iff₀ (sq_pos_of_pos hx)]
  dsimp [ψ] at hψ_nonneg
  linarith

private lemma deriv_deriv_sunZhouG_bounds {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    -1 / 3 ≤ deriv (deriv sunZhouG) x ∧ deriv (deriv sunZhouG) x < 0 := by
  let η : ℝ → ℝ := fun t ↦ (2 - t ^ 2) * Real.sin t - 2 * t * Real.cos t
  have hη_deriv : ∀ t : ℝ, HasDerivAt η (-t ^ 2 * Real.cos t) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 - u ^ 2) (-2 * t) t := by
      convert (hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_pow 2 t) using 1
      ring
    have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    convert (h1.mul (Real.hasDerivAt_sin t)).sub (h2.mul (Real.hasDerivAt_cos t)) using 1
    ring
  have hη_anti : StrictAntiOn η (Set.Icc 0 (Real.pi / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 2)) (by dsimp [η]; fun_prop) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hη_deriv t).deriv]
    have hcos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩
    nlinarith [sq_pos_of_pos ht.1]
  have hη_neg : η x < 0 := by
    have h0 : η x < η 0 :=
      hη_anti ⟨le_rfl, by positivity [Real.pi_pos]⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    simpa [η] using h0
  let ζ : ℝ → ℝ := fun t ↦ η t + t ^ 3 / 3
  have hζ_mono : MonotoneOn ζ (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [ζ, η]; fun_prop)
    · intro t _
      dsimp [ζ, η]
      fun_prop
    · intro t ht
      rw [interior_Ici] at ht
      have ht3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).div_const (3 : ℝ) using 1
        ring
      have hd : HasDerivAt ζ (t ^ 2 * (1 - Real.cos t)) t := by
        convert (hη_deriv t).add ht3 using 1
        ring
      rw [hd.deriv]
      exact mul_nonneg (sq_nonneg t) (sub_nonneg.mpr (Real.cos_le_one t))
  have hζ_nonneg : 0 ≤ ζ x := by
    have h0 : ζ 0 ≤ ζ x := hζ_mono Set.self_mem_Ici hx.1.le hx.1.le
    simpa [ζ, η] using h0
  have hx3 : 0 < x ^ 3 := pow_pos hx.1 3
  rw [(hasDerivAt_deriv_sunZhouG hx.1.ne').deriv]
  change -1 / 3 ≤ η x / x ^ 3 ∧ η x / x ^ 3 < 0
  refine ⟨?_, div_neg_of_neg_of_pos hη_neg hx3⟩
  rw [le_div_iff₀ hx3]
  dsimp [ζ] at hζ_nonneg
  linarith

private lemma deriv_deriv_sunZhouF_pos_of_lt_half {x : ℝ} (hx : x ∈ Set.Ioo 0 (1 / 2)) :
    0 < deriv (deriv sunZhouF) x := by
  have hx_pi : x ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨hx.1, by linarith [Real.pi_gt_three, hx.2]⟩
  have hg'' := (deriv_deriv_sunZhouG_bounds hx_pi).1
  have hcos : 7 / 8 ≤ Real.cos x := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := x)
    nlinarith [hx.1, hx.2]
  have hsin : Real.sin x ≤ 1 / 2 := (Real.sin_le hx.1.le).trans hx.2.le
  rw [(hasDerivAt_deriv_sunZhouF hx.1.ne').deriv]
  linarith

/-- There exists $\Delta \in (0, 1 / 4)$ such that $f''(x) > 0$ for all $x \in (0, \Delta)$. -/
theorem exists_delta_deriv_deriv_sunZhouF_pos :
    ∃ Δ ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ x ∈ Set.Ioo 0 Δ, 0 < deriv (deriv sunZhouF) x :=
  ⟨1 / 6, ⟨by norm_num, by norm_num⟩, fun _ hx ↦
    deriv_deriv_sunZhouF_pos_of_lt_half ⟨hx.1, by linarith [hx.2]⟩⟩

/-- Combined derivative sign package for $f$ and $g$: $f' + g' > 0$ on $(0, \pi / 4)$,
$g' < 0$ on $(0, \pi / 4)$, and $f'' > 0$ on $(0, \Delta)$ for some $\Delta \in (0, 1 / 4)$. -/
theorem sunZhouF_sunZhouG_deriv_props {d : ℕ} (_hd : 0 < d) :
    (∀ x ∈ Set.Ioo 0 (Real.pi / 4), 0 < deriv sunZhouF x + deriv sunZhouG x) ∧
      (∀ x ∈ Set.Ioo 0 (Real.pi / 4), deriv sunZhouG x < 0) ∧
      (∃ Δ ∈ Set.Ioo (0 : ℝ) (1 / 4), ∀ x ∈ Set.Ioo 0 Δ, 0 < deriv (deriv sunZhouF) x) :=
  ⟨fun _ hx ↦ deriv_sunZhouF_add_deriv_sunZhouG_pos hx,
    fun _ hx ↦ deriv_sunZhouG_neg hx,
    exists_delta_deriv_deriv_sunZhouF_pos⟩

/-! ### Positivity, strict monotonicity, and strict convexity of $D_d$ -/

/-- Positivity of $f'(u)$ on $(0, \pi / 4)$. -/
theorem deriv_sunZhouF_pos_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 4)) :
    0 < deriv sunZhouF u := by
  have h1 := deriv_sunZhouF_add_deriv_sunZhouG_pos hu
  have h2 := deriv_sunZhouG_neg hu
  linarith

private lemma strictMonoOn_sunZhouF_Icc : StrictMonoOn sunZhouF (Set.Icc 0 (Real.pi / 4)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 4)) continuous_sunZhouF.continuousOn ?_
  intro u hu
  rw [interior_Icc] at hu
  exact deriv_sunZhouF_pos_of_mem_Ioo hu

/-- Lower bound $1 < f(u)$ on $(0, \pi / 4)$. -/
theorem one_lt_sunZhouF_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 4)) :
    1 < sunZhouF u := by
  have h0 : sunZhouF 0 < sunZhouF u :=
    strictMonoOn_sunZhouF_Icc ⟨le_rfl, by positivity [Real.pi_pos]⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
  simpa using h0

private lemma sunZhouF_lt_two_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 4)) :
    sunZhouF u < 2 := by
  have hcs : Real.sin u < Real.cos u := sin_lt_cos_of_mem_Ioo hu
  have hsinc : Real.sinc u ≤ 1 := Real.sinc_le_one u
  rw [sunZhouF_def]
  linarith

/-- Bounds $0 < g(u) < 1$ on $(0, \pi / 4)$. -/
theorem sunZhouG_pos_lt_one_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 4)) :
    0 < sunZhouG u ∧ sunZhouG u < 1 := by
  refine ⟨?_, ?_⟩
  · apply Real.sinc_pos
    rw [abs_of_pos hu.1]
    linarith [Real.pi_pos, hu.2]
  · have h := Real.strictAntiOn_sinc_Icc ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hu.1.le, by linarith [Real.pi_pos, hu.2]⟩ hu.1
    simpa [sunZhouG] using h

/-- For every $d > 0$ and $x \in (0, 1 / 4)$, $D_d(x) > 0$. -/
theorem sunZhouD_pos {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : x ∈ Set.Ioo 0 (1 / 4)) :
    0 < sunZhouD d x := by
  have hu : Real.pi * x ∈ Set.Ioo 0 (Real.pi / 4) :=
    ⟨mul_pos Real.pi_pos hx.1, by nlinarith [Real.pi_pos, hx.2]⟩
  have hf : 1 < sunZhouF (Real.pi * x) := one_lt_sunZhouF_of_mem_Ioo hu
  have hg := sunZhouG_pos_lt_one_of_mem_Ioo hu
  rw [sunZhouD_eq_sunZhouF_sub_sunZhouG]
  exact sub_pos.mpr (pow_lt_pow_left₀ (hg.2.trans hf) hg.1.le hd.ne')

/-- For every $d > 0$ and $x \in (0, 1 / 4)$, $D_d'(x) > 0$. -/
theorem deriv_sunZhouD_pos {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : x ∈ Set.Ioo 0 (1 / 4)) :
    0 < deriv (sunZhouD d) x := by
  have hu : Real.pi * x ∈ Set.Ioo 0 (Real.pi / 4) :=
    ⟨mul_pos Real.pi_pos hx.1, by nlinarith [Real.pi_pos, hx.2]⟩
  have hf : 1 < sunZhouF (Real.pi * x) := one_lt_sunZhouF_of_mem_Ioo hu
  have hg := sunZhouG_pos_lt_one_of_mem_Ioo hu
  have hf' : 0 < deriv sunZhouF (Real.pi * x) := deriv_sunZhouF_pos_of_mem_Ioo hu
  have hg' : deriv sunZhouG (Real.pi * x) < 0 := deriv_sunZhouG_neg hu
  rw [(hasDerivAt_sunZhouD d hx.1.ne').deriv]
  have hterm1 : 0 < sunZhouF (Real.pi * x) ^ (d - 1) * deriv sunZhouF (Real.pi * x) :=
    mul_pos (pow_pos (zero_lt_one.trans hf) _) hf'
  have hterm2 : sunZhouG (Real.pi * x) ^ (d - 1) * deriv sunZhouG (Real.pi * x) < 0 :=
    mul_neg_of_pos_of_neg (pow_pos hg.1 _) hg'
  have hcast : 0 < (d : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hd) Real.pi_pos
  nlinarith

/-- For every $d > 0$ and $x \in (0, 1 / 4)$, $D_d''(x) > 0$. -/
theorem deriv_deriv_sunZhouD_pos {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : x ∈ Set.Ioo 0 (1 / 4)) :
    0 < deriv (deriv (sunZhouD d)) x := by
  let u := Real.pi * x
  have hu : u ∈ Set.Ioo 0 (Real.pi / 4) :=
    ⟨mul_pos Real.pi_pos hx.1, by dsimp [u]; nlinarith [Real.pi_pos, hx.2]⟩
  have hu_pi2 : u ∈ Set.Ioo 0 (Real.pi / 2) := ⟨hu.1, by linarith [Real.pi_pos, hu.2]⟩
  rw [(hasDerivAt_deriv_sunZhouD d hx.1.ne').deriv]
  change 0 < (d : ℝ) * Real.pi ^ 2 *
    (((d - 1 : ℕ) : ℝ) *
        (sunZhouF u ^ (d - 2) * deriv sunZhouF u ^ 2 -
          sunZhouG u ^ (d - 2) * deriv sunZhouG u ^ 2) +
      (sunZhouF u ^ (d - 1) * deriv (deriv sunZhouF) u -
        sunZhouG u ^ (d - 1) * deriv (deriv sunZhouG) u))
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with rfl | hd2
  · simp only [Nat.sub_self, Nat.cast_one, Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul]
    rw [(hasDerivAt_deriv_sunZhouF hu.1.ne').deriv]
    have hcs : Real.sin u < Real.cos u := sin_lt_cos_of_mem_Ioo hu
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    nlinarith
  · have hf_gt : 1 < sunZhouF u := one_lt_sunZhouF_of_mem_Ioo hu
    have hf_lt : sunZhouF u < 2 := sunZhouF_lt_two_of_mem_Ioo hu
    have hg := sunZhouG_pos_lt_one_of_mem_Ioo hu
    have hf'_pos : 0 < deriv sunZhouF u := deriv_sunZhouF_pos_of_mem_Ioo hu
    have hg'_neg : deriv sunZhouG u < 0 := deriv_sunZhouG_neg hu
    have hsum_pos : 0 < deriv sunZhouF u + deriv sunZhouG u :=
      deriv_sunZhouF_add_deriv_sunZhouG_pos hu
    have hsq_lt : deriv sunZhouG u ^ 2 < deriv sunZhouF u ^ 2 := by
      nlinarith
    have hpow_f : 1 ≤ sunZhouF u ^ (d - 2) := one_le_pow₀ hf_gt.le
    have hpow_g : sunZhouG u ^ (d - 2) ≤ 1 := pow_le_one₀ hg.1.le hg.2.le
    have hpow_g_pos : 0 < sunZhouG u ^ (d - 1) := pow_pos hg.1 (d - 1)
    have hg'' := deriv_deriv_sunZhouG_bounds hu_pi2
    have hfirst_pos :
        0 < sunZhouF u ^ (d - 2) * deriv sunZhouF u ^ 2 -
          sunZhouG u ^ (d - 2) * deriv sunZhouG u ^ 2 := by
      nlinarith [sq_nonneg (deriv sunZhouG u)]
    have hcore_pos :
        0 < sunZhouF u ^ (d - 2) * (deriv sunZhouF u ^ 2 + sunZhouF u * deriv (deriv sunZhouF) u) -
          sunZhouG u ^ (d - 2) * deriv sunZhouG u ^ 2 := by
      rcases lt_or_ge u (1 / 2) with hu_half | hu_half
      · have hf''_pos : 0 < deriv (deriv sunZhouF) u :=
          deriv_deriv_sunZhouF_pos_of_lt_half ⟨hu.1, hu_half⟩
        have hmul_pos : 0 < sunZhouF u * deriv (deriv sunZhouF) u :=
          mul_pos (zero_lt_one.trans hf_gt) hf''_pos
        nlinarith [sq_nonneg (deriv sunZhouG u)]
      · have hu_lt : u < 4 / 5 := by linarith [Real.pi_lt_d2, hu.2]
        have hsin : 23 / 48 < Real.sin u := by
          have hs1 : (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 3 / 6 < Real.sin (1 / 2) :=
            Real.sin_gt_sub_cube (by norm_num)
          have hs2 : Real.sin (1 / 2) ≤ Real.sin u :=
            Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three])
              (by linarith [Real.pi_pos, hu.2]) hu_half
          linarith
        have hcos : 17 / 25 < Real.cos u := by
          have hc1 := Real.one_sub_sq_div_two_le_cos (x := u)
          nlinarith [hu.1, hu_lt]
        have hg'_lb : -4 / 15 < deriv sunZhouG u := by
          have hlb := neg_div_three_le_deriv_sunZhouG hu.1
          linarith
        have hf'_lb : 7 / 8 < deriv sunZhouF u := by
          rw [(hasDerivAt_sunZhouF hu.1.ne').deriv, ← (hasDerivAt_sunZhouG hu.1.ne').deriv]
          linarith
        have hf'_sq : 49 / 64 < deriv sunZhouF u ^ 2 := by nlinarith
        have hg'_sq : deriv sunZhouG u ^ 2 < 16 / 225 := by nlinarith
        have hf''_lb : -1 / 3 < deriv (deriv sunZhouF) u := by
          rw [(hasDerivAt_deriv_sunZhouF hu.1.ne').deriv]
          have hcs : Real.sin u < Real.cos u := sin_lt_cos_of_mem_Ioo hu
          linarith [hg''.1]
        have hff'' : -2 / 3 < sunZhouF u * deriv (deriv sunZhouF) u := by
          rcases le_or_gt 0 (deriv (deriv sunZhouF) u) with h0 | h0
          · have : 0 ≤ sunZhouF u * deriv (deriv sunZhouF) u :=
              mul_nonneg (zero_le_one.trans hf_gt.le) h0
            linarith
          · nlinarith
        have hsum_core : 0 < deriv sunZhouF u ^ 2 + sunZhouF u * deriv (deriv sunZhouF) u := by
          linarith
        nlinarith [sq_nonneg (deriv sunZhouG u)]
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := Nat.exists_eq_add_of_le' hd2
    have hsplit :
        (((m + 2 - 1 : ℕ) : ℝ) *
            (sunZhouF u ^ (m + 2 - 2) * deriv sunZhouF u ^ 2 -
              sunZhouG u ^ (m + 2 - 2) * deriv sunZhouG u ^ 2) +
          (sunZhouF u ^ (m + 2 - 1) * deriv (deriv sunZhouF) u -
            sunZhouG u ^ (m + 2 - 1) * deriv (deriv sunZhouG) u)) =
        (m : ℝ) * (sunZhouF u ^ m * deriv sunZhouF u ^ 2 -
            sunZhouG u ^ m * deriv sunZhouG u ^ 2) +
          (sunZhouF u ^ m * (deriv sunZhouF u ^ 2 + sunZhouF u * deriv (deriv sunZhouF) u) -
            sunZhouG u ^ m * deriv sunZhouG u ^ 2) -
          sunZhouG u ^ (m + 1) * deriv (deriv sunZhouG) u := by
      simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast, pow_succ (sunZhouF u) m]
      ring
    rw [hsplit]
    simp only [Nat.add_sub_cancel] at hfirst_pos hcore_pos hpow_g_pos
    have hm_nonneg : 0 ≤ (m : ℝ) * (sunZhouF u ^ m * deriv sunZhouF u ^ 2 -
        sunZhouG u ^ m * deriv sunZhouG u ^ 2) :=
      mul_nonneg (Nat.cast_nonneg m) hfirst_pos.le
    have hg_term_neg : sunZhouG u ^ (m + 1) * deriv (deriv sunZhouG) u < 0 :=
      mul_neg_of_pos_of_neg hpow_g_pos hg''.2
    have hcoeff : 0 < ((m + 2 : ℕ) : ℝ) * Real.pi ^ 2 := by positivity [Real.pi_pos]
    nlinarith

/-- On $(0, \Delta)$ for any $\Delta \le 1 / 4$ and $d > 0$, $D_d''(x) > 0$. -/
theorem deriv_deriv_sunZhouD_pos_of_le_quarter {d : ℕ} (hd : 0 < d) {Δ : ℝ} (hΔ : Δ ≤ 1 / 4)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 Δ) : 0 < deriv (deriv (sunZhouD d)) x :=
  deriv_deriv_sunZhouD_pos hd ⟨hx.1, hx.2.trans_le hΔ⟩

/-- Strict monotonicity of `sunZhouD d` on $[0, 1 / 4]$ for every $d > 0$. -/
theorem strictMonoOn_sunZhouD {d : ℕ} (hd : 0 < d) :
    StrictMonoOn (sunZhouD d) (Set.Icc 0 (1 / 4)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 4)) (continuous_sunZhouD d).continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  exact deriv_sunZhouD_pos hd hx

/-- Strict convexity of `sunZhouD d` on $[0, 1 / 4]$ for every $d > 0$. -/
theorem strictConvexOn_sunZhouD {d : ℕ} (hd : 0 < d) :
    StrictConvexOn ℝ (Set.Icc 0 (1 / 4)) (sunZhouD d) := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 (1 / 4)) (continuous_sunZhouD d).continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  simpa [Function.iterate_succ, Function.iterate_zero] using deriv_deriv_sunZhouD_pos hd hx

/-- Strict convexity of `sunZhouD d` on $(0, 1 / 4)$ for every $d > 0$. -/
theorem strictConvexOn_sunZhouD_Ioo {d : ℕ} (hd : 0 < d) :
    StrictConvexOn ℝ (Set.Ioo 0 (1 / 4)) (sunZhouD d) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioo 0 (1 / 4)) (continuous_sunZhouD d).continuousOn ?_
  intro x hx
  rw [interior_Ioo] at hx
  simpa [Function.iterate_succ, Function.iterate_zero] using deriv_deriv_sunZhouD_pos hd hx

/-! ### Existence, uniqueness, and vanishing limit of $x_d$ -/

/-- For $d \ge 1$ and $0 < r \le 1$, there exists $x \in (0, 1 / 4]$ with $D_d(x) = r$. -/
theorem exists_sunZhouRoot {d : ℕ} {r : ℝ} (hd : 1 ≤ d) (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    ∃ x : ℝ, x ∈ Set.Ioc 0 (1 / 4) ∧ sunZhouD d x = r := by
  have hmem : r ∈ Set.Icc (sunZhouD d 0) (sunZhouD d (1 / 4)) := by
    rw [sunZhouD_zero]
    exact ⟨hr₀.le, hr₁.trans (one_le_sunZhouD_one_quarter hd)⟩
  obtain ⟨x, hx_Icc, hDx⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (continuous_sunZhouD d).continuousOn hmem
  have hx_ne : x ≠ 0 := by
    rintro rfl
    rw [sunZhouD_zero] at hDx
    exact hr₀.ne hDx
  exact ⟨x, ⟨lt_of_le_of_ne hx_Icc.1 hx_ne.symm, hx_Icc.2⟩, hDx⟩

/-- For $d \ge 1$ and $0 < A \le B$, there exists a unique $x \in (0, 1 / 4]$ solving
$D_d(x) = A / B$. -/
theorem existsUnique_sunZhouRoot {d : ℕ} (hd : 1 ≤ d) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    ∃! x : ℝ, x ∈ Set.Ioc 0 (1 / 4) ∧ sunZhouD d x = A / B := by
  have hB : 0 < B := hA.trans_le hAB
  have hr₀ : 0 < A / B := div_pos hA hB
  have hr₁ : A / B ≤ 1 := (div_le_one hB).mpr hAB
  obtain ⟨x, hx, hDx⟩ := exists_sunZhouRoot hd hr₀ hr₁
  refine ⟨x, ⟨hx, hDx⟩, ?_⟩
  rintro y ⟨hy, hDy⟩
  exact (strictMonoOn_sunZhouD hd).injOn ⟨hy.1.le, hy.2⟩ ⟨hx.1.le, hx.2⟩ (hDy.trans hDx.symm)

/-- The unique root $x_d \in (0, 1 / 4]$ solving $D_d(x) = r$ for $1 \le d$ and $0 < r \le 1$,
extended by $0$ outside that parameter range. -/
noncomputable def sunZhouRoot (d : ℕ) (r : ℝ) : ℝ :=
  if h : 1 ≤ d ∧ 0 < r ∧ r ≤ 1 then (exists_sunZhouRoot h.1 h.2.1 h.2.2).choose else 0

/-- For $1 \le d$ and $0 < r \le 1$, `sunZhouRoot d r` lies in $(0, 1 / 4]$. -/
theorem sunZhouRoot_mem_Ioc {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    sunZhouRoot d r ∈ Set.Ioc 0 (1 / 4) := by
  unfold sunZhouRoot
  split_ifs with h
  · exact (exists_sunZhouRoot h.1 h.2.1 h.2.2).choose_spec.1
  · exact absurd ⟨hd, hr₀, hr₁⟩ h

/-- For $1 \le d$ and $0 < r \le 1$, $D_d(\text{sunZhouRoot } d\; r) = r$. -/
theorem sunZhouD_sunZhouRoot {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    sunZhouD d (sunZhouRoot d r) = r := by
  unfold sunZhouRoot
  split_ifs with h
  · exact (exists_sunZhouRoot h.1 h.2.1 h.2.2).choose_spec.2
  · exact absurd ⟨hd, hr₀, hr₁⟩ h

/-- Uniqueness characterization: any $x \in (0, 1 / 4]$ with $D_d(x) = r$ (for $1 \le d$ and
$0 < r \le 1$) equals `sunZhouRoot d r`. -/
theorem eq_sunZhouRoot_of_mem_Ioc {d : ℕ} (hd : 1 ≤ d) {r x : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1)
    (hx : x ∈ Set.Ioc 0 (1 / 4)) (hDx : sunZhouD d x = r) :
    x = sunZhouRoot d r := by
  have hmem := sunZhouRoot_mem_Ioc hd hr₀ hr₁
  have hroot := sunZhouD_sunZhouRoot hd hr₀ hr₁
  exact (strictMonoOn_sunZhouD hd).injOn ⟨hx.1.le, hx.2⟩ ⟨hmem.1.le, hmem.2⟩ (hDx.trans hroot.symm)

/-- For $d \ge 2$ and $0 < r \le 1$, the root satisfies $\text{sunZhouRoot } d\; r < 1 / 4$. -/
theorem sunZhouRoot_lt_quarter_of_two_le {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr₀ : 0 < r)
    (hr₁ : r ≤ 1) : sunZhouRoot d r < 1 / 4 := by
  have hd1 : 1 ≤ d := by omega
  have hmem := sunZhouRoot_mem_Ioc hd1 hr₀ hr₁
  rcases hmem.2.eq_or_lt with heq | hlt
  · have hD := sunZhouD_sunZhouRoot hd1 hr₀ hr₁
    rw [heq] at hD
    linarith [one_lt_sunZhouD_one_quarter hd]
  · exact hlt

/-- For $d \ge 1$ and $0 < r < 1$, the root satisfies $\text{sunZhouRoot } d\; r < 1 / 4$. -/
theorem sunZhouRoot_lt_quarter_of_lt {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    sunZhouRoot d r < 1 / 4 := by
  have hmem := sunZhouRoot_mem_Ioc hd hr₀ hr₁.le
  rcases hmem.2.eq_or_lt with heq | hlt
  · have hD := sunZhouD_sunZhouRoot hd hr₀ hr₁.le
    rw [heq] at hD
    linarith [one_le_sunZhouD_one_quarter hd]
  · exact hlt

/-- At $d = 1$ and $r = 1$, $\text{sunZhouRoot } 1\; 1 = 1 / 4$. -/
@[simp, grind =]
theorem sunZhouRoot_one_one : sunZhouRoot 1 1 = 1 / 4 :=
  (eq_sunZhouRoot_of_mem_Ioc le_rfl zero_lt_one le_rfl ⟨by norm_num, le_rfl⟩
    sunZhouD_one_one_quarter).symm

/-- Any sequence $(x_d)$ eventually satisfying $x_d \in (0, 1 / 4]$ and $D_d(x_d) = A / B$
(with $0 < A \le B$) converges to $0$ as $d \to \infty$. -/
theorem tendsto_zero_of_sunZhouD_eq {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) {x : ℕ → ℝ}
    (hx : ∀ᶠ d in Filter.atTop, x d ∈ Set.Ioc 0 (1 / 4) ∧ sunZhouD d (x d) = A / B) :
    Filter.Tendsto x Filter.atTop (nhds 0) := by
  have hB : 0 < B := hA.trans_le hAB
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [hx] with d hd
    exact ha.trans hd.1.1
  · let δ := min (ε / 2) (1 / 8)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt_q : δ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
    have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hu : Real.pi * δ ∈ Set.Ioo 0 (Real.pi / 4) :=
      ⟨mul_pos Real.pi_pos hδ_pos, by nlinarith [Real.pi_pos, hδ_lt_q]⟩
    have hf : 1 < sunZhouF (Real.pi * δ) := one_lt_sunZhouF_of_mem_Ioo hu
    have hg := sunZhouG_pos_lt_one_of_mem_Ioo hu
    have hpow : Filter.Tendsto (fun d : ℕ ↦ sunZhouF (Real.pi * δ) ^ d) Filter.atTop
        Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hf
    have hev : ∀ᶠ d : ℕ in Filter.atTop, A / B + 1 < sunZhouF (Real.pi * δ) ^ d :=
      hpow.eventually_gt_atTop (A / B + 1)
    filter_upwards [hx, hev, eventually_ge_atTop 1] with d hd hF hd1
    have hDδ : A / B < sunZhouD d δ := by
      rw [sunZhouD_eq_sunZhouF_sub_sunZhouG]
      have hg_pow : sunZhouG (Real.pi * δ) ^ d ≤ 1 := pow_le_one₀ hg.1.le hg.2.le
      linarith
    rw [← hd.2] at hDδ
    have hlt_δ : x d < δ := by
      by_contra! hge
      have hle := (strictMonoOn_sunZhouD hd1).monotoneOn ⟨hδ_pos.le, hδ_lt_q.le⟩
        ⟨hd.1.1.le, hd.1.2⟩ hge
      linarith
    exact hlt_δ.trans hδ_lt_ε

/-- As $d \to \infty$, $\text{sunZhouRoot } d\; (A / B) \to 0$ for $0 < A \le B$. -/
theorem tendsto_sunZhouRoot_zero {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    Filter.Tendsto (fun d : ℕ ↦ sunZhouRoot d (A / B)) Filter.atTop (nhds 0) := by
  have hB : 0 < B := hA.trans_le hAB
  have hr₀ : 0 < A / B := div_pos hA hB
  have hr₁ : A / B ≤ 1 := (div_le_one hB).mpr hAB
  refine tendsto_zero_of_sunZhouD_eq hA hAB ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  exact ⟨sunZhouRoot_mem_Ioc hd hr₀ hr₁, sunZhouD_sunZhouRoot hd hr₀ hr₁⟩

end Papers.arxiv_1009_2045
