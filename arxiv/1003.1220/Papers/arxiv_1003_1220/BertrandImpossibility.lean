module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soley Ersoy, Murat Tosun, "Timelike
   Bertrand Curves in Semi-Euclidean Space", arXiv:1003.1220 (v1),
   https://arxiv.org/abs/1003.1220 (Int. J. Math. Stat. 14 (2013), no. 2, 78-89). Original paper
   copyright (c) 2010 Soley Ersoy and Murat Tosun, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6 of
   CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Papers.arxiv_1003_1220.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Timelike Bertrand Curves and Higher-Dimensional Impossibility (`arXiv:1003.1220v1`, §3)

This module formalizes Section 3 of Soley Ersoy and Murat Tosun,
*Timelike Bertrand Curves in Semi-Euclidean Space* (`arXiv:1003.1220v1`):

1. **Affine `1`-normal lines and Bertrand mate relations**: `oneNormalLine`,
   `IsBertrandMateWith`, `IsBertrandCurve`, and ambient-signature specializations
   `IsTimelikePlanarBertrandCurve` ($\mathbb{E}_1^2$), `IsTimelikeBertrandCurve31`
   ($\mathbb{E}_1^3$), and `IsTimelikeBertrandCurve42` ($\mathbb{E}_2^4$, Definition 3.1).
2. **Universal Bertrand existence in the Lorentzian plane (Theorem 3.1)**: every
   $C^\infty$-special timelike planar curve in $\mathbb{E}_1^2$ is a timelike Bertrand curve
   (`isTimelikePlanarBertrandCurve`).
3. **Sharp characterization of timelike Bertrand curves in $\mathbb{E}_1^3$ (Theorem 3.2)**:
   - Necessity of $a k_1 + b k_2 = 1$ together with $|a| < |b|$ and $b k_1 + a k_2 \ne 0$
     (`exists_linear_relation_of_isTimelikeBertrandCurve31`).
   - Sharp equivalence (`isTimelikeBertrandCurve31_iff`): a `SpecialTimelikeFrenetCurve31` is a
     timelike Bertrand curve if and only if there exist constants $a \ne 0$ and $b$ with
     $|a| < |b|$, $a k_1(s) + b k_2(s) = 1$, and $b k_1(s) + a k_2(s) \ne 0$ on $L$.
   - Explicit counterexamples showing that unrestricted nonzero constants $a, b$ with $|b| \le |a|$
     or vanishing $b k_1(s_0) + a k_2(s_0) = 0$ fail sufficiency
     (`counterexample_bertrand31_spacelike_offset`, `counterexample_bertrand31_inflection`).
4. **Higher-dimensional impossibility (Theorem 3.3, Result 3.1)**: no
   $C^\infty$-special Frenet curve in $\mathbb{E}_\nu^{n+1}$ for $n \ge 3$ is a Bertrand curve
   (`not_isBertrandCurve_of_three_le`), specializing directly to $\mathbb{E}_2^4$
   (`not_isTimelikeBertrandCurve42`).

## Main declarations

- `Papers.arxiv_1003_1220.oneNormalLine`, `Papers.arxiv_1003_1220.IsBertrandMateWith`,
  `Papers.arxiv_1003_1220.IsBertrandCurve`,
  `Papers.arxiv_1003_1220.IsTimelikePlanarBertrandCurve`,
  `Papers.arxiv_1003_1220.IsTimelikeBertrandCurve31`,
  `Papers.arxiv_1003_1220.IsTimelikeBertrandCurve42`
- `Papers.arxiv_1003_1220.isTimelikePlanarBertrandCurve`
- `Papers.arxiv_1003_1220.exists_linear_relation_of_isTimelikeBertrandCurve31`,
  `Papers.arxiv_1003_1220.isTimelikeBertrandCurve31_iff`,
  `Papers.arxiv_1003_1220.counterexample_bertrand31_spacelike_offset`,
  `Papers.arxiv_1003_1220.counterexample_bertrand31_inflection`
- `Papers.arxiv_1003_1220.not_isBertrandCurve_of_three_le`,
  `Papers.arxiv_1003_1220.not_isTimelikeBertrandCurve42`

## Source correspondence

- `main.tex` (`arXiv:1003.1220v1`, Section 3, lines 163--309):
  - Theorem 3.1 (lines 167--170): `Papers.arxiv_1003_1220.isTimelikePlanarBertrandCurve`
  - Theorem 3.2 (lines 172--178):
    `Papers.arxiv_1003_1220.exists_linear_relation_of_isTimelikeBertrandCurve31`,
    `Papers.arxiv_1003_1220.isTimelikeBertrandCurve31_iff`,
    `Papers.arxiv_1003_1220.counterexample_bertrand31_spacelike_offset`,
    `Papers.arxiv_1003_1220.counterexample_bertrand31_inflection`
  - Definition 3.1 (lines 181--196): `Papers.arxiv_1003_1220.oneNormalLine`,
    `Papers.arxiv_1003_1220.IsBertrandMateWith`,
    `Papers.arxiv_1003_1220.IsTimelikeBertrandCurve42`
  - Theorem 3.3 (lines 198--299): `Papers.arxiv_1003_1220.not_isTimelikeBertrandCurve42`
  - Result 3.1 (lines 305--308): `Papers.arxiv_1003_1220.not_isBertrandCurve_of_three_le`

## Formalization notes

- In `arXiv:1003.1220v1`, the cited statement of Theorem 3.2 (lines 172--178) omits the
  timelike-mate inequality $|a| < |b|$ and the non-vanishing curvature condition
  $b k_1(s) + a k_2(s) \ne 0$ for the reverse implication: in $\mathbb{E}_1^3$, the offset curve
  $\bar{\mathbf{c}}(s) = \mathbf{c}(s) - a\mathbf{n}_1(s)$ along $a k_1 + b k_2 = 1$ has velocity
  $k_2(s)(b\mathbf{t}(s) - a\mathbf{n}_2(s))$ with squared causal norm $-(b^2 - a^2) k_2(s)^2$
  (spacelike or lightlike when $|b| \le |a|$), and when $|a| < |b|$ unit-speed normalization gives
  mate curvatures $\bar{k}_1(\varphi(s)) = (b k_1(s) + a k_2(s)) / ((b^2 - a^2) k_2(s))$ and
  $\bar{k}_2(\varphi(s)) = \varepsilon / ((b^2 - a^2) k_2(s))$
  (where $\varepsilon = \mathrm{sgn}(k_2)$).
  Both necessity of the sharp conditions, the sharp equivalence, and explicit global $C^\infty$
  counterexamples on $\mathbb{R}$ are proved below and documented in
  `Papers/arxiv_1003_1220/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Set
open scoped BigOperators Matrix Topology ContDiff

namespace Papers.arxiv_1003_1220

/-! ### 1. Affine `1`-Normal Lines and Bertrand Mate Predicates -/

section Definitions

/-- The affine `1`-normal (principal normal) line of a `SpecialFrenetCurve` $C$ in
$\mathbb{E}_\nu^{n+1}$ ($n \ge 1$) at parameter $s$, passing through $\mathbf{c}(s)$ in the
direction spanned by $\mathbf{e}_1(s)$. -/
def oneNormalLine {n ν : ℕ} [NeZero n] (C : SpecialFrenetCurve n ν) (s : ℝ) :
    AffineSubspace ℝ (Fin (n + 1) → ℝ) :=
  AffineSubspace.mk' (C.curve s)
    (Submodule.span ℝ {C.frame s ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne n))⟩})

/-- Definitional unfolding of `Papers.arxiv_1003_1220.oneNormalLine`. -/
theorem oneNormalLine_def {n ν : ℕ} [NeZero n] (C : SpecialFrenetCurve n ν) (s : ℝ) :
    oneNormalLine C s =
      AffineSubspace.mk' (C.curve s)
        (Submodule.span ℝ {C.frame s ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne n))⟩}) :=
  rfl

/-- Direction submodule of `oneNormalLine C s`. -/
@[simp]
theorem direction_oneNormalLine {n ν : ℕ} [NeZero n] (C : SpecialFrenetCurve n ν) (s : ℝ) :
    (oneNormalLine C s).direction =
      Submodule.span ℝ {C.frame s ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne n))⟩} :=
  AffineSubspace.direction_mk' _ _

/-- Basepoint membership $\mathbf{c}(s) \in \mathrm{oneNormalLine}(C, s)$. -/
@[simp]
theorem curve_mem_oneNormalLine {n ν : ℕ} [NeZero n] (C : SpecialFrenetCurve n ν) (s : ℝ) :
    C.curve s ∈ oneNormalLine C s :=
  AffineSubspace.self_mem_mk' _ _

/-- Pointwise coordinate characterization of membership in `oneNormalLine C s`. -/
theorem mem_oneNormalLine_iff {n ν : ℕ} [NeZero n] (C : SpecialFrenetCurve n ν) (s : ℝ)
    (p : Fin (n + 1) → ℝ) :
    p ∈ oneNormalLine C s ↔
      ∃ α : ℝ, p - C.curve s =
        α • C.frame s ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne n))⟩ := by
  rw [oneNormalLine_def, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  exact ⟨fun ⟨α, hα⟩ ↦ ⟨α, hα.symm⟩, fun ⟨α, hα⟩ ↦ ⟨α, hα.symm⟩⟩

/-- Two $C^\infty$-special Frenet curves $C$ and $\bar C$ in $\mathbb{E}_\nu^{n+1}$ ($n \ge 1$)
form a *Bertrand mate pair* via a regular $C^\infty$ map $\varphi : L \to \bar L$ if $\bar C$ is
pointwise distinct from $C$ under $\varphi$ at some point of $L$ and their affine `1`-normal lines
coincide at every corresponding pair of points $(s, \varphi(s))$. -/
def IsBertrandMateWith {n ν : ℕ} [NeZero n] (C Cbar : SpecialFrenetCurve n ν)
    (φ : ℝ → ℝ) : Prop :=
  MapsTo φ C.domain Cbar.domain ∧
    ContDiffOn ℝ ∞ φ C.domain ∧
    (∀ s ∈ C.domain, deriv φ s ≠ 0) ∧
    (∃ s ∈ C.domain, Cbar.curve (φ s) ≠ C.curve s) ∧
    (∀ s ∈ C.domain, oneNormalLine C s = oneNormalLine Cbar (φ s))

@[simp, grind =]
theorem isBertrandMateWith_iff {n ν : ℕ} [NeZero n] {C Cbar : SpecialFrenetCurve n ν}
    {φ : ℝ → ℝ} :
    IsBertrandMateWith C Cbar φ ↔
      MapsTo φ C.domain Cbar.domain ∧
        ContDiffOn ℝ ∞ φ C.domain ∧
        (∀ s ∈ C.domain, deriv φ s ≠ 0) ∧
        (∃ s ∈ C.domain, Cbar.curve (φ s) ≠ C.curve s) ∧
        (∀ s ∈ C.domain, oneNormalLine C s = oneNormalLine Cbar (φ s)) := Iff.rfl

/-- A $C^\infty$-special Frenet curve $C$ in $\mathbb{E}_\nu^{n+1}$ ($n \ge 1$) is a *Bertrand
curve* if there exist a $C^\infty$-special Frenet curve $\bar C$ in $\mathbb{E}_\nu^{n+1}$ and a
regular $C^\infty$ map $\varphi$ such that `IsBertrandMateWith C Cbar φ`. -/
def IsBertrandCurve {n ν : ℕ} [NeZero n] (C : SpecialFrenetCurve n ν) : Prop :=
  ∃ (Cbar : SpecialFrenetCurve n ν) (φ : ℝ → ℝ), IsBertrandMateWith C Cbar φ

@[simp, grind =]
theorem isBertrandCurve_iff {n ν : ℕ} [NeZero n] {C : SpecialFrenetCurve n ν} :
    IsBertrandCurve C ↔
      ∃ (Cbar : SpecialFrenetCurve n ν) (φ : ℝ → ℝ), IsBertrandMateWith C Cbar φ := Iff.rfl

/-- A $C^\infty$-special timelike planar curve $C$ in $\mathbb{E}_1^2$ is a *timelike Bertrand
curve* if it admits a `SpecialTimelikePlanarCurve` Bertrand mate. -/
def IsTimelikePlanarBertrandCurve (C : SpecialTimelikePlanarCurve) : Prop :=
  ∃ (Cbar : SpecialTimelikePlanarCurve) (φ : ℝ → ℝ),
    IsBertrandMateWith C.toSpecialFrenetCurve Cbar.toSpecialFrenetCurve φ

@[simp, grind =]
theorem isTimelikePlanarBertrandCurve_iff {C : SpecialTimelikePlanarCurve} :
    IsTimelikePlanarBertrandCurve C ↔
      ∃ (Cbar : SpecialTimelikePlanarCurve) (φ : ℝ → ℝ),
        IsBertrandMateWith C.toSpecialFrenetCurve Cbar.toSpecialFrenetCurve φ := Iff.rfl

/-- A $C^\infty$-special timelike Frenet curve $C$ in $\mathbb{E}_1^3$ is a *timelike Bertrand
curve* if it admits a `SpecialTimelikeFrenetCurve31` Bertrand mate. -/
def IsTimelikeBertrandCurve31 (C : SpecialTimelikeFrenetCurve31) : Prop :=
  ∃ (Cbar : SpecialTimelikeFrenetCurve31) (φ : ℝ → ℝ),
    IsBertrandMateWith C.toSpecialFrenetCurve Cbar.toSpecialFrenetCurve φ

@[simp, grind =]
theorem isTimelikeBertrandCurve31_iff_exists {C : SpecialTimelikeFrenetCurve31} :
    IsTimelikeBertrandCurve31 C ↔
      ∃ (Cbar : SpecialTimelikeFrenetCurve31) (φ : ℝ → ℝ),
        IsBertrandMateWith C.toSpecialFrenetCurve Cbar.toSpecialFrenetCurve φ := Iff.rfl

/-- A $C^\infty$-special timelike Frenet curve $C$ in $\mathbb{E}_2^4$ is a *timelike Bertrand
curve* if it admits a `SpecialTimelikeFrenetCurve42` Bertrand mate. -/
def IsTimelikeBertrandCurve42 (C : SpecialTimelikeFrenetCurve42) : Prop :=
  ∃ (Cbar : SpecialTimelikeFrenetCurve42) (φ : ℝ → ℝ),
    IsBertrandMateWith C.toSpecialFrenetCurve Cbar.toSpecialFrenetCurve φ

@[simp, grind =]
theorem isTimelikeBertrandCurve42_iff {C : SpecialTimelikeFrenetCurve42} :
    IsTimelikeBertrandCurve42 C ↔
      ∃ (Cbar : SpecialTimelikeFrenetCurve42) (φ : ℝ → ℝ),
        IsBertrandMateWith C.toSpecialFrenetCurve Cbar.toSpecialFrenetCurve φ := Iff.rfl

end Definitions

/-! ### 2. Structural Consequences of Shared `1`-Normal Lines in $\mathbb{E}_\nu^{n+1}$ -/

section SharedNormalLineCalculus

private theorem frame_ne_zero {n ν : ℕ} (C : SpecialFrenetCurve n ν) {s : ℝ} (hs : s ∈ C.domain)
    (i : Fin (n + 1)) : C.frame s i ≠ 0 := by
  intro h0
  have hself : semiEuclideanInner (n + 1) ν (C.frame s i) (C.frame s i) = C.frameSign i := by
    simpa using C.semiEuclideanInner_frame hs i i
  rw [h0, semiEuclideanInner_zero_left] at hself
  exact C.isCausalSignVec_frameSign.ne_zero i hself.symm

/-- If `oneNormalLine C s = oneNormalLine Cbar (φ s)` for all $s \in L$, then there exists a
unique nonzero constant $\alpha \in \mathbb{R}$ such that
$\bar{\mathbf{c}}(\varphi(s)) = \mathbf{c}(s) + \alpha \mathbf{e}_1(s)$ and
$\bar{\mathbf{e}}_1(\varphi(s)) = \pm \mathbf{e}_1(s)$ along $L$. -/
theorem constant_offset_of_isBertrandMateWith {n ν : ℕ} [NeZero n]
    {C Cbar : SpecialFrenetCurve n ν} {φ : ℝ → ℝ} (hMate : IsBertrandMateWith C Cbar φ) :
    ∃ α : ℝ, α ≠ 0 ∧
      (∀ s ∈ C.domain,
        Cbar.curve (φ s) = C.curve s +
          α • C.frame s ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne n))⟩) ∧
      (∀ s ∈ C.domain,
        ∃ μ : ℝ, μ ≠ 0 ∧
          Cbar.frame (φ s) ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne n))⟩ =
            μ • C.frame s ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne n))⟩) := by
  rcases hMate with ⟨hMaps, hφ_cd, _, ⟨s_dist, hs_dist, h_dist⟩, hLine⟩
  let i₁ : Fin (n + 1) := ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
  let α_fn : ℝ → ℝ := fun s ↦
    C.frameSign i₁ * semiEuclideanInner (n + 1) ν (Cbar.curve (φ s) - C.curve s) (C.frame s i₁)
  have hdiff_eq : ∀ s ∈ C.domain, Cbar.curve (φ s) - C.curve s = α_fn s • C.frame s i₁ := by
    intro s hs
    have hmem : Cbar.curve (φ s) ∈ oneNormalLine C s := by
      rw [hLine s hs]; exact curve_mem_oneNormalLine Cbar (φ s)
    obtain ⟨c, hc⟩ := (mem_oneNormalLine_iff C s (Cbar.curve (φ s))).mp hmem
    have hself1 : semiEuclideanInner (n + 1) ν (C.frame s i₁) (C.frame s i₁) =
        C.frameSign i₁ := by
      simpa using C.semiEuclideanInner_frame hs i₁ i₁
    have hpair : α_fn s = c := by
      dsimp only [α_fn]
      rw [hc, semiEuclideanInner_smul_left, hself1]
      have hsq := C.isCausalSignVec_frameSign.mul_self i₁
      calc
        C.frameSign i₁ * (c * C.frameSign i₁) = (C.frameSign i₁ * C.frameSign i₁) * c := by ring
        _ = c := by rw [hsq, one_mul]
    rwa [hpair]
  have hdir : ∀ s ∈ C.domain, ∃ μ : ℝ, μ ≠ 0 ∧ Cbar.frame (φ s) i₁ = μ • C.frame s i₁ := by
    intro s hs
    have hspan : Submodule.span ℝ {C.frame s i₁} = Submodule.span ℝ {Cbar.frame (φ s) i₁} := by
      simpa using congr_arg AffineSubspace.direction (hLine s hs)
    have hmem : Cbar.frame (φ s) i₁ ∈ Submodule.span ℝ {C.frame s i₁} := by
      rw [hspan]; exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hmem
    refine ⟨μ, ?_, hμ.symm⟩
    intro hμ0
    apply frame_ne_zero Cbar (hMaps hs) i₁
    rw [← hμ, hμ0, zero_smul]
  have hα_deriv : ∀ s ∈ C.domain, HasDerivAt α_fn 0 s := by
    intro s hs
    have hφ_d : HasDerivAt φ (deriv φ s) s :=
      ((hφ_cd.contDiffAt (C.isOpen_domain.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have hcbar_d : HasDerivAt (fun τ ↦ Cbar.curve (φ τ))
        (deriv φ s • Cbar.frame (φ s) 0) s :=
      (Cbar.hasDerivAt_curve (φ s) (hMaps hs)).scomp s hφ_d
    have hsub_d : HasDerivAt (fun τ ↦ Cbar.curve (φ τ) - C.curve τ)
        (deriv φ s • Cbar.frame (φ s) 0 - C.frame s 0) s :=
      hcbar_d.sub (C.hasDerivAt_curve s hs)
    have he1_d := C.hasDerivAt_frame s hs i₁
    have hinner_d := hasDerivAt_semiEuclideanInner (n + 1) ν hsub_d he1_d
    have hα_d : HasDerivAt α_fn
        (C.frameSign i₁ *
          (semiEuclideanInner (n + 1) ν (deriv φ s • Cbar.frame (φ s) 0 - C.frame s 0)
              (C.frame s i₁) +
            semiEuclideanInner (n + 1) ν (Cbar.curve (φ s) - C.curve s)
              (frenetDerivVec C.frameSign (C.frame s) (fun j ↦ C.curv j s) i₁))) s := by
      simpa [α_fn] using hinner_d.const_mul (C.frameSign i₁)
    refine hα_d.congr_deriv ?_
    obtain ⟨μ, hμ_ne, hμ_eq⟩ := hdir s hs
    have horth_bar : semiEuclideanInner (n + 1) ν (Cbar.frame (φ s) 0) (C.frame s i₁) = 0 := by
      have h01 : (0 : Fin (n + 1)) ≠ i₁ := by simp [i₁]
      have hbar01 : semiEuclideanInner (n + 1) ν (Cbar.frame (φ s) 0) (Cbar.frame (φ s) i₁) =
          0 := by
        simpa [h01] using Cbar.semiEuclideanInner_frame (hMaps hs) 0 i₁
      rw [hμ_eq, semiEuclideanInner_smul_right] at hbar01
      exact (mul_eq_zero.mp hbar01).resolve_left hμ_ne
    have horth_c : semiEuclideanInner (n + 1) ν (C.frame s 0) (C.frame s i₁) = 0 := by
      have h01 : (0 : Fin (n + 1)) ≠ i₁ := by simp [i₁]
      simpa [h01] using C.semiEuclideanInner_frame hs 0 i₁
    have hterm1 :
        semiEuclideanInner (n + 1) ν (deriv φ s • Cbar.frame (φ s) 0 - C.frame s 0)
          (C.frame s i₁) = 0 := by
      rw [semiEuclideanInner_sub_left, semiEuclideanInner_smul_left, horth_bar, horth_c]
      ring
    have hterm2 :
        semiEuclideanInner (n + 1) ν (Cbar.curve (φ s) - C.curve s)
          (frenetDerivVec C.frameSign (C.frame s) (fun j ↦ C.curv j s) i₁) = 0 := by
      rw [hdiff_eq s hs, semiEuclideanInner_smul_left, semiEuclideanInner_def, frenetDerivVec_def,
        PseudoEuclidean.signedInner_sum_right]
      have hsum0 : ∑ j : Fin (n + 1),
          PseudoEuclidean.signedInner (semiEuclideanSign (n + 1) ν) (C.frame s i₁)
            (frenetMatrix C.frameSign (fun l ↦ C.curv l s) i₁ j • C.frame s j) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [PseudoEuclidean.signedInner_smul_right]
        by_cases hij : i₁ = j
        · subst hij
          simp [frenetMatrix_apply]
        · have horth := (C.isPseudoOrthonormalFrame s hs).signedInner_of_ne hij
          rw [horth, mul_zero]
      rw [hsum0, mul_zero]
    rw [hterm1, hterm2, add_zero, mul_zero]
  have hα_const : ∀ s ∈ C.domain, α_fn s = α_fn s_dist := fun s hs ↦
    eq_of_hasDerivAt_zero_on C.isOpen_domain C.isPreconnected_domain hα_deriv hs hs_dist
  have hα_ne : α_fn s_dist ≠ 0 := by
    intro h0
    apply h_dist
    have hd := hdiff_eq s_dist hs_dist
    rw [h0, zero_smul, sub_eq_zero] at hd
    exact hd
  refine ⟨α_fn s_dist, hα_ne, fun s hs ↦ ?_, hdir⟩
  have hd := hdiff_eq s hs
  rw [hα_const s hs, sub_eq_iff_eq_add] at hd
  exact hd.trans (add_comm _ _)

end SharedNormalLineCalculus

/-! ### 3. Every Planar Timelike Curve in $\mathbb{E}_1^2$ is Bertrand -/

section PlanarBertrand

/-- Every $C^\infty$-special timelike planar curve in $\mathbb{E}_1^2$ is a timelike Bertrand
curve (via a parallel offset curve $\mathbf{c}(s) \pm \mathbf{n}_1(s)$). -/
theorem isTimelikePlanarBertrandCurve (C : SpecialTimelikePlanarCurve) :
    IsTimelikePlanarBertrandCurve C := by
  have hk_cont : ContinuousOn (C.curv 0) C.domain := (C.contDiffOn_curv 0).continuousOn
  have hk_ne : ∀ s ∈ C.domain, C.curv 0 s ≠ 0 := fun s hs ↦ C.curv_ne_zero s hs 0
  obtain ⟨α, hα_ne, hσ_pos⟩ :
      ∃ α : ℝ, α ≠ 0 ∧ ∀ s ∈ C.domain, 0 < 1 + α * C.curv 0 s := by
    rcases pos_or_neg_of_continuousOn_ne_zero C.isPreconnected_domain hk_cont hk_ne with
        hpos | hneg
    · exact ⟨1, one_ne_zero, fun s hs ↦ by linarith [hpos s hs]⟩
    · exact ⟨-1, by norm_num, fun s hs ↦ by linarith [hneg s hs]⟩
  obtain ⟨s₀, hs₀⟩ := C.nonempty_domain
  let σ : ℝ → ℝ := fun s ↦ 1 + α * C.curv 0 s
  have hσ_cd : ContDiffOn ℝ ∞ σ C.domain :=
    contDiffOn_const.add (contDiffOn_const.mul (C.contDiffOn_curv 0))
  let φ : ℝ → ℝ := arcLengthFrom s₀ σ
  obtain ⟨hφ_deriv, hφ_cd⟩ :=
    hasDerivAt_and_contDiffOn_arcLengthFrom C.isOpen_domain C.isPreconnected_domain hs₀ hσ_cd
  have hφ_deriv_pos : ∀ s ∈ C.domain, 0 < deriv φ s := fun s hs ↦ by
    rw [(hφ_deriv s hs).deriv]; exact hσ_pos s hs
  let ψ : ℝ → ℝ := Function.invFunOn φ C.domain
  obtain ⟨hLbar_open, hLbar_pre, hLbar_ne, _, hψ_cd, hleft_raw, hright, hψ_deriv⟩ :=
    smooth_reparam_inverse C.isOpen_domain C.isPreconnected_domain C.nonempty_domain hφ_cd
      hφ_deriv_pos
  have hleft : ∀ s ∈ C.domain, ψ (φ s) = s := hleft_raw
  let cbar_raw : ℝ → Fin 2 → ℝ := fun s ↦ C.curve s + α • C.frame s 1
  have hcbar_raw_cd : ContDiffOn ℝ ∞ cbar_raw C.domain :=
    C.contDiffOn_curve.add ((contDiffOn_const (c := α)).smul (C.contDiffOn_frame 1))
  have hcbar_raw_deriv : ∀ s ∈ C.domain, HasDerivAt cbar_raw (σ s • C.frame s 0) s := by
    intro s hs
    have hd1 := C.hasDerivAt_frame s hs 1
    rw [C.frameSign_eq, frenetDerivVec_e21_one] at hd1
    refine ((C.hasDerivAt_curve s hs).add (hd1.const_smul α)).congr_deriv ?_
    ext m; simp [σ]; ring
  let Cbar : SpecialTimelikePlanarCurve :=
    { domain := φ '' C.domain
      curve := cbar_raw ∘ ψ
      frame := fun u i ↦ C.frame (ψ u) i
      frameSign := semiEuclideanSign 2 1
      curv := fun _ u ↦ C.curv 0 (ψ u) / σ (ψ u)
      frameSign_eq := rfl
      isOpen_domain := hLbar_open
      isPreconnected_domain := hLbar_pre
      nonempty_domain := hLbar_ne
      contDiffOn_curve := hcbar_raw_cd.comp hψ_cd fun u hu ↦ (hright u hu).1
      contDiffOn_frame := fun i ↦
        (C.contDiffOn_frame i).comp hψ_cd fun u hu ↦ (hright u hu).1
      contDiffOn_curv := fun _ ↦
        ((C.contDiffOn_curv 0).comp hψ_cd fun u hu ↦ (hright u hu).1).div
          (hσ_cd.comp hψ_cd fun u hu ↦ (hright u hu).1)
          fun u hu ↦ (hσ_pos (ψ u) (hright u hu).1).ne'
      isPseudoOrthonormalFrame := fun u hu ↦ by
        simpa [C.frameSign_eq] using C.isPseudoOrthonormalFrame (ψ u) (hright u hu).1
      hasDerivAt_curve := by
        rintro _ ⟨s, hs, rfl⟩
        have hψ_s : HasDerivAt ψ (σ s)⁻¹ (φ s) := by
          simpa [(hφ_deriv s hs).deriv] using hψ_deriv s hs
        have hraw_s : HasDerivAt cbar_raw (σ s • C.frame s 0) (ψ (φ s)) := by
          rw [hleft s hs]; exact hcbar_raw_deriv s hs
        refine (hraw_s.scomp (φ s) hψ_s).congr_deriv ?_
        rw [hleft s hs, smul_smul, inv_mul_cancel₀ (hσ_pos s hs).ne', one_smul]
      hasDerivAt_frame := by
        rintro _ ⟨s, hs, rfl⟩ i
        have hψ_s : HasDerivAt ψ (σ s)⁻¹ (φ s) := by
          simpa [(hφ_deriv s hs).deriv] using hψ_deriv s hs
        have hf_s : HasDerivAt (fun τ ↦ C.frame τ i)
            (frenetDerivVec (semiEuclideanSign 2 1) (C.frame s) (fun j ↦ C.curv j s) i)
            (ψ (φ s)) := by
          rw [hleft s hs, ← C.frameSign_eq]
          exact C.hasDerivAt_frame s hs i
        refine (hf_s.scomp (φ s) hψ_s).congr_deriv ?_
        rw [hleft s hs]
        fin_cases i <;>
          · simp only [Fin.zero_eta, Fin.mk_one, frenetDerivVec_e21_zero, frenetDerivVec_e21_one,
              div_eq_mul_inv, smul_smul]
            congr 1; ring
      curv_ne_zero := by
        rintro _ ⟨s, hs, rfl⟩ j
        fin_cases j
        rw [hleft s hs]
        exact div_ne_zero (C.curv_ne_zero s hs 0) (hσ_pos s hs).ne' }
  refine ⟨Cbar, φ, mapsTo_image φ C.domain, hφ_cd, fun s hs ↦ (hφ_deriv_pos s hs).ne', ?_, ?_⟩
  · refine ⟨s₀, hs₀, ?_⟩
    have hc_eq : Cbar.curve (φ s₀) = C.curve s₀ + α • C.frame s₀ 1 := by
      change cbar_raw (ψ (φ s₀)) = C.curve s₀ + α • C.frame s₀ 1
      rw [hleft s₀ hs₀]
    rw [hc_eq]
    intro heq
    have hzero : α • C.frame s₀ 1 = 0 := by
      have := congr_arg (fun v ↦ v - C.curve s₀) heq
      simpa using this
    exact (smul_eq_zero.mp hzero).elim hα_ne (frame_ne_zero C.toSpecialFrenetCurve hs₀ 1)
  · intro s hs
    apply AffineSubspace.ext_of_direction_eq
    · rw [direction_oneNormalLine, direction_oneNormalLine]
      have hf_eq : Cbar.frame (φ s) ⟨1, by decide⟩ = C.frame s ⟨1, by decide⟩ := by
        change C.frame (ψ (φ s)) ⟨1, by decide⟩ = C.frame s ⟨1, by decide⟩
        rw [hleft s hs]
      rw [hf_eq]
    · refine ⟨Cbar.curve (φ s), SetLike.mem_coe.mpr ?_,
        SetLike.mem_coe.mpr (curve_mem_oneNormalLine Cbar.toSpecialFrenetCurve (φ s))⟩
      rw [mem_oneNormalLine_iff]
      refine ⟨α, ?_⟩
      have hc_eq : Cbar.curve (φ s) = C.curve s + α • C.frame s ⟨1, by decide⟩ := by
        change cbar_raw (ψ (φ s)) = C.curve s + α • C.frame s 1
        rw [hleft s hs]
      rw [hc_eq, add_sub_cancel_left]

end PlanarBertrand

/-! ### 4. Sharp Characterization and Counterexamples in $\mathbb{E}_1^3$ -/

section LorentzianThreeSpaceBertrand

/-- If a `SpecialTimelikeFrenetCurve31` $C$ in $\mathbb{E}_1^3$ is a timelike Bertrand curve, then
there exist constants $a, b \in \mathbb{R}$ with $a \ne 0$, $|a| < |b|$,
$a k_1(s) + b k_2(s) = 1$, and $b k_1(s) + a k_2(s) \ne 0$ for all $s \in L$. -/
theorem exists_linear_relation_of_isTimelikeBertrandCurve31
    {C : SpecialTimelikeFrenetCurve31} (hB : IsTimelikeBertrandCurve31 C) :
    ∃ a b : ℝ, a ≠ 0 ∧ |a| < |b| ∧
      (∀ s ∈ C.domain, a * C.curv 0 s + b * C.curv 1 s = 1) ∧
      (∀ s ∈ C.domain, b * C.curv 0 s + a * C.curv 1 s ≠ 0) := by
  rcases hB with ⟨Cbar, φ, hMate⟩
  obtain ⟨α, hα_ne, hcurve_eq, hdir_e1⟩ := constant_offset_of_isBertrandMateWith hMate
  rcases hMate with ⟨hMaps, hφ_cd, hφ_ne, _, _⟩
  let u_fn : ℝ → ℝ := fun s ↦ -semiEuclideanInner 3 1 (Cbar.frame (φ s) 0) (C.frame s 0)
  let v_fn : ℝ → ℝ := fun s ↦ semiEuclideanInner 3 1 (Cbar.frame (φ s) 0) (C.frame s 2)
  have htbar_decomp : ∀ s ∈ C.domain,
      Cbar.frame (φ s) 0 = u_fn s • C.frame s 0 + v_fn s • C.frame s 2 ∧
        deriv φ s * u_fn s = 1 + α * C.curv 0 s ∧
        deriv φ s * v_fn s = α * C.curv 1 s := by
    intro s hs
    have hφ_d : HasDerivAt φ (deriv φ s) s :=
      ((hφ_cd.contDiffAt (C.isOpen_domain.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have h_lhs : HasDerivAt (fun τ ↦ Cbar.curve (φ τ)) (deriv φ s • Cbar.frame (φ s) 0) s :=
      (Cbar.hasDerivAt_curve (φ s) (hMaps hs)).scomp s hφ_d
    have hd_e1 := C.hasDerivAt_frame s hs 1
    rw [C.frameSign_eq, frenetDerivVec_e31_one] at hd_e1
    have h_rhs : HasDerivAt (fun τ ↦ C.curve τ + α • C.frame τ 1)
        ((1 + α * C.curv 0 s) • C.frame s 0 + (α * C.curv 1 s) • C.frame s 2) s := by
      refine ((C.hasDerivAt_curve s hs).add (hd_e1.const_smul α)).congr_deriv ?_
      ext m; simp; ring
    have hev : (fun τ ↦ Cbar.curve (φ τ)) =ᶠ[𝓝 s] (fun τ ↦ C.curve τ + α • C.frame τ 1) := by
      filter_upwards [C.isOpen_domain.mem_nhds hs] with τ hτ
      exact hcurve_eq τ hτ
    have hvel_eq : deriv φ s • Cbar.frame (φ s) 0 =
        (1 + α * C.curv 0 s) • C.frame s 0 + (α * C.curv 1 s) • C.frame s 2 :=
      h_lhs.unique (h_rhs.congr_of_eventuallyEq hev)
    have hpair0 : deriv φ s * u_fn s = 1 + α * C.curv 0 s := by
      have hp := congr_arg (fun w ↦ semiEuclideanInner 3 1 w (C.frame s 0)) hvel_eq
      simp only [semiEuclideanInner_smul_left, semiEuclideanInner_add_left,
        C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
        semiEuclideanSign_3_1_zero] at hp
      dsimp only [u_fn]; linarith
    have hpair2 : deriv φ s * v_fn s = α * C.curv 1 s := by
      have hp := congr_arg (fun w ↦ semiEuclideanInner 3 1 w (C.frame s 2)) hvel_eq
      simp only [semiEuclideanInner_smul_left, semiEuclideanInner_add_left,
        C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
        semiEuclideanSign_3_1_two] at hp
      dsimp only [v_fn]; linarith
    have htbar : Cbar.frame (φ s) 0 = u_fn s • C.frame s 0 + v_fn s • C.frame s 2 := by
      have hφ_inv := inv_mul_cancel₀ (hφ_ne s hs)
      calc
        Cbar.frame (φ s) 0 = (deriv φ s)⁻¹ • (deriv φ s • Cbar.frame (φ s) 0) := by
          rw [smul_smul, hφ_inv, one_smul]
        _ = (deriv φ s)⁻¹ •
              ((1 + α * C.curv 0 s) • C.frame s 0 + (α * C.curv 1 s) • C.frame s 2) := by
          rw [hvel_eq]
        _ = u_fn s • C.frame s 0 + v_fn s • C.frame s 2 := by
          rw [smul_add, smul_smul, smul_smul, ← hpair0, ← hpair2,
            inv_mul_cancel_left₀ (hφ_ne s hs), inv_mul_cancel_left₀ (hφ_ne s hs)]
    exact ⟨htbar, hpair0, hpair2⟩
  have hu_sq_sub_v_sq : ∀ s ∈ C.domain, u_fn s ^ 2 - v_fn s ^ 2 = 1 := by
    intro s hs
    have hnorm : semiEuclideanInner 3 1 (Cbar.frame (φ s) 0) (Cbar.frame (φ s) 0) = -1 := by
      simpa [Cbar.frameSign_eq, semiEuclideanSign_3_1_zero] using
        Cbar.semiEuclideanInner_frame (hMaps hs) 0 0
    rw [(htbar_decomp s hs).1] at hnorm
    simp only [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
      semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
      C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
      semiEuclideanSign_3_1_zero, semiEuclideanSign_3_1_two] at hnorm
    linarith
  have huv_deriv : ∀ s ∈ C.domain, HasDerivAt u_fn 0 s ∧ HasDerivAt v_fn 0 s := by
    intro s hs
    have hφ_d : HasDerivAt φ (deriv φ s) s :=
      ((hφ_cd.contDiffAt (C.isOpen_domain.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have htbar_d : HasDerivAt (fun τ ↦ Cbar.frame (φ τ) 0)
        ((deriv φ s * Cbar.curv 0 (φ s)) • Cbar.frame (φ s) 1) s := by
      have hd0 := Cbar.hasDerivAt_frame (φ s) (hMaps hs) 0
      rw [Cbar.frameSign_eq, frenetDerivVec_e31_zero] at hd0
      exact (hd0.scomp s hφ_d).congr_deriv (by rw [smul_smul])
    obtain ⟨μ, _, hμ_eq⟩ := hdir_e1 s hs
    have hμ_eq1 : Cbar.frame (φ s) 1 = μ • C.frame s 1 := hμ_eq
    have hu_d : HasDerivAt u_fn 0 s := by
      have hd0 := C.hasDerivAt_frame s hs 0
      rw [C.frameSign_eq, frenetDerivVec_e31_zero] at hd0
      have hp := (hasDerivAt_semiEuclideanInner 3 1 htbar_d hd0).neg
      refine hp.congr_deriv ?_
      rw [hμ_eq1]
      simp only [semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
        C.semiEuclideanInner_frame hs, Fin.reduceEq, ↓reduceIte,
        (htbar_decomp s hs).1, semiEuclideanInner_add_left]
      ring
    have hv_d : HasDerivAt v_fn 0 s := by
      have hd2 := C.hasDerivAt_frame s hs 2
      rw [C.frameSign_eq, frenetDerivVec_e31_two] at hd2
      have hp := hasDerivAt_semiEuclideanInner 3 1 htbar_d hd2
      refine hp.congr_deriv ?_
      rw [hμ_eq1]
      simp only [semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
        C.semiEuclideanInner_frame hs, Fin.reduceEq, ↓reduceIte,
        (htbar_decomp s hs).1, semiEuclideanInner_add_left]
      ring
    exact ⟨hu_d, hv_d⟩
  obtain ⟨s₀, hs₀⟩ := C.nonempty_domain
  let u₀ := u_fn s₀
  let v₀ := v_fn s₀
  have hu_const : ∀ s ∈ C.domain, u_fn s = u₀ := fun s hs ↦
    eq_of_hasDerivAt_zero_on C.isOpen_domain C.isPreconnected_domain
      (fun r hr ↦ (huv_deriv r hr).1) hs hs₀
  have hv_const : ∀ s ∈ C.domain, v_fn s = v₀ := fun s hs ↦
    eq_of_hasDerivAt_zero_on C.isOpen_domain C.isPreconnected_domain
      (fun r hr ↦ (huv_deriv r hr).2) hs hs₀
  have hv₀_ne : v₀ ≠ 0 := by
    intro hv0
    have hmul := (htbar_decomp s₀ hs₀).2.2
    rw [hv_const s₀ hs₀, hv0, mul_zero] at hmul
    exact mul_ne_zero hα_ne (C.curv_ne_zero s₀ hs₀ 1) hmul.symm
  have hu₀_sq : u₀ ^ 2 - v₀ ^ 2 = 1 := by
    simpa [hu_const s₀ hs₀, hv_const s₀ hs₀] using hu_sq_sub_v_sq s₀ hs₀
  let a : ℝ := -α
  let b : ℝ := α * u₀ / v₀
  have ha_ne : a ≠ 0 := neg_ne_zero.mpr hα_ne
  have hab_lt : |a| < |b| := by
    have hsq_lt : a ^ 2 < b ^ 2 := by
      dsimp only [a, b]
      have hv2_pos : 0 < v₀ ^ 2 := sq_pos_of_ne_zero hv₀_ne
      have hα2_pos : 0 < α ^ 2 := sq_pos_of_ne_zero hα_ne
      rw [div_pow, lt_div_iff₀ hv2_pos]
      nlinarith [hu₀_sq]
    exact sq_lt_sq.mp hsq_lt
  have hlin : ∀ s ∈ C.domain, a * C.curv 0 s + b * C.curv 1 s = 1 := by
    intro s hs
    have h1 := (htbar_decomp s hs).2.1
    have h2 := (htbar_decomp s hs).2.2
    rw [hu_const s hs] at h1
    rw [hv_const s hs] at h2
    have hrel : (1 + α * C.curv 0 s) * v₀ = (α * C.curv 1 s) * u₀ := by
      calc
        (1 + α * C.curv 0 s) * v₀ = deriv φ s * u₀ * v₀ := by rw [← h1]
        _ = (deriv φ s * v₀) * u₀ := by ring
        _ = (α * C.curv 1 s) * u₀ := by rw [h2]
    dsimp only [a, b]
    field_simp [hv₀_ne]
    linarith
  have hcurv_bar_ne : ∀ s ∈ C.domain, b * C.curv 0 s + a * C.curv 1 s ≠ 0 := by
    intro s hs
    have hφ_d : HasDerivAt φ (deriv φ s) s :=
      ((hφ_cd.contDiffAt (C.isOpen_domain.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have htbar_d : HasDerivAt (fun τ ↦ Cbar.frame (φ τ) 0)
        ((deriv φ s * Cbar.curv 0 (φ s)) • Cbar.frame (φ s) 1) s := by
      have hd0 := Cbar.hasDerivAt_frame (φ s) (hMaps hs) 0
      rw [Cbar.frameSign_eq, frenetDerivVec_e31_zero] at hd0
      exact (hd0.scomp s hφ_d).congr_deriv (by rw [smul_smul])
    have hd0 := C.hasDerivAt_frame s hs 0
    have hd2 := C.hasDerivAt_frame s hs 2
    rw [C.frameSign_eq, frenetDerivVec_e31_zero] at hd0
    rw [C.frameSign_eq, frenetDerivVec_e31_two] at hd2
    have hrhs_d : HasDerivAt (fun τ ↦ u₀ • C.frame τ 0 + v₀ • C.frame τ 2)
        ((u₀ * C.curv 0 s - v₀ * C.curv 1 s) • C.frame s 1) s := by
      refine ((hd0.const_smul u₀).add (hd2.const_smul v₀)).congr_deriv ?_
      ext m; simp; ring
    have hev : (fun τ ↦ Cbar.frame (φ τ) 0) =ᶠ[𝓝 s]
        (fun τ ↦ u₀ • C.frame τ 0 + v₀ • C.frame τ 2) := by
      filter_upwards [C.isOpen_domain.mem_nhds hs] with τ hτ
      rw [(htbar_decomp τ hτ).1, hu_const τ hτ, hv_const τ hτ]
    have hderiv_eq :
        (deriv φ s * Cbar.curv 0 (φ s)) • Cbar.frame (φ s) 1 =
          (u₀ * C.curv 0 s - v₀ * C.curv 1 s) • C.frame s 1 :=
      htbar_d.unique (hrhs_d.congr_of_eventuallyEq hev)
    have hcoef_ne : u₀ * C.curv 0 s - v₀ * C.curv 1 s ≠ 0 := by
      intro hzero
      rw [hzero, zero_smul] at hderiv_eq
      rcases smul_eq_zero.mp hderiv_eq with hprod0 | he1_zero
      · exact mul_ne_zero (hφ_ne s hs) (Cbar.curv_ne_zero (φ s) (hMaps hs) 0) hprod0
      · exact frame_ne_zero Cbar.toSpecialFrenetCurve (hMaps hs) 1 he1_zero
    have hid : b * C.curv 0 s + a * C.curv 1 s =
        (α / v₀) * (u₀ * C.curv 0 s - v₀ * C.curv 1 s) := by
      dsimp only [a, b]
      field_simp [hv₀_ne]
      ring
    rw [hid]
    exact mul_ne_zero (div_ne_zero hα_ne hv₀_ne) hcoef_ne
  exact ⟨a, b, ha_ne, hab_lt, hlin, hcurv_bar_ne⟩

/-- If a `SpecialTimelikeFrenetCurve31` $C$ in $\mathbb{E}_1^3$ admits constants
$a, b \in \mathbb{R}$ with $a \ne 0$, $|a| < |b|$, $a k_1(s) + b k_2(s) = 1$, and
$b k_1(s) + a k_2(s) \ne 0$ for all $s \in L$, then $C$ is a timelike Bertrand curve. -/
theorem isTimelikeBertrandCurve31_of_linear_relation
    {C : SpecialTimelikeFrenetCurve31} {a b : ℝ} (ha : a ≠ 0) (hab : |a| < |b|)
    (hlin : ∀ s ∈ C.domain, a * C.curv 0 s + b * C.curv 1 s = 1)
    (hcurv : ∀ s ∈ C.domain, b * C.curv 0 s + a * C.curv 1 s ≠ 0) :
    IsTimelikeBertrandCurve31 C := by
  have hb2_gt : a ^ 2 < b ^ 2 := sq_lt_sq.mpr hab
  have hdiff_pos : 0 < b ^ 2 - a ^ 2 := sub_pos.mpr hb2_gt
  set R : ℝ := Real.sqrt (b ^ 2 - a ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hdiff_pos
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hR_sq : R ^ 2 = b ^ 2 - a ^ 2 := Real.sq_sqrt hdiff_pos.le
  have hk2_cont : ContinuousOn (C.curv 1) C.domain := (C.contDiffOn_curv 1).continuousOn
  have hk2_ne : ∀ s ∈ C.domain, C.curv 1 s ≠ 0 := fun s hs ↦ C.curv_ne_zero s hs 1
  obtain ⟨ε, hε_sq, hε_k2_pos⟩ :
      ∃ ε : ℝ, ε ^ 2 = 1 ∧ ∀ s ∈ C.domain, 0 < ε * C.curv 1 s := by
    rcases pos_or_neg_of_continuousOn_ne_zero C.isPreconnected_domain hk2_cont hk2_ne with
        hpos | hneg
    · exact ⟨1, by norm_num, fun s hs ↦ by simpa using hpos s hs⟩
    · exact ⟨-1, by norm_num, fun s hs ↦ by linarith [hneg s hs]⟩
  have hε_ne : ε ≠ 0 := fun h0 ↦ by rw [h0] at hε_sq; norm_num at hε_sq
  let σ : ℝ → ℝ := fun s ↦ ε * R * C.curv 1 s
  have hσ_pos : ∀ s ∈ C.domain, 0 < σ s := fun s hs ↦ by
    have : σ s = R * (ε * C.curv 1 s) := by dsimp [σ]; ring
    rw [this]; exact mul_pos hR_pos (hε_k2_pos s hs)
  have hσ_cd : ContDiffOn ℝ ∞ σ C.domain :=
    contDiffOn_const.mul (C.contDiffOn_curv 1)
  obtain ⟨s₀, hs₀⟩ := C.nonempty_domain
  let φ : ℝ → ℝ := arcLengthFrom s₀ σ
  obtain ⟨hφ_deriv, hφ_cd⟩ :=
    hasDerivAt_and_contDiffOn_arcLengthFrom C.isOpen_domain C.isPreconnected_domain hs₀ hσ_cd
  have hφ_deriv_pos : ∀ s ∈ C.domain, 0 < deriv φ s := fun s hs ↦ by
    rw [(hφ_deriv s hs).deriv]; exact hσ_pos s hs
  let ψ : ℝ → ℝ := Function.invFunOn φ C.domain
  obtain ⟨hLbar_open, hLbar_pre, hLbar_ne, _, hψ_cd, hleft_raw, hright, hψ_deriv⟩ :=
    smooth_reparam_inverse C.isOpen_domain C.isPreconnected_domain C.nonempty_domain hφ_cd
      hφ_deriv_pos
  have hleft : ∀ s ∈ C.domain, ψ (φ s) = s := hleft_raw
  let cbar_raw : ℝ → Fin 3 → ℝ := fun s ↦ C.curve s - a • C.frame s 1
  have hcbar_raw_cd : ContDiffOn ℝ ∞ cbar_raw C.domain :=
    C.contDiffOn_curve.sub ((contDiffOn_const (c := a)).smul (C.contDiffOn_frame 1))
  have hcbar_raw_deriv : ∀ s ∈ C.domain,
      HasDerivAt cbar_raw (C.curv 1 s • (b • C.frame s 0 - a • C.frame s 2)) s := by
    intro s hs
    have hd1 := C.hasDerivAt_frame s hs 1
    rw [C.frameSign_eq, frenetDerivVec_e31_one] at hd1
    have h1a : 1 - a * C.curv 0 s = b * C.curv 1 s := by linarith [hlin s hs]
    refine ((C.hasDerivAt_curve s hs).sub (hd1.const_smul a)).congr_deriv ?_
    ext m
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      C.frame s 0 m - a * (C.curv 0 s * C.frame s 0 m + C.curv 1 s * C.frame s 2 m)
        = (1 - a * C.curv 0 s) * C.frame s 0 m - a * C.curv 1 s * C.frame s 2 m := by ring
      _ = C.curv 1 s * (b * C.frame s 0 m - a * C.frame s 2 m) := by rw [h1a]; ring
  let ebar_raw : ℝ → Fin 3 → Fin 3 → ℝ := fun s i ↦
    match i with
    | 0 => (ε / R) • (b • C.frame s 0 - a • C.frame s 2)
    | 1 => C.frame s 1
    | 2 => (1 / R) • ((-a) • C.frame s 0 + b • C.frame s 2)
  have hebar_raw_cd : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun s ↦ ebar_raw s i) C.domain := by
    intro i
    fin_cases i
    · exact (contDiffOn_const (c := ε / R)).smul
        (((contDiffOn_const (c := b)).smul (C.contDiffOn_frame 0)).sub
          ((contDiffOn_const (c := a)).smul (C.contDiffOn_frame 2)))
    · exact C.contDiffOn_frame 1
    · exact (contDiffOn_const (c := 1 / R)).smul
        (((contDiffOn_const (c := -a)).smul (C.contDiffOn_frame 0)).add
          ((contDiffOn_const (c := b)).smul (C.contDiffOn_frame 2)))
  let kbar_raw : Fin 2 → ℝ → ℝ := fun j s ↦
    match j with
    | 0 => (b * C.curv 0 s + a * C.curv 1 s) / (R ^ 2 * C.curv 1 s)
    | 1 => ε / (R ^ 2 * C.curv 1 s)
  have hkbar_raw_cd : ∀ j : Fin 2, ContDiffOn ℝ ∞ (kbar_raw j) C.domain := by
    intro j
    fin_cases j
    · exact ((contDiffOn_const.mul (C.contDiffOn_curv 0)).add
        (contDiffOn_const.mul (C.contDiffOn_curv 1))).div
        (contDiffOn_const.mul (C.contDiffOn_curv 1))
        fun s hs ↦ mul_ne_zero (pow_ne_zero 2 hR_ne) (hk2_ne s hs)
    · exact contDiffOn_const.div (contDiffOn_const.mul (C.contDiffOn_curv 1))
        fun s hs ↦ mul_ne_zero (pow_ne_zero 2 hR_ne) (hk2_ne s hs)
  have hebar_ortho : ∀ s ∈ C.domain,
      PseudoEuclidean.IsPseudoOrthonormalFrame (semiEuclideanSign 3 1) (semiEuclideanSign 3 1)
        (ebar_raw s) := by
    intro s hs
    refine ⟨isCausalSignVec_semiEuclideanSign 3 1, fun p q ↦ ?_⟩
    fin_cases p <;> fin_cases q
    · dsimp only [ebar_raw, Fin.zero_eta]
      rw [← semiEuclideanInner_def]
      simp only [semiEuclideanInner_sub_left, semiEuclideanInner_sub_right,
        semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
        C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
        semiEuclideanSign_3_1_zero, semiEuclideanSign_3_1_two]
      field_simp [hR_ne]
      linear_combination hR_sq - (b ^ 2 - a ^ 2) * hε_sq
    · dsimp only [ebar_raw, Fin.zero_eta, Fin.mk_one]
      rw [← semiEuclideanInner_def]
      simp [semiEuclideanInner_sub_left, semiEuclideanInner_smul_left,
        C.semiEuclideanInner_frame hs]
    · dsimp only [ebar_raw, Fin.zero_eta, Fin.reduceFinMk]
      rw [← semiEuclideanInner_def]
      simp only [semiEuclideanInner_sub_left, semiEuclideanInner_add_right,
        semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
        C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
        semiEuclideanSign_3_1_zero, semiEuclideanSign_3_1_two]
      ring
    · dsimp only [ebar_raw, Fin.mk_one, Fin.zero_eta]
      rw [← semiEuclideanInner_def]
      simp [semiEuclideanInner_sub_right, semiEuclideanInner_smul_right,
        C.semiEuclideanInner_frame hs]
    · dsimp only [ebar_raw, Fin.mk_one]
      rw [← semiEuclideanInner_def]
      simp [C.semiEuclideanInner_frame hs, C.frameSign_eq]
    · dsimp only [ebar_raw, Fin.mk_one, Fin.reduceFinMk]
      rw [← semiEuclideanInner_def]
      simp [semiEuclideanInner_add_right, semiEuclideanInner_neg_right,
        semiEuclideanInner_smul_right, C.semiEuclideanInner_frame hs]
    · dsimp only [ebar_raw, Fin.reduceFinMk, Fin.zero_eta]
      rw [← semiEuclideanInner_def]
      simp only [semiEuclideanInner_add_left, semiEuclideanInner_sub_right,
        semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
        C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
        semiEuclideanSign_3_1_zero, semiEuclideanSign_3_1_two]
      ring
    · dsimp only [ebar_raw, Fin.reduceFinMk, Fin.mk_one]
      rw [← semiEuclideanInner_def]
      simp [semiEuclideanInner_add_left, semiEuclideanInner_neg_left,
        semiEuclideanInner_smul_left, C.semiEuclideanInner_frame hs]
    · dsimp only [ebar_raw, Fin.reduceFinMk]
      rw [← semiEuclideanInner_def]
      simp only [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
        semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
        C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
        semiEuclideanSign_3_1_zero, semiEuclideanSign_3_1_two]
      field_simp [hR_ne]
      linear_combination -hR_sq
  have hebar_deriv : ∀ s ∈ C.domain, ∀ i : Fin 3,
      HasDerivAt (fun τ ↦ ebar_raw τ i)
        (σ s • frenetDerivVec (semiEuclideanSign 3 1) (ebar_raw s) (fun j ↦ kbar_raw j s) i)
        s := by
    intro s hs i
    have hd0 := C.hasDerivAt_frame s hs 0
    have hd1 := C.hasDerivAt_frame s hs 1
    have hd2 := C.hasDerivAt_frame s hs 2
    rw [C.frameSign_eq, frenetDerivVec_e31_zero] at hd0
    rw [C.frameSign_eq, frenetDerivVec_e31_one] at hd1
    rw [C.frameSign_eq, frenetDerivVec_e31_two] at hd2
    have hk2s_ne : C.curv 1 s ≠ 0 := C.curv_ne_zero s hs 1
    fin_cases i
    · dsimp only [Fin.zero_eta, ebar_raw]
      refine (((hd0.const_smul b).sub (hd2.const_smul a)).const_smul (ε / R)).congr_deriv ?_
      rw [frenetDerivVec_e31_zero]
      dsimp only [ebar_raw, kbar_raw, σ]
      ext m
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hR_ne, hk2s_ne]
      ring
    · dsimp only [Fin.mk_one, ebar_raw]
      refine hd1.congr_deriv ?_
      rw [frenetDerivVec_e31_one]
      dsimp only [ebar_raw, kbar_raw, σ]
      ext m
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hlin_s := hlin s hs
      field_simp [hR_ne, hk2s_ne]
      linear_combination
        (C.curv 0 s * C.frame s 0 m + C.curv 1 s * C.frame s 2 m) * hR_sq -
          (b * C.curv 0 s + a * C.curv 1 s) * (b * C.frame s 0 m - a * C.frame s 2 m) * hε_sq -
          ((-a) * C.frame s 0 m + b * C.frame s 2 m) * hε_sq +
          ((-a) * C.frame s 0 m + b * C.frame s 2 m) * hlin_s
    · dsimp only [Fin.reduceFinMk, ebar_raw]
      refine (((hd0.const_smul (-a)).add (hd2.const_smul b)).const_smul (1 / R)).congr_deriv ?_
      rw [frenetDerivVec_e31_two]
      dsimp only [ebar_raw, kbar_raw, σ]
      ext m
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hlin_s := hlin s hs
      field_simp [hR_ne, hk2s_ne]
      linear_combination -C.frame s 1 m * hlin_s + C.frame s 1 m * hε_sq
  let Cbar : SpecialTimelikeFrenetCurve31 :=
    { domain := φ '' C.domain
      curve := cbar_raw ∘ ψ
      frame := fun u i ↦ (ebar_raw · i) (ψ u)
      frameSign := semiEuclideanSign 3 1
      curv := fun j u ↦ kbar_raw j (ψ u)
      frameSign_eq := rfl
      isOpen_domain := hLbar_open
      isPreconnected_domain := hLbar_pre
      nonempty_domain := hLbar_ne
      contDiffOn_curve := hcbar_raw_cd.comp hψ_cd fun u hu ↦ (hright u hu).1
      contDiffOn_frame := fun i ↦
        (hebar_raw_cd i).comp hψ_cd fun u hu ↦ (hright u hu).1
      contDiffOn_curv := fun j ↦
        (hkbar_raw_cd j).comp hψ_cd fun u hu ↦ (hright u hu).1
      isPseudoOrthonormalFrame := fun u hu ↦ hebar_ortho (ψ u) (hright u hu).1
      hasDerivAt_curve := by
        rintro _ ⟨s, hs, rfl⟩
        have hψ_s : HasDerivAt ψ (σ s)⁻¹ (φ s) := by
          simpa [(hφ_deriv s hs).deriv] using hψ_deriv s hs
        have hraw_s : HasDerivAt cbar_raw
            (C.curv 1 s • (b • C.frame s 0 - a • C.frame s 2)) (ψ (φ s)) := by
          rw [hleft s hs]; exact hcbar_raw_deriv s hs
        refine (hraw_s.scomp (φ s) hψ_s).congr_deriv ?_
        change (σ s)⁻¹ • C.curv 1 s • (b • C.frame s 0 - a • C.frame s 2) = ebar_raw (ψ (φ s)) 0
        rw [hleft s hs]
        dsimp only [ebar_raw, σ]
        have hk2s_ne : C.curv 1 s ≠ 0 := C.curv_ne_zero s hs 1
        ext m
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hε_ne, hR_ne, hk2s_ne]
        linear_combination -(C.frame s 0 m * b - C.frame s 2 m * a) * hε_sq
      hasDerivAt_frame := by
        rintro _ ⟨s, hs, rfl⟩ i
        have hψ_s : HasDerivAt ψ (σ s)⁻¹ (φ s) := by
          simpa [(hφ_deriv s hs).deriv] using hψ_deriv s hs
        have hf_s : HasDerivAt (fun τ ↦ ebar_raw τ i)
            (σ s • frenetDerivVec (semiEuclideanSign 3 1) (ebar_raw s) (fun j ↦ kbar_raw j s) i)
            (ψ (φ s)) := by
          rw [hleft s hs]; exact hebar_deriv s hs i
        refine (hf_s.scomp (φ s) hψ_s).congr_deriv ?_
        change (σ s)⁻¹ • σ s •
            frenetDerivVec (semiEuclideanSign 3 1) (ebar_raw s) (fun j ↦ kbar_raw j s) i =
          frenetDerivVec (semiEuclideanSign 3 1) (ebar_raw (ψ (φ s)))
            (fun j ↦ kbar_raw j (ψ (φ s))) i
        rw [hleft s hs, smul_smul, inv_mul_cancel₀ (hσ_pos s hs).ne', one_smul]
      curv_ne_zero := by
        rintro _ ⟨s, hs, rfl⟩ j
        rw [hleft s hs]
        have hk2s_ne : C.curv 1 s ≠ 0 := C.curv_ne_zero s hs 1
        have hden_ne : R ^ 2 * C.curv 1 s ≠ 0 := mul_ne_zero (pow_ne_zero 2 hR_ne) hk2s_ne
        fin_cases j
        · exact div_ne_zero (hcurv s hs) hden_ne
        · exact div_ne_zero hε_ne hden_ne }
  refine ⟨Cbar, φ, mapsTo_image φ C.domain, hφ_cd, fun s hs ↦ (hφ_deriv_pos s hs).ne', ?_, ?_⟩
  · refine ⟨s₀, hs₀, ?_⟩
    have hc_eq : Cbar.curve (φ s₀) = C.curve s₀ - a • C.frame s₀ 1 := by
      change cbar_raw (ψ (φ s₀)) = C.curve s₀ - a • C.frame s₀ 1
      rw [hleft s₀ hs₀]
    rw [hc_eq]
    intro heq
    have hzero : a • C.frame s₀ 1 = 0 := sub_eq_self.mp heq
    exact (smul_eq_zero.mp hzero).elim ha (frame_ne_zero C.toSpecialFrenetCurve hs₀ 1)
  · intro s hs
    apply AffineSubspace.ext_of_direction_eq
    · rw [direction_oneNormalLine, direction_oneNormalLine]
      have hf_eq : Cbar.frame (φ s) ⟨1, by decide⟩ = C.frame s ⟨1, by decide⟩ := by
        change ebar_raw (ψ (φ s)) 1 = C.frame s 1
        rw [hleft s hs]
      rw [hf_eq]
    · refine ⟨Cbar.curve (φ s), SetLike.mem_coe.mpr ?_,
        SetLike.mem_coe.mpr (curve_mem_oneNormalLine Cbar.toSpecialFrenetCurve (φ s))⟩
      rw [mem_oneNormalLine_iff]
      refine ⟨-a, ?_⟩
      have hc_eq : Cbar.curve (φ s) = C.curve s - a • C.frame s ⟨1, by decide⟩ := by
        change cbar_raw (ψ (φ s)) = C.curve s - a • C.frame s 1
        rw [hleft s hs]
      rw [hc_eq]
      ext m; simp

/-- Sharp characterization of timelike Bertrand curves in $\mathbb{E}_1^3$: a
$C^\infty$-special timelike Frenet curve $C$ in $\mathbb{E}_1^3$ is a timelike Bertrand curve if
and only if there exist constants $a, b \in \mathbb{R}$ with $a \ne 0$, $|a| < |b|$,
$a k_1(s) + b k_2(s) = 1$, and $b k_1(s) + a k_2(s) \ne 0$ for all $s \in L$. -/
theorem isTimelikeBertrandCurve31_iff (C : SpecialTimelikeFrenetCurve31) :
    IsTimelikeBertrandCurve31 C ↔
      ∃ a b : ℝ, a ≠ 0 ∧ |a| < |b| ∧
        (∀ s ∈ C.domain, a * C.curv 0 s + b * C.curv 1 s = 1) ∧
        (∀ s ∈ C.domain, b * C.curv 0 s + a * C.curv 1 s ≠ 0) :=
  ⟨exists_linear_relation_of_isTimelikeBertrandCurve31,
    fun ⟨_, _, ha, hab, hlin, hcurv⟩ ↦
      isTimelikeBertrandCurve31_of_linear_relation ha hab hlin hcurv⟩

/-- Non-vacuity witness for `IsTimelikeBertrandCurve31`: the non-constant global curve in
$\mathbb{E}_1^3$ with $k_1(s) = 3 + \sin s > 0$ and $k_2(s) = \frac{1 - k_1(s)}{2} < 0$ ($a = 1$,
$b = 2$, $|a| < |b|$) is a genuine timelike Bertrand curve. -/
theorem exists_nonconstant_timelikeBertrandCurve31 :
    ∃ C : SpecialTimelikeFrenetCurve31,
      C.domain = Set.univ ∧ (∃ s₁ s₂ : ℝ, C.curv 0 s₁ ≠ C.curv 0 s₂) ∧
        IsTimelikeBertrandCurve31 C := by
  let k : Fin 2 → ℝ → ℝ :=
    ![fun s ↦ 3 + Real.sin s, fun s ↦ (1 - (3 + Real.sin s)) / 2]
  have hk_smooth : ∀ j : Fin 2, ContDiff ℝ ∞ (k j) := by
    intro j
    fin_cases j <;>
      simp only [k, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      fun_prop
  have hk_ne : ∀ (s : ℝ) (j : Fin 2), k j s ≠ 0 := by
    intro s j
    have hsin_ge := Real.neg_one_le_sin s
    have hsin_le := Real.sin_le_one s
    fin_cases j <;>
      · simp only [k, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
  let C := specialTimelikeFrenetCurve31OfCurvatures k hk_smooth hk_ne
  refine ⟨C, rfl, ⟨0, Real.pi / 2, ?_⟩, ?_⟩
  · simp [C, k]
  · rw [isTimelikeBertrandCurve31_iff]
    refine ⟨1, 2, one_ne_zero, by norm_num, fun s _ ↦ ?_, fun s _ ↦ ?_⟩
    · simp only [C, specialTimelikeFrenetCurve31OfCurvatures_curv, k,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [C, specialTimelikeFrenetCurve31OfCurvatures_curv, k,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsin := Real.neg_one_le_sin s
      linarith

/-- Global $C^\infty$-special timelike Frenet curve $C$ on $\mathbb{R}$ in $\mathbb{E}_1^3$
($k_1(s) = 2 + \sin s > 0$, $k_2(s) = -3 - 2\sin s < 0$) satisfying $a k_1(s) + b k_2(s) = 1$ with
nonzero constants $a = 2, b = 1$, yet admitting no timelike Bertrand mate because $|b| < |a|$
forces the offset velocity to be spacelike. -/
theorem counterexample_bertrand31_spacelike_offset :
    ∃ C : SpecialTimelikeFrenetCurve31,
      (∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧
        ∀ s ∈ C.domain, a * C.curv 0 s + b * C.curv 1 s = 1) ∧
      ¬ IsTimelikeBertrandCurve31 C := by
  let k : Fin 2 → ℝ → ℝ := ![fun s ↦ 2 + Real.sin s, fun s ↦ -3 - 2 * Real.sin s]
  have hk_smooth : ∀ j : Fin 2, ContDiff ℝ ∞ (k j) := by
    intro j
    fin_cases j <;>
      simp only [k, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      fun_prop
  have hk_ne : ∀ (s : ℝ) (j : Fin 2), k j s ≠ 0 := by
    intro s j
    have hsin := Real.neg_one_le_sin s
    fin_cases j <;>
      · simp only [k, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
  let C := specialTimelikeFrenetCurve31OfCurvatures k hk_smooth hk_ne
  refine ⟨C, ⟨2, 1, by norm_num, one_ne_zero, fun s _ ↦ ?_⟩, ?_⟩
  · simp only [C, specialTimelikeFrenetCurve31OfCurvatures_curv, k,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [isTimelikeBertrandCurve31_iff]
    rintro ⟨a, b, _, hab, hlin, _⟩
    have h0 := hlin 0 (Set.mem_univ 0)
    have hpi := hlin (Real.pi / 2) (Set.mem_univ _)
    simp only [C, specialTimelikeFrenetCurve31OfCurvatures_curv, k,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.sin_zero, Real.sin_pi_div_two] at h0 hpi
    have ha2 : a = 2 := by linarith
    have hb1 : b = 1 := by linarith
    subst ha2 hb1
    norm_num at hab

/-- Global $C^\infty$-special timelike Frenet curve $C$ on $\mathbb{R}$ in $\mathbb{E}_1^3$
($k_1(s) = -\frac{1}{3} + \frac{1}{6}\sin s < 0$, $k_2(s) = \frac{1 - k_1(s)}{2} > 0$) satisfying
$a k_1(s) + b k_2(s) = 1$ with $a = 1, b = 2$ and $|a| < |b|$, yet admitting no timelike Bertrand
mate because $2 k_1(0) + k_2(0) = 0$ forces the candidate mate's first curvature to vanish at
$s = 0$. -/
theorem counterexample_bertrand31_inflection :
    ∃ C : SpecialTimelikeFrenetCurve31,
      (∃ a b : ℝ, a ≠ 0 ∧ |a| < |b| ∧
        ∀ s ∈ C.domain, a * C.curv 0 s + b * C.curv 1 s = 1) ∧
      ¬ IsTimelikeBertrandCurve31 C := by
  let k : Fin 2 → ℝ → ℝ :=
    ![fun s ↦ -(1 / 3 : ℝ) + (1 / 6 : ℝ) * Real.sin s,
      fun s ↦ (1 - (-(1 / 3 : ℝ) + (1 / 6 : ℝ) * Real.sin s)) / 2]
  have hk_smooth : ∀ j : Fin 2, ContDiff ℝ ∞ (k j) := by
    intro j
    fin_cases j <;>
      simp only [k, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      fun_prop
  have hk_ne : ∀ (s : ℝ) (j : Fin 2), k j s ≠ 0 := by
    intro s j
    have hsin_le := Real.sin_le_one s
    fin_cases j <;>
      · simp only [k, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
  let C := specialTimelikeFrenetCurve31OfCurvatures k hk_smooth hk_ne
  refine ⟨C, ⟨1, 2, one_ne_zero, by norm_num, fun s _ ↦ ?_⟩, ?_⟩
  · simp only [C, specialTimelikeFrenetCurve31OfCurvatures_curv, k,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [isTimelikeBertrandCurve31_iff]
    rintro ⟨a, b, _, _, hlin, hcurv⟩
    have h0 := hlin 0 (Set.mem_univ 0)
    have hpi := hlin (Real.pi / 2) (Set.mem_univ _)
    simp only [C, specialTimelikeFrenetCurve31OfCurvatures_curv, k,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.sin_zero, Real.sin_pi_div_two] at h0 hpi
    have ha1 : a = 1 := by linarith
    have hb2 : b = 2 := by linarith
    subst ha1 hb2
    have hne0 := hcurv 0 (Set.mem_univ 0)
    simp only [C, specialTimelikeFrenetCurve31OfCurvatures_curv, k,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_zero] at hne0
    norm_num at hne0

end LorentzianThreeSpaceBertrand

/-! ### 5. Higher-Dimensional Impossibility for $n \ge 3$ and $\mathbb{E}_2^4$ -/

section HigherDimImpossibility

/-- For every $n \ge 3$ and every index $\nu$, no $C^\infty$-special Frenet curve in
$\mathbb{E}_\nu^{n+1}$ is a Bertrand curve. -/
theorem not_isBertrandCurve_of_three_le {n ν : ℕ} [NeZero n] (hn : 3 ≤ n)
    (C : SpecialFrenetCurve n ν) : ¬ IsBertrandCurve C := by
  rintro ⟨Cbar, φ, hMate⟩
  obtain ⟨α, hα_ne, hcurve_eq, hdir_e1⟩ := constant_offset_of_isBertrandMateWith hMate
  rcases hMate with ⟨hMaps, hφ_cd, hφ_ne, _, _⟩
  obtain ⟨s₀, hs₀⟩ := C.nonempty_domain
  let i₁ : Fin (n + 1) := ⟨1, by omega⟩
  let i₂ : Fin (n + 1) := ⟨2, by omega⟩
  let i₃ : Fin (n + 1) := ⟨3, by omega⟩
  let k₁_idx : Fin n := ⟨0, by omega⟩
  let k₂_idx : Fin n := ⟨1, by omega⟩
  let k₃_idx : Fin n := ⟨2, by omega⟩
  have hvel_eq : ∀ s ∈ C.domain,
      deriv φ s • Cbar.frame (φ s) 0 =
        (1 - α * C.frameSign 0 * C.curv k₁_idx s) • C.frame s 0 +
          (α * C.frameSign i₂ * C.curv k₂_idx s) • C.frame s i₂ := by
    intro s hs
    have hφ_d : HasDerivAt φ (deriv φ s) s :=
      ((hφ_cd.contDiffAt (C.isOpen_domain.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have h_lhs : HasDerivAt (fun τ ↦ Cbar.curve (φ τ)) (deriv φ s • Cbar.frame (φ s) 0) s :=
      (Cbar.hasDerivAt_curve (φ s) (hMaps hs)).scomp s hφ_d
    have hd1 := C.hasDerivAt_frame s hs i₁
    have hd1_eq : frenetDerivVec C.frameSign (C.frame s) (fun j ↦ C.curv j s) i₁ =
        (-C.frameSign 0 * C.curv k₁_idx s) • C.frame s 0 +
          (C.frameSign i₂ * C.curv k₂_idx s) • C.frame s i₂ := by
      simpa [i₁, i₂, k₁_idx, k₂_idx] using
        frenetDerivVec_inner (m := 1) le_rfl (by omega : 1 < n)
          C.frameSign (C.frame s) (fun j ↦ C.curv j s)
    rw [hd1_eq] at hd1
    have h_rhs : HasDerivAt (fun τ ↦ C.curve τ + α • C.frame τ i₁)
        ((1 - α * C.frameSign 0 * C.curv k₁_idx s) • C.frame s 0 +
          (α * C.frameSign i₂ * C.curv k₂_idx s) • C.frame s i₂) s := by
      refine ((C.hasDerivAt_curve s hs).add (hd1.const_smul α)).congr_deriv ?_
      ext m; simp; ring
    have hev : (fun τ ↦ Cbar.curve (φ τ)) =ᶠ[𝓝 s] (fun τ ↦ C.curve τ + α • C.frame τ i₁) := by
      filter_upwards [C.isOpen_domain.mem_nhds hs] with τ hτ
      exact hcurve_eq τ hτ
    exact h_lhs.unique (h_rhs.congr_of_eventuallyEq hev)
  let u_fn : ℝ → ℝ := fun s ↦ (1 - α * C.frameSign 0 * C.curv k₁_idx s) / deriv φ s
  let v_fn : ℝ → ℝ := fun s ↦ (α * C.frameSign i₂ * C.curv k₂_idx s) / deriv φ s
  have htbar_eq : ∀ s ∈ C.domain,
      Cbar.frame (φ s) 0 = u_fn s • C.frame s 0 + v_fn s • C.frame s i₂ := by
    intro s hs
    have hne := hφ_ne s hs
    calc
      Cbar.frame (φ s) 0 = (deriv φ s)⁻¹ • (deriv φ s • Cbar.frame (φ s) 0) := by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = u_fn s • C.frame s 0 + v_fn s • C.frame s i₂ := by
        rw [hvel_eq s hs, smul_add, smul_smul, smul_smul]
        simp [u_fn, v_fn, div_eq_inv_mul]
  have hu_cd : ContDiffOn ℝ ∞ u_fn C.domain := by
    refine (contDiffOn_const.sub (contDiffOn_const.mul (C.contDiffOn_curv k₁_idx))).div ?_ hφ_ne
    exact hφ_cd.deriv_of_isOpen C.isOpen_domain (by simp)
  have hv_cd : ContDiffOn ℝ ∞ v_fn C.domain := by
    refine (contDiffOn_const.mul (C.contDiffOn_curv k₂_idx)).div ?_ hφ_ne
    exact hφ_cd.deriv_of_isOpen C.isOpen_domain (by simp)
  have hu_d : HasDerivAt u_fn (deriv u_fn s₀) s₀ :=
    ((hu_cd.contDiffAt (C.isOpen_domain.mem_nhds hs₀)).differentiableAt (by simp)).hasDerivAt
  have hv_d : HasDerivAt v_fn (deriv v_fn s₀) s₀ :=
    ((hv_cd.contDiffAt (C.isOpen_domain.mem_nhds hs₀)).differentiableAt (by simp)).hasDerivAt
  have hφ_d : HasDerivAt φ (deriv φ s₀) s₀ :=
    ((hφ_cd.contDiffAt (C.isOpen_domain.mem_nhds hs₀)).differentiableAt (by simp)).hasDerivAt
  have htbar_d : HasDerivAt (fun τ ↦ Cbar.frame (φ τ) 0)
      ((deriv φ s₀ * Cbar.frameSign i₁ * Cbar.curv k₁_idx (φ s₀)) • Cbar.frame (φ s₀) i₁) s₀ := by
    have hd0 := Cbar.hasDerivAt_frame (φ s₀) (hMaps hs₀) 0
    have hd0_eq : frenetDerivVec Cbar.frameSign (Cbar.frame (φ s₀))
        (fun j ↦ Cbar.curv j (φ s₀)) 0 =
        (Cbar.frameSign i₁ * Cbar.curv k₁_idx (φ s₀)) • Cbar.frame (φ s₀) i₁ :=
      frenetDerivVec_zero (by omega : 1 ≤ n) Cbar.frameSign (Cbar.frame (φ s₀)) _
    rw [hd0_eq] at hd0
    refine (hd0.scomp s₀ hφ_d).congr_deriv ?_
    rw [smul_smul]; congr 1; ring
  have hc0_d := C.hasDerivAt_frame s₀ hs₀ 0
  have hc0_eq : frenetDerivVec C.frameSign (C.frame s₀) (fun j ↦ C.curv j s₀) 0 =
      (C.frameSign i₁ * C.curv k₁_idx s₀) • C.frame s₀ i₁ :=
    frenetDerivVec_zero (by omega : 1 ≤ n) C.frameSign (C.frame s₀) _
  rw [hc0_eq] at hc0_d
  have hc2_d := C.hasDerivAt_frame s₀ hs₀ i₂
  have hc2_eq : frenetDerivVec C.frameSign (C.frame s₀) (fun j ↦ C.curv j s₀) i₂ =
      (-C.frameSign i₁ * C.curv k₂_idx s₀) • C.frame s₀ i₁ +
        (C.frameSign i₃ * C.curv k₃_idx s₀) • C.frame s₀ i₃ := by
    simpa [i₁, i₂, i₃, k₂_idx, k₃_idx] using
      frenetDerivVec_inner (m := 2) (by omega : 1 ≤ 2) (by omega : 2 < n)
        C.frameSign (C.frame s₀) (fun j ↦ C.curv j s₀)
  rw [hc2_eq] at hc2_d
  have hrhs_d := (hu_d.smul hc0_d).add (hv_d.smul hc2_d)
  have hev_t : (fun τ ↦ Cbar.frame (φ τ) 0) =ᶠ[𝓝 s₀]
      ((u_fn • fun τ ↦ C.frame τ 0) + v_fn • fun τ ↦ C.frame τ i₂) := by
    filter_upwards [C.isOpen_domain.mem_nhds hs₀] with τ hτ
    exact htbar_eq τ hτ
  have hderiv_eq := htbar_d.unique (hrhs_d.congr_of_eventuallyEq hev_t)
  obtain ⟨μ, _, hμ_eq⟩ := hdir_e1 s₀ hs₀
  have hμ_eq1 : Cbar.frame (φ s₀) i₁ = μ • C.frame s₀ i₁ := hμ_eq
  have hp3 := congr_arg (fun w ↦ semiEuclideanInner (n + 1) ν w (C.frame s₀ i₃)) hderiv_eq
  rw [hμ_eq1] at hp3
  have hne_13 : i₁ ≠ i₃ := by intro h; have := congr_arg Fin.val h; dsimp [i₁, i₃] at this; omega
  have hne_03 : (0 : Fin (n + 1)) ≠ i₃ := by
    intro h; have := congr_arg Fin.val h; dsimp [i₃] at this; omega
  have hne_23 : i₂ ≠ i₃ := by intro h; have := congr_arg Fin.val h; dsimp [i₂, i₃] at this; omega
  simp only [semiEuclideanInner_add_left, semiEuclideanInner_smul_left,
    C.semiEuclideanInner_frame hs₀, hne_13, hne_03, hne_23, ↓reduceIte,
    mul_zero, add_zero, zero_add] at hp3
  have hsq3 : C.frameSign i₃ * C.frameSign i₃ = 1 :=
    C.isCausalSignVec_frameSign.mul_self i₃
  have hv_k3_zero : v_fn s₀ * C.curv k₃_idx s₀ = 0 := by
    have : v_fn s₀ * (C.frameSign i₃ * C.curv k₃_idx s₀ * C.frameSign i₃) =
        (C.frameSign i₃ * C.frameSign i₃) * (v_fn s₀ * C.curv k₃_idx s₀) := by ring
    rw [this, hsq3, one_mul] at hp3
    exact hp3.symm
  have hv_zero : v_fn s₀ = 0 :=
    (mul_eq_zero.mp hv_k3_zero).resolve_right (C.curv_ne_zero s₀ hs₀ k₃_idx)
  dsimp only [v_fn] at hv_zero
  have hnum_zero : α * C.frameSign i₂ * C.curv k₂_idx s₀ = 0 :=
    (div_eq_zero_iff.mp hv_zero).resolve_right (hφ_ne s₀ hs₀)
  exact mul_ne_zero (mul_ne_zero hα_ne (C.isCausalSignVec_frameSign.ne_zero i₂))
    (C.curv_ne_zero s₀ hs₀ k₂_idx) hnum_zero

/-- In $\mathbb{E}_2^4$, no $C^\infty$-special timelike Frenet curve is a timelike Bertrand curve
(nor even a Bertrand curve of arbitrary frame signature). -/
theorem not_isTimelikeBertrandCurve42 (C : SpecialTimelikeFrenetCurve42) :
    ¬ IsTimelikeBertrandCurve42 C := by
  rintro ⟨Cbar, φ, hMate⟩
  exact not_isBertrandCurve_of_three_le (n := 3) (ν := 2) le_rfl C.toSpecialFrenetCurve
    ⟨Cbar.toSpecialFrenetCurve, φ, hMate⟩

end HigherDimImpossibility

end Papers.arxiv_1003_1220
