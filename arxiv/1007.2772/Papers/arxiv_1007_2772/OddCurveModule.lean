module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. N. Zhelyabin, "New Examples of Simple
   Jordan Superalgebras over an Arbitrary Field of Characteristic Zero", arXiv:1007.2772 (v1),
   https://arxiv.org/abs/1007.2772. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1007_2772.CurveAlgebra
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Odd Module `M = x A + y A` and `Δ`-Simplicity of `A` (`arXiv:1007.2772`)

This module formalizes the odd `A`-submodule $M = x A + y A \subseteq \Gamma$, its finite
projectivity, non-cyclicity, and non-freeness over $A$, and the multi-derivation simplicity
results of Section 1 (`arXiv:1007.2772`) in Lean with standard axioms.

## Main declarations

* `oddCurveModule`: the $A$-submodule $M = x A + y A \subseteq \Gamma$, satisfying
  $M^2 \subseteq A$.
* `oddCurveCoordX`, `oddCurveCoordY`, `oddCurveCoordX_smul_add_oddCurveCoordY_smul`,
  `instModuleFiniteOddCurveModule`, `instModuleProjectiveOddCurveModule`: the dual $A$-linear
  coordinate forms $m \mapsto x m$ and $m \mapsto y^3 m$, the dual-basis reconstruction identity
  $(x m) x + (y^3 m) y = m$, and finite projectivity of $M$ as an $A$-module.
* `not_isPrincipal_oddCurveModule`, `not_free_oddCurveModule`: over any integral domain $F$, $M$
  is neither cyclic nor free as an $A$-module.
* `deriv11`, `deriv12`, `deriv22`, `deltaSet`: the three derivations
  $\Delta = \{D_{11}, D_{12}, D_{22}\} = \{(1 - y^4) D, x y D, y^2 D\}$ on $A$.
* `isSetSimpleDifferentialRing_deltaSet`: over any field $F$ of characteristic zero, $A$ is
  $\Delta$-differentially simple.
* `one_eq_linear_comb_delta`, `span_deltaSet_range_eq_top`: unit generation
  $\sum_{d \in \Delta} A d(A) = A$ over any field of characteristic $\ne 2$.

## Source correspondence

* `Papers.«arxiv-1007.2772».oddCurveModule`, `oddCurveCoordX`, `oddCurveCoordY`,
  `oddCurveCoordX_smul_add_oddCurveCoordY_smul`, `instModuleFiniteOddCurveModule`,
  `instModuleProjectiveOddCurveModule`, `not_isPrincipal_oddCurveModule`, and
  `not_free_oddCurveModule` formalize the odd $A$-module $M = x A + y A$, its finite generation
  and projectivity over $A$, and its non-cyclicity and non-freeness (Section 1, Proposition 3).
* `Papers.«arxiv-1007.2772».deriv11`, `deriv12`, `deriv22`, `deltaSet`,
  `isSetSimpleDifferentialRing_deltaSet`, and `span_deltaSet_range_eq_top` formalize the
  derivation set $\Delta$ and $\Delta$-differential simplicity of $A$ from Section 1.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1007_2772

open Polynomial

/-! ### Odd `A`-module `M = x A + y A`: finite projectivity and non-cyclicity (Proposition 3) -/

section OddModule

variable (F : Type*) [CommRing F]

/-- The $A$-submodule $M = x A + y A \subseteq \Gamma$. -/
noncomputable def oddCurveModule : Submodule ↥(evenCurveSubalg F) (CurveAlg F) :=
  Submodule.span ↥(evenCurveSubalg F) {xElem F, yElem F}

/-- Definitional unfolding of `oddCurveModule`. -/
theorem oddCurveModule_def :
    oddCurveModule F = Submodule.span ↥(evenCurveSubalg F) {xElem F, yElem F} := by rfl

/-- Generator membership: $x \in M$. -/
@[simp]
theorem xElem_mem_oddCurveModule : xElem F ∈ oddCurveModule F :=
  Submodule.subset_span (Set.mem_insert _ _)

/-- Generator membership: $y \in M$. -/
@[simp]
theorem yElem_mem_oddCurveModule : yElem F ∈ oddCurveModule F :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- An element $m \in \Gamma$ lies in $M = x A + y A$ if and only if $m = x a_1 + y a_2$ for some
$a_1, a_2 \in A$. -/
theorem mem_oddCurveModule_iff (m : CurveAlg F) :
    m ∈ oddCurveModule F ↔
      ∃ a₁ a₂ : ↥(evenCurveSubalg F), m = xElem F * a₁ + yElem F * a₂ := by
  rw [oddCurveModule_def, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a₁, a₂, rfl⟩
    exact ⟨a₁, a₂, by simp [Algebra.smul_def, mul_comm]⟩
  · rintro ⟨a₁, a₂, rfl⟩
    exact ⟨a₁, a₂, by simp [Algebra.smul_def, mul_comm]⟩

/-- Polynomial characterization of $M$: $m \in M$ if and only if
$m = y f(y^2) + x g(y^2)$ for some $f, g \in F[X]$. -/
theorem mem_oddCurveModule_iff_polynomial (m : CurveAlg F) :
    m ∈ oddCurveModule F ↔
      ∃ f g : F[X], m = yElem F * aeval (yElem F ^ 2) f + xElem F * aeval (yElem F ^ 2) g := by
  rw [mem_oddCurveModule_iff]
  constructor
  · rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, rfl⟩
    obtain ⟨p₁, q₁, rfl⟩ := (mem_evenCurveSubalg_iff F u₁).mp hu₁
    obtain ⟨p₂, q₂, rfl⟩ := (mem_evenCurveSubalg_iff F u₂).mp hu₂
    refine ⟨(1 - X ^ 2) * q₁ + p₂, p₁ + X * q₂, ?_⟩
    simp only [map_add, map_mul, map_sub, map_one, map_pow, aeval_X]
    calc
      xElem F * (aeval (yElem F ^ 2) p₁ + xElem F * yElem F * aeval (yElem F ^ 2) q₁) +
          yElem F * (aeval (yElem F ^ 2) p₂ + xElem F * yElem F * aeval (yElem F ^ 2) q₂)
        = yElem F * (xElem F ^ 2 * aeval (yElem F ^ 2) q₁ + aeval (yElem F ^ 2) p₂) +
            xElem F * (aeval (yElem F ^ 2) p₁ + yElem F ^ 2 * aeval (yElem F ^ 2) q₂) := by ring
      _ = _ := by
        rw [xElem_sq]
        ring
  · rintro ⟨f, g, rfl⟩
    refine ⟨⟨aeval (yElem F ^ 2) g, aeval_yElem_sq_mem_evenCurveSubalg F g⟩,
      ⟨aeval (yElem F ^ 2) f, aeval_yElem_sq_mem_evenCurveSubalg F f⟩, ?_⟩
    ring

/-- The product of any two elements of $M = x A + y A$ belongs to $A$: $M^2 \subseteq A$. -/
theorem oddCurveModule_mul_mem_evenCurveSubalg {m₁ m₂ : CurveAlg F}
    (hm₁ : m₁ ∈ oddCurveModule F) (hm₂ : m₂ ∈ oddCurveModule F) :
    m₁ * m₂ ∈ evenCurveSubalg F := by
  obtain ⟨f₁, g₁, rfl⟩ := (mem_oddCurveModule_iff_polynomial F m₁).mp hm₁
  obtain ⟨f₂, g₂, rfl⟩ := (mem_oddCurveModule_iff_polynomial F m₂).mp hm₂
  rw [mem_evenCurveSubalg_iff]
  refine ⟨X * f₁ * f₂ + (1 - X ^ 2) * g₁ * g₂, f₁ * g₂ + g₁ * f₂, ?_⟩
  simp only [map_add, map_mul, map_sub, map_one, map_pow, aeval_X]
  calc
    (yElem F * aeval (yElem F ^ 2) f₁ + xElem F * aeval (yElem F ^ 2) g₁) *
        (yElem F * aeval (yElem F ^ 2) f₂ + xElem F * aeval (yElem F ^ 2) g₂)
      = yElem F ^ 2 * aeval (yElem F ^ 2) f₁ * aeval (yElem F ^ 2) f₂ +
          xElem F ^ 2 * aeval (yElem F ^ 2) g₁ * aeval (yElem F ^ 2) g₂ +
          xElem F * yElem F *
            (aeval (yElem F ^ 2) f₁ * aeval (yElem F ^ 2) g₂ +
              aeval (yElem F ^ 2) g₁ * aeval (yElem F ^ 2) f₂) := by ring
    _ = _ := by rw [xElem_sq]; ring

/-- Unique representation in $M$: $y f(y^2) + x g(y^2) = 0$ if and only if $f = 0$ and $g = 0$. -/
@[simp]
theorem yElem_mul_aeval_yElem_sq_add_xElem_mul_eq_zero_iff {f g : F[X]} :
    yElem F * aeval (yElem F ^ 2) f + xElem F * aeval (yElem F ^ 2) g = 0 ↔
      f = 0 ∧ g = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hf, hg⟩ ↦ by simp [hf, hg]⟩
  have h1 :
      aeval (yElem F) (X * expand F 2 f) +
        xElem F * aeval (yElem F) (expand F 2 g) = 0 := by
    rw [map_mul, aeval_X, ← aeval_yElem_sq_eq_aeval_expand, ← aeval_yElem_sq_eq_aeval_expand]
    exact h
  obtain ⟨hf0, hg0⟩ := (aeval_yElem_add_xElem_mul_eq_zero_iff F).mp h1
  refine ⟨?_, (expand_eq_zero zero_lt_two).mp hg0⟩
  have hf_exp : expand F 2 f = 0 := by
    ext n
    have hc := congrArg (fun r : F[X] ↦ r.coeff (n + 1)) hf0
    simpa [coeff_X_mul] using hc
  exact (expand_eq_zero zero_lt_two).mp hf_exp

/-- Over any integral domain $F$ (in particular, over any field $F$), $M = x A + y A$ is not a
cyclic $A$-module: no element $m \in \Gamma$ generates $M$ as an $A$-submodule. -/
theorem not_isPrincipal_oddCurveModule [IsDomain F] :
    ¬ (oddCurveModule F).IsPrincipal := by
  rintro ⟨m, hm⟩
  have hx : xElem F ∈ Submodule.span ↥(evenCurveSubalg F) {m} :=
    hm ▸ xElem_mem_oddCurveModule F
  have hy : yElem F ∈ Submodule.span ↥(evenCurveSubalg F) {m} :=
    hm ▸ yElem_mem_oddCurveModule F
  have hm_mem : m ∈ oddCurveModule F := by
    rw [hm]
    exact Submodule.subset_span (Set.mem_singleton m)
  obtain ⟨f, g, rfl⟩ := (mem_oddCurveModule_iff_polynomial F m).mp hm_mem
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨p₁, q₁, hp₁q₁⟩ := (mem_evenCurveSubalg_iff F a.1).mp a.2
  obtain ⟨p₂, q₂, hp₂q₂⟩ := (mem_evenCurveSubalg_iff F b.1).mp b.2
  have hx_eq :
      p₁ * f + (1 - X ^ 2) * q₁ * g = 0 ∧ p₁ * g + X * q₁ * f = 1 := by
    have ha_eq :
        yElem F * aeval (yElem F ^ 2) (p₁ * f + (1 - X ^ 2) * q₁ * g) +
          xElem F * aeval (yElem F ^ 2) (p₁ * g + X * q₁ * f - 1) = 0 := by
      have ha' : (a : CurveAlg F) * (yElem F * aeval (yElem F ^ 2) f +
          xElem F * aeval (yElem F ^ 2) g) = xElem F := by
        simpa [Algebra.smul_def] using ha
      rw [hp₁q₁] at ha'
      have hexp :
          (aeval (yElem F ^ 2) p₁ + xElem F * yElem F * aeval (yElem F ^ 2) q₁) *
              (yElem F * aeval (yElem F ^ 2) f + xElem F * aeval (yElem F ^ 2) g) =
            yElem F * (aeval (yElem F ^ 2) p₁ * aeval (yElem F ^ 2) f +
                xElem F ^ 2 * aeval (yElem F ^ 2) q₁ * aeval (yElem F ^ 2) g) +
              xElem F * (aeval (yElem F ^ 2) p₁ * aeval (yElem F ^ 2) g +
                yElem F ^ 2 * aeval (yElem F ^ 2) q₁ * aeval (yElem F ^ 2) f) := by ring
      rw [xElem_sq] at hexp
      simp only [map_sub, map_add, map_mul, map_one, map_pow, aeval_X]
      linear_combination (hexp.symm.trans ha')
    have h0 := (yElem_mul_aeval_yElem_sq_add_xElem_mul_eq_zero_iff F).mp ha_eq
    exact ⟨h0.1, sub_eq_zero.mp h0.2⟩
  have hy_eq :
      p₂ * f + (1 - X ^ 2) * q₂ * g = 1 ∧ p₂ * g + X * q₂ * f = 0 := by
    have hb_eq :
        yElem F * aeval (yElem F ^ 2) (p₂ * f + (1 - X ^ 2) * q₂ * g - 1) +
          xElem F * aeval (yElem F ^ 2) (p₂ * g + X * q₂ * f) = 0 := by
      have hb' : (b : CurveAlg F) * (yElem F * aeval (yElem F ^ 2) f +
          xElem F * aeval (yElem F ^ 2) g) = yElem F := by
        simpa [Algebra.smul_def] using hb
      rw [hp₂q₂] at hb'
      have hexp :
          (aeval (yElem F ^ 2) p₂ + xElem F * yElem F * aeval (yElem F ^ 2) q₂) *
              (yElem F * aeval (yElem F ^ 2) f + xElem F * aeval (yElem F ^ 2) g) =
            yElem F * (aeval (yElem F ^ 2) p₂ * aeval (yElem F ^ 2) f +
                xElem F ^ 2 * aeval (yElem F ^ 2) q₂ * aeval (yElem F ^ 2) g) +
              xElem F * (aeval (yElem F ^ 2) p₂ * aeval (yElem F ^ 2) g +
                yElem F ^ 2 * aeval (yElem F ^ 2) q₂ * aeval (yElem F ^ 2) f) := by ring
      rw [xElem_sq] at hexp
      simp only [map_sub, map_add, map_mul, map_one, map_pow, aeval_X]
      linear_combination (hexp.symm.trans hb')
    have h0 := (yElem_mul_aeval_yElem_sq_add_xElem_mul_eq_zero_iff F).mp hb_eq
    exact ⟨sub_eq_zero.mp h0.1, h0.2⟩
  let normM : F[X] := X * f ^ 2 - (1 - X ^ 2) * g ^ 2
  have hdvd1 : normM ∣ -(1 - X ^ 2) := by
    refine ⟨p₁ ^ 2 - X * (1 - X ^ 2) * q₁ ^ 2, ?_⟩
    have hkey :
        (X * f ^ 2 - (1 - X ^ 2) * g ^ 2) * (p₁ ^ 2 - X * (1 - X ^ 2) * q₁ ^ 2) =
          X * (p₁ * f + (1 - X ^ 2) * q₁ * g) ^ 2 -
            (1 - X ^ 2) * (p₁ * g + X * q₁ * f) ^ 2 := by ring
    change -(1 - X ^ 2) = normM * (p₁ ^ 2 - X * (1 - X ^ 2) * q₁ ^ 2)
    rw [show normM = X * f ^ 2 - (1 - X ^ 2) * g ^ 2 from rfl, hkey, hx_eq.1, hx_eq.2]
    ring
  have hdvd2 : normM ∣ X := by
    refine ⟨p₂ ^ 2 - X * (1 - X ^ 2) * q₂ ^ 2, ?_⟩
    have hkey :
        (X * f ^ 2 - (1 - X ^ 2) * g ^ 2) * (p₂ ^ 2 - X * (1 - X ^ 2) * q₂ ^ 2) =
          X * (p₂ * f + (1 - X ^ 2) * q₂ * g) ^ 2 -
            (1 - X ^ 2) * (p₂ * g + X * q₂ * f) ^ 2 := by ring
    change X = normM * (p₂ ^ 2 - X * (1 - X ^ 2) * q₂ ^ 2)
    rw [show normM = X * f ^ 2 - (1 - X ^ 2) * g ^ 2 from rfl, hkey, hy_eq.1, hy_eq.2]
    ring
  have hunit : IsUnit normM := by
    have hbez : normM ∣ 1 := by
      have h1 : (1 : F[X]) = X * X + (-(1 : F[X])) * (-(1 - X ^ 2)) := by ring
      rw [h1]
      exact dvd_add (dvd_mul_of_dvd_right hdvd2 X) (dvd_mul_of_dvd_right hdvd1 (-1))
    exact isUnit_of_dvd_one hbez
  obtain ⟨c, _, hnorm_eq⟩ := Polynomial.isUnit_iff.mp hunit
  have hdeg_pos : 0 < normM.natDegree := by
    by_cases hf0 : f = 0
    · have hg0 : g ≠ 0 := by
        intro hg0
        rw [hf0, hg0] at hx_eq
        simp at hx_eq
      have h1x2_ne : (1 - X ^ 2 : F[X]) ≠ 0 := by
        intro h0
        have hc := congrArg (fun r : F[X] ↦ r.coeff 0) h0
        simp at hc
      have hdeg1x2 : (1 - X ^ 2 : F[X]).natDegree = 2 := by
        rw [sub_eq_add_neg, add_comm, natDegree_add_eq_left_of_natDegree_lt] <;> simp
      have hnorm_g : normM = -((1 - X ^ 2) * g ^ 2) := by
        simp [normM, hf0]
      rw [hnorm_g, natDegree_neg, natDegree_mul h1x2_ne (pow_ne_zero 2 hg0), hdeg1x2]
      omega
    · by_cases hg0 : g = 0
      · have hnorm_f : normM = X * f ^ 2 := by simp [normM, hg0]
        rw [hnorm_f, natDegree_mul X_ne_zero (pow_ne_zero 2 hf0), natDegree_X]
        omega
      · have h1x2_ne : (1 - X ^ 2 : F[X]) ≠ 0 := by
          intro h0
          have hc := congrArg (fun r : F[X] ↦ r.coeff 0) h0
          simp at hc
        have hdeg1x2 : (1 - X ^ 2 : F[X]).natDegree = 2 := by
          rw [sub_eq_add_neg, add_comm, natDegree_add_eq_left_of_natDegree_lt] <;> simp
        have hdeg_lhs : (X * f ^ 2).natDegree = 1 + 2 * f.natDegree := by
          rw [natDegree_mul X_ne_zero (pow_ne_zero 2 hf0), natDegree_X, sq, natDegree_mul hf0 hf0]
          omega
        have hdeg_rhs : ((1 - X ^ 2) * g ^ 2).natDegree = 2 + 2 * g.natDegree := by
          rw [natDegree_mul h1x2_ne (pow_ne_zero 2 hg0), hdeg1x2, sq, natDegree_mul hg0 hg0]
          omega
        have hne_deg : (X * f ^ 2).natDegree ≠ (-((1 - X ^ 2) * g ^ 2)).natDegree := by
          rw [natDegree_neg, hdeg_lhs, hdeg_rhs]
          omega
        have hnorm_add : normM = X * f ^ 2 + (-((1 - X ^ 2) * g ^ 2)) := sub_eq_add_neg _ _
        rw [hnorm_add]
        rcases lt_or_gt_of_ne hne_deg with hlt | hgt
        · rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_neg, hdeg_rhs]
          omega
        · rw [natDegree_add_eq_left_of_natDegree_lt hgt, hdeg_lhs]
          omega
  rw [← hnorm_eq, natDegree_C] at hdeg_pos
  exact Nat.lt_irrefl 0 hdeg_pos

/-- Direct quantifier formulation: no element $m \in \Gamma$ spans $M$ over $A$. -/
theorem not_exists_span_singleton_oddCurveModule [IsDomain F] :
    ¬ ∃ m : CurveAlg F, Submodule.span ↥(evenCurveSubalg F) {m} = oddCurveModule F := by
  rintro ⟨m, hm⟩
  exact not_isPrincipal_oddCurveModule (F := F) ⟨m, hm.symm⟩

/-- Bundled-module formulation of Proposition 3: the $A$-module `↥(oddCurveModule F)` is not
cyclic (`¬ (⊤ : Submodule ↥(evenCurveSubalg F) ↥(oddCurveModule F)).IsPrincipal`). -/
theorem not_isPrincipal_top_oddCurveModule [IsDomain F] :
    ¬ (⊤ : Submodule ↥(evenCurveSubalg F) ↥(oddCurveModule F)).IsPrincipal := by
  rintro ⟨z, hz⟩
  refine not_exists_span_singleton_oddCurveModule (F := F) ⟨(z : CurveAlg F), ?_⟩
  have hmap := congrArg (Submodule.map (oddCurveModule F).subtype) hz
  simpa [Submodule.map_span] using hmap.symm

/-- Over any integral domain $F$, the odd $A$-module $M = x A + y A$ is not free. -/
theorem not_free_oddCurveModule [IsDomain F] :
    ¬ Module.Free ↥(evenCurveSubalg F) ↥(oddCurveModule F) := by
  intro hfree
  let ι := Module.Free.ChooseBasisIndex ↥(evenCurveSubalg F) ↥(oddCurveModule F)
  let b := Module.Free.chooseBasis ↥(evenCurveSubalg F) ↥(oddCurveModule F)
  have hne_empty : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hsub : Subsingleton ↥(oddCurveModule F) := b.repr.toEquiv.subsingleton
    have hx0 : (⟨xElem F, xElem_mem_oddCurveModule F⟩ : ↥(oddCurveModule F)) = 0 :=
      Subsingleton.elim _ _
    exact xElem_ne_zero F (congrArg Subtype.val hx0)
  obtain ⟨i₀⟩ := hne_empty
  have huniq : ∀ i₁ : ι, i₁ = i₀ := by
    intro i₁
    by_contra hne
    let m₀ : CurveAlg F := (b i₀ : CurveAlg F)
    let m₁ : CurveAlg F := (b i₁ : CurveAlg F)
    have hmul0 :
        ∀ u ∈ oddCurveModule F, m₀ * u ∈ evenCurveSubalg F :=
      fun u hu ↦ oddCurveModule_mul_mem_evenCurveSubalg F (b i₀).2 hu
    have hmul1 :
        ∀ u ∈ oddCurveModule F, m₁ * u ∈ evenCurveSubalg F :=
      fun u hu ↦ oddCurveModule_mul_mem_evenCurveSubalg F (b i₁).2 hu
    have kill_left :
        ∀ (u : CurveAlg F) (hu : u ∈ oddCurveModule F), m₀ * u = 0 := by
      intro u hu
      let ax₀ : ↥(evenCurveSubalg F) := ⟨m₁ * u, hmul1 u hu⟩
      let ax₁ : ↥(evenCurveSubalg F) := ⟨m₀ * u, hmul0 u hu⟩
      have hlin : ax₀ • b i₀ - ax₁ • b i₁ = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sub, SetLike.val_smul, SetLike.val_smul,
          Algebra.smul_def, Algebra.smul_def, Submodule.coe_zero]
        change (m₁ * u) * m₀ - (m₀ * u) * m₁ = 0
        ring
      have hrep := congrArg (fun z ↦ (b.repr z) i₁) hlin
      simp only [map_sub, map_smul, map_zero, Finsupp.coe_sub, Finsupp.coe_smul,
        Finsupp.coe_zero, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
        b.repr_self, smul_eq_mul] at hrep
      rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_same, mul_zero,
        mul_one, zero_sub, neg_eq_zero] at hrep
      exact congrArg Subtype.val hrep
    have hm0x : m₀ * xElem F = 0 := kill_left (xElem F) (xElem_mem_oddCurveModule F)
    have hm0y : m₀ * yElem F = 0 := kill_left (yElem F) (yElem_mem_oddCurveModule F)
    have hm0_zero : b i₀ = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_zero]
      calc
        m₀ = m₀ * (xElem F ^ 2 + yElem F ^ 4) := by
          rw [xElem_sq_add_yElem_pow_four F, mul_one]
        _ = (m₀ * xElem F) * xElem F + (m₀ * yElem F) * yElem F ^ 3 := by ring
        _ = 0 := by rw [hm0x, hm0y]; ring
    exact b.ne_zero i₀ hm0_zero
  have htop :
      (⊤ : Submodule ↥(evenCurveSubalg F) ↥(oddCurveModule F)) =
        Submodule.span ↥(evenCurveSubalg F) {b i₀} := by
    have hrange : Set.range b = {b i₀} := by
      ext z
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        rw [huniq i]
      · rintro rfl
        exact ⟨i₀, rfl⟩
    rw [← b.span_eq, hrange]
  exact not_isPrincipal_top_oddCurveModule (F := F) ⟨⟨b i₀, htop⟩⟩

/-- First dual coordinate $A$-linear form $M \to A$, sending $m \mapsto x m$. -/
noncomputable def oddCurveCoordX :
    ↥(oddCurveModule F) →ₗ[↥(evenCurveSubalg F)] ↥(evenCurveSubalg F) where
  toFun m :=
    ⟨xElem F * m.1,
      oddCurveModule_mul_mem_evenCurveSubalg F (xElem_mem_oddCurveModule F) m.2⟩
  map_add' m₁ m₂ := Subtype.ext (by
    simp only [Submodule.coe_add, Subalgebra.coe_add, mul_add])
  map_smul' a m := Subtype.ext (by
    change xElem F * (a.1 * m.1) = a.1 * (xElem F * m.1)
    ring)

/-- Definitional unfolding of `oddCurveCoordX` on elements of $M$. -/
theorem oddCurveCoordX_def (m : ↥(oddCurveModule F)) :
    oddCurveCoordX F m =
      ⟨xElem F * m.1,
        oddCurveModule_mul_mem_evenCurveSubalg F (xElem_mem_oddCurveModule F) m.2⟩ := by
  rfl

/-- Coercion formula for `oddCurveCoordX`: $(x \cdot m : \Gamma) = x m$. -/
@[simp, grind =]
theorem coe_oddCurveCoordX_apply (m : ↥(oddCurveModule F)) :
    (oddCurveCoordX F m : CurveAlg F) = xElem F * (m : CurveAlg F) := by
  rfl

/-- Second dual coordinate $A$-linear form $M \to A$, sending $m \mapsto y^3 m = y^2 (y m)$. -/
noncomputable def oddCurveCoordY :
    ↥(oddCurveModule F) →ₗ[↥(evenCurveSubalg F)] ↥(evenCurveSubalg F) where
  toFun m :=
    ⟨yElem F ^ 2, yElem_sq_mem_evenCurveSubalg F⟩ *
      ⟨yElem F * m.1,
        oddCurveModule_mul_mem_evenCurveSubalg F (yElem_mem_oddCurveModule F) m.2⟩
  map_add' m₁ m₂ := Subtype.ext (by
    simp only [Submodule.coe_add, Subalgebra.coe_add, Subalgebra.coe_mul]
    ring)
  map_smul' a m := Subtype.ext (by
    change yElem F ^ 2 * (yElem F * (a.1 * m.1)) = a.1 * (yElem F ^ 2 * (yElem F * m.1))
    ring)

/-- Definitional unfolding of `oddCurveCoordY` on elements of $M$. -/
theorem oddCurveCoordY_def (m : ↥(oddCurveModule F)) :
    oddCurveCoordY F m =
      ⟨yElem F ^ 2, yElem_sq_mem_evenCurveSubalg F⟩ *
        ⟨yElem F * m.1,
          oddCurveModule_mul_mem_evenCurveSubalg F (yElem_mem_oddCurveModule F) m.2⟩ := by
  rfl

/-- Coercion formula for `oddCurveCoordY`: $(y^3 \cdot m : \Gamma) = y^3 m$. -/
@[simp, grind =]
theorem coe_oddCurveCoordY_apply (m : ↥(oddCurveModule F)) :
    (oddCurveCoordY F m : CurveAlg F) = yElem F ^ 3 * (m : CurveAlg F) := by
  rw [oddCurveCoordY_def, Subalgebra.coe_mul]
  change yElem F ^ 2 * (yElem F * (m : CurveAlg F)) = yElem F ^ 3 * (m : CurveAlg F)
  ring

/-- Dual-basis reconstruction identity on $M$: every $m \in M$ satisfies
$(x m) \cdot x + (y^3 m) \cdot y = (x^2 + y^4) m = m$. -/
theorem oddCurveCoordX_smul_add_oddCurveCoordY_smul (m : ↥(oddCurveModule F)) :
    oddCurveCoordX F m • (⟨xElem F, xElem_mem_oddCurveModule F⟩ : ↥(oddCurveModule F)) +
      oddCurveCoordY F m • ⟨yElem F, yElem_mem_oddCurveModule F⟩ = m := by
  apply Subtype.ext
  rw [Submodule.coe_add, SetLike.val_smul, SetLike.val_smul, Algebra.smul_def, Algebra.smul_def]
  change (oddCurveCoordX F m : CurveAlg F) * xElem F +
    (oddCurveCoordY F m : CurveAlg F) * yElem F = (m : CurveAlg F)
  rw [coe_oddCurveCoordX_apply, coe_oddCurveCoordY_apply]
  calc
    xElem F * (m : CurveAlg F) * xElem F + yElem F ^ 3 * (m : CurveAlg F) * yElem F
      = (xElem F ^ 2 + yElem F ^ 4) * (m : CurveAlg F) := by ring
    _ = (m : CurveAlg F) := by rw [xElem_sq_add_yElem_pow_four F, one_mul]

/-- The odd submodule $M = x A + y A$ is finitely generated as an $A$-module over any commutative
base ring $F$. -/
instance instModuleFiniteOddCurveModule :
    Module.Finite ↥(evenCurveSubalg F) ↥(oddCurveModule F) :=
  Module.Finite.of_fg
    (by
      rw [oddCurveModule_def]
      exact Submodule.fg_span ((Set.finite_singleton (yElem F)).insert (xElem F)))

/-- The odd submodule $M = x A + y A$ is a projective $A$-module over any commutative base ring
$F$, realized as a direct summand of $A \times A$ via the dual-basis splitting
$m \mapsto (x m, y^3 m)$ and $(a, b) \mapsto a x + b y$. -/
instance instModuleProjectiveOddCurveModule :
    Module.Projective ↥(evenCurveSubalg F) ↥(oddCurveModule F) := by
  let ret :
      (↥(evenCurveSubalg F) × ↥(evenCurveSubalg F)) →ₗ[↥(evenCurveSubalg F)]
        ↥(oddCurveModule F) :=
    { toFun := fun ab ↦
        ab.1 • ⟨xElem F, xElem_mem_oddCurveModule F⟩ +
          ab.2 • ⟨yElem F, yElem_mem_oddCurveModule F⟩
      map_add' := fun ab₁ ab₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel
      map_smul' := fun c ab ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, mul_smul,
          smul_eq_mul] }
  exact Module.Projective.of_split
    ((oddCurveCoordX F).prod (oddCurveCoordY F))
    ret
    (LinearMap.ext fun m ↦ oddCurveCoordX_smul_add_oddCurveCoordY_smul F m)

end OddModule

/-! ### Derivations `D₁₁`, `D₁₂`, `D₂₂`, `Δ`-simplicity of `A`, and unit generation -/

section DeltaSimplicity

section DeltaDefs

variable (F : Type*) [CommRing F]

/-- The derivation $D_{11} = (1 - y^4) D = x^2 D$ on $A$. -/
noncomputable def deriv11 : Derivation F ↥(evenCurveSubalg F) ↥(evenCurveSubalg F) :=
  (⟨1 - yElem F ^ 4, one_sub_yElem_pow_four_mem_evenCurveSubalg F⟩ :
      ↥(evenCurveSubalg F)) • subalgDeriv F

/-- The derivation $D_{12} = x y D$ on $A$. -/
noncomputable def deriv12 : Derivation F ↥(evenCurveSubalg F) ↥(evenCurveSubalg F) :=
  (⟨xElem F * yElem F, xElem_mul_yElem_mem_evenCurveSubalg F⟩ :
      ↥(evenCurveSubalg F)) • subalgDeriv F

/-- The derivation $D_{22} = y^2 D$ on $A$. -/
noncomputable def deriv22 : Derivation F ↥(evenCurveSubalg F) ↥(evenCurveSubalg F) :=
  (⟨yElem F ^ 2, yElem_sq_mem_evenCurveSubalg F⟩ :
      ↥(evenCurveSubalg F)) • subalgDeriv F

/-- The set of three derivations $\Delta = \{D_{11}, D_{12}, D_{22}\}$ on $A$. -/
noncomputable def deltaSet : Set (Derivation F ↥(evenCurveSubalg F) ↥(evenCurveSubalg F)) :=
  {deriv11 F, deriv12 F, deriv22 F}

/-- Definitional unfolding of `deriv11`. -/
theorem deriv11_def :
    deriv11 F =
      (⟨1 - yElem F ^ 4, one_sub_yElem_pow_four_mem_evenCurveSubalg F⟩ :
        ↥(evenCurveSubalg F)) • subalgDeriv F := by rfl

/-- Definitional unfolding of `deriv12`. -/
theorem deriv12_def :
    deriv12 F =
      (⟨xElem F * yElem F, xElem_mul_yElem_mem_evenCurveSubalg F⟩ :
        ↥(evenCurveSubalg F)) • subalgDeriv F := by rfl

/-- Definitional unfolding of `deriv22`. -/
theorem deriv22_def :
    deriv22 F =
      (⟨yElem F ^ 2, yElem_sq_mem_evenCurveSubalg F⟩ :
        ↥(evenCurveSubalg F)) • subalgDeriv F := by rfl

/-- Coercion formula for `deriv11`: $D_{11}(a) = (1 - y^4) D(a)$. -/
@[simp, grind =]
theorem coe_deriv11_apply (a : ↥(evenCurveSubalg F)) :
    (deriv11 F a : CurveAlg F) = (1 - yElem F ^ 4) * curveDeriv F a.1 := by
  simp [deriv11]

/-- Coercion formula for `deriv12`: $D_{12}(a) = x y D(a)$. -/
@[simp, grind =]
theorem coe_deriv12_apply (a : ↥(evenCurveSubalg F)) :
    (deriv12 F a : CurveAlg F) = xElem F * yElem F * curveDeriv F a.1 := by
  simp [deriv12]

/-- Coercion formula for `deriv22`: $D_{22}(a) = y^2 D(a)$. -/
@[simp, grind =]
theorem coe_deriv22_apply (a : ↥(evenCurveSubalg F)) :
    (deriv22 F a : CurveAlg F) = yElem F ^ 2 * curveDeriv F a.1 := by
  simp [deriv22]

/-- Decomposition of $D$ on $A$ in terms of $\Delta$: $D = D_{11} + y^2 D_{22}$. -/
theorem subalgDeriv_eq_deriv11_add_y_sq_deriv22 :
    subalgDeriv F =
      deriv11 F +
        (⟨yElem F ^ 2, yElem_sq_mem_evenCurveSubalg F⟩ :
          ↥(evenCurveSubalg F)) • deriv22 F := by
  ext a : 1
  apply Subtype.ext
  rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Subalgebra.coe_add, Subalgebra.coe_mul, coe_subalgDeriv_apply, coe_deriv11_apply,
    coe_deriv22_apply]
  ring

private lemma coe_nsmul_evenCurveSubalg' (n : ℕ)
    (a : ↥(evenCurveSubalg F)) :
    ((n • a : ↥(evenCurveSubalg F)) : CurveAlg F) = (n : CurveAlg F) * a := by
  rw [nsmul_eq_mul, Subalgebra.coe_mul]
  exact congrArg (· * (a : CurveAlg F)) (map_natCast (evenCurveSubalg F).val n)

/-- Explicit integer-coefficient combination expressing $4 \cdot 1_A$ in terms of $\Delta(A)$:
$4 = 2 y^2 D_{22}(x y) - 4 D_{11}(x y) - 9 y^2 D_{12}(y^2)$. -/
theorem four_eq_deltaSet_comb :
    (4 : ↥(evenCurveSubalg F)) =
      2 • (⟨yElem F ^ 2, yElem_sq_mem_evenCurveSubalg F⟩ *
          deriv22 F ⟨xElem F * yElem F, xElem_mul_yElem_mem_evenCurveSubalg F⟩) -
        4 • deriv11 F ⟨xElem F * yElem F, xElem_mul_yElem_mem_evenCurveSubalg F⟩ -
        9 • (⟨yElem F ^ 2, yElem_sq_mem_evenCurveSubalg F⟩ *
          deriv12 F ⟨yElem F ^ 2, yElem_sq_mem_evenCurveSubalg F⟩) := by
  apply Subtype.ext
  rw [Subalgebra.coe_sub, Subalgebra.coe_sub, coe_nsmul_evenCurveSubalg',
    coe_nsmul_evenCurveSubalg', coe_nsmul_evenCurveSubalg', Subalgebra.coe_mul,
    Subalgebra.coe_mul, coe_deriv22_apply, coe_deriv11_apply, coe_deriv12_apply,
    curveDeriv_xElem_mul_yElem, curveDeriv_yElem_sq]
  have h4 : ((4 : ↥(evenCurveSubalg F)) : CurveAlg F) = 4 := rfl
  rw [h4]
  simp only [Nat.cast_ofNat]
  calc
    (4 : CurveAlg F)
      = 2 * (yElem F ^ 2 * (yElem F ^ 2 * (3 * yElem F ^ 4 - 1))) -
          4 * ((1 - yElem F ^ 4) * (3 * yElem F ^ 4 - 1)) +
          18 * yElem F ^ 4 * xElem F ^ 2 := by
        rw [xElem_sq]; ring
    _ = _ := by ring

end DeltaDefs

/-- A ring $R$ is $\Delta$-differentially simple with respect to a set of derivations $\Delta$ if
$R$ is nontrivial and every ideal $I \subseteq R$ preserved by all $d \in \Delta$ is either
`(0)` or `R`. -/
def IsSetSimpleDifferentialRing {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
    (Δ : Set (Derivation R A A)) : Prop :=
  Nontrivial A ∧ ∀ I : Ideal A, (∀ d ∈ Δ, I.IsDifferential d) → I = ⊥ ∨ I = ⊤

/-- Unfolding lemma for `IsSetSimpleDifferentialRing`. -/
theorem isSetSimpleDifferentialRing_iff {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
    (Δ : Set (Derivation R A A)) :
    IsSetSimpleDifferentialRing Δ ↔
      Nontrivial A ∧ ∀ I : Ideal A, (∀ d ∈ Δ, I.IsDifferential d) → I = ⊥ ∨ I = ⊤ :=
  Iff.rfl

/-- Over any field $F$ of characteristic zero, the even subalgebra
$A = F\langle 1, y^2, x y \rangle$ is $\Delta$-differentially simple for
$\Delta = \{D_{11}, D_{12}, D_{22}\}$. -/
theorem isSetSimpleDifferentialRing_deltaSet (F : Type*) [Field F] [CharZero F] :
    IsSetSimpleDifferentialRing (deltaSet F) := by
  refine ⟨inferInstance, fun I hI ↦ ?_⟩
  have hD : I.IsDifferential (subalgDeriv F) := by
    intro a ha
    rw [subalgDeriv_eq_deriv11_add_y_sq_deriv22 F]
    have h11 : deriv11 F a ∈ I :=
      hI (deriv11 F) (Set.mem_insert _ _) ha
    have h22 : deriv22 F a ∈ I :=
      hI (deriv22 F)
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) ha
    exact I.add_mem h11 (I.mul_mem_left _ h22)
  have hsim := isSimpleDifferentialRing_subalgDeriv F
  rw [Derivation.isSimpleDifferentialRing_iff] at hsim
  exact hsim.2 hD

/-- Over any field $F$ with $\mathrm{char}(F) \ne 2$, $1 \in A$ is an $A$-linear combination of
values of $D_{11}$, $D_{12}$, and $D_{22}$ on $A$. -/
theorem one_eq_linear_comb_delta (F : Type*) [Field F] [NeZero (2 : F)] :
    ∃ a₁ a₂ a₃ b₁ b₂ b₃ : ↥(evenCurveSubalg F),
      (1 : ↥(evenCurveSubalg F)) =
        a₁ * deriv11 F b₁ + a₂ * deriv12 F b₂ + a₃ * deriv22 F b₃ := by
  have hc4 : (4 : F) ≠ 0 := by
    have h2 : (2 : F) ≠ 0 := NeZero.ne 2
    have h4_eq2 : (4 : F) = 2 * 2 := by norm_num
    rw [h4_eq2]
    exact mul_ne_zero h2 h2
  let inv4 : ↥(evenCurveSubalg F) := algebraMap F ↥(evenCurveSubalg F) (4 : F)⁻¹
  let ySq : ↥(evenCurveSubalg F) := ⟨yElem F ^ 2, yElem_sq_mem_evenCurveSubalg F⟩
  let xySub : ↥(evenCurveSubalg F) := ⟨xElem F * yElem F, xElem_mul_yElem_mem_evenCurveSubalg F⟩
  refine ⟨-(4 : ↥(evenCurveSubalg F)) * inv4, -(9 : ↥(evenCurveSubalg F)) * inv4 * ySq,
    (2 : ↥(evenCurveSubalg F)) * inv4 * ySq, xySub, ySq, xySub, ?_⟩
  have h14 : (4 : ↥(evenCurveSubalg F)) * inv4 = 1 := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_one]
    change (4 : CurveAlg F) * algebraMap F (CurveAlg F) (4 : F)⁻¹ = 1
    have h4F : (4 : CurveAlg F) = algebraMap F (CurveAlg F) 4 := by
      rw [map_ofNat]
    rw [h4F, ← map_mul, mul_inv_cancel₀ hc4, map_one]
  have h4 := four_eq_deltaSet_comb F
  have h4' :
      (4 : ↥(evenCurveSubalg F)) =
        2 * (ySq * deriv22 F xySub) - 4 * deriv11 F xySub - 9 * (ySq * deriv12 F ySq) := by
    simpa [ySq, xySub, nsmul_eq_mul] using h4
  calc
    (1 : ↥(evenCurveSubalg F))
      = (4 : ↥(evenCurveSubalg F)) * inv4 := h14.symm
    _ = (2 * (ySq * deriv22 F xySub) - 4 * deriv11 F xySub -
          9 * (ySq * deriv12 F ySq)) * inv4 := by rw [← h4']
    _ = _ := by ring

/-- Over any field $F$ with $\mathrm{char}(F) \ne 2$ (in particular, $\mathrm{char}(F) = 0$),
$1 \in A$ lies in the $A$-ideal generated by $D_{11}(A) \cup D_{12}(A) \cup D_{22}(A)$, so
$\sum_{d \in \Delta} A d(A) = A$. -/
theorem span_deltaSet_range_eq_top (F : Type*) [Field F] [NeZero (2 : F)] :
    Submodule.span ↥(evenCurveSubalg F)
        {u | ∃ d ∈ deltaSet F, ∃ a : ↥(evenCurveSubalg F), d a = u} = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  rw [← mul_one x, ← smul_eq_mul]
  refine Submodule.smul_mem _ x ?_
  obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, h1⟩ := one_eq_linear_comb_delta F
  rw [h1]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · refine Submodule.smul_mem _ a₁ (Submodule.subset_span ?_)
    exact ⟨deriv11 F, Set.mem_insert _ _, b₁, rfl⟩
  · refine Submodule.smul_mem _ a₂ (Submodule.subset_span ?_)
    exact ⟨deriv12 F, Set.mem_insert_of_mem _ (Set.mem_insert _ _), b₂, rfl⟩
  · refine Submodule.smul_mem _ a₃ (Submodule.subset_span ?_)
    exact ⟨deriv22 F,
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)), b₃, rfl⟩

end DeltaSimplicity

end Papers.arxiv_1007_2772
