module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Najman, "The Diophantine equation
   $x^4\pm y^4=iz^2$ in Gaussian integers", arXiv:1005.1528 (v1),
   https://arxiv.org/abs/1005.1528v1. Original paper copyright (c) 2010 the author(s), licensed
   under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
public import Papers.arxiv_1005_1528.Definitions

import PaperLib.AlgebraicGeometry.EllipticCurve.ConstantJ
import PaperLib.NumberTheory.EllipticCurve.TorsionIntegralPoints.Denominator
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic.IntervalCases
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion

/-!
# Ranks and Torsion Groups of $E_+ : y^2 = x^3 + x$ and $E_- : y^2 = x^3 - x$ over $\mathbb{Q}(i)$

This module establishes the two arithmetic/elliptic-curve pillars used in `main.tex` Sections 2
and 3 (`E₊ : y^2 = x^3 + x` and `E₋ : y^2 = x^3 - x` over $\mathbb{Q}(i)$), proved completely in
standard Lean axioms:

1. **Every point of $E_+(\mathbb{Q}(i))$ and $E_-(\mathbb{Q}(i))$ has order dividing $4$**
   (in particular, both curves have Mordell–Weil rank $0$ over $\mathbb{Q}(i)$):
   * Over $\mathbb{Q}$, Fermat's descent for $a^4 + b^4 = c^2$ (`not_fermat_42` from Mathlib)
     and $a^4 - b^4 = c^2$ with $a b c \ne 0$ (`not_fermat_sub_42`, proved here via Pythagorean
     triple descent) show that $E_+(\mathbb{Q}) = E_+(\mathbb{Q})[2]$ and
     $E_-(\mathbb{Q}) = E_-(\mathbb{Q})[2]$, i.e., `2 • Q = 0` for all $Q \in E_\pm(\mathbb{Q})$.
   * Over $\mathbb{Q}(i)$, complex conjugation $\sigma = \mathtt{qiConj}$ induces an additive
     automorphism `P ↦ σ(P)` of $E_\pm(\mathbb{Q}(i))$, while CM scaling
     $\varphi(x, y) = (-x, i y)$ (`shortCurveZeroRightAut`) satisfies $\sigma(\varphi(P)) =
     -\varphi(\sigma(P))$. Thus both $P + \sigma(P)$ and $\varphi(P - \sigma(P))$ are fixed by
     $\sigma$, descend to $E_\pm(\mathbb{Q})$, and are therefore annihilated by $2$. Combining
     $2 P + 2 \sigma(P) = 0$ and $2 P - 2 \sigma(P) = 0$ yields $4 \cdot P = 0$ for every
     $P \in E_\pm(\mathbb{Q}(i))$.

2. **Exact torsion groups**:
   * Every point $P \in E_+(\mathbb{Q}(i))$ satisfies `4 • P = 0`, hence is torsion. Checking the
     doubling equation shows no point has order $4$, forcing
     `E₊(Qi) = {0, (0, 0), (iQi, 0), (-iQi, 0)} ≃+ ZMod 2 × ZMod 2`.
   * Checking the doubling equation on $E_- : y^2 = x^3 - x$ over $\mathbb{Q}(i)$ yields the
     eight points `{0, (0, 0), (1, 0), (-1, 0), (iQi, ±(1 - iQi)), (-iQi, ±(1 + iQi))} ≃+
     ZMod 2 × ZMod 4`.

## Main declarations

* `Papers.arxiv_1005_1528.not_fermat_sub_42`: Fermat's descent theorem that `a^4 - b^4 = c^2`
  has no integer solutions with `a ≠ 0`, `b ≠ 0`, `c ≠ 0`.
* `Papers.arxiv_1005_1528.two_nsmul_eq_zero_curvePlus_rat`,
  `Papers.arxiv_1005_1528.two_nsmul_eq_zero_curveMinus_rat`: every rational point of `E₊(ℚ)` and
  `E₋(ℚ)` has order dividing `2`.
* `Papers.arxiv_1005_1528.four_nsmul_eq_zero_curvePlus`,
  `Papers.arxiv_1005_1528.four_nsmul_eq_zero_curveMinus`,
  `Papers.arxiv_1005_1528.rank_int_curvePlus_eq_zero`,
  `Papers.arxiv_1005_1528.rank_int_curveMinus_eq_zero`: every point of `E₊(Qi)` and `E₋(Qi)`
  is torsion of order dividing `4` (Mordell–Weil rank `0`).
* `Papers.arxiv_1005_1528.curvePlus_point_eq_cases`,
  `Papers.arxiv_1005_1528.curvePlusPointAddEquiv`: full classification and `ZMod 2 × ZMod 2`
  group isomorphism for `E₊(Qi)`.
* `Papers.arxiv_1005_1528.curveMinus_point_eq_cases`,
  `Papers.arxiv_1005_1528.curveMinusPointAddEquiv`: full classification and `ZMod 2 × ZMod 4`
  group isomorphism for `E₋(Qi)`.

## Source correspondence

* `main.tex` Section 2 & Section 3: rank-`0` and torsion-group computations for $E_+$ and $E_-$.
-/

public section

namespace Papers.arxiv_1005_1528

open WeierstrassCurve

/-! ### 1. Fermat's Descent for $a^4 - b^4 = c^2$ -/

private def FermatSub42 (a b c : ℤ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ^ 4 - b ^ 4 = c ^ 2

private lemma fermatSub42_mul {a b c k : ℤ} (hk0 : k ≠ 0) :
    FermatSub42 a b c ↔ FermatSub42 (k * a) (k * b) (k ^ 2 * c) := by
  refine ⟨fun ⟨ha, hb, hc, heq⟩ ↦
    ⟨mul_ne_zero hk0 ha, mul_ne_zero hk0 hb, mul_ne_zero (pow_ne_zero 2 hk0) hc,
      by linear_combination k ^ 4 * heq⟩, ?_⟩
  rintro ⟨ha, hb, hc, heq⟩
  refine ⟨right_ne_zero_of_mul ha, right_ne_zero_of_mul hb, right_ne_zero_of_mul hc, ?_⟩
  apply (mul_right_inj' (pow_ne_zero 4 hk0)).mp
  linear_combination heq

private def FermatSub42Minimal (a b c : ℤ) : Prop :=
  FermatSub42 a b c ∧ ∀ a1 b1 c1 : ℤ, FermatSub42 a1 b1 c1 → a.natAbs ≤ a1.natAbs

private lemma exists_minimal_fermatSub42 {a b c : ℤ} (h : FermatSub42 a b c) :
    ∃ a0 b0 c0 : ℤ, FermatSub42Minimal a0 b0 c0 := by
  classical
  let S : Set ℕ := { n | ∃ s : ℤ × ℤ × ℤ, FermatSub42 s.1 s.2.1 s.2.2 ∧ n = s.1.natAbs }
  have S_nonempty : S.Nonempty := ⟨a.natAbs, ⟨(a, b, c), h, rfl⟩⟩
  obtain ⟨s0, hs0, hs1⟩ := Nat.find_spec S_nonempty
  refine ⟨s0.1, s0.2.1, s0.2.2, hs0, fun a1 b1 c1 h1 ↦ ?_⟩
  rw [← hs1]
  exact Nat.find_min' S_nonempty ⟨(a1, b1, c1), h1, rfl⟩

private lemma coprime_of_minimal_fermatSub42 {a b c : ℤ} (h : FermatSub42Minimal a b c) :
    IsCoprime a b := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  by_contra hab
  obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hab
  obtain ⟨a1, rfl⟩ := Int.natCast_dvd.mpr hpa
  obtain ⟨b1, rfl⟩ := Int.natCast_dvd.mpr hpb
  have hpc : (p : ℤ) ^ 2 ∣ c := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, ← h.1.2.2.2]
    exact ⟨a1 ^ 4 - b1 ^ 4, by ring⟩
  obtain ⟨c1, rfl⟩ := hpc
  have hf : FermatSub42 a1 b1 c1 :=
    (fermatSub42_mul (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr h.1
  apply Nat.le_lt_asymm (h.2 a1 b1 c1 hf)
  rw [Int.natAbs_mul, lt_mul_iff_one_lt_left (Int.natAbs_pos.mpr hf.1), Int.natAbs_natCast]
  exact hp.one_lt

private lemma sq_of_prod_eq_sq_of_gcd_one {x y d : ℤ} (hcop : Int.gcd x y = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x * y = d ^ 2) :
    (∃ u : ℤ, x = u ^ 2) ∧ (∃ v : ℤ, y = v ^ 2) := by
  obtain ⟨u, hu⟩ := Int.sq_of_gcd_eq_one hcop hxy
  obtain ⟨v, hv⟩ := Int.sq_of_gcd_eq_one (by rw [Int.gcd_comm]; exact hcop)
    (by rw [mul_comm]; exact hxy)
  refine ⟨⟨u, ?_⟩, ⟨v, ?_⟩⟩
  · rcases hu with hpos | hneg
    · exact hpos
    · have hx0 : x = 0 := by nlinarith [sq_nonneg u]
      have hu0 : u = 0 := by nlinarith [sq_nonneg u]
      rw [hx0, hu0]; ring
  · rcases hv with hpos | hneg
    · exact hpos
    · have hy0 : y = 0 := by nlinarith [sq_nonneg v]
      have hv0 : v = 0 := by nlinarith [sq_nonneg v]
      rw [hy0, hv0]; ring

private lemma fermatSub42_even_step {a b c b' e o : ℤ}
    (h : FermatSub42Minimal a b c) (ha0 : a ≠ 0)
    (heo : 2 * b' ^ 2 = e * o) (ha2_eq : a ^ 2 = e ^ 2 + o ^ 2) (hcop : Int.gcd e o = 1)
    (he_even : e % 2 = 0) (ho_odd : o % 2 = 1) (he_pos : 0 < e) (ho_pos : 0 < o) : False := by
  obtain ⟨e', rfl⟩ := Int.dvd_of_emod_eq_zero he_even
  have hcop' : Int.gcd e' o = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp (Int.isCoprime_iff_gcd_eq_one.mpr hcop).of_mul_left_right
  have hsq_eq : e' * o = b' ^ 2 := by
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    linear_combination -heo
  have he'_nn : 0 ≤ e' := by omega
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ :=
    sq_of_prod_eq_sq_of_gcd_one hcop' he'_nn ho_pos.le hsq_eq
  have hu0 : u ≠ 0 := by rintro rfl; rw [hu] at he_pos; omega
  have hv0 : v ≠ 0 := by rintro rfl; rw [hv] at ho_pos; omega
  have hv_odd : v % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one v with hve | hvo
    · exfalso
      obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hve
      rw [hv] at ho_odd
      ring_nf at ho_odd
      omega
    · exact hvo
  have hpt2 : PythagoreanTriple (v ^ 2) (2 * u ^ 2) (a.natAbs : ℤ) := by
    rw [PythagoreanTriple, ← sq, ← sq, ← sq, Int.natAbs_sq, ha2_eq, hu, hv]
    ring
  have hcop_vu : Int.gcd (v ^ 2) (2 * u ^ 2) = 1 := by
    rw [← hv, ← hu, Int.gcd_comm]
    exact hcop
  have hv2_odd : v ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hv_odd]; decide
  have ha_pos : (0 : ℤ) < a.natAbs := by exact_mod_cast Int.natAbs_pos.mpr ha0
  obtain ⟨p, q, hp_eq, hq_eq, ha_eq, hcop_pq, -, hp_nn⟩ :=
    hpt2.coprime_classification' hcop_vu hv2_odd ha_pos
  have hp_pos : 0 < p := by
    apply lt_of_le_of_ne hp_nn
    rintro rfl
    have : 2 * u ^ 2 = 0 := by simpa using hq_eq
    exact hu0 (by nlinarith)
  have hq_pos : 0 < q := by nlinarith [sq_pos_of_ne_zero hu0]
  have hpq_sq : p * q = u ^ 2 := by
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    linear_combination -hq_eq
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ :=
    sq_of_prod_eq_sq_of_gcd_one hcop_pq hp_pos.le hq_pos.le hpq_sq
  have hr0 : r ≠ 0 := by rintro rfl; rw [hr] at hp_pos; omega
  have hs0 : s ≠ 0 := by rintro rfl; rw [hs] at hq_pos; omega
  have hf_small : FermatSub42 r s v := by
    refine ⟨hr0, hs0, hv0, ?_⟩
    calc r ^ 4 - s ^ 4 = (r ^ 2) ^ 2 - (s ^ 2) ^ 2 := by ring
      _ = p ^ 2 - q ^ 2 := by rw [← hr, ← hs]
      _ = v ^ 2 := hp_eq.symm
  have hmin := h.2 r s v hf_small
  have hr_le : (r.natAbs : ℤ) ≤ r ^ 2 := Int.natAbs_le_self_sq r
  rw [← hr] at hr_le
  have hp_le : p ≤ p ^ 2 := Int.le_self_sq p
  have hq2_pos : 0 < q ^ 2 := sq_pos_of_ne_zero hq_pos.ne'
  have hr_lt : (r.natAbs : ℤ) < a.natAbs := by linarith
  omega

private lemma not_minimal_fermatSub42 {a b c : ℤ} (h : FermatSub42Minimal a b c) : False := by
  have ha0 : a ≠ 0 := h.1.1
  have hb0 : b ≠ 0 := h.1.2.1
  have hc0 : c ≠ 0 := h.1.2.2.1
  have heq : a ^ 4 - b ^ 4 = c ^ 2 := h.1.2.2.2
  have hab : IsCoprime a b := coprime_of_minimal_fermatSub42 h
  have hbc : IsCoprime b c := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    by_contra hgcd
    obtain ⟨p, hp, hpb, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hgcd
    have hpa4 : (p : ℤ) ∣ a ^ 4 := by
      have hp4b : (p : ℤ) ∣ b ^ 4 := dvd_pow (Int.natCast_dvd.mpr hpb) (by decide)
      have hp2c : (p : ℤ) ∣ c ^ 2 := dvd_pow (Int.natCast_dvd.mpr hpc) (by decide)
      have : (p : ℤ) ∣ b ^ 4 + c ^ 2 := dvd_add hp4b hp2c
      rwa [show b ^ 4 + c ^ 2 = a ^ 4 by linear_combination -heq] at this
    have hpa : (p : ℤ) ∣ a := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpa4
    have hdvd1 : (p : ℤ) ∣ Int.gcd a b := Int.dvd_coe_gcd hpa (Int.natCast_dvd.mpr hpb)
    rw [Int.isCoprime_iff_gcd_eq_one.mp hab] at hdvd1
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd1)
  have hbc2 : Int.gcd (b ^ 2) c = 1 := Int.isCoprime_iff_gcd_eq_one.mp hbc.pow_left
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha0
  rcases Int.emod_two_eq_zero_or_one b with hb_even | hb_odd
  · -- Case 1: `b` even, so `c` odd and `(c, b^2, a^2)` is primitive Pythagorean.
    have hc_odd : c % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one c with hc_even | hc_odd
      · exfalso
        have hdvd2 : (2 : ℤ) ∣ Int.gcd b c :=
          Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero hb_even) (Int.dvd_of_emod_eq_zero hc_even)
        rw [Int.isCoprime_iff_gcd_eq_one.mp hbc] at hdvd2
        omega
      · exact hc_odd
    have hpt : PythagoreanTriple c (b ^ 2) (a ^ 2) := by
      rw [PythagoreanTriple, ← sq, ← sq, ← sq]
      linear_combination -heq
    have hgcd_cb : Int.gcd c (b ^ 2) = 1 := by rw [Int.gcd_comm]; exact hbc2
    obtain ⟨m, n, hc_eq, hb2_eq, ha2_eq, hcop_mn, hpar_mn, hm_nonneg⟩ :=
      hpt.coprime_classification' hgcd_cb hc_odd ha2_pos
    have hm_pos : 0 < m := by
      apply lt_of_le_of_ne hm_nonneg
      rintro rfl
      have : b ^ 2 = 0 := by simpa using hb2_eq
      exact pow_ne_zero 2 hb0 this
    have hn_pos : 0 < n := by
      have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hb0
      nlinarith
    obtain ⟨b', rfl⟩ := Int.dvd_of_emod_eq_zero hb_even
    have hmn_eq : 2 * b' ^ 2 = m * n := by
      apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
      linear_combination hb2_eq
    rcases hpar_mn with ⟨hm_e, hn_o⟩ | ⟨hm_o, hn_e⟩
    · exact fermatSub42_even_step h ha0 hmn_eq ha2_eq hcop_mn hm_e hn_o hm_pos hn_pos
    · exact fermatSub42_even_step h ha0 (hmn_eq.trans (mul_comm m n))
        (ha2_eq.trans (add_comm (m ^ 2) (n ^ 2)))
        (by rw [Int.gcd_comm]; exact hcop_mn) hn_e hm_o hn_pos hm_pos
  · -- Case 2: `b` odd, so `(b^2, c, a^2)` gives `b^2 = m^2 - n^2` and `a^2 = m^2 + n^2`,
    -- yielding `m^4 - n^4 = (a * b)^2` with `m.natAbs < a.natAbs`.
    have hpt : PythagoreanTriple (b ^ 2) c (a ^ 2) := by
      rw [PythagoreanTriple, ← sq, ← sq, ← sq]
      linear_combination -heq
    have hb2_odd : b ^ 2 % 2 = 1 := by
      rw [sq, Int.mul_emod, hb_odd]; decide
    obtain ⟨m, n, hb2_eq, hc_eq, ha2_eq, -, -, hm_nonneg⟩ :=
      hpt.coprime_classification' hbc2 hb2_odd ha2_pos
    have hm_pos : 0 < m := by
      apply lt_of_le_of_ne hm_nonneg
      rintro rfl
      have : c = 0 := by simpa using hc_eq
      exact hc0 this
    have hn_ne : n ≠ 0 := by rintro rfl; simp [hc0] at hc_eq
    have hf_small : FermatSub42 m n (a * b) := by
      refine ⟨hm_pos.ne', hn_ne, mul_ne_zero ha0 hb0, ?_⟩
      calc m ^ 4 - n ^ 4 = (m ^ 2 + n ^ 2) * (m ^ 2 - n ^ 2) := by ring
        _ = a ^ 2 * b ^ 2 := by rw [← ha2_eq, ← hb2_eq]
        _ = (a * b) ^ 2 := by ring
    have hmin := h.2 m n (a * b) hf_small
    have hm_le : (m.natAbs : ℤ) ≤ m ^ 2 := by
      rw [Int.natAbs_of_nonneg hm_pos.le]
      exact Int.le_self_sq m
    have hn2_pos : 0 < n ^ 2 := sq_pos_of_ne_zero hn_ne
    have hm2_lt : (m.natAbs : ℤ) ^ 2 < (a.natAbs : ℤ) ^ 2 := by
      rw [Int.natAbs_sq, Int.natAbs_sq]
      linarith
    have hm_lt : m.natAbs < a.natAbs := by
      have : (m.natAbs : ℤ) < a.natAbs := by
        nlinarith [Int.natCast_nonneg m.natAbs, Int.natCast_nonneg a.natAbs]
      omega
    omega

/-- Fermat's descent theorem for $a^4 - b^4 = c^2$: there exist no nonzero integers `a, b, c`
satisfying `a ^ 4 - b ^ 4 = c ^ 2`. -/
theorem not_fermat_sub_42 {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a ^ 4 - b ^ 4 ≠ c ^ 2 := by
  intro heq
  obtain ⟨a0, b0, c0, hmin⟩ := exists_minimal_fermatSub42 ⟨ha, hb, hc, heq⟩
  exact not_minimal_fermatSub42 hmin

/-! ### 2. Rational Points of $E_+(\mathbb{Q})$ and $E_-(\mathbb{Q})$ Are $2$-Torsion -/

/-- Every rational point `Q` on $E_+ : y^2 = x^3 + x$ satisfies `2 • Q = 0`. -/
theorem two_nsmul_eq_zero_curvePlus_rat (Q : ((curvePlus ℤ).baseChange ℚ).toAffine.Point) :
    (2 : ℕ) • Q = 0 := by
  rcases Q with _ | ⟨x, y, hns⟩
  · exact smul_zero 2
  · by_cases hy : y = 0
    · rw [two_nsmul]
      refine Affine.Point.add_self_of_Y_eq ?_
      simp [Affine.negY, hy]
    · exfalso
      have hEq₀ : ((curvePlus ℤ).baseChange ℚ).toAffine.Equation x y := hns.left
      set d : ℕ := PaperLib.WeierstrassCurve.pointRootDen (curvePlus ℤ) hEq₀
      have hd_def : PaperLib.WeierstrassCurve.pointRootDen (curvePlus ℤ) hEq₀ = d := rfl
      have hd_pos : 0 < (d : ℤ) := by
        exact_mod_cast PaperLib.WeierstrassCurve.pointRootDen_pos (curvePlus ℤ) hEq₀
      have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      obtain ⟨hx_eq, hy_eq⟩ :=
        PaperLib.WeierstrassCurve.eq_num_div_pointRootDen_sq_and_cube (curvePlus ℤ) hEq₀
      have hcop : x.num.natAbs.Coprime d :=
        (PaperLib.WeierstrassCurve.coprime_num_pointRootDen (curvePlus ℤ) hEq₀).1
      rw [hd_def] at hx_eq hy_eq
      have hEq : y ^ 2 = x ^ 3 + x := by simpa using hEq₀
      have hrel : x.num * (x.num ^ 2 + (d : ℤ) ^ 4) = y.num ^ 2 := by
        have hQ : (y.num : ℚ) ^ 2 / (d : ℚ) ^ 6 =
            (x.num : ℚ) * ((x.num : ℚ) ^ 2 + (d : ℚ) ^ 4) / (d : ℚ) ^ 6 := by
          calc (y.num : ℚ) ^ 2 / (d : ℚ) ^ 6
              = y ^ 2 := by conv_rhs => rw [hy_eq, div_pow, ← pow_mul]
            _ = x ^ 3 + x := hEq
            _ = (x.num : ℚ) * ((x.num : ℚ) ^ 2 + (d : ℚ) ^ 4) / (d : ℚ) ^ 6 := by
                conv_lhs => rw [hx_eq]
                field_simp [hd_ne]
        have hmul : (y.num : ℚ) ^ 2 = (x.num : ℚ) * ((x.num : ℚ) ^ 2 + (d : ℚ) ^ 4) := by
          field_simp [hd_ne] at hQ
          exact hQ
        exact_mod_cast hmul.symm
      have hx_ne : x.num ≠ 0 := by
        intro hx0
        have : y.num = 0 := by
          rw [hx0, zero_mul] at hrel
          exact sq_eq_zero_iff.mp hrel.symm
        exact hy (by rw [hy_eq, this, Int.cast_zero, zero_div])
      have hx_nonneg : 0 ≤ x.num := by
        have hsum_pos : 0 < x.num ^ 2 + (d : ℤ) ^ 4 := by positivity
        have hprod_nonneg : 0 ≤ x.num * (x.num ^ 2 + (d : ℤ) ^ 4) := by
          rw [hrel]; exact sq_nonneg y.num
        exact nonneg_of_mul_nonneg_left hprod_nonneg hsum_pos
      have hcop_factors : Int.gcd x.num (x.num ^ 2 + (d : ℤ) ^ 4) = 1 := by
        apply Int.isCoprime_iff_gcd_eq_one.mp
        have hxd : IsCoprime x.num (d : ℤ) :=
          Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast]; exact hcop)
        have hd4 : IsCoprime x.num ((d : ℤ) ^ 4) := hxd.pow_right
        have hsq : IsCoprime x.num ((d : ℤ) ^ 4 + x.num * x.num) := hd4.add_mul_right_right x.num
        rwa [add_comm, ← sq] at hsq
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ :=
        sq_of_prod_eq_sq_of_gcd_one hcop_factors hx_nonneg (by positivity) hrel
      have hu0 : u ≠ 0 := by rintro rfl; simp [hx_ne] at hu
      have hd0 : (d : ℤ) ≠ 0 := hd_pos.ne'
      apply not_fermat_42 hu0 hd0 (c := v)
      calc u ^ 4 + (d : ℤ) ^ 4 = (u ^ 2) ^ 2 + (d : ℤ) ^ 4 := by ring
        _ = x.num ^ 2 + (d : ℤ) ^ 4 := by rw [← hu]
        _ = v ^ 2 := hv

private lemma isInteger_of_rat_sq_eq_int {w : ℚ} {n : ℤ} (hw : w ^ 2 = (n : ℚ)) :
    ∃ m : ℤ, (m : ℚ) = w := by
  have hwd : (w.den : ℚ) ≠ 0 := by exact_mod_cast w.den_ne_zero
  have hwn : w.num ^ 2 = n * (w.den : ℤ) ^ 2 := by
    have hq : (w.num : ℚ) ^ 2 = (n : ℚ) * (w.den : ℚ) ^ 2 := by
      have hw0 : w = (w.num : ℚ) / (w.den : ℚ) := (Rat.num_div_den w).symm
      rw [hw0] at hw
      field_simp [hwd] at hw
      linear_combination hw
    exact_mod_cast hq
  have hdvd : w.den ^ 2 ∣ w.num.natAbs ^ 2 := by
    refine ⟨n.natAbs, ?_⟩
    zify
    have hn_nonneg : 0 ≤ n := by
      have : (0 : ℚ) ≤ (n : ℚ) := by rw [← hw]; exact sq_nonneg w
      exact_mod_cast this
    rw [sq_abs, abs_of_nonneg hn_nonneg, mul_comm]
    exact hwn
  have hcop : Nat.Coprime (w.den ^ 2) (w.num.natAbs ^ 2) :=
    (w.reduced.symm.pow_left 2).pow_right 2
  have hden1_sq : w.den ^ 2 = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa))
  have hden1 : w.den = 1 := by nlinarith
  refine ⟨w.num, ?_⟩
  have hw0 := Rat.num_div_den w
  rw [hden1, Nat.cast_one, div_one] at hw0
  exact hw0

private lemma not_rat_sq_eq_two {x : ℚ} : x ^ 2 ≠ 2 := by
  intro hsq
  have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hmul : x.num ^ 2 = 2 * (x.den : ℤ) ^ 2 := by
    have hq : (x.num : ℚ) ^ 2 = 2 * (x.den : ℚ) ^ 2 := by
      have hx_nd : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      rw [hx_nd] at hsq
      field_simp [hxd] at hsq
      linear_combination hsq
    exact_mod_cast hq
  have h2_num : 2 ∣ x.num ^ 2 := ⟨(x.den : ℤ) ^ 2, hmul⟩
  have h2_n : 2 ∣ x.num := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2_num
  obtain ⟨k, hk⟩ := h2_n
  have h2_den : 2 ∣ (x.den : ℤ) ^ 2 := by
    have : 2 * (x.den : ℤ) ^ 2 = 4 * k ^ 2 := by rw [← hmul, hk]; ring
    exact ⟨k ^ 2, by linarith⟩
  have h2_d : 2 ∣ (x.den : ℤ) := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2_den
  have hdvd2 : 2 ∣ x.num.natAbs.gcd x.den :=
    Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ⟨k, hk⟩) (Int.natCast_dvd_natCast.mp h2_d)
  rw [x.reduced] at hdvd2
  exact Nat.prime_two.not_dvd_one hdvd2

/-- Every rational point `Q` on $E_- : y^2 = x^3 - x$ satisfies `2 • Q = 0`. -/
theorem two_nsmul_eq_zero_curveMinus_rat (Q : ((curveMinus ℤ).baseChange ℚ).toAffine.Point) :
    (2 : ℕ) • Q = 0 := by
  rcases Q with _ | ⟨x, y, hns⟩
  · exact smul_zero 2
  · by_cases hy : y = 0
    · rw [two_nsmul]
      refine Affine.Point.add_self_of_Y_eq ?_
      simp [Affine.negY, hy]
    · exfalso
      have hEq : ((curveMinus ℤ).baseChange ℚ).toAffine.Equation x y := hns.left
      rw [baseChange_curveMinus, curveMinus_equation_iff] at hEq
      let u₁ : ℚ := (x ^ 2 + 1) / (2 * y)
      let u₂ : ℚ := (x ^ 2 - 2 * x - 1) / (2 * y)
      let u₃ : ℚ := (x ^ 2 + 2 * x - 1) / (2 * y)
      have h2y : 2 * y ≠ 0 := mul_ne_zero (by norm_num) hy
      have hu1_sq_sub : u₁ ^ 2 - 1 = u₂ ^ 2 := by
        dsimp only [u₁, u₂]; field_simp [h2y]; linear_combination -4 * hEq
      have hu1_sq_add : u₁ ^ 2 + 1 = u₃ ^ 2 := by
        dsimp only [u₁, u₃]; field_simp [h2y]; linear_combination 4 * hEq
      have hu1_ne : u₁ ≠ 0 := by
        intro h0
        have hx1 : x ^ 2 + 1 = 0 := (div_eq_zero_iff.mp h0).resolve_right h2y
        nlinarith [sq_nonneg x]
      have hu2_ne : u₂ ≠ 0 := by
        intro h0
        have hx2 : x ^ 2 - 2 * x - 1 = 0 := (div_eq_zero_iff.mp h0).resolve_right h2y
        exact not_rat_sq_eq_two (x := x - 1) (by linear_combination hx2)
      have hu3_ne : u₃ ≠ 0 := by
        intro h0
        have hx3 : x ^ 2 + 2 * x - 1 = 0 := (div_eq_zero_iff.mp h0).resolve_right h2y
        exact not_rat_sq_eq_two (x := x + 1) (by linear_combination hx3)
      have hu4 : u₁ ^ 4 - 1 = (u₂ * u₃) ^ 2 := by
        calc u₁ ^ 4 - 1 = (u₁ ^ 2 - 1) * (u₁ ^ 2 + 1) := by ring
          _ = u₂ ^ 2 * u₃ ^ 2 := by rw [hu1_sq_sub, hu1_sq_add]
          _ = (u₂ * u₃) ^ 2 := by ring
      set p : ℤ := u₁.num
      set q : ℤ := (u₁.den : ℤ)
      have hq_pos : 0 < q := Int.natCast_pos.mpr u₁.den_pos
      have hq_ne : (q : ℚ) ≠ 0 := by exact_mod_cast hq_pos.ne'
      have hp_ne : p ≠ 0 := Rat.num_ne_zero.mpr hu1_ne
      have hu1_eq : u₁ = (p : ℚ) / (q : ℚ) := (Rat.num_div_den u₁).symm
      have hw_sq : (u₂ * u₃ * (q : ℚ) ^ 2) ^ 2 = ((p ^ 4 - q ^ 4 : ℤ) : ℚ) := by
        have hq4 : u₁ ^ 4 * (q : ℚ) ^ 4 = (p : ℚ) ^ 4 := by
          rw [hu1_eq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 4 hq_ne)]
        push_cast
        calc (u₂ * u₃ * (q : ℚ) ^ 2) ^ 2
            = (u₂ * u₃) ^ 2 * (q : ℚ) ^ 4 := by ring
          _ = (u₁ ^ 4 - 1) * (q : ℚ) ^ 4 := by rw [← hu4]
          _ = u₁ ^ 4 * (q : ℚ) ^ 4 - (q : ℚ) ^ 4 := by ring
          _ = (p : ℚ) ^ 4 - (q : ℚ) ^ 4 := by rw [hq4]
      obtain ⟨c, hc⟩ := isInteger_of_rat_sq_eq_int hw_sq
      have hc_ne : c ≠ 0 := by
        intro hc0
        have hw0 : u₂ * u₃ * (q : ℚ) ^ 2 = 0 := by rw [← hc, hc0, Int.cast_zero]
        have : u₂ * u₃ = 0 := (mul_eq_zero.mp hw0).resolve_right (pow_ne_zero 2 hq_ne)
        rcases mul_eq_zero.mp this with h2 | h3
        · exact hu2_ne h2
        · exact hu3_ne h3
      apply not_fermat_sub_42 hp_ne hq_pos.ne' hc_ne
      have hc2_rat : ((p ^ 4 - q ^ 4 : ℤ) : ℚ) = (c : ℚ) ^ 2 := by
        rw [hc]
        exact hw_sq.symm
      exact_mod_cast hc2_rat

/-! ### 3. Conjugation & CM Descent: Every Point of $E_\pm(\mathbb{Q}(i))$ Has Order Dividing $4$ -/

private lemma addEquivCast_some {K : Type*} [Field K] [DecidableEq K]
    {V V' : WeierstrassCurve K} (h : V = V') {x y : K} (hns : V.toAffine.Nonsingular x y) :
    AddEquiv.cast (M := fun W : WeierstrassCurve K ↦ W.toAffine.Point) h (.some x y hns) =
      .some x y (h ▸ hns) := by
  subst h; rfl

private lemma addEquivCast_symm_some {K : Type*} [Field K] [DecidableEq K]
    {V V' : WeierstrassCurve K} (h : V = V') {x y : K} (hns : V'.toAffine.Nonsingular x y) :
    (AddEquiv.cast (M := fun W : WeierstrassCurve K ↦ W.toAffine.Point) h).symm (.some x y hns) =
      .some x y (h.symm ▸ hns) := by
  subst h; rfl

private lemma four_nsmul_eq_zero_shortCurve_rat_zero_right (A : ℚ)
    (h_rat : ∀ Q : ((shortCurve A 0).baseChange ℚ).toAffine.Point, (2 : ℕ) • Q = 0)
    (P : ((shortCurve A 0).baseChange Qi).toAffine.Point) :
    (4 : ℕ) • P = 0 := by
  let hW : (shortCurve A 0).baseChange Qi = shortCurve (algebraMap ℚ Qi A) 0 := by simp
  let σ : ((shortCurve A 0).baseChange Qi).toAffine.Point →+
      ((shortCurve A 0).baseChange Qi).toAffine.Point :=
    Affine.Point.map qiConj.toAlgHom
  let ι : ℚ →ₐ[ℚ] Qi := Algebra.ofId ℚ Qi
  let e₁ : ((shortCurve A 0).baseChange Qi).toAffine.Point ≃+
      (shortCurve (algebraMap ℚ Qi A) 0).toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve Qi ↦ V.toAffine.Point) hW
  let e₂ : (shortCurve (algebraMap ℚ Qi A) 0).toAffine.Point ≃+
      ((shortCurve A 0).baseChange Qi).toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve Qi ↦ V.toAffine.Point) hW.symm
  let φ : ((shortCurve A 0).baseChange Qi).toAffine.Point ≃+
      ((shortCurve A 0).baseChange Qi).toAffine.Point :=
    e₁.trans ((shortCurveZeroRightAut (algebraMap ℚ Qi A) iQi_sq).trans e₂)
  have hσ_invol : ∀ X, σ (σ X) = X := by
    intro X
    cases X with
    | zero => rw [← Affine.Point.zero_def, map_zero, map_zero]
    | some x y h =>
      dsimp only [σ]
      rw [Affine.Point.map_some, Affine.Point.map_some]
      congr 1 <;> exact qiConj_qiConj _
  have hσ_descend : ∀ X, σ X = X →
      ∃ Q : ((shortCurve A 0).baseChange ℚ).toAffine.Point, Affine.Point.map ι Q = X := by
    intro X hX
    rw [Affine.Point.exists_map_eq_iff]
    have hxy := (Affine.Point.map_eq_self_iff qiConj.toAlgHom X).mp hX
    exact ⟨(qiConj_eq_self_iff _).mp hxy.1, (qiConj_eq_self_iff _).mp hxy.2⟩
  have h2_of_fix : ∀ X, σ X = X → (2 : ℕ) • X = 0 := by
    intro X hX
    obtain ⟨Q, rfl⟩ := hσ_descend X hX
    rw [← map_nsmul, h_rat Q, map_zero]
  have h1 : (2 : ℕ) • (P + σ P) = 0 := by
    apply h2_of_fix
    rw [map_add, hσ_invol, add_comm]
  have hφ_some : ∀ {x y : Qi} (h : ((shortCurve A 0).baseChange Qi).toAffine.Nonsingular x y),
      ∃ h', φ (.some x y h) = .some (-x) (iQi * y) h' := by
    intro x y h
    refine ⟨hW.symm ▸ shortCurve_zero_right_nonsingular_neg_mul (algebraMap ℚ Qi A) iQi_sq
      (hW ▸ h), ?_⟩
    dsimp only [φ, AddEquiv.trans_apply, e₁, e₂]
    rw [addEquivCast_some hW h, shortCurveZeroRightAut_some, addEquivCast_some hW.symm]
  have hσ_some : ∀ {u v : Qi} (huv : ((shortCurve A 0).baseChange Qi).toAffine.Nonsingular u v),
      ∃ h', σ (.some u v huv) = .some (qiConj u) (qiConj v) h' :=
    fun huv ↦ ⟨_, Affine.Point.map_some qiConj.toAlgHom huv⟩
  have hσφ : ∀ X, σ (φ X) = -φ (σ X) := by
    intro X
    cases X with
    | zero =>
      rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero, neg_zero]
    | some x y h =>
      obtain ⟨h1', hφ1⟩ := hφ_some h
      obtain ⟨h2', hσ1⟩ := hσ_some h1'
      obtain ⟨h3', hσ2⟩ := hσ_some h
      obtain ⟨h4', hφ2⟩ := hφ_some h3'
      rw [hφ1, hσ1, hσ2, hφ2, Affine.Point.neg_some]
      simp only [map_neg, map_mul, qiConj_iQi, neg_mul,
        Affine.negY, baseChange_shortCurve, map_zero, shortCurve_a₁, shortCurve_a₃,
        zero_mul, sub_zero]
  have h2 : (2 : ℕ) • (P - σ P) = 0 := by
    have hfix : σ (φ (P - σ P)) = φ (P - σ P) := by
      rw [hσφ, map_sub, hσ_invol, ← map_neg, neg_sub]
    have h2φ : φ ((2 : ℕ) • (P - σ P)) = 0 := by
      rw [map_nsmul]
      exact h2_of_fix _ hfix
    exact φ.injective (h2φ.trans φ.map_zero.symm)
  calc (4 : ℕ) • P
      = (2 : ℕ) • (P + σ P) + (2 : ℕ) • (P - σ P) := by
          simp only [nsmul_add, nsmul_sub]
          rw [show (4 : ℕ) = 2 + 2 by norm_num, add_nsmul]
          abel
    _ = 0 + 0 := by rw [h1, h2]
    _ = 0 := add_zero 0

private lemma rank_int_eq_zero_of_nsmul_eq_zero {M : Type*} [AddCommGroup M]
    (h4 : ∀ x : M, (4 : ℕ) • x = 0) : Module.rank ℤ M = 0 := by
  rw [Module.rank_def]
  refine le_antisymm (ciSup_le fun ⟨s, hs⟩ ↦ ?_) zero_le
  by_cases hne : s.Nonempty
  · exfalso
    obtain ⟨x, hx⟩ := hne
    have h0 : Finsupp.linearCombination ℤ (Subtype.val : s → M)
        (Finsupp.single ⟨x, hx⟩ (4 : ℤ)) = 0 := by
      rw [Finsupp.linearCombination_single, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, natCast_zsmul]
      exact h4 x
    have hsingle := (linearIndependent_iff.mp hs.linearIndependent)
      (Finsupp.single ⟨x, hx⟩ (4 : ℤ)) h0
    have h40 : (4 : ℤ) = 0 := by
      simpa using congrArg (fun f : s →₀ ℤ ↦ f ⟨x, hx⟩) hsingle
    exact (by decide : (4 : ℤ) ≠ 0) h40
  · have his : IsEmpty s := ⟨fun ⟨x, hx⟩ ↦ hne ⟨x, hx⟩⟩
    exact (Cardinal.mk_eq_zero_iff.mpr his).le

/-- Every point `P` on $E_+(\mathbb{Q}(i)) : y^2 = x^3 + x$ satisfies `4 • P = 0`. -/
theorem four_nsmul_eq_zero_curvePlus (P : (curvePlus Qi).toAffine.Point) :
    (4 : ℕ) • P = 0 := by
  have hW : (shortCurve (1 : ℚ) 0).baseChange Qi = curvePlus Qi := by
    simp only [baseChange_shortCurve, map_one, map_zero, curvePlus_def]
  have hWrat : (curvePlus ℤ).baseChange ℚ = (shortCurve (1 : ℚ) 0).baseChange ℚ := by
    simp only [baseChange_shortCurve, map_one, map_zero, curvePlus_def]
  let e := AddEquiv.cast (M := fun V : WeierstrassCurve Qi ↦ V.toAffine.Point) hW
  let eRat := AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point) hWrat
  have hrat : ∀ Q : ((shortCurve (1 : ℚ) 0).baseChange ℚ).toAffine.Point, (2 : ℕ) • Q = 0 := by
    intro Q
    have h2 := two_nsmul_eq_zero_curvePlus_rat (eRat.symm Q)
    have h2' := congrArg eRat h2
    rw [map_nsmul, AddEquiv.apply_symm_apply, map_zero] at h2'
    exact h2'
  obtain ⟨P0, rfl⟩ := e.surjective P
  rw [← map_nsmul, four_nsmul_eq_zero_shortCurve_rat_zero_right 1 hrat P0, map_zero]

/-- Every point `P` on $E_+(\mathbb{Q}(i)) : y^2 = x^3 + x$ has finite order. -/
theorem isOfFinAddOrder_curvePlus (P : (curvePlus Qi).toAffine.Point) :
    IsOfFinAddOrder P :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by norm_num, four_nsmul_eq_zero_curvePlus P⟩

/-- Every point of $E_+(\mathbb{Q}(i))$ lies in the torsion subgroup, so the torsion subgroup
is `⊤`. -/
theorem torsion_curvePlus_eq_top :
    AddCommGroup.torsion (curvePlus Qi).toAffine.Point = ⊤ := by
  ext P
  exact ⟨fun _ ↦ trivial, fun _ ↦ isOfFinAddOrder_curvePlus P⟩

/-- The Mordell–Weil $\mathbb{Z}$-rank of $E_+(\mathbb{Q}(i)) : y^2 = x^3 + x$ is `0`. -/
theorem rank_int_curvePlus_eq_zero :
    Module.rank ℤ (curvePlus Qi).toAffine.Point = 0 :=
  rank_int_eq_zero_of_nsmul_eq_zero four_nsmul_eq_zero_curvePlus

/-- Every point `P` on $E_-(\mathbb{Q}(i)) : y^2 = x^3 - x$ satisfies `4 • P = 0`. -/
theorem four_nsmul_eq_zero_curveMinus (P : (curveMinus Qi).toAffine.Point) :
    (4 : ℕ) • P = 0 := by
  have hW : (shortCurve (-1 : ℚ) 0).baseChange Qi = curveMinus Qi := by
    simp only [baseChange_shortCurve, map_neg, map_one, map_zero, curveMinus_def]
  have hWrat : (curveMinus ℤ).baseChange ℚ = (shortCurve (-1 : ℚ) 0).baseChange ℚ := by
    simp only [baseChange_shortCurve, map_neg, map_one, map_zero, curveMinus_def]
  let e := AddEquiv.cast (M := fun V : WeierstrassCurve Qi ↦ V.toAffine.Point) hW
  let eRat := AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point) hWrat
  have hrat : ∀ Q : ((shortCurve (-1 : ℚ) 0).baseChange ℚ).toAffine.Point,
      (2 : ℕ) • Q = 0 := by
    intro Q
    have h2 := two_nsmul_eq_zero_curveMinus_rat (eRat.symm Q)
    have h2' := congrArg eRat h2
    rw [map_nsmul, AddEquiv.apply_symm_apply, map_zero] at h2'
    exact h2'
  obtain ⟨P0, rfl⟩ := e.surjective P
  rw [← map_nsmul, four_nsmul_eq_zero_shortCurve_rat_zero_right (-1) hrat P0, map_zero]

/-- Every point `P` on $E_-(\mathbb{Q}(i)) : y^2 = x^3 - x$ has finite order. -/
theorem isOfFinAddOrder_curveMinus (P : (curveMinus Qi).toAffine.Point) :
    IsOfFinAddOrder P :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by norm_num, four_nsmul_eq_zero_curveMinus P⟩

/-- Every point of $E_-(\mathbb{Q}(i))$ lies in the torsion subgroup, so the torsion subgroup
is `⊤`. -/
theorem torsion_curveMinus_eq_top :
    AddCommGroup.torsion (curveMinus Qi).toAffine.Point = ⊤ := by
  ext P
  exact ⟨fun _ ↦ trivial, fun _ ↦ isOfFinAddOrder_curveMinus P⟩

/-- The Mordell–Weil $\mathbb{Z}$-rank of $E_-(\mathbb{Q}(i)) : y^2 = x^3 - x$ is `0`. -/
theorem rank_int_curveMinus_eq_zero :
    Module.rank ℤ (curveMinus Qi).toAffine.Point = 0 :=
  rank_int_eq_zero_of_nsmul_eq_zero four_nsmul_eq_zero_curveMinus

/-! ### 4. Full Point Classifications and Group Structures of $E_+(\mathbb{Q}(i))$ and
$E_-(\mathbb{Q}(i))$ -/

private lemma not_isSquare_two_or_neg_two_qi : ¬ IsSquare (2 : Qi) ∧ ¬ IsSquare (-2 : Qi) := by
  have hsq : ∀ (x : Qi) (c : ℚ), c = 2 ∨ c = -2 → x ^ 2 ≠ algebraMap ℚ Qi c := by
    intro x c hc hxeq
    obtain ⟨a, b, rfl⟩ := exists_rat_add_mul_iQi x
    have hexp : (algebraMap ℚ Qi a + algebraMap ℚ Qi b * iQi) ^ 2 =
        algebraMap ℚ Qi (a ^ 2 - b ^ 2) + algebraMap ℚ Qi (2 * a * b) * iQi := by
      simp only [map_sub, map_pow, map_mul, map_ofNat]
      linear_combination (algebraMap ℚ Qi b) ^ 2 * iQi_sq
    rw [hexp] at hxeq
    have hzero : algebraMap ℚ Qi c = algebraMap ℚ Qi c + algebraMap ℚ Qi 0 * iQi := by
      simp
    rw [hzero] at hxeq
    obtain ⟨hab_re, hab_im⟩ := rat_add_mul_iQi_inj hxeq
    have hab0 : a = 0 ∨ b = 0 := by
      rcases mul_eq_zero.mp hab_im with h2a | hb0
      · exact Or.inl ((mul_eq_zero.mp h2a).resolve_left (by norm_num))
      · exact Or.inr hb0
    rcases hab0 with rfl | rfl
    · rcases hc with rfl | rfl
      · nlinarith [sq_nonneg b]
      · exact not_rat_sq_eq_two (x := b) (by linear_combination -hab_re)
    · rcases hc with rfl | rfl
      · exact not_rat_sq_eq_two (x := a) (by linear_combination hab_re)
      · nlinarith [sq_nonneg a]
  exact ⟨fun ⟨x, hx⟩ ↦ hsq x 2 (Or.inl rfl) (by rw [sq]; simpa using hx.symm),
    fun ⟨x, hx⟩ ↦ hsq x (-2) (Or.inr rfl) (by rw [sq]; simpa using hx.symm)⟩

private lemma not_isSquare_two_qi : ¬ IsSquare (2 : Qi) := not_isSquare_two_or_neg_two_qi.1

private lemma not_isSquare_neg_two_qi : ¬ IsSquare (-2 : Qi) := not_isSquare_two_or_neg_two_qi.2

private lemma zmod_val_nsmul_add {n : ℕ} [NeZero n] {G : Type*} [AddCommGroup G]
    {g : G} (hg : n • g = 0) (a b : ZMod n) :
    (a + b).val • g = a.val • g + b.val • g := by
  have hmod : (a + b).val = (a.val + b.val) % n := ZMod.val_add a b
  have hdiv : ∀ k : ℕ, (k % n) • g = k • g := fun k ↦ by
    have hmul : (n * (k / n)) • g = 0 := by rw [mul_nsmul, hg, smul_zero]
    conv_rhs => rw [← Nat.div_add_mod k n, add_nsmul, hmul, zero_add]
  rw [hmod, hdiv, add_nsmul]

private lemma shortCurve_two_nsmul_eq_two_torsion_sq {A x y r : Qi}
    (hxy : (shortCurve A 0).toAffine.Nonsingular x y)
    (hr : (shortCurve A 0).toAffine.Nonsingular r 0)
    (h2P : (2 : ℕ) • (Affine.Point.some x y hxy : (shortCurve A 0).toAffine.Point) =
      .some r 0 hr) :
    IsSquare (3 * r ^ 2 + A) := by
  have hψ : (shortCurve A 0).toAffine.polynomialY.evalEval x y ≠ 0 := by
    intro h0
    have hsum := (Affine.Point.some_add_self_eq_zero_iff hxy).mpr h0
    rw [← two_nsmul, h2P] at hsum
    exact Affine.Point.some_ne_zero hr hsum
  have hψr : (shortCurve A 0).toAffine.polynomialY.evalEval r 0 = 0 := by
    simp [Affine.evalEval_polynomialY]
  have hdbl := Affine.Point.xCoord_add_self_sub_mul_sq hr.1 hψr hxy hψ
  rw [← two_nsmul, h2P, Affine.Point.xCoord_some, sub_self, zero_mul,
    Affine.evalEval_polynomialX, shortCurve_a₁, shortCurve_a₂, shortCurve_a₄] at hdbl
  simp only [zero_mul, mul_zero, add_zero, zero_sub] at hdbl
  have hsq0 : (x - r) ^ 2 + -(3 * r ^ 2 + A) = 0 := sq_eq_zero_iff.mp hdbl.symm
  exact ⟨x - r, by rw [← sq]; linear_combination -hsq0⟩

/-! #### Exact torsion classification for $E_+(\mathbb{Q}(i)) : y^2 = x^3 + x$ -/

private lemma curvePlus_nonsingular_of_eq {x y : Qi} (h : y ^ 2 = x ^ 3 + x)
    (hnd : 3 * x ^ 2 + 1 ≠ 0 ∨ 2 * y ≠ 0) :
    (curvePlus Qi).toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff', curvePlus_equation_iff]
  refine ⟨h, ?_⟩
  simp only [curvePlus_a₁, curvePlus_a₂, curvePlus_a₃, curvePlus_a₄,
    zero_mul, mul_zero, add_zero, zero_sub, neg_ne_zero]
  exact hnd

private lemma two_ne_zero_qi : (2 : Qi) ≠ 0 := by norm_num

private lemma neg_two_ne_zero_qi : (-2 : Qi) ≠ 0 := by norm_num

/-- The order-`2` point `(0, 0)` on `curvePlus Qi`. -/
noncomputable def curvePlusPointZero : (curvePlus Qi).toAffine.Point :=
  Affine.Point.some 0 0 (curvePlus_nonsingular_of_eq (by ring) (Or.inl (by norm_num)))

/-- The order-`2` point `(i, 0)` on `curvePlus Qi`. -/
noncomputable def curvePlusPointI : (curvePlus Qi).toAffine.Point :=
  Affine.Point.some iQi 0 (curvePlus_nonsingular_of_eq
    (by linear_combination -iQi * iQi_sq)
    (Or.inl (fun h0 ↦ neg_two_ne_zero_qi (by linear_combination h0 - 3 * iQi_sq))))

/-- The order-`2` point `(-i, 0)` on `curvePlus Qi`. -/
noncomputable def curvePlusPointNegI : (curvePlus Qi).toAffine.Point :=
  Affine.Point.some (-iQi) 0 (curvePlus_nonsingular_of_eq
    (by linear_combination iQi * iQi_sq)
    (Or.inl (fun h0 ↦ neg_two_ne_zero_qi (by linear_combination h0 - 3 * iQi_sq))))

@[simp] theorem curvePlusPointZero_ne_zero : curvePlusPointZero ≠ 0 :=
  Affine.Point.some_ne_zero _

@[simp] theorem curvePlusPointI_ne_zero : curvePlusPointI ≠ 0 :=
  Affine.Point.some_ne_zero _

@[simp] theorem curvePlusPointNegI_ne_zero : curvePlusPointNegI ≠ 0 :=
  Affine.Point.some_ne_zero _

@[simp] theorem curvePlusPointZero_xCoord : curvePlusPointZero.xCoord = 0 := by
  dsimp only [curvePlusPointZero]; rw [Affine.Point.xCoord_some]

@[simp] theorem curvePlusPointZero_yCoord : curvePlusPointZero.yCoord = 0 := by
  dsimp only [curvePlusPointZero]; rw [Affine.Point.yCoord_some]

@[simp] theorem curvePlusPointI_xCoord : curvePlusPointI.xCoord = iQi := by
  dsimp only [curvePlusPointI]; rw [Affine.Point.xCoord_some]

@[simp] theorem curvePlusPointI_yCoord : curvePlusPointI.yCoord = 0 := by
  dsimp only [curvePlusPointI]; rw [Affine.Point.yCoord_some]

@[simp] theorem curvePlusPointNegI_xCoord : curvePlusPointNegI.xCoord = -iQi := by
  dsimp only [curvePlusPointNegI]; rw [Affine.Point.xCoord_some]

@[simp] theorem curvePlusPointNegI_yCoord : curvePlusPointNegI.yCoord = 0 := by
  dsimp only [curvePlusPointNegI]; rw [Affine.Point.yCoord_some]

@[simp]
theorem curvePlusPointZero_ne_curvePlusPointI : curvePlusPointZero ≠ curvePlusPointI := by
  intro h
  have hx := congrArg Affine.Point.xCoord h
  simp only [curvePlusPointZero_xCoord, curvePlusPointI_xCoord] at hx
  exact iQi_ne_zero hx.symm

@[simp]
theorem curvePlusPointZero_ne_curvePlusPointNegI : curvePlusPointZero ≠ curvePlusPointNegI := by
  intro h
  have hx := congrArg Affine.Point.xCoord h
  simp only [curvePlusPointZero_xCoord, curvePlusPointNegI_xCoord] at hx
  exact iQi_ne_zero (neg_eq_zero.mp hx.symm)

@[simp]
theorem curvePlusPointI_ne_curvePlusPointNegI : curvePlusPointI ≠ curvePlusPointNegI := by
  intro h
  have hx := congrArg Affine.Point.xCoord h
  simp only [curvePlusPointI_xCoord, curvePlusPointNegI_xCoord] at hx
  have h2i : (2 : Qi) * iQi = 0 := by linear_combination hx
  exact iQi_ne_zero ((mul_eq_zero.mp h2i).resolve_left two_ne_zero_qi)

/-- Every point of $E_+(\mathbb{Q}(i))$ satisfies `2 • P = 0`. -/
theorem two_nsmul_eq_zero_curvePlus (P : (curvePlus Qi).toAffine.Point) : (2 : ℕ) • P = 0 := by
  by_contra h2P
  have h4P : (2 : ℕ) • ((2 : ℕ) • P) = 0 := by
    rw [← mul_nsmul]
    exact four_nsmul_eq_zero_curvePlus P
  have hord2 : addOrderOf ((2 : ℕ) • P) = 2 := addOrderOf_eq_prime h4P h2P
  let e := AddEquiv.cast (M := fun V : WeierstrassCurve Qi ↦ V.toAffine.Point) (curvePlus_def Qi)
  have hord2' : addOrderOf (e ((2 : ℕ) • P)) = 2 := by rw [e.addOrderOf_eq, hord2]
  obtain ⟨r, hr, h2P_eq⟩ := (shortCurve_addOrderOf_eq_two_iff (1 : Qi) 0 _).mp hord2'
  have hP0 : e P ≠ 0 := fun h0 ↦ h2P (e.injective (by rw [map_nsmul, h0, smul_zero, map_zero]))
  obtain ⟨x, y, hxy, hP_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
  rw [map_nsmul, hP_eq] at h2P_eq
  have hreq : r ^ 3 + r = 0 := by
    have := (shortCurve_equation_iff (1 : Qi) 0 r 0).mp hr.1
    linear_combination -this
  have hr_cases : r = 0 ∨ r = iQi ∨ r = -iQi := by
    have hfac : r * ((r - iQi) * (r + iQi)) = 0 := by
      linear_combination hreq - r * iQi_sq
    rcases mul_eq_zero.mp hfac with r0 | hfac2
    · exact Or.inl r0
    · rcases mul_eq_zero.mp hfac2 with hri | hrni
      · exact Or.inr (Or.inl (sub_eq_zero.mp hri))
      · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hrni))
  rcases hr_cases with rfl | rfl | rfl
  · obtain ⟨x', y', h', hEq, hx2, hy2⟩ :=
      (shortCurve_zero_right_two_nsmul_eq_zero_zero_iff (one_ne_zero : (1 : Qi) ≠ 0)
        (.some x y hxy)).mp h2P_eq
    obtain ⟨rfl, rfl⟩ := (Affine.Point.some.injEq ..).mp hEq
    rcases sq_eq_one_iff.mp hx2 with rfl | rfl
    · exact not_isSquare_two_qi ⟨y, by rw [← sq]; linear_combination -hy2⟩
    · exact not_isSquare_neg_two_qi ⟨y, by rw [← sq]; linear_combination -hy2⟩
  · have hsq := shortCurve_two_nsmul_eq_two_torsion_sq hxy hr h2P_eq
    have hval : 3 * iQi ^ 2 + 1 = -2 := by linear_combination 3 * iQi_sq
    rw [hval] at hsq
    exact not_isSquare_neg_two_qi hsq
  · have hsq := shortCurve_two_nsmul_eq_two_torsion_sq hxy hr h2P_eq
    have hval : 3 * (-iQi) ^ 2 + 1 = -2 := by linear_combination 3 * iQi_sq
    rw [hval] at hsq
    exact not_isSquare_neg_two_qi hsq

/-- Complete classification of the points of $E_+(\mathbb{Q}(i))$: they are precisely `0`,
`(0, 0)`, `(i, 0)`, and `(-i, 0)`. -/
theorem curvePlus_point_eq_cases (P : (curvePlus Qi).toAffine.Point) :
    P = 0 ∨ P = curvePlusPointZero ∨ P = curvePlusPointI ∨ P = curvePlusPointNegI := by
  rcases P with _ | ⟨x, y, h⟩
  · exact Or.inl rfl
  · have h2P := two_nsmul_eq_zero_curvePlus (.some x y h)
    have hy : y = 0 := by
      let e := AddEquiv.cast (M := fun V : WeierstrassCurve Qi ↦ V.toAffine.Point)
        (curvePlus_def Qi)
      have h2' : (2 : ℕ) • (Affine.Point.some x y ((curvePlus_def Qi) ▸ h) :
          (shortCurve (1 : Qi) 0).toAffine.Point) = 0 := by
        have hcast : e (.some x y h) = .some x y ((curvePlus_def Qi) ▸ h) :=
          addEquivCast_some (curvePlus_def Qi) h
        rw [← hcast, ← map_nsmul, h2P, map_zero]
      exact y_eq_zero_of_order_two two_ne_zero_qi ((curvePlus_def Qi) ▸ h) h2'
    subst hy
    have heq := (curvePlus_equation_iff x 0).mp h.1
    have hfac : x * ((x - iQi) * (x + iQi)) = 0 := by
      linear_combination -heq - x * iQi_sq
    rcases mul_eq_zero.mp hfac with rfl | hfac2
    · exact Or.inr (Or.inl rfl)
    · rcases mul_eq_zero.mp hfac2 with hxi | hxni
      · have hx : x = iQi := sub_eq_zero.mp hxi
        subst hx
        exact Or.inr (Or.inr (Or.inl rfl))
      · have hx : x = -iQi := eq_neg_of_add_eq_zero_left hxni
        subst hx
        exact Or.inr (Or.inr (Or.inr rfl))

private lemma zmod2_eq_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma zmod4_eq_cases : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide

private lemma curvePlusPointZero_add_pointI :
    curvePlusPointZero + curvePlusPointI = curvePlusPointNegI := by
  rcases curvePlus_point_eq_cases (curvePlusPointZero + curvePlusPointI) with
    h0 | hz | hi | hni
  · exfalso
    have hneg : curvePlusPointZero = -curvePlusPointZero :=
      eq_neg_of_add_eq_zero_left (by rw [← two_nsmul]; exact two_nsmul_eq_zero_curvePlus _)
    have heq : curvePlusPointI = curvePlusPointZero :=
      (eq_neg_of_add_eq_zero_right h0).trans hneg.symm
    exact curvePlusPointZero_ne_curvePlusPointI heq.symm
  · exact absurd (add_eq_left.mp hz) curvePlusPointI_ne_zero
  · exact absurd (add_eq_right.mp hi) curvePlusPointZero_ne_zero
  · exact hni

/-- Explicit additive group isomorphism $E_+(\mathbb{Q}(i)) \simeq \mathbb{Z}_2 \oplus
\mathbb{Z}_2$. -/
noncomputable def curvePlusPointAddEquiv :
    (curvePlus Qi).toAffine.Point ≃+ ZMod 2 × ZMod 2 := by
  have h2_0 : (2 : ℕ) • curvePlusPointZero = 0 := two_nsmul_eq_zero_curvePlus _
  have h2_I : (2 : ℕ) • curvePlusPointI = 0 := two_nsmul_eq_zero_curvePlus _
  let f : ZMod 2 × ZMod 2 →+ (curvePlus Qi).toAffine.Point :=
    { toFun := fun p ↦ p.1.val • curvePlusPointZero + p.2.val • curvePlusPointI
      map_zero' := by simp only [Prod.fst_zero, Prod.snd_zero, ZMod.val_zero, zero_smul, add_zero]
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add,
          zmod_val_nsmul_add h2_0, zmod_val_nsmul_add h2_I]
        abel }
  have hf_apply : ∀ a b,
      f (a, b) = a.val • curvePlusPointZero + b.val • curvePlusPointI := fun _ _ ↦ rfl
  have hbij : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).mpr fun p hp ↦ ?_, fun P ↦ ?_⟩
    · rcases p with ⟨a, b⟩
      rcases zmod2_eq_cases a with rfl | rfl <;> rcases zmod2_eq_cases b with rfl | rfl
      · rfl
      · rw [hf_apply, ZMod.val_zero, ZMod.val_one, zero_smul, one_smul, zero_add] at hp
        exact absurd hp curvePlusPointI_ne_zero
      · rw [hf_apply, ZMod.val_one, ZMod.val_zero, one_smul, zero_smul, add_zero] at hp
        exact absurd hp curvePlusPointZero_ne_zero
      · rw [hf_apply, ZMod.val_one, one_smul, one_smul, curvePlusPointZero_add_pointI] at hp
        exact absurd hp curvePlusPointNegI_ne_zero
    · rcases curvePlus_point_eq_cases P with rfl | rfl | rfl | rfl
      · exact ⟨(0, 0), map_zero f⟩
      · exact ⟨(1, 0), by
          rw [hf_apply, ZMod.val_one, ZMod.val_zero, one_smul, zero_smul, add_zero]⟩
      · exact ⟨(0, 1), by
          rw [hf_apply, ZMod.val_zero, ZMod.val_one, zero_smul, one_smul, zero_add]⟩
      · exact ⟨(1, 1), by
          rw [hf_apply, ZMod.val_one, one_smul, one_smul, curvePlusPointZero_add_pointI]⟩
  exact (AddEquiv.ofBijective f hbij).symm

theorem curvePlusPointAddEquiv_symm_apply (p : ZMod 2 × ZMod 2) :
    curvePlusPointAddEquiv.symm p =
      p.1.val • curvePlusPointZero + p.2.val • curvePlusPointI := by rfl

@[simp]
theorem curvePlusPointAddEquiv_symm_one_zero :
    curvePlusPointAddEquiv.symm (1, 0) = curvePlusPointZero := by
  rw [curvePlusPointAddEquiv_symm_apply, ZMod.val_one, ZMod.val_zero, one_smul, zero_smul,
    add_zero]

@[simp]
theorem curvePlusPointAddEquiv_symm_zero_one :
    curvePlusPointAddEquiv.symm (0, 1) = curvePlusPointI := by
  rw [curvePlusPointAddEquiv_symm_apply, ZMod.val_zero, ZMod.val_one, zero_smul, one_smul,
    zero_add]

@[simp]
theorem curvePlusPointAddEquiv_symm_one_one :
    curvePlusPointAddEquiv.symm (1, 1) = curvePlusPointNegI := by
  rw [curvePlusPointAddEquiv_symm_apply, ZMod.val_one, one_smul, one_smul,
    curvePlusPointZero_add_pointI]

@[simp]
theorem curvePlusPointAddEquiv_pointZero :
    curvePlusPointAddEquiv curvePlusPointZero = (1, 0) := by
  rw [← curvePlusPointAddEquiv_symm_one_zero, AddEquiv.apply_symm_apply]

@[simp]
theorem curvePlusPointAddEquiv_pointI :
    curvePlusPointAddEquiv curvePlusPointI = (0, 1) := by
  rw [← curvePlusPointAddEquiv_symm_zero_one, AddEquiv.apply_symm_apply]

@[simp]
theorem curvePlusPointAddEquiv_pointNegI :
    curvePlusPointAddEquiv curvePlusPointNegI = (1, 1) := by
  rw [← curvePlusPointAddEquiv_symm_one_one, AddEquiv.apply_symm_apply]

/-- `E₊(Qi)` has cardinality `4`. -/
theorem curvePlus_card : Nat.card (curvePlus Qi).toAffine.Point = 4 := by
  rw [Nat.card_congr curvePlusPointAddEquiv.toEquiv, Nat.card_eq_fintype_card]
  decide

/-! #### Exact torsion classification for $E_-(\mathbb{Q}(i)) : y^2 = x^3 - x$ -/

private lemma curveMinus_nonsingular_of_eq {x y : Qi} (h : y ^ 2 = x ^ 3 - x)
    (hnd : 3 * x ^ 2 - 1 ≠ 0 ∨ 2 * y ≠ 0) :
    (curveMinus Qi).toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff', curveMinus_equation_iff]
  refine ⟨h, ?_⟩
  simp only [curveMinus_a₁, curveMinus_a₂, curveMinus_a₃, curveMinus_a₄,
    zero_mul, mul_zero, add_zero, zero_sub, neg_ne_zero]
  simpa [sub_eq_add_neg] using hnd

private lemma one_sub_iQi_ne_zero : (1 - iQi : Qi) ≠ 0 := by
  intro h
  have hi : iQi = 1 := (sub_eq_zero.mp h).symm
  have h2 : (-1 : Qi) = 1 := by rw [← iQi_sq, hi]; norm_num
  norm_num at h2

private lemma one_add_iQi_ne_zero : (1 + iQi : Qi) ≠ 0 := by
  intro h
  have hi : iQi = -1 := eq_neg_of_add_eq_zero_right h
  have h2 : (-1 : Qi) = 1 := by rw [← iQi_sq, hi]; norm_num
  norm_num at h2

/-- The order-`2` point `(0, 0)` on `curveMinus Qi`. -/
noncomputable def curveMinusPointZero : (curveMinus Qi).toAffine.Point :=
  Affine.Point.some 0 0 (curveMinus_nonsingular_of_eq (by ring) (Or.inl (by norm_num)))

/-- The order-`2` point `(1, 0)` on `curveMinus Qi`. -/
noncomputable def curveMinusPointOne : (curveMinus Qi).toAffine.Point :=
  Affine.Point.some 1 0 (curveMinus_nonsingular_of_eq (by ring) (Or.inl (by norm_num)))

/-- The order-`2` point `(-1, 0)` on `curveMinus Qi`. -/
noncomputable def curveMinusPointNegOne : (curveMinus Qi).toAffine.Point :=
  Affine.Point.some (-1) 0 (curveMinus_nonsingular_of_eq (by ring) (Or.inl (by norm_num)))

/-- The order-`4` point `(i, 1 - i)` on `curveMinus Qi`. -/
noncomputable def curveMinusPointIOneSubI : (curveMinus Qi).toAffine.Point :=
  Affine.Point.some iQi (1 - iQi) (curveMinus_nonsingular_of_eq
    (by linear_combination (1 - iQi) * iQi_sq)
    (Or.inr (mul_ne_zero two_ne_zero_qi one_sub_iQi_ne_zero)))

/-- The order-`4` point `(i, -(1 - i))` on `curveMinus Qi`. -/
noncomputable def curveMinusPointINegOneSubI : (curveMinus Qi).toAffine.Point :=
  Affine.Point.some iQi (-(1 - iQi)) (curveMinus_nonsingular_of_eq
    (by linear_combination (1 - iQi) * iQi_sq)
    (Or.inr (mul_ne_zero two_ne_zero_qi (neg_ne_zero.mpr one_sub_iQi_ne_zero))))

/-- The order-`4` point `(-i, 1 + i)` on `curveMinus Qi`. -/
noncomputable def curveMinusPointNegIOneAddI : (curveMinus Qi).toAffine.Point :=
  Affine.Point.some (-iQi) (1 + iQi) (curveMinus_nonsingular_of_eq
    (by linear_combination (1 + iQi) * iQi_sq)
    (Or.inr (mul_ne_zero two_ne_zero_qi one_add_iQi_ne_zero)))

/-- The order-`4` point `(-i, -(1 + i))` on `curveMinus Qi`. -/
noncomputable def curveMinusPointNegINegOneAddI : (curveMinus Qi).toAffine.Point :=
  Affine.Point.some (-iQi) (-(1 + iQi)) (curveMinus_nonsingular_of_eq
    (by linear_combination (1 + iQi) * iQi_sq)
    (Or.inr (mul_ne_zero two_ne_zero_qi (neg_ne_zero.mpr one_add_iQi_ne_zero))))

@[simp] theorem curveMinusPointZero_ne_zero : curveMinusPointZero ≠ 0 :=
  Affine.Point.some_ne_zero _
@[simp] theorem curveMinusPointOne_ne_zero : curveMinusPointOne ≠ 0 :=
  Affine.Point.some_ne_zero _
@[simp] theorem curveMinusPointNegOne_ne_zero : curveMinusPointNegOne ≠ 0 :=
  Affine.Point.some_ne_zero _
@[simp] theorem curveMinusPointIOneSubI_ne_zero : curveMinusPointIOneSubI ≠ 0 :=
  Affine.Point.some_ne_zero _
@[simp] theorem curveMinusPointINegOneSubI_ne_zero : curveMinusPointINegOneSubI ≠ 0 :=
  Affine.Point.some_ne_zero _
@[simp] theorem curveMinusPointNegIOneAddI_ne_zero : curveMinusPointNegIOneAddI ≠ 0 :=
  Affine.Point.some_ne_zero _
@[simp] theorem curveMinusPointNegINegOneAddI_ne_zero : curveMinusPointNegINegOneAddI ≠ 0 :=
  Affine.Point.some_ne_zero _

@[simp] theorem curveMinusPointZero_xCoord : curveMinusPointZero.xCoord = 0 := by
  dsimp only [curveMinusPointZero]; rw [Affine.Point.xCoord_some]

@[simp] theorem curveMinusPointZero_yCoord : curveMinusPointZero.yCoord = 0 := by
  dsimp only [curveMinusPointZero]; rw [Affine.Point.yCoord_some]

@[simp] theorem curveMinusPointOne_xCoord : curveMinusPointOne.xCoord = 1 := by
  dsimp only [curveMinusPointOne]; rw [Affine.Point.xCoord_some]

@[simp] theorem curveMinusPointOne_yCoord : curveMinusPointOne.yCoord = 0 := by
  dsimp only [curveMinusPointOne]; rw [Affine.Point.yCoord_some]

@[simp] theorem curveMinusPointNegOne_xCoord : curveMinusPointNegOne.xCoord = -1 := by
  dsimp only [curveMinusPointNegOne]; rw [Affine.Point.xCoord_some]

@[simp] theorem curveMinusPointNegOne_yCoord : curveMinusPointNegOne.yCoord = 0 := by
  dsimp only [curveMinusPointNegOne]; rw [Affine.Point.yCoord_some]

@[simp] theorem curveMinusPointIOneSubI_xCoord : curveMinusPointIOneSubI.xCoord = iQi := by
  dsimp only [curveMinusPointIOneSubI]; rw [Affine.Point.xCoord_some]

@[simp] theorem curveMinusPointIOneSubI_yCoord : curveMinusPointIOneSubI.yCoord = 1 - iQi := by
  dsimp only [curveMinusPointIOneSubI]; rw [Affine.Point.yCoord_some]

@[simp] theorem curveMinusPointINegOneSubI_xCoord : curveMinusPointINegOneSubI.xCoord = iQi := by
  dsimp only [curveMinusPointINegOneSubI]; rw [Affine.Point.xCoord_some]

@[simp] theorem curveMinusPointINegOneSubI_yCoord :
    curveMinusPointINegOneSubI.yCoord = -(1 - iQi) := by
  dsimp only [curveMinusPointINegOneSubI]; rw [Affine.Point.yCoord_some]

@[simp] theorem curveMinusPointNegIOneAddI_xCoord : curveMinusPointNegIOneAddI.xCoord = -iQi := by
  dsimp only [curveMinusPointNegIOneAddI]; rw [Affine.Point.xCoord_some]

@[simp] theorem curveMinusPointNegIOneAddI_yCoord :
    curveMinusPointNegIOneAddI.yCoord = 1 + iQi := by
  dsimp only [curveMinusPointNegIOneAddI]; rw [Affine.Point.yCoord_some]

@[simp] theorem curveMinusPointNegINegOneAddI_xCoord :
    curveMinusPointNegINegOneAddI.xCoord = -iQi := by
  dsimp only [curveMinusPointNegINegOneAddI]; rw [Affine.Point.xCoord_some]

@[simp] theorem curveMinusPointNegINegOneAddI_yCoord :
    curveMinusPointNegINegOneAddI.yCoord = -(1 + iQi) := by
  dsimp only [curveMinusPointNegINegOneAddI]; rw [Affine.Point.yCoord_some]

private lemma curveMinus_two_nsmul_eq_zero_cases (P : (curveMinus Qi).toAffine.Point)
    (h2P : (2 : ℕ) • P = 0) :
    P = 0 ∨ P = curveMinusPointZero ∨ P = curveMinusPointOne ∨ P = curveMinusPointNegOne := by
  rcases P with _ | ⟨x, y, h⟩
  · exact Or.inl rfl
  · have hy : y = 0 := by
      let e := AddEquiv.cast (M := fun V : WeierstrassCurve Qi ↦ V.toAffine.Point)
        (curveMinus_def Qi)
      have h2' : (2 : ℕ) • (Affine.Point.some x y ((curveMinus_def Qi) ▸ h) :
          (shortCurve (-1 : Qi) 0).toAffine.Point) = 0 := by
        have hcast : e (.some x y h) = .some x y ((curveMinus_def Qi) ▸ h) :=
          addEquivCast_some (curveMinus_def Qi) h
        rw [← hcast, ← map_nsmul, h2P, map_zero]
      exact y_eq_zero_of_order_two two_ne_zero_qi ((curveMinus_def Qi) ▸ h) h2'
    subst hy
    have heq := (curveMinus_equation_iff x 0).mp h.1
    have hfac : x * ((x - 1) * (x + 1)) = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp hfac with rfl | hfac2
    · exact Or.inr (Or.inl rfl)
    · rcases mul_eq_zero.mp hfac2 with hx1 | hxm1
      · have hx : x = 1 := sub_eq_zero.mp hx1
        subst hx
        exact Or.inr (Or.inr (Or.inl rfl))
      · have hx : x = -1 := eq_neg_of_add_eq_zero_left hxm1
        subst hx
        exact Or.inr (Or.inr (Or.inr rfl))

/-- Complete classification of the points of $E_-(\mathbb{Q}(i))$: there are exactly `8`
points. -/
theorem curveMinus_point_eq_cases (P : (curveMinus Qi).toAffine.Point) :
    P = 0 ∨ P = curveMinusPointZero ∨ P = curveMinusPointOne ∨ P = curveMinusPointNegOne ∨
      P = curveMinusPointIOneSubI ∨ P = curveMinusPointINegOneSubI ∨
      P = curveMinusPointNegIOneAddI ∨ P = curveMinusPointNegINegOneAddI := by
  by_cases h2P : (2 : ℕ) • P = 0
  · rcases curveMinus_two_nsmul_eq_zero_cases P h2P with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · have h4P : (2 : ℕ) • ((2 : ℕ) • P) = 0 := by
      rw [← mul_nsmul]
      exact four_nsmul_eq_zero_curveMinus P
    have hord2 : addOrderOf ((2 : ℕ) • P) = 2 := addOrderOf_eq_prime h4P h2P
    let e := AddEquiv.cast (M := fun V : WeierstrassCurve Qi ↦ V.toAffine.Point) (curveMinus_def Qi)
    have hord2' : addOrderOf (e ((2 : ℕ) • P)) = 2 := by rw [e.addOrderOf_eq, hord2]
    obtain ⟨r, hr, h2P_eq⟩ := (shortCurve_addOrderOf_eq_two_iff (-1 : Qi) 0 _).mp hord2'
    have hP0 : e P ≠ 0 := fun h0 ↦
      h2P (e.injective (by rw [map_nsmul, h0, smul_zero, map_zero]))
    obtain ⟨x, y, hxy, hP_eq⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
    rw [map_nsmul, hP_eq] at h2P_eq
    have hreq : r ^ 3 - r = 0 := by
      have := (shortCurve_equation_iff (-1 : Qi) 0 r 0).mp hr.1
      linear_combination -this
    have hr_cases : r = 0 ∨ r = 1 ∨ r = -1 := by
      have hfac : r * ((r - 1) * (r + 1)) = 0 := by linear_combination hreq
      rcases mul_eq_zero.mp hfac with r0 | hfac2
      · exact Or.inl r0
      · rcases mul_eq_zero.mp hfac2 with hr1 | hrm1
        · exact Or.inr (Or.inl (sub_eq_zero.mp hr1))
        · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hrm1))
    rcases hr_cases with rfl | rfl | rfl
    · obtain ⟨x', y', h', hEq, hx2, hy2⟩ :=
        (shortCurve_zero_right_two_nsmul_eq_zero_zero_iff (by norm_num : (-1 : Qi) ≠ 0)
          (.some x y hxy)).mp h2P_eq
      obtain ⟨rfl, rfl⟩ := (Affine.Point.some.injEq ..).mp hEq
      have hx_fac : (x - iQi) * (x + iQi) = 0 := by linear_combination hx2 - iQi_sq
      have hPe : P = e.symm (.some x y hxy) := e.symm_apply_eq.mpr hP_eq
      have he_symm_some : ∀ {u v : Qi} (huv : (shortCurve (-1 : Qi) 0).toAffine.Nonsingular u v)
          (huv' : (curveMinus Qi).toAffine.Nonsingular u v),
          e.symm (.some u v huv) = .some u v huv' := fun huv huv' ↦ by
        rw [show e = AddEquiv.cast (M := fun V : WeierstrassCurve Qi ↦ V.toAffine.Point)
          (curveMinus_def Qi) from rfl, addEquivCast_symm_some (curveMinus_def Qi) huv]
      rcases mul_eq_zero.mp hx_fac with hxi | hxni
      · have hx : x = iQi := sub_eq_zero.mp hxi
        subst hx
        have hy_fac : (y - (1 - iQi)) * (y + (1 - iQi)) = 0 := by
          linear_combination hy2 + (2 * iQi - 1) * iQi_sq
        rcases mul_eq_zero.mp hy_fac with hy1 | hy2'
        · have hy : y = 1 - iQi := sub_eq_zero.mp hy1
          subst hy
          right; right; right; right; left
          exact hPe.trans (he_symm_some hxy _)
        · have hy : y = -(1 - iQi) := eq_neg_of_add_eq_zero_left hy2'
          subst hy
          right; right; right; right; right; left
          exact hPe.trans (he_symm_some hxy _)
      · have hx : x = -iQi := eq_neg_of_add_eq_zero_left hxni
        subst hx
        have hy_fac : (y - (1 + iQi)) * (y + (1 + iQi)) = 0 := by
          linear_combination hy2 - (2 * iQi + 1) * iQi_sq
        rcases mul_eq_zero.mp hy_fac with hy1 | hy2'
        · have hy : y = 1 + iQi := sub_eq_zero.mp hy1
          subst hy
          right; right; right; right; right; right; left
          exact hPe.trans (he_symm_some hxy _)
        · have hy : y = -(1 + iQi) := eq_neg_of_add_eq_zero_left hy2'
          subst hy
          right; right; right; right; right; right; right
          exact hPe.trans (he_symm_some hxy _)
    · have hsq := shortCurve_two_nsmul_eq_two_torsion_sq hxy hr h2P_eq
      have hval : (3 * (1 : Qi) ^ 2 + (-1)) = 2 := by norm_num
      rw [hval] at hsq
      exact absurd hsq not_isSquare_two_qi
    · have hsq := shortCurve_two_nsmul_eq_two_torsion_sq hxy hr h2P_eq
      have hval : (3 * (-1 : Qi) ^ 2 + (-1)) = 2 := by norm_num
      rw [hval] at hsq
      exact absurd hsq not_isSquare_two_qi

private lemma two_nsmul_curveMinusPointOne : (2 : ℕ) • curveMinusPointOne = 0 := by
  rw [two_nsmul]
  exact Affine.Point.add_self_of_Y_eq (by
    change (0 : Qi) = (curveMinus Qi).toAffine.negY 1 0
    simp [Affine.negY])

private lemma two_nsmul_curveMinusPointIOneSubI :
    (2 : ℕ) • curveMinusPointIOneSubI = curveMinusPointZero := by
  let e := AddEquiv.cast (M := fun V : WeierstrassCurve Qi ↦ V.toAffine.Point) (curveMinus_def Qi)
  have h1 : e curveMinusPointIOneSubI =
      Affine.Point.some iQi (1 - iQi)
        ((curveMinus_def Qi) ▸ curveMinus_nonsingular_of_eq
          (by linear_combination (1 - iQi) * iQi_sq)
          (Or.inr (mul_ne_zero two_ne_zero_qi one_sub_iQi_ne_zero))) :=
    addEquivCast_some (curveMinus_def Qi) _
  have h0 : e curveMinusPointZero =
      Affine.Point.some 0 0 (shortCurve_zero_right_nonsingular_zero_zero (by norm_num)) :=
    addEquivCast_some (curveMinus_def Qi) _
  apply e.injective
  rw [map_nsmul, h1, h0]
  refine (shortCurve_zero_right_two_nsmul_eq_zero_zero_iff (by norm_num : (-1 : Qi) ≠ 0) _).mpr ?_
  refine ⟨iQi, 1 - iQi, _, rfl, iQi_sq, ?_⟩
  linear_combination (1 - 2 * iQi) * iQi_sq

private lemma four_nsmul_curveMinusPointIOneSubI :
    (4 : ℕ) • curveMinusPointIOneSubI = 0 :=
  four_nsmul_eq_zero_curveMinus _

private lemma neg_curveMinusPointIOneSubI :
    -curveMinusPointIOneSubI = curveMinusPointINegOneSubI := by
  apply Affine.Point.eq_of_coords (neg_ne_zero.mpr curveMinusPointIOneSubI_ne_zero)
    curveMinusPointINegOneSubI_ne_zero
  · rw [Affine.Point.xCoord_neg, curveMinusPointIOneSubI_xCoord,
      curveMinusPointINegOneSubI_xCoord]
  · rw [Affine.Point.yCoord_neg curveMinusPointIOneSubI_ne_zero,
      curveMinusPointIOneSubI_xCoord, curveMinusPointIOneSubI_yCoord,
      curveMinusPointINegOneSubI_yCoord]
    simp [Affine.negY]

private lemma three_nsmul_curveMinusPointIOneSubI :
    (3 : ℕ) • curveMinusPointIOneSubI = curveMinusPointINegOneSubI := by
  have h3eq : (3 : ℕ) • curveMinusPointIOneSubI = -curveMinusPointIOneSubI := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul, four_nsmul_curveMinusPointIOneSubI]
  rw [h3eq, neg_curveMinusPointIOneSubI]

private lemma curveMinusPointOne_add_zero :
    curveMinusPointOne + curveMinusPointZero = curveMinusPointNegOne := by
  have h2_0 : (2 : ℕ) • curveMinusPointZero = 0 := by
    rw [two_nsmul]
    exact Affine.Point.add_self_of_Y_eq (by
      change (0 : Qi) = (curveMinus Qi).toAffine.negY 0 0
      simp [Affine.negY])
  have h2_sum : (2 : ℕ) • (curveMinusPointOne + curveMinusPointZero) = 0 := by
    rw [nsmul_add, two_nsmul_curveMinusPointOne, h2_0, add_zero]
  rcases curveMinus_two_nsmul_eq_zero_cases (curveMinusPointOne + curveMinusPointZero) h2_sum with
    h0 | hz | h1 | hn1
  · exfalso
    have hneg : curveMinusPointZero = -curveMinusPointZero :=
      eq_neg_of_add_eq_zero_left (by rwa [← two_nsmul])
    have heq : curveMinusPointOne = curveMinusPointZero :=
      (eq_neg_of_add_eq_zero_left h0).trans hneg.symm
    have hx := congrArg Affine.Point.xCoord heq
    simp only [curveMinusPointOne_xCoord, curveMinusPointZero_xCoord] at hx
    exact one_ne_zero hx
  · exact absurd (add_eq_right.mp hz) curveMinusPointOne_ne_zero
  · exact absurd (add_eq_left.mp h1) curveMinusPointZero_ne_zero
  · exact hn1

private lemma curveMinusPointOne_add_iOneSubI :
    curveMinusPointOne + curveMinusPointIOneSubI = curveMinusPointNegINegOneAddI := by
  have hX : (1 : Qi) ≠ iQi := by
    intro h
    have := congrArg (fun z : Qi ↦ z ^ 2) h
    rw [one_pow, iQi_sq] at this
    exact (by norm_num : (1 : Qi) ≠ -1) this
  have hsum_ne : curveMinusPointOne + curveMinusPointIOneSubI ≠ 0 := by
    change Affine.Point.some 1 0 _ + Affine.Point.some iQi (1 - iQi) _ ≠ 0
    rw [Affine.Point.add_of_X_ne hX]
    exact Affine.Point.some_ne_zero _
  apply Affine.Point.eq_of_coords hsum_ne curveMinusPointNegINegOneAddI_ne_zero
  · rw [curveMinusPointNegINegOneAddI_xCoord]
    change (Affine.Point.some 1 0 _ + Affine.Point.some iQi (1 - iQi) _).xCoord = -iQi
    rw [Affine.Point.add_of_X_ne hX, Affine.Point.xCoord_some, Affine.addX,
      Affine.slope_of_X_ne hX]
    have h1i : 1 - iQi ≠ 0 := fun h ↦ hX (sub_eq_zero.mp h)
    have hslope : (0 - (1 - iQi)) / (1 - iQi) = -1 := by
      rw [zero_sub, neg_div, div_self h1i]
    rw [hslope]
    simp only [curveMinus_a₁, curveMinus_a₂]
    ring
  · rw [curveMinusPointNegINegOneAddI_yCoord]
    change (Affine.Point.some 1 0 _ + Affine.Point.some iQi (1 - iQi) _).yCoord = -(1 + iQi)
    rw [Affine.Point.add_of_X_ne hX, Affine.Point.yCoord_some, Affine.addY,
      Affine.slope_of_X_ne hX, Affine.negAddY]
    have h1i : 1 - iQi ≠ 0 := fun h ↦ hX (sub_eq_zero.mp h)
    have hslope : (0 - (1 - iQi)) / (1 - iQi) = -1 := by
      rw [zero_sub, neg_div, div_self h1i]
    rw [hslope]
    simp only [Affine.negY, Affine.addX, curveMinus_a₁, curveMinus_a₂, curveMinus_a₃]
    ring

private lemma curveMinusPointOne_add_three_smul_iOneSubI :
    curveMinusPointOne + (3 : ℕ) • curveMinusPointIOneSubI = curveMinusPointNegIOneAddI := by
  have hneg : curveMinusPointOne + (3 : ℕ) • curveMinusPointIOneSubI =
      -(curveMinusPointOne + curveMinusPointIOneSubI) := by
    have h1 := two_nsmul_curveMinusPointOne
    have h4 := four_nsmul_curveMinusPointIOneSubI
    apply eq_neg_of_add_eq_zero_left
    calc (curveMinusPointOne + (3 : ℕ) • curveMinusPointIOneSubI) +
          (curveMinusPointOne + curveMinusPointIOneSubI)
        = (2 : ℕ) • curveMinusPointOne + (4 : ℕ) • curveMinusPointIOneSubI := by
            rw [two_nsmul, show (4 : ℕ) = 3 + 1 by rfl, add_nsmul, one_nsmul]
            abel
      _ = 0 := by rw [h1, h4, add_zero]
  rw [hneg, curveMinusPointOne_add_iOneSubI]
  apply Affine.Point.eq_of_coords (neg_ne_zero.mpr curveMinusPointNegINegOneAddI_ne_zero)
    curveMinusPointNegIOneAddI_ne_zero
  · rw [Affine.Point.xCoord_neg, curveMinusPointNegINegOneAddI_xCoord,
      curveMinusPointNegIOneAddI_xCoord]
  · rw [Affine.Point.yCoord_neg curveMinusPointNegINegOneAddI_ne_zero,
      curveMinusPointNegINegOneAddI_xCoord, curveMinusPointNegINegOneAddI_yCoord,
      curveMinusPointNegIOneAddI_yCoord]
    simp [Affine.negY]

/-- Explicit additive group isomorphism $E_-(\mathbb{Q}(i)) \simeq \mathbb{Z}_2 \oplus
\mathbb{Z}_4$. -/
noncomputable def curveMinusPointAddEquiv :
    (curveMinus Qi).toAffine.Point ≃+ ZMod 2 × ZMod 4 := by
  have h2 : (2 : ℕ) • curveMinusPointOne = 0 := two_nsmul_curveMinusPointOne
  have h4 : (4 : ℕ) • curveMinusPointIOneSubI = 0 := four_nsmul_curveMinusPointIOneSubI
  let f : ZMod 2 × ZMod 4 →+ (curveMinus Qi).toAffine.Point :=
    { toFun := fun p ↦ p.1.val • curveMinusPointOne + p.2.val • curveMinusPointIOneSubI
      map_zero' := by simp only [Prod.fst_zero, Prod.snd_zero, ZMod.val_zero, zero_smul, add_zero]
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, zmod_val_nsmul_add h2, zmod_val_nsmul_add h4]
        abel }
  have hz1_2 : (1 : ZMod 2).val = 1 := rfl
  have hz1_4 : (1 : ZMod 4).val = 1 := rfl
  have hz2 : (2 : ZMod 4).val = 2 := rfl
  have hz3 : (3 : ZMod 4).val = 3 := rfl
  have hf_apply : ∀ a b,
      f (a, b) = a.val • curveMinusPointOne + b.val • curveMinusPointIOneSubI := fun _ _ ↦ rfl
  have hbij : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).mpr fun p hp ↦ ?_, fun P ↦ ?_⟩
    · rcases p with ⟨a, b⟩
      rcases zmod2_eq_cases a with rfl | rfl <;>
        rcases zmod4_eq_cases b with rfl | rfl | rfl | rfl
      · rfl
      · rw [hf_apply, ZMod.val_zero, hz1_4, zero_smul, one_smul, zero_add] at hp
        exact absurd hp curveMinusPointIOneSubI_ne_zero
      · rw [hf_apply, ZMod.val_zero, hz2, zero_smul, zero_add,
          two_nsmul_curveMinusPointIOneSubI] at hp
        exact absurd hp curveMinusPointZero_ne_zero
      · rw [hf_apply, ZMod.val_zero, hz3, zero_smul, zero_add,
          three_nsmul_curveMinusPointIOneSubI] at hp
        exact absurd hp curveMinusPointINegOneSubI_ne_zero
      · rw [hf_apply, hz1_2, ZMod.val_zero, one_smul, zero_smul, add_zero] at hp
        exact absurd hp curveMinusPointOne_ne_zero
      · rw [hf_apply, hz1_2, hz1_4, one_smul, one_smul,
          curveMinusPointOne_add_iOneSubI] at hp
        exact absurd hp curveMinusPointNegINegOneAddI_ne_zero
      · rw [hf_apply, hz1_2, hz2, one_smul, two_nsmul_curveMinusPointIOneSubI,
          curveMinusPointOne_add_zero] at hp
        exact absurd hp curveMinusPointNegOne_ne_zero
      · rw [hf_apply, hz1_2, hz3, one_smul,
          curveMinusPointOne_add_three_smul_iOneSubI] at hp
        exact absurd hp curveMinusPointNegIOneAddI_ne_zero
    · rcases curveMinus_point_eq_cases P with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(0, 0), map_zero f⟩
      · exact ⟨(0, 2), by
          rw [hf_apply, ZMod.val_zero, hz2, zero_smul, zero_add,
            two_nsmul_curveMinusPointIOneSubI]⟩
      · exact ⟨(1, 0), by
          rw [hf_apply, hz1_2, ZMod.val_zero, one_smul, zero_smul, add_zero]⟩
      · exact ⟨(1, 2), by
          rw [hf_apply, hz1_2, hz2, one_smul, two_nsmul_curveMinusPointIOneSubI,
            curveMinusPointOne_add_zero]⟩
      · exact ⟨(0, 1), by
          rw [hf_apply, ZMod.val_zero, hz1_4, zero_smul, one_smul, zero_add]⟩
      · exact ⟨(0, 3), by
          rw [hf_apply, ZMod.val_zero, hz3, zero_smul, zero_add,
            three_nsmul_curveMinusPointIOneSubI]⟩
      · exact ⟨(1, 3), by
          rw [hf_apply, hz1_2, hz3, one_smul, curveMinusPointOne_add_three_smul_iOneSubI]⟩
      · exact ⟨(1, 1), by
          rw [hf_apply, hz1_2, hz1_4, one_smul, one_smul, curveMinusPointOne_add_iOneSubI]⟩
  exact (AddEquiv.ofBijective f hbij).symm

theorem curveMinusPointAddEquiv_symm_apply (p : ZMod 2 × ZMod 4) :
    curveMinusPointAddEquiv.symm p =
      p.1.val • curveMinusPointOne + p.2.val • curveMinusPointIOneSubI := by rfl

@[simp]
theorem curveMinusPointAddEquiv_symm_zero_one :
    curveMinusPointAddEquiv.symm (0, 1) = curveMinusPointIOneSubI := by
  rw [curveMinusPointAddEquiv_symm_apply, ZMod.val_zero, show (1 : ZMod 4).val = 1 by rfl,
    zero_smul, one_smul, zero_add]

@[simp]
theorem curveMinusPointAddEquiv_symm_zero_two :
    curveMinusPointAddEquiv.symm (0, 2) = curveMinusPointZero := by
  rw [curveMinusPointAddEquiv_symm_apply, ZMod.val_zero, show (2 : ZMod 4).val = 2 by rfl,
    zero_smul, zero_add, two_nsmul_curveMinusPointIOneSubI]

@[simp]
theorem curveMinusPointAddEquiv_symm_zero_three :
    curveMinusPointAddEquiv.symm (0, 3) = curveMinusPointINegOneSubI := by
  rw [curveMinusPointAddEquiv_symm_apply, ZMod.val_zero, show (3 : ZMod 4).val = 3 by rfl,
    zero_smul, zero_add, three_nsmul_curveMinusPointIOneSubI]

@[simp]
theorem curveMinusPointAddEquiv_symm_one_zero :
    curveMinusPointAddEquiv.symm (1, 0) = curveMinusPointOne := by
  rw [curveMinusPointAddEquiv_symm_apply, ZMod.val_one, ZMod.val_zero, one_smul, zero_smul,
    add_zero]

@[simp]
theorem curveMinusPointAddEquiv_symm_one_one :
    curveMinusPointAddEquiv.symm (1, 1) = curveMinusPointNegINegOneAddI := by
  rw [curveMinusPointAddEquiv_symm_apply, ZMod.val_one, show (1 : ZMod 4).val = 1 by rfl,
    one_smul, one_smul, curveMinusPointOne_add_iOneSubI]

@[simp]
theorem curveMinusPointAddEquiv_symm_one_two :
    curveMinusPointAddEquiv.symm (1, 2) = curveMinusPointNegOne := by
  rw [curveMinusPointAddEquiv_symm_apply, ZMod.val_one, show (2 : ZMod 4).val = 2 by rfl,
    one_smul, two_nsmul_curveMinusPointIOneSubI, curveMinusPointOne_add_zero]

@[simp]
theorem curveMinusPointAddEquiv_symm_one_three :
    curveMinusPointAddEquiv.symm (1, 3) = curveMinusPointNegIOneAddI := by
  rw [curveMinusPointAddEquiv_symm_apply, ZMod.val_one, show (3 : ZMod 4).val = 3 by rfl,
    one_smul, curveMinusPointOne_add_three_smul_iOneSubI]

@[simp]
theorem curveMinusPointAddEquiv_pointZero :
    curveMinusPointAddEquiv curveMinusPointZero = (0, 2) := by
  rw [← curveMinusPointAddEquiv_symm_zero_two, AddEquiv.apply_symm_apply]

@[simp]
theorem curveMinusPointAddEquiv_pointOne :
    curveMinusPointAddEquiv curveMinusPointOne = (1, 0) := by
  rw [← curveMinusPointAddEquiv_symm_one_zero, AddEquiv.apply_symm_apply]

@[simp]
theorem curveMinusPointAddEquiv_pointNegOne :
    curveMinusPointAddEquiv curveMinusPointNegOne = (1, 2) := by
  rw [← curveMinusPointAddEquiv_symm_one_two, AddEquiv.apply_symm_apply]

@[simp]
theorem curveMinusPointAddEquiv_pointIOneSubI :
    curveMinusPointAddEquiv curveMinusPointIOneSubI = (0, 1) := by
  rw [← curveMinusPointAddEquiv_symm_zero_one, AddEquiv.apply_symm_apply]

@[simp]
theorem curveMinusPointAddEquiv_pointINegOneSubI :
    curveMinusPointAddEquiv curveMinusPointINegOneSubI = (0, 3) := by
  rw [← curveMinusPointAddEquiv_symm_zero_three, AddEquiv.apply_symm_apply]

@[simp]
theorem curveMinusPointAddEquiv_pointNegIOneAddI :
    curveMinusPointAddEquiv curveMinusPointNegIOneAddI = (1, 3) := by
  rw [← curveMinusPointAddEquiv_symm_one_three, AddEquiv.apply_symm_apply]

@[simp]
theorem curveMinusPointAddEquiv_pointNegINegOneAddI :
    curveMinusPointAddEquiv curveMinusPointNegINegOneAddI = (1, 1) := by
  rw [← curveMinusPointAddEquiv_symm_one_one, AddEquiv.apply_symm_apply]

/-- `E₋(Qi)` has cardinality `8`. -/
theorem curveMinus_card : Nat.card (curveMinus Qi).toAffine.Point = 8 := by
  rw [Nat.card_congr curveMinusPointAddEquiv.toEquiv, Nat.card_eq_fintype_card]
  decide

end Papers.arxiv_1005_1528
