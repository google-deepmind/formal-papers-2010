module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. De Loera, C. Hillar, P. N. Malkin, M.
   Omar, "Recognizing Graph Theoretic Properties with Polynomial Ideals", arXiv:1002.4435,
   https://arxiv.org/abs/1002.4435. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Computability.Complexity.GraphMetric
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryGaussian
public import Papers.arxiv_1002_4435.NonThreeColoringReduction

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Recognition for Degree-1 3-Colorability Certificates (Section 2)

Formalizes polynomial-time recognition (`inP_hasDegOneNullstellensatzCert`,
`inP_hasCycleCoverParityCond`) from Section 2 of J. A. De Loera, C. Hillar, P. N. Malkin, and
M. Omar, *"Recognizing Graph Theoretic Properties with Polynomial Ideals"* (`arXiv:1002.4435v3`),
and publicly re-exports `Papers.arxiv_1002_4435.NonThreeColoringReduction` (`lem_deg1equiv`,
`thm_non3color`, `not_colorable_of_hasCycleCoverParityCond`):

1. **Polynomial-time recognition**: membership in `Computability.InP SimpleGraph.encodeFinGraph`
   for both `HasDegOneNullstellensatzCert` and `HasCycleCoverParityCond` via binary Gaussian
   elimination (`PaperLib.Computability.InP.of_exists_zmod_two_mulVec_eq`).

All declarations live in `namespace Papers.arxiv_1002_4435` and depend only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

- Source paper (`arXiv:1002.4435v3`, Section 2, lines 296–299, 572–575): Polynomial-time
  recognition of degree-1 3-colorability Nullstellensatz certificates.
-/

public section

namespace Papers.arxiv_1002_4435

open MvPolynomial

/-! ### 1. Monomial Coefficient Helpers (Private) -/

section Helpers

variable {V : Type*}

private lemma x_mul_x_sq_eq_monomial (a b : V) :
    (X a * X b ^ 2 : MvPolynomial V (ZMod 2)) = monomial (arcMon a b) 1 := by
  rw [X, X_pow_eq_monomial, monomial_mul_monomial, mul_one, arcMon_def]


private lemma coeff_edgeParityPoly_local [DecidableEq V] {i j : V} {m : V →₀ ℕ} :
    (edgeParityPoly i j).coeff m =
      (if m = arcMon j i then 1 else 0) +
        (if m = arcMon i j then 1 else 0) +
        (if m = 0 then 1 else 0) := by
  have h : edgeParityPoly i j =
      monomial (arcMon j i) 1 + monomial (arcMon i j) 1 + monomial 0 1 := by
    rw [edgeParityPoly_def, mul_comm (X i ^ 2), x_mul_x_sq_eq_monomial,
      x_mul_x_sq_eq_monomial, monomial_zero', C_1]
  rw [h]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, eq_comm]


private lemma coeff_partialThreePoly [DecidableEq V] {i j k : V} {m : V →₀ ℕ} :
    (X i * X j ^ 2 + X j * X k ^ 2 : MvPolynomial V (ZMod 2)).coeff m =
      (if m = arcMon i j then 1 else 0) + (if m = arcMon j k then 1 else 0) := by
  rw [x_mul_x_sq_eq_monomial, x_mul_x_sq_eq_monomial]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, eq_comm]

private lemma coeff_chordlessFourPoly [DecidableEq V] {i j k l : V} {m : V →₀ ℕ} :
    (X i * X j ^ 2 + X j * X k ^ 2 + X k * X l ^ 2 + X l * X i ^ 2 :
        MvPolynomial V (ZMod 2)).coeff m =
      (if m = arcMon i j then 1 else 0) + (if m = arcMon j k then 1 else 0) +
        (if m = arcMon k l then 1 else 0) + (if m = arcMon l i then 1 else 0) := by
  rw [x_mul_x_sq_eq_monomial, x_mul_x_sq_eq_monomial,
    x_mul_x_sq_eq_monomial, x_mul_x_sq_eq_monomial]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, eq_comm]


private lemma single_three_ne_arcMon {v i j : V} (hij : i ≠ j) :
    Finsupp.single v 3 ≠ arcMon i j := by
  intro h
  have hv := congrArg (fun f : V →₀ ℕ ↦ f v) h
  rw [Finsupp.single_eq_same] at hv
  by_cases hvi : v = i
  · subst hvi; rw [arcMon_apply_fst_of_ne hij] at hv; omega
  · by_cases hvj : v = j
    · subst hvj; rw [arcMon_apply_snd_of_ne hij] at hv; omega
    · rw [arcMon_apply_of_ne (Ne.symm hvi) (Ne.symm hvj)] at hv; omega

private lemma arcMon_eq_iff_of_ne {u v a b : V} (hab : a ≠ b) :
    arcMon u v = arcMon a b ↔ u = a ∧ v = b := by
  constructor
  · intro h
    by_cases huv : u = v
    · subst huv
      have h3 : arcMon u u = Finsupp.single u 3 := by
        rw [arcMon_def, ← Finsupp.single_add]
      rw [h3] at h
      exact absurd h (single_three_ne_arcMon hab)
    · exact arcMon_inj_of_ne huv hab h
  · rintro ⟨rfl, rfl⟩; rfl

end Helpers

/-! ### 4. Polynomial-Time Recognition (`ejc.tex:296–299, 574`) -/

section PolyTimeRecognition

open Computability PaperLib.Computability

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
end LocalCombinators

private lemma nat_mul_add_div_mod {x y n : ℕ} (hy : y < n) :
    (x * n + y) / n = x ∧ (x * n + y) % n = y := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le y) hy
  rw [Nat.mul_comm x n]
  exact ⟨by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hy, add_zero],
    by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hy]⟩

private lemma nat_mul_add_lt {a b n m : ℕ} (ha : a < n) (hb : b < m) : a * m + b < n * m :=
  calc a * m + b < a * m + m := Nat.add_lt_add_left hb (a * m)
    _ = (a + 1) * m := by rw [Nat.add_one_mul]
    _ ≤ n * m := Nat.mul_le_mul_right m ha

private lemma boolToZMod2_or_disjoint {a b : Bool} (h : ¬ (a = true ∧ b = true)) :
    boolToZMod2 (a || b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> simp_all

private lemma boolToZMod2_decide (P : Prop) [Decidable P] :
    boolToZMod2 (decide P) = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

private def hSysRows (I : SimpleGraph.FinGraph) : ℕ :=
  1 + I.1 * I.1

private def hSysCols (I : SimpleGraph.FinGraph) : ℕ :=
  I.1 * I.1 + I.1 * I.1 * I.1 + I.1 * I.1 * I.1 * I.1

private def hSysRhs (p : SimpleGraph.FinGraph × ℕ) : Bool :=
  decide (p.2 = 0)

private noncomputable def valid3Bool (I : SimpleGraph.FinGraph) (i j k : ℕ) : Bool :=
  finGraphAdjBool I i j && finGraphAdjBool I j k && finGraphAdjBool I k i

private noncomputable def valid4Bool (I : SimpleGraph.FinGraph) (i j k l : ℕ) : Bool :=
  finGraphAdjBool I i j && finGraphAdjBool I j k &&
    finGraphAdjBool I k l && finGraphAdjBool I l i &&
    !(decide (i = k)) && !(decide (j = l)) &&
    !(finGraphAdjBool I i k) && !(finGraphAdjBool I j l)

private lemma valid3Bool_eq_true_iff (I : SimpleGraph.FinGraph) (i j k : ℕ) :
    valid3Bool I i j k = true ↔
      ∃ (hi : i < I.1) (hj : j < I.1) (hk : k < I.1),
        IsOrientedPartialThreeCycle I.2 ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ := by
  dsimp only [valid3Bool]
  simp only [Bool.and_eq_true, finGraphAdjBool_eq_true_iff, isOrientedPartialThreeCycle_iff]
  exact ⟨fun ⟨⟨⟨hi, hj, hij⟩, ⟨_, hk, hjk⟩⟩, ⟨_, _, hki⟩⟩ ↦ ⟨hi, hj, hk, hij, hjk, hki⟩,
    fun ⟨hi, hj, hk, hij, hjk, hki⟩ ↦ ⟨⟨⟨hi, hj, hij⟩, ⟨hj, hk, hjk⟩⟩, ⟨hk, hi, hki⟩⟩⟩

private lemma valid4Bool_eq_true_iff (I : SimpleGraph.FinGraph) (i j k l : ℕ) :
    valid4Bool I i j k l = true ↔
      ∃ (hi : i < I.1) (hj : j < I.1) (hk : k < I.1) (hl : l < I.1),
        IsOrientedChordlessFourCycle I.2 ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩ := by
  dsimp only [valid4Bool]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    decide_eq_true_eq, finGraphAdjBool_eq_true_iff, isOrientedChordlessFourCycle_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨hi, hj, hij⟩, ⟨_, hk, hjk⟩⟩, ⟨_, hl, hkl⟩⟩, ⟨_, _, hli⟩⟩, hik⟩, hjl⟩,
        hnik⟩, hnjl⟩
    exact ⟨hi, hj, hk, hl, hij, hjk, hkl, hli,
      fun h ↦ hik (congrArg Fin.val h), fun h ↦ hjl (congrArg Fin.val h),
      fun hadj ↦ hnik ⟨hi, hk, hadj⟩, fun hadj ↦ hnjl ⟨hj, hl, hadj⟩⟩
  · rintro ⟨hi, hj, hk, hl, hij, hjk, hkl, hli, hik, hjl, hnik, hnjl⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hi, hj, hij⟩, ⟨hj, hk, hjk⟩⟩, ⟨hk, hl, hkl⟩⟩, ⟨hl, hi, hli⟩⟩,
      fun h ↦ hik (Fin.ext h)⟩, fun h ↦ hjl (Fin.ext h)⟩,
      fun ⟨_, _, h⟩ ↦ hnik h⟩, fun ⟨_, _, h⟩ ↦ hnjl h⟩

private noncomputable def hSysCoeff (q : SimpleGraph.FinGraph × ℕ × ℕ) : Bool :=
  let I := q.1; let n := I.1; let r := q.2.1; let c := q.2.2
  let n2 := n * n; let n3 := n2 * n
  let isR0 := decide (r = 0); let u := (r - 1) / n; let v := (r - 1) % n
  if decide (c < n2) then
    let i := c / n; let j := c % n
    finGraphAdjBool I i j &&
      (isR0 || ((decide (u = i) && decide (v = j)) || (decide (u = j) && decide (v = i))))
  else if decide (c < n2 + n3) then
    let idx := c - n2
    let i := idx / n2; let j := (idx / n) % n; let k := idx % n
    !isR0 && valid3Bool I i j k &&
      ((decide (u = i) && decide (v = j)) || (decide (u = j) && decide (v = k)))
  else
    let idx := c - (n2 + n3)
    let i := idx / n3; let j := (idx / n2) % n; let k := (idx / n) % n; let l := idx % n
    !isR0 && valid4Bool I i j k l &&
      (((decide (u = i) && decide (v = j)) || (decide (u = j) && decide (v = k))) ||
        ((decide (u = k) && decide (v = l)) || (decide (u = l) && decide (v = i))))

private lemma computableInPolyTime_hSysRows :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit hSysRows := by
  have hN := computableInPolyTime_numVertices_finGraph
  exact (padd (pconst 1) (pmul hN hN)).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_hSysCols :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit hSysCols := by
  have hN := computableInPolyTime_numVertices_finGraph
  have hN2 := pmul hN hN; have hN3 := pmul hN2 hN
  exact (padd (padd hN2 hN3) (pmul hN3 hN)).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_hSysRhs :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
      encodeBool hSysRhs :=
  (peq psnd (pconst 0)).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_hSysCoeff :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph (encodeProdList unaryUnit unaryUnit))
      encodeBool hSysCoeff := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph (encodeProdList unaryUnit unaryUnit)
  have hI : ComputableInPolyTime enc SimpleGraph.encodeFinGraph (fun q ↦ q.1) := pfst
  have hN : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1) :=
    hI.comp computableInPolyTime_numVertices_finGraph
  have hr : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.1) := psnd.comp pfst
  have hc : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.2) := psnd.comp psnd
  have hN2 := pmul hN hN; have hN3 := pmul hN2 hN
  have hisR0 := peq hr (pconst 0); have hr1 := psub hr (pconst 1)
  have hu := pdiv hr1 hN; have hv := pmod hr1 hN
  let adj {f g : SimpleGraph.FinGraph × ℕ × ℕ → ℕ}
      (hf : ComputableInPolyTime enc unaryUnit f)
      (hg : ComputableInPolyTime enc unaryUnit g) :
      ComputableInPolyTime enc encodeBool (fun q ↦ finGraphAdjBool q.1 (f q) (g q)) :=
    (hI.prodMk (hf.prodMk hg)).comp computableInPolyTime_adj_finGraph
  let arcEq {f g : SimpleGraph.FinGraph × ℕ × ℕ → ℕ}
      (hf : ComputableInPolyTime enc unaryUnit f)
      (hg : ComputableInPolyTime enc unaryUnit g) :
      ComputableInPolyTime enc encodeBool
        (fun q ↦ decide ((q.2.1 - 1) / q.1.1 = f q) && decide ((q.2.1 - 1) % q.1.1 = g q)) :=
    (peq hu hf).and (peq hv hg)
  have hi1 := pdiv hc hN; have hj1 := pmod hc hN
  have hB1 := (adj hi1 hj1).and (hisR0.or ((arcEq hi1 hj1).or (arcEq hj1 hi1)))
  have hidx2 := psub hc hN2
  have hi2 := pdiv hidx2 hN2; have hj2 := pmod (pdiv hidx2 hN) hN; have hk2 := pmod hidx2 hN
  have hvalid3 := ((adj hi2 hj2).and (adj hj2 hk2)).and (adj hk2 hi2)
  have hB2 := (hisR0.not.and hvalid3).and ((arcEq hi2 hj2).or (arcEq hj2 hk2))
  have hidx3 := psub hc (padd hN2 hN3)
  have hi3 := pdiv hidx3 hN3; have hj3 := pmod (pdiv hidx3 hN2) hN
  have hk3 := pmod (pdiv hidx3 hN) hN; have hl3 := pmod hidx3 hN
  have hvalid4 :=
    (((((((adj hi3 hj3).and (adj hj3 hk3)).and (adj hk3 hl3)).and (adj hl3 hi3)).and
      (peq hi3 hk3).not).and (peq hj3 hl3).not).and (adj hi3 hk3).not).and (adj hj3 hl3).not
  have hB3 := (hisR0.not.and hvalid4).and
    (((arcEq hi3 hj3).or (arcEq hj3 hk3)).or ((arcEq hk3 hl3).or (arcEq hl3 hi3)))
  exact (ComputableInPolyTime.ite (plt hc hN2) hB1
    (ComputableInPolyTime.ite (plt hc (padd hN2 hN3)) hB2 hB3)).of_eq fun _ ↦ rfl

private noncomputable def colPoly (I : SimpleGraph.FinGraph) (c : ℕ) :
    MvPolynomial (Fin I.1) (ZMod 2) :=
  let _ := Classical.propDecidable
  let n := I.1; let n2 := n * n; let n3 := n2 * n
  if c < n2 then
    let i := c / n; let j := c % n
    if h : i < n ∧ j < n then
      if I.2.Adj ⟨i, h.1⟩ ⟨j, h.2⟩ then edgeParityPoly ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
    else 0
  else if c < n2 + n3 then
    let idx := c - n2
    let i := idx / n2; let j := (idx / n) % n; let k := idx % n
    if h : i < n ∧ j < n ∧ k < n then
      if IsOrientedPartialThreeCycle I.2 ⟨i, h.1⟩ ⟨j, h.2.1⟩ ⟨k, h.2.2⟩ then
        X ⟨i, h.1⟩ * X ⟨j, h.2.1⟩ ^ 2 + X ⟨j, h.2.1⟩ * X ⟨k, h.2.2⟩ ^ 2
      else 0
    else 0
  else if c < n2 + n3 + n3 * n then
    let idx := c - (n2 + n3)
    let i := idx / n3; let j := (idx / n2) % n; let k := (idx / n) % n; let l := idx % n
    if h : i < n ∧ j < n ∧ k < n ∧ l < n then
      if IsOrientedChordlessFourCycle I.2 ⟨i, h.1⟩ ⟨j, h.2.1⟩ ⟨k, h.2.2.1⟩ ⟨l, h.2.2.2⟩ then
        X ⟨i, h.1⟩ * X ⟨j, h.2.1⟩ ^ 2 + X ⟨j, h.2.1⟩ * X ⟨k, h.2.2.1⟩ ^ 2 +
          X ⟨k, h.2.2.1⟩ * X ⟨l, h.2.2.2⟩ ^ 2 + X ⟨l, h.2.2.2⟩ * X ⟨i, h.1⟩ ^ 2
      else 0
    else 0
  else 0

private lemma colPoly_mem_span (I : SimpleGraph.FinGraph) (c : ℕ) :
    colPoly I c ∈ Submodule.span (ZMod 2) (reducedCycleSystemH I.2) := by
  classical
  dsimp only [colPoly]
  split_ifs with hc1 h1 hadj1 hc2 h2 h3 hc3 h4 h5 <;> try exact Submodule.zero_mem _
  · rw [edgeParityPoly_def]
    exact Submodule.subset_span (mem_reducedCycleSystemH_iff.mpr (.inl ⟨_, _, hadj1, rfl⟩))
  · exact Submodule.subset_span (mem_reducedCycleSystemH_iff.mpr (.inr (.inl ⟨_, _, _, h3, rfl⟩)))
  · exact Submodule.subset_span
      (mem_reducedCycleSystemH_iff.mpr (.inr (.inr ⟨_, _, _, _, h5, rfl⟩)))

private lemma colPoly_surj (I : SimpleGraph.FinGraph) {p : MvPolynomial (Fin I.1) (ZMod 2)}
    (hp : p ∈ reducedCycleSystemH I.2) :
    ∃ c : Fin (hSysCols I), colPoly I c.1 = p := by
  classical
  let n := I.1; let n2 := n * n; let n3 := n2 * n
  rcases mem_reducedCycleSystemH_iff.mp hp with
      ⟨i, j, hij, rfl⟩ | ⟨i, j, k, h3, rfl⟩ | ⟨i, j, k, l, h4, rfl⟩
  · have hlt2 : i.1 * n + j.1 < n2 := nat_mul_add_lt i.isLt j.isLt
    have hlt_cols : i.1 * n + j.1 < hSysCols I := lt_of_lt_of_le hlt2
      (by dsimp [hSysCols, n2, n]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    refine ⟨⟨i.1 * n + j.1, hlt_cols⟩, ?_⟩
    obtain ⟨hdiv, hmod⟩ := nat_mul_add_div_mod (x := i.1) j.isLt
    dsimp only [colPoly, n, n2] at hlt2 ⊢
    simp only [hlt2, ↓reduceIte, hdiv, hmod, i.isLt, j.isLt, and_self, ↓reduceDIte, hij,
      Fin.eta, edgeParityPoly_def]
  · have hjk_lt : j.1 * n + k.1 < n2 := nat_mul_add_lt j.isLt k.isLt
    have hidx_lt : i.1 * n2 + (j.1 * n + k.1) < n3 := by
      rw [show n3 = n * n2 from Nat.mul_comm n2 n]; exact nat_mul_add_lt i.isLt hjk_lt
    let idx := i.1 * n2 + (j.1 * n + k.1)
    have hc_ge : ¬ (n2 + idx < n2) := by omega
    have hc_lt23 : n2 + idx < n2 + n3 := by omega
    have hlt_cols : n2 + idx < hSysCols I :=
      lt_of_lt_of_le hc_lt23 (by dsimp [hSysCols, n3, n2, n]; exact Nat.le_add_right _ _)
    refine ⟨⟨n2 + idx, hlt_cols⟩, ?_⟩
    have hidxi : idx / n2 = i.1 := (nat_mul_add_div_mod hjk_lt).1
    have hidx_eq : idx = (i.1 * n + j.1) * n + k.1 := by dsimp [idx, n2]; ring
    have hidx_div : idx / n = i.1 * n + j.1 := hidx_eq ▸ (nat_mul_add_div_mod k.isLt).1
    have hidxk : idx % n = k.1 := hidx_eq ▸ (nat_mul_add_div_mod k.isLt).2
    have hidxj : (idx / n) % n = j.1 := hidx_div ▸ (nat_mul_add_div_mod j.isLt).2
    have hsub : n2 + idx - n2 = idx := Nat.add_sub_cancel_left n2 idx
    dsimp only [colPoly, n, n2, n3] at hc_ge hc_lt23 hidxi hidxj hidxk hsub ⊢
    simp only [hc_ge, ↓reduceIte, hc_lt23, hsub, hidxi, hidxj, hidxk,
      i.isLt, j.isLt, k.isLt, and_self, ↓reduceDIte, Fin.eta, h3]
  · have hkl_lt : k.1 * n + l.1 < n2 := nat_mul_add_lt k.isLt l.isLt
    have hjkl_lt : j.1 * n2 + (k.1 * n + l.1) < n3 := by
      rw [show n3 = n * n2 from Nat.mul_comm n2 n]; exact nat_mul_add_lt j.isLt hkl_lt
    have hidx_lt : i.1 * n3 + (j.1 * n2 + (k.1 * n + l.1)) < n3 * n := by
      rw [Nat.mul_comm n3 n]; exact nat_mul_add_lt i.isLt hjkl_lt
    let idx := i.1 * n3 + (j.1 * n2 + (k.1 * n + l.1))
    have hc_ge1 : ¬ (n2 + n3 + idx < n2) := by omega
    have hc_ge2 : ¬ (n2 + n3 + idx < n2 + n3) := by omega
    have hc_lt : n2 + n3 + idx < n2 + n3 + n3 * n := by omega
    have hlt_cols : n2 + n3 + idx < hSysCols I :=
      lt_of_lt_of_le hc_lt (by dsimp [hSysCols, n3, n2, n]; exact le_rfl)
    refine ⟨⟨n2 + n3 + idx, hlt_cols⟩, ?_⟩
    have hidxi : idx / n3 = i.1 := (nat_mul_add_div_mod hjkl_lt).1
    have hidx_eq2 : idx = (i.1 * n + j.1) * n2 + (k.1 * n + l.1) := by dsimp [idx, n3, n2]; ring
    have hidxj : (idx / n2) % n = j.1 :=
      hidx_eq2 ▸ (nat_mul_add_div_mod hkl_lt).1 ▸ (nat_mul_add_div_mod j.isLt).2
    have hidx_eq1 : idx = ((i.1 * n + j.1) * n + k.1) * n + l.1 := by dsimp [idx, n3, n2]; ring
    have hidxl : idx % n = l.1 := hidx_eq1 ▸ (nat_mul_add_div_mod l.isLt).2
    have hidxk : (idx / n) % n = k.1 :=
      hidx_eq1 ▸ (nat_mul_add_div_mod l.isLt).1 ▸ (nat_mul_add_div_mod k.isLt).2
    have hsub : n2 + n3 + idx - (n2 + n3) = idx := Nat.add_sub_cancel_left (n2 + n3) idx
    dsimp only [colPoly, n, n2, n3] at hc_ge1 hc_ge2 hc_lt hidxi hidxj hidxk hidxl hsub ⊢
    simp only [hc_ge1, ↓reduceIte, hc_ge2, hc_lt, hsub, hidxi, hidxj, hidxk, hidxl,
      i.isLt, j.isLt, k.isLt, l.isLt, and_self, ↓reduceDIte, Fin.eta, h4]

private lemma colPoly_coeff_other (I : SimpleGraph.FinGraph) (c : ℕ) {m : Fin I.1 →₀ ℕ}
    (hm0 : m ≠ 0) (hm : ∀ u v : Fin I.1, u ≠ v → m ≠ arcMon u v) :
    (colPoly I c).coeff m = 0 := by
  classical
  dsimp only [colPoly]
  split_ifs with hc1 h1 hadj1 hc2 h2 h3 hc3 h4 h5 <;> try rfl
  · rw [coeff_edgeParityPoly_local]
    have hij := I.2.ne_of_adj hadj1
    simp [hm _ _ hij.symm, hm _ _ hij, hm0]
  · have h3' := isOrientedPartialThreeCycle_iff.mp h3
    rw [coeff_partialThreePoly]; simp [hm _ _ h3'.1.ne, hm _ _ h3'.2.1.ne]
  · have h4' := isOrientedChordlessFourCycle_iff.mp h5
    rw [coeff_chordlessFourPoly]
    simp [hm _ _ h4'.1.ne, hm _ _ h4'.2.1.ne, hm _ _ h4'.2.2.1.ne, hm _ _ h4'.2.2.2.1.ne]

private lemma boolToZMod2_hSysCoeff_row0 (I : SimpleGraph.FinGraph) (c : Fin (hSysCols I)) :
    boolToZMod2 (hSysCoeff (I, 0, c.1)) = (colPoly I c.1).coeff 0 := by
  classical
  have hlt : c.1 < I.1 * I.1 + I.1 * I.1 * I.1 + I.1 * I.1 * I.1 * I.1 := c.isLt
  dsimp only [hSysCoeff, colPoly]
  rw [show decide (0 = 0) = true from rfl]
  by_cases hc1 : c.1 < I.1 * I.1
  · simp only [decide_eq_true_eq, hc1, ↓reduceIte, Bool.true_or, Bool.and_true]
    by_cases h1 : c.1 / I.1 < I.1 ∧ c.1 % I.1 < I.1
    · rw [dite_eq_left h1]
      by_cases hadj : I.2.Adj ⟨c.1 / I.1, h1.1⟩ ⟨c.1 % I.1, h1.2⟩
      · have ht := (finGraphAdjBool_eq_true_iff I (c.1 / I.1) (c.1 % I.1)).mpr ⟨h1.1, h1.2, hadj⟩
        simp [hadj, ht, coeff_edgeParityPoly_local, Ne.symm (arcMon_ne_zero _ _)]
      · have hf : finGraphAdjBool I (c.1 / I.1) (c.1 % I.1) = false :=
          Bool.eq_false_iff.mpr fun hb ↦ by
            obtain ⟨_, _, hadj'⟩ := (finGraphAdjBool_eq_true_iff I _ _).mp hb
            exact hadj hadj'
        simp [hadj, hf]
    · rw [dite_eq_right h1]
      have hf : finGraphAdjBool I (c.1 / I.1) (c.1 % I.1) = false :=
        Bool.eq_false_iff.mpr fun hb ↦ by
          obtain ⟨hi, hj, _⟩ := (finGraphAdjBool_eq_true_iff I _ _).mp hb
          exact h1 ⟨hi, hj⟩
      simp [hf]
  · by_cases hc2 : c.1 < I.1 * I.1 + I.1 * I.1 * I.1
    · simp only [decide_eq_true_eq, hc1, hc2, ↓reduceIte,
        Bool.not_true, Bool.false_and, boolToZMod2_false]
      split_ifs
      · rw [coeff_partialThreePoly]; simp [Ne.symm (arcMon_ne_zero _ _)]
      · rfl
      · rfl
    · simp only [decide_eq_true_eq, hc1, hc2, hlt, ↓reduceIte,
        Bool.not_true, Bool.false_and, boolToZMod2_false]
      split_ifs
      · rw [coeff_chordlessFourPoly]; simp [Ne.symm (arcMon_ne_zero _ _)]
      · rfl
      · rfl

private lemma boolToZMod2_hSysCoeff_arc (I : SimpleGraph.FinGraph) (u v : Fin I.1)
    (c : Fin (hSysCols I)) :
    boolToZMod2 (hSysCoeff (I, 1 + u.1 * I.1 + v.1, c.1)) =
      (colPoly I c.1).coeff (arcMon u v) := by
  classical
  have hlt : c.1 < I.1 * I.1 + I.1 * I.1 * I.1 + I.1 * I.1 * I.1 * I.1 := c.isLt
  have hr0 : 1 + u.1 * I.1 + v.1 ≠ 0 := by rw [add_assoc, add_comm 1]; exact Nat.succ_ne_zero _
  have hsub : 1 + u.1 * I.1 + v.1 - 1 = u.1 * I.1 + v.1 := by omega
  obtain ⟨hu_eq, hv_eq⟩ := nat_mul_add_div_mod (x := u.1) v.isLt
  have hb_fin : ∀ {a b : ℕ} (ha : a < I.1) (hb : b < I.1),
      (decide (u.1 = a) && decide (v.1 = b)) = decide (u = ⟨a, ha⟩ ∧ v = ⟨b, hb⟩) :=
    fun {a b} ha hb ↦ Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff])
  dsimp only [hSysCoeff, colPoly]
  rw [hsub, hu_eq, hv_eq]
  by_cases hc1 : c.1 < I.1 * I.1
  · simp only [decide_eq_true_eq, hc1, ↓reduceIte, decide_eq_false hr0, Bool.false_or]
    by_cases h1 : c.1 / I.1 < I.1 ∧ c.1 % I.1 < I.1
    · rw [dite_eq_left h1]
      by_cases hadj : I.2.Adj ⟨c.1 / I.1, h1.1⟩ ⟨c.1 % I.1, h1.2⟩
      · have hij := I.2.ne_of_adj hadj
        have ht := (finGraphAdjBool_eq_true_iff I (c.1 / I.1) (c.1 % I.1)).mpr ⟨h1.1, h1.2, hadj⟩
        simp only [hadj, ↓reduceIte, coeff_edgeParityPoly_local, ht, Bool.true_and,
          arcMon_eq_iff_of_ne hij.symm, arcMon_eq_iff_of_ne hij, arcMon_ne_zero u v, add_zero]
        rw [hb_fin h1.1 h1.2, hb_fin h1.2 h1.1, boolToZMod2_or_disjoint,
          boolToZMod2_decide, boolToZMod2_decide, add_comm]
        simp only [decide_eq_true_eq]
        rintro ⟨⟨rfl, _⟩, ⟨hvu, _⟩⟩; exact hij hvu
      · have hf : finGraphAdjBool I (c.1 / I.1) (c.1 % I.1) = false :=
          Bool.eq_false_iff.mpr fun hb ↦ by
            obtain ⟨_, _, hadj'⟩ := (finGraphAdjBool_eq_true_iff I _ _).mp hb
            exact hadj hadj'
        simp [hadj, hf]
    · rw [dite_eq_right h1]
      have hf : finGraphAdjBool I (c.1 / I.1) (c.1 % I.1) = false :=
        Bool.eq_false_iff.mpr fun hb ↦ by
          obtain ⟨hi, hj, _⟩ := (finGraphAdjBool_eq_true_iff I _ _).mp hb
          exact h1 ⟨hi, hj⟩
      simp [hf]
  · by_cases hc2 : c.1 < I.1 * I.1 + I.1 * I.1 * I.1
    · simp only [decide_eq_true_eq, hc1, hc2, ↓reduceIte, decide_eq_false hr0,
        Bool.not_false, Bool.true_and]
      let idx := c.1 - I.1 * I.1
      let i := idx / (I.1 * I.1); let j := (idx / I.1) % I.1; let k := idx % I.1
      by_cases h2 : i < I.1 ∧ j < I.1 ∧ k < I.1
      · rw [dite_eq_left h2]
        by_cases hcyc : IsOrientedPartialThreeCycle I.2 ⟨i, h2.1⟩ ⟨j, h2.2.1⟩ ⟨k, h2.2.2⟩
        · have h3' := isOrientedPartialThreeCycle_iff.mp hcyc
          have ht := (valid3Bool_eq_true_iff I i j k).mpr ⟨h2.1, h2.2.1, h2.2.2, hcyc⟩
          dsimp only [idx, i, j, k] at h2 hcyc h3' ht
          simp only [hcyc, ↓reduceIte, coeff_partialThreePoly, ht, Bool.true_and,
            arcMon_eq_iff_of_ne h3'.1.ne, arcMon_eq_iff_of_ne h3'.2.1.ne]
          rw [hb_fin h2.1 h2.2.1, hb_fin h2.2.1 h2.2.2, boolToZMod2_or_disjoint,
            boolToZMod2_decide, boolToZMod2_decide]
          simp only [decide_eq_true_eq]
          rintro ⟨⟨rfl, _⟩, ⟨hij, _⟩⟩; exact h3'.1.ne hij
        · have hf : valid3Bool I i j k = false := Bool.eq_false_iff.mpr fun hb ↦ by
            obtain ⟨_, _, _, hcyc'⟩ := (valid3Bool_eq_true_iff I i j k).mp hb
            exact hcyc hcyc'
          dsimp only [idx, i, j, k] at hcyc hf
          simp only [hcyc, ↓reduceIte, hf, Bool.false_and, boolToZMod2_false]; rfl
      · rw [dite_eq_right h2]
        have hf : valid3Bool I i j k = false := Bool.eq_false_iff.mpr fun hb ↦ by
          obtain ⟨hi, hj, hk, _⟩ := (valid3Bool_eq_true_iff I i j k).mp hb
          exact h2 ⟨hi, hj, hk⟩
        dsimp only [idx, i, j, k] at hf
        simp only [hf, Bool.false_and, boolToZMod2_false]; rfl
    · simp only [decide_eq_true_eq, hc1, hc2, hlt, ↓reduceIte, decide_eq_false hr0,
        Bool.not_false, Bool.true_and]
      let idx := c.1 - (I.1 * I.1 + I.1 * I.1 * I.1)
      let i := idx / (I.1 * I.1 * I.1); let j := (idx / (I.1 * I.1)) % I.1
      let k := (idx / I.1) % I.1; let l := idx % I.1
      by_cases h3 : i < I.1 ∧ j < I.1 ∧ k < I.1 ∧ l < I.1
      · rw [dite_eq_left h3]
        by_cases hcyc : IsOrientedChordlessFourCycle I.2
            ⟨i, h3.1⟩ ⟨j, h3.2.1⟩ ⟨k, h3.2.2.1⟩ ⟨l, h3.2.2.2⟩
        · have h4' := isOrientedChordlessFourCycle_iff.mp hcyc
          have ht := (valid4Bool_eq_true_iff I i j k l).mpr
            ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, hcyc⟩
          dsimp only [idx, i, j, k, l] at h3 hcyc h4' ht
          simp only [hcyc, ↓reduceIte, coeff_chordlessFourPoly, ht, Bool.true_and,
            arcMon_eq_iff_of_ne h4'.1.ne, arcMon_eq_iff_of_ne h4'.2.1.ne,
            arcMon_eq_iff_of_ne h4'.2.2.1.ne, arcMon_eq_iff_of_ne h4'.2.2.2.1.ne]
          rw [hb_fin h3.1 h3.2.1, hb_fin h3.2.1 h3.2.2.1,
            hb_fin h3.2.2.1 h3.2.2.2, hb_fin h3.2.2.2 h3.1]
          rw [boolToZMod2_or_disjoint, boolToZMod2_or_disjoint, boolToZMod2_or_disjoint,
            boolToZMod2_decide, boolToZMod2_decide, boolToZMod2_decide, boolToZMod2_decide,
            ← add_assoc]
          · simp only [decide_eq_true_eq]
            rintro ⟨⟨rfl, _⟩, ⟨hkl, _⟩⟩; exact h4'.2.2.1.ne hkl
          · simp only [decide_eq_true_eq]
            rintro ⟨⟨rfl, _⟩, ⟨hij, _⟩⟩; exact h4'.1.ne hij
          · simp only [Bool.or_eq_true, decide_eq_true_eq]
            rintro ⟨⟨hu, hv⟩ | ⟨hu, hv⟩, ⟨hu', hv'⟩ | ⟨hu', hv'⟩⟩
            · exact h4'.2.2.2.2.1 (hu.symm.trans hu')
            · exact h4'.1.ne (hv'.symm.trans hv)
            · exact h4'.2.2.1.ne (hv.symm.trans hv')
            · exact h4'.2.2.2.2.2.1 (hu.symm.trans hu')
        · have hf : valid4Bool I i j k l = false := Bool.eq_false_iff.mpr fun hb ↦ by
            obtain ⟨_, _, _, _, hcyc'⟩ := (valid4Bool_eq_true_iff I i j k l).mp hb
            exact hcyc hcyc'
          dsimp only [idx, i, j, k, l] at hcyc hf
          simp only [hcyc, ↓reduceIte, hf, Bool.false_and, boolToZMod2_false]; rfl
      · rw [dite_eq_right h3]
        have hf : valid4Bool I i j k l = false := Bool.eq_false_iff.mpr fun hb ↦ by
          obtain ⟨hi, hj, hk, hl, _⟩ := (valid4Bool_eq_true_iff I i j k l).mp hb
          exact h3 ⟨hi, hj, hk, hl⟩
        dsimp only [idx, i, j, k, l] at hf
        simp only [hf, Bool.false_and, boolToZMod2_false]; rfl

private lemma exists_hSys_iff_mem_span_H (I : SimpleGraph.FinGraph) :
    (∃ x : Fin (hSysCols I) → ZMod 2, ∀ r : Fin (hSysRows I),
      ∑ c : Fin (hSysCols I), boolToZMod2 (hSysCoeff (I, r.1, c.1)) * x c =
        boolToZMod2 (hSysRhs (I, r.1))) ↔
      (1 : MvPolynomial (Fin I.1) (ZMod 2)) ∈
        Submodule.span (ZMod 2) (reducedCycleSystemH I.2) := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    let P : MvPolynomial (Fin I.1) (ZMod 2) := ∑ c : Fin (hSysCols I), x c • colPoly I c.1
    have hP_mem : P ∈ Submodule.span (ZMod 2) (reducedCycleSystemH I.2) :=
      Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (colPoly_mem_span I c.1)
    have hP_eq : P = 1 := by
      ext m
      change (∑ c : Fin (hSysCols I), x c • colPoly I c.1).coeff m =
        (1 : MvPolynomial (Fin I.1) (ZMod 2)).coeff m
      simp_rw [smul_eq_C_mul]
      rw [coeff_sum, coeff_one]
      have hterm : ∀ c : Fin (hSysCols I),
          (C (x c) * colPoly I c.1).coeff m = (colPoly I c.1).coeff m * x c := fun c ↦ by
        rw [coeff_C_mul, mul_comm]
      rw [Finset.sum_congr rfl fun c _ ↦ hterm c]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [ite_true]
        have hr0 := hx ⟨0, by dsimp [hSysRows]; omega⟩
        simp only [hSysRhs, decide_true, boolToZMod2_true] at hr0
        rw [← hr0]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [boolToZMod2_hSysCoeff_row0]
      · simp only [Ne.symm hm0, ite_false]
        by_cases hmarc : ∃ u v : Fin I.1, u ≠ v ∧ m = arcMon u v
        · obtain ⟨u, v, _, rfl⟩ := hmarc
          have hlt_row : 1 + u.1 * I.1 + v.1 < hSysRows I := by
            dsimp [hSysRows]; have := nat_mul_add_lt u.isLt v.isLt; omega
          have hru := hx ⟨1 + u.1 * I.1 + v.1, hlt_row⟩
          have hr_false : hSysRhs (I, 1 + u.1 * I.1 + v.1) = false :=
            decide_eq_false (by rw [add_assoc, add_comm 1]; exact Nat.succ_ne_zero _)
          rw [hr_false, boolToZMod2_false] at hru
          rw [← hru]
          exact Finset.sum_congr rfl fun c _ ↦ by rw [boolToZMod2_hSysCoeff_arc]
        · push Not at hmarc
          exact Finset.sum_eq_zero fun c _ ↦ by rw [colPoly_coeff_other I c.1 hm0 hmarc, zero_mul]
    rwa [← hP_eq]
  · intro hmem
    obtain ⟨T, hT, hsum⟩ := mem_span_zmod2_iff_exists_finset_sum.mp hmem
    let colOf : {p : MvPolynomial (Fin I.1) (ZMod 2) // p ∈ T} → Fin (hSysCols I) := fun p ↦
      Classical.choose (colPoly_surj I (hT p.2))
    have hcolOf_eq : ∀ p : {p : MvPolynomial (Fin I.1) (ZMod 2) // p ∈ T},
        colPoly I (colOf p).1 = p.1 := fun p ↦ Classical.choose_spec (colPoly_surj I (hT p.2))
    have hcolOf_inj : Set.InjOn colOf (T.attach : Finset _) := fun p₁ _ p₂ _ heq ↦
      Subtype.ext (by rw [← hcolOf_eq p₁, ← hcolOf_eq p₂, heq])
    let x : Fin (hSysCols I) → ZMod 2 := fun c ↦ if c ∈ T.attach.image colOf then 1 else 0
    refine ⟨x, fun r ↦ ?_⟩
    have hsum_poly : ∑ c : Fin (hSysCols I), x c • colPoly I c.1 = 1 := by
      have hterm : ∀ c : Fin (hSysCols I),
          x c • colPoly I c.1 = if c ∈ T.attach.image colOf then colPoly I c.1 else 0 := fun c ↦ by
        dsimp [x]; split_ifs <;> simp
      rw [Finset.sum_congr rfl fun c _ ↦ hterm c, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_image hcolOf_inj,
        Finset.sum_congr rfl fun p _ ↦ hcolOf_eq p, Finset.sum_attach T (fun p ↦ p), hsum]
    rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
    · have hc := congrArg (fun q : MvPolynomial (Fin I.1) (ZMod 2) ↦ q.coeff 0) hsum_poly
      simp_rw [smul_eq_C_mul] at hc; rw [coeff_sum, coeff_one] at hc
      simp only [ite_true] at hc
      have h1 : ∑ c : Fin (hSysCols I), boolToZMod2 (hSysCoeff (I, r.1, c.1)) * x c =
          ∑ c : Fin (hSysCols I), (C (x c) * colPoly I c.1).coeff 0 :=
        Finset.sum_congr rfl fun c _ ↦ by
          rw [hr0, boolToZMod2_hSysCoeff_row0, coeff_C_mul, mul_comm]
      rw [h1, hc, hr0]; simp [hSysRhs]
    · have hr_lt : r.1 - 1 < I.1 * I.1 := by have hlt := r.isLt; dsimp [hSysRows] at hlt; omega
      have hIpos : 0 < I.1 := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hr_lt
      let u : Fin I.1 := ⟨(r.1 - 1) / I.1, Nat.div_lt_of_lt_mul hr_lt⟩
      let v : Fin I.1 := ⟨(r.1 - 1) % I.1, Nat.mod_lt _ hIpos⟩
      have hr_eq : r.1 = 1 + u.1 * I.1 + v.1 := by
        have hdm := Nat.div_add_mod (r.1 - 1) I.1
        dsimp [u, v]; rw [Nat.mul_comm] at hdm; omega
      have hc := congrArg (fun q : MvPolynomial (Fin I.1) (ZMod 2) ↦ q.coeff (arcMon u v)) hsum_poly
      simp_rw [smul_eq_C_mul] at hc; rw [coeff_sum, coeff_one] at hc
      simp only [Ne.symm (arcMon_ne_zero u v), ite_false] at hc
      have h1 : ∑ c : Fin (hSysCols I), boolToZMod2 (hSysCoeff (I, r.1, c.1)) * x c =
          ∑ c : Fin (hSysCols I), (C (x c) * colPoly I c.1).coeff (arcMon u v) :=
        Finset.sum_congr rfl fun c _ ↦ by
          rw [hr_eq, boolToZMod2_hSysCoeff_arc, coeff_C_mul, mul_comm]
      rw [h1, hc, show hSysRhs (I, r.1) = false from decide_eq_false (Nat.ne_of_gt hrpos),
        boolToZMod2_false]

/-- **Polynomial-time recognition (`ejc.tex:296–299, 574`)**: the class of finite simple graphs
admitting a degree-1 Nullstellensatz certificate of non-3-colorability over `ZMod 2` lies in `P`. -/
theorem inP_hasDegOneNullstellensatzCert :
    Computability.InP SimpleGraph.encodeFinGraph
      {I : SimpleGraph.FinGraph | HasDegOneNullstellensatzCert I.2} := by
  have hP := PaperLib.Computability.InP.of_exists_zmod_two_mulVec_eq
    computableInPolyTime_hSysRows computableInPolyTime_hSysCols
    computableInPolyTime_hSysCoeff computableInPolyTime_hSysRhs
  have hset :
      {I : SimpleGraph.FinGraph | ∃ x : Fin (hSysCols I) → ZMod 2, ∀ r : Fin (hSysRows I),
        ∑ c : Fin (hSysCols I), boolToZMod2 (hSysCoeff (I, r.1, c.1)) * x c =
          boolToZMod2 (hSysRhs (I, r.1))} =
      {I : SimpleGraph.FinGraph | HasDegOneNullstellensatzCert I.2} := by
    ext I
    exact (exists_hSys_iff_mem_span_H I).trans
      ((lem_deg1equiv I.2).symm.trans (mem_span_threeColorSystemF2_iff_hasDegOneCert I.2))
  rwa [← hset]

/-- The class of finite simple graphs satisfying the cycle-cover parity condition
`HasCycleCoverParityCond` lies in `P`. -/
theorem inP_hasCycleCoverParityCond :
    Computability.InP SimpleGraph.encodeFinGraph
      {I : SimpleGraph.FinGraph | HasCycleCoverParityCond I.2} := by
  have hset :
      {I : SimpleGraph.FinGraph | HasDegOneNullstellensatzCert I.2} =
        {I : SimpleGraph.FinGraph | HasCycleCoverParityCond I.2} := by
    ext I; exact thm_non3color I.2
  rw [← hset]
  exact inP_hasDegOneNullstellensatzCert

end PolyTimeRecognition

end Papers.arxiv_1002_4435
