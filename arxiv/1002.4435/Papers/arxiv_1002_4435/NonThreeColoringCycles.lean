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

public import Papers.arxiv_1002_4435.NonThreeColoring

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cycle-Cover System and Equivalence for Degree-1 3-Colorability Certificates (Section 2)

Formalizes the oriented partial 3-cycle and chordless 4-cycle system `reducedCycleSystemH`, the
cycle-cover parity condition `HasCycleCoverParityCond`, and Lemma `lem_deg1equiv2`
(`lem:deg1equiv2`) from Section 2 of J. A. De Loera, C. Hillar, P. N. Malkin, and M. Omar,
*"Recognizing Graph Theoretic Properties with Polynomial Ideals"* (`arXiv:1002.4435v3`):

1. **Cycle-cover system (`reducedCycleSystemH`, `HasCycleCoverParityCond`)**:
   oriented partial 3-cycles `IsOrientedPartialThreeCycle`, oriented chordless 4-cycles
   `IsOrientedChordlessFourCycle`, arc-set representations `partialThreeArcs` / `chordlessFourArcs`,
   and the cycle-cover parity condition `HasCycleCoverParityCond`.
2. **Cycle-cover equivalence `lem_deg1equiv2` (`lem:deg1equiv2`)**:
   equivalence between `HasCycleCoverParityCond G` and
   `1 ∈ Submodule.span (ZMod 2) (reducedCycleSystemH G)`.

All declarations live in `namespace Papers.arxiv_1002_4435` and depend only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

- Source paper (`arXiv:1002.4435v3`, Section 2, lines 268–570): Definition of `H`,
  Theorem `thm:non3color`, and Lemma `lem:deg1equiv2`.
-/

public section

namespace Papers.arxiv_1002_4435

open MvPolynomial

/-! ### 2. Oriented Partial 3-Cycles, Chordless 4-Cycles, and System `H` (`ejc.tex:268–299`) -/

section CycleSystem

variable {V : Type*}

/-- An *oriented partial 3-cycle* `(i, j, k)` in `G`: directed arcs `(i, j)` and `(j, k)` such
that the closing edge `{k, i}` also lies in `G`. -/
def IsOrientedPartialThreeCycle (G : SimpleGraph V) (i j k : V) : Prop :=
  G.Adj i j ∧ G.Adj j k ∧ G.Adj k i

/-- Definitional unfolding of `IsOrientedPartialThreeCycle`. -/
lemma isOrientedPartialThreeCycle_def (G : SimpleGraph V) (i j k : V) :
    IsOrientedPartialThreeCycle G i j k = (G.Adj i j ∧ G.Adj j k ∧ G.Adj k i) := by
  delta IsOrientedPartialThreeCycle; rfl

/-- Characterization of `IsOrientedPartialThreeCycle`. -/
@[simp]
theorem isOrientedPartialThreeCycle_iff {G : SimpleGraph V} {i j k : V} :
    IsOrientedPartialThreeCycle G i j k ↔ G.Adj i j ∧ G.Adj j k ∧ G.Adj k i := by
  rw [isOrientedPartialThreeCycle_def]

/-- An *oriented chordless 4-cycle* `(i, j, k, l)` in `G`: directed arcs `(i, j), (j, k),
(k, l), (l, i)` on four vertices whose diagonals `{i, k}` and `{j, l}` are non-edges. -/
def IsOrientedChordlessFourCycle (G : SimpleGraph V) (i j k l : V) : Prop :=
  G.Adj i j ∧ G.Adj j k ∧ G.Adj k l ∧ G.Adj l i ∧
    i ≠ k ∧ j ≠ l ∧ ¬ G.Adj i k ∧ ¬ G.Adj j l

/-- Definitional unfolding of `IsOrientedChordlessFourCycle`. -/
lemma isOrientedChordlessFourCycle_def (G : SimpleGraph V) (i j k l : V) :
    IsOrientedChordlessFourCycle G i j k l =
      (G.Adj i j ∧ G.Adj j k ∧ G.Adj k l ∧ G.Adj l i ∧
        i ≠ k ∧ j ≠ l ∧ ¬ G.Adj i k ∧ ¬ G.Adj j l) := by
  delta IsOrientedChordlessFourCycle; rfl

/-- Characterization of `IsOrientedChordlessFourCycle`. -/
@[simp]
theorem isOrientedChordlessFourCycle_iff {G : SimpleGraph V} {i j k l : V} :
    IsOrientedChordlessFourCycle G i j k l ↔
      G.Adj i j ∧ G.Adj j k ∧ G.Adj k l ∧ G.Adj l i ∧
        i ≠ k ∧ j ≠ l ∧ ¬ G.Adj i k ∧ ¬ G.Adj j l := by
  rw [isOrientedChordlessFourCycle_def]

/-- The 2-arc set `{(i, j), (j, k)}` representing the oriented partial 3-cycle `(i, j, k)`. -/
def partialThreeArcs [DecidableEq V] (i j k : V) : Finset (V × V) :=
  {(i, j), (j, k)}

/-- Definitional unfolding of `partialThreeArcs`. -/
lemma partialThreeArcs_def [DecidableEq V] (i j k : V) :
    partialThreeArcs i j k = {(i, j), (j, k)} := by
  delta partialThreeArcs; rfl

/-- The 4-arc set `{(i, j), (j, k), (k, l), (l, i)}` representing the oriented chordless
4-cycle `(i, j, k, l)`. -/
def chordlessFourArcs [DecidableEq V] (i j k l : V) : Finset (V × V) :=
  {(i, j), (j, k), (k, l), (l, i)}

/-- Definitional unfolding of `chordlessFourArcs`. -/
lemma chordlessFourArcs_def [DecidableEq V] (i j k l : V) :
    chordlessFourArcs i j k l = {(i, j), (j, k), (k, l), (l, i)} := by
  delta chordlessFourArcs; rfl

/-- Predicate identifying finite directed-arc sets `c : Finset (V × V)` that represent either an
oriented partial 3-cycle or an oriented chordless 4-cycle of `G`. -/
def IsCycleCertElem (G : SimpleGraph V) (c : Finset (V × V)) : Prop :=
  let _ := Classical.decEq V
  (∃ i j k : V, IsOrientedPartialThreeCycle G i j k ∧ c = partialThreeArcs i j k) ∨
    (∃ i j k l : V, IsOrientedChordlessFourCycle G i j k l ∧ c = chordlessFourArcs i j k l)

/-- Definitional unfolding of `IsCycleCertElem`. -/
lemma isCycleCertElem_def (G : SimpleGraph V) (c : Finset (V × V)) :
    IsCycleCertElem G c =
      (let _ := Classical.decEq V
       (∃ i j k : V, IsOrientedPartialThreeCycle G i j k ∧ c = partialThreeArcs i j k) ∨
         (∃ i j k l : V,
           IsOrientedChordlessFourCycle G i j k l ∧ c = chordlessFourArcs i j k l)) := by
  delta IsCycleCertElem; rfl

/-- Any `partialThreeArcs i j k` coming from an oriented partial 3-cycle satisfies
`IsCycleCertElem G`. -/
theorem isCycleCertElem_partialThreeArcs [DecidableEq V] {G : SimpleGraph V} {i j k : V}
    (h : IsOrientedPartialThreeCycle G i j k) :
    IsCycleCertElem G (partialThreeArcs i j k) := by
  classical
  rw [isCycleCertElem_def]
  exact .inl ⟨i, j, k, h, by ext x; simp [partialThreeArcs_def]⟩

/-- Any `chordlessFourArcs i j k l` coming from an oriented chordless 4-cycle satisfies
`IsCycleCertElem G`. -/
theorem isCycleCertElem_chordlessFourArcs [DecidableEq V] {G : SimpleGraph V} {i j k l : V}
    (h : IsOrientedChordlessFourCycle G i j k l) :
    IsCycleCertElem G (chordlessFourArcs i j k l) := by
  classical
  rw [isCycleCertElem_def]
  exact .inr ⟨i, j, k, l, h, by ext x; simp [chordlessFourArcs_def]⟩

/-- Number `|C_{(u, v)}|` of cycles in `C` containing the directed arc `(u, v)`. -/
noncomputable def arcIncidenceCount (C : Finset (Finset (V × V))) (u v : V) : ℕ :=
  let _ := Classical.dec
  (C.filter (fun c ↦ (u, v) ∈ c)).card

/-- Definitional unfolding of `arcIncidenceCount`. -/
lemma arcIncidenceCount_def (C : Finset (Finset (V × V))) (u v : V) :
    arcIncidenceCount C u v = (let _ := Classical.dec; (C.filter (fun c ↦ (u, v) ∈ c)).card) := by
  delta arcIncidenceCount; rfl

/-- Sum formula for `arcIncidenceCount` independent of decidability instances. -/
theorem arcIncidenceCount_eq_sum [DecidableEq V] (C : Finset (Finset (V × V))) (u v : V) :
    arcIncidenceCount C u v = ∑ c ∈ C, if (u, v) ∈ c then 1 else 0 := by
  rw [arcIncidenceCount_def]
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1

/-- The cycle-cover parity condition of Theorem `thm:non3color` (`ejc.tex:290–295`): existence of
a set `C` of oriented partial 3-cycles and oriented chordless 4-cycles such that
(1) `|C_{(u,v)}| + |C_{(v,u)}| ≡ 0 (mod 2)` for every edge `{u, v} ∈ E`, and
(2) `∑_{(u,v) ∈ Arcs(G), u < v} |C_{(u,v)}| ≡ 1 (mod 2)`. -/
def HasCycleCoverParityCond [Fintype V] [LinearOrder V] (G : SimpleGraph V) : Prop :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  ∃ C : Finset (Finset (V × V)),
    (∀ c ∈ C, IsCycleCertElem G c) ∧
    (∀ u v : V, G.Adj u v → (arcIncidenceCount C u v + arcIncidenceCount C v u) % 2 = 0) ∧
    (∑ a ∈ Finset.univ.filter (fun a : V × V ↦ G.Adj a.1 a.2 ∧ a.1 < a.2),
      arcIncidenceCount C a.1 a.2) % 2 = 1

/-- Definitional unfolding of `HasCycleCoverParityCond`. -/
lemma hasCycleCoverParityCond_def [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    HasCycleCoverParityCond G =
      (let _ := Classical.decEq V
       let _ := Classical.decRel G.Adj
       ∃ C : Finset (Finset (V × V)),
         (∀ c ∈ C, IsCycleCertElem G c) ∧
         (∀ u v : V, G.Adj u v → (arcIncidenceCount C u v + arcIncidenceCount C v u) % 2 = 0) ∧
         (∑ a ∈ Finset.univ.filter (fun a : V × V ↦ G.Adj a.1 a.2 ∧ a.1 < a.2),
           arcIncidenceCount C a.1 a.2) % 2 = 1) := by
  delta HasCycleCoverParityCond; rfl

/-- Characterization of `HasCycleCoverParityCond G` for any decidable adjacency instance. -/
theorem hasCycleCoverParityCond_iff [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    HasCycleCoverParityCond G ↔
      ∃ C : Finset (Finset (V × V)),
        (∀ c ∈ C, IsCycleCertElem G c) ∧
        (∀ u v : V, G.Adj u v → (arcIncidenceCount C u v + arcIncidenceCount C v u) % 2 = 0) ∧
        (∑ a ∈ Finset.univ.filter (fun a : V × V ↦ G.Adj a.1 a.2 ∧ a.1 < a.2),
          arcIncidenceCount C a.1 a.2) % 2 = 1 := by
  classical
  rw [hasCycleCoverParityCond_def]
  convert Iff.rfl

/-- Polynomial `∑ (u, v) ∈ c, X u * X v ^ 2` over `ZMod 2` associated to an arc set `c`. -/
noncomputable def cyclePoly (c : Finset (V × V)) : MvPolynomial V (ZMod 2) :=
  ∑ a ∈ c, X a.1 * X a.2 ^ 2

/-- Definitional unfolding of `cyclePoly`. -/
lemma cyclePoly_def (c : Finset (V × V)) :
    cyclePoly c = ∑ a ∈ c, X a.1 * X a.2 ^ 2 := by
  delta cyclePoly; rfl

/-- The reduced polynomial system `H` from `lem:deg1equiv` (`ejc.tex:396–400`), consisting of
`X i ^ 2 * X j + X i * X j ^ 2 + 1` for edges `{i, j}`, `X i * X j ^ 2 + X j * X k ^ 2` for
oriented partial 3-cycles, and `X i * X j ^ 2 + X j * X k ^ 2 + X k * X l ^ 2 + X l * X i ^ 2` for
oriented chordless 4-cycles. -/
def reducedCycleSystemH (G : SimpleGraph V) : Set (MvPolynomial V (ZMod 2)) :=
  {p | ∃ i j : V, G.Adj i j ∧ p = X i ^ 2 * X j + X i * X j ^ 2 + 1} ∪
    {p | ∃ i j k : V, IsOrientedPartialThreeCycle G i j k ∧
      p = X i * X j ^ 2 + X j * X k ^ 2} ∪
    {p | ∃ i j k l : V, IsOrientedChordlessFourCycle G i j k l ∧
      p = X i * X j ^ 2 + X j * X k ^ 2 + X k * X l ^ 2 + X l * X i ^ 2}

/-- Definitional unfolding of `reducedCycleSystemH`. -/
lemma reducedCycleSystemH_def (G : SimpleGraph V) :
    reducedCycleSystemH G =
      ({p | ∃ i j : V, G.Adj i j ∧ p = X i ^ 2 * X j + X i * X j ^ 2 + 1} ∪
        {p | ∃ i j k : V, IsOrientedPartialThreeCycle G i j k ∧
          p = X i * X j ^ 2 + X j * X k ^ 2} ∪
        {p | ∃ i j k l : V, IsOrientedChordlessFourCycle G i j k l ∧
          p = X i * X j ^ 2 + X j * X k ^ 2 + X k * X l ^ 2 + X l * X i ^ 2}) := by
  delta reducedCycleSystemH; rfl

/-- Membership characterization for `reducedCycleSystemH`. -/
@[simp]
theorem mem_reducedCycleSystemH_iff {G : SimpleGraph V} {p : MvPolynomial V (ZMod 2)} :
    p ∈ reducedCycleSystemH G ↔
      (∃ i j : V, G.Adj i j ∧ p = X i ^ 2 * X j + X i * X j ^ 2 + 1) ∨
      (∃ i j k : V, IsOrientedPartialThreeCycle G i j k ∧
        p = X i * X j ^ 2 + X j * X k ^ 2) ∨
      (∃ i j k l : V, IsOrientedChordlessFourCycle G i j k l ∧
        p = X i * X j ^ 2 + X j * X k ^ 2 + X k * X l ^ 2 + X l * X i ^ 2) := by
  rw [reducedCycleSystemH_def]
  simp only [Set.mem_union, Set.mem_ofPred_eq, or_assoc]

end CycleSystem

/-! ### 3. Edge-Parity Polynomial and Cycle-Cover Equivalence `lem:deg1equiv2` -/

section LemDeg1Equiv2

variable {V : Type*}

/-- The edge-parity polynomial `X i ^ 2 * X j + X i * X j ^ 2 + 1` over `ZMod 2` appearing in
`reducedCycleSystemH` (`ejc.tex:396`). -/
noncomputable def edgeParityPoly (i j : V) : MvPolynomial V (ZMod 2) :=
  X i ^ 2 * X j + X i * X j ^ 2 + 1

/-- Definitional unfolding of `edgeParityPoly`. -/
lemma edgeParityPoly_def (i j : V) :
    edgeParityPoly i j = X i ^ 2 * X j + X i * X j ^ 2 + 1 := by
  delta edgeParityPoly; rfl

/-- Symmetry of `edgeParityPoly` in its vertex arguments. -/
theorem edgeParityPoly_comm (i j : V) : edgeParityPoly i j = edgeParityPoly j i := by
  rw [edgeParityPoly_def, edgeParityPoly_def]
  ring

private lemma coeff_edgeParityPoly [DecidableEq V] {i j : V} {m : V →₀ ℕ} :
    (edgeParityPoly i j).coeff m =
      (if m = arcMon j i then 1 else 0) +
        (if m = arcMon i j then 1 else 0) +
        (if m = 0 then 1 else 0) := by
  have h : edgeParityPoly i j =
      monomial (arcMon j i) 1 + monomial (arcMon i j) 1 + monomial 0 1 := by
    rw [edgeParityPoly_def]
    have h1 : (X i ^ 2 * X j : MvPolynomial V (ZMod 2)) = monomial (arcMon j i) 1 := by
      rw [mul_comm, X, X_pow_eq_monomial, monomial_mul_monomial, mul_one, arcMon_def]
    have h2 : (X i * X j ^ 2 : MvPolynomial V (ZMod 2)) = monomial (arcMon i j) 1 := by
      rw [X, X_pow_eq_monomial, monomial_mul_monomial, mul_one, arcMon_def]
    rw [h1, h2, monomial_zero', C_1]
  rw [h]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, eq_comm]

private lemma coeff_edgeParityPoly_zero {i j : V} :
    (edgeParityPoly i j).coeff 0 = 1 := by
  classical
  rw [coeff_edgeParityPoly]
  simp [Ne.symm (arcMon_ne_zero j i), Ne.symm (arcMon_ne_zero i j)]

private lemma coeff_edgeParityPoly_arcMon [DecidableEq V] {i j u v : V}
    (hij : i ≠ j) (huv : u ≠ v) :
    (edgeParityPoly i j).coeff (arcMon u v) = if s(u, v) = s(i, j) then 1 else 0 := by
  rw [coeff_edgeParityPoly]
  have h0 : arcMon u v ≠ 0 := arcMon_ne_zero u v
  simp only [h0, ite_false, add_zero]
  by_cases h1 : arcMon u v = arcMon j i
  · obtain ⟨rfl, rfl⟩ := arcMon_inj_of_ne huv hij.symm h1
    have h2 : arcMon u v ≠ arcMon v u := fun h ↦ huv (arcMon_inj_of_ne huv huv.symm h).1
    have hs : s(u, v) = s(v, u) := Sym2.eq_swap
    simp [h2, hs]
  · by_cases h2 : arcMon u v = arcMon i j
    · obtain ⟨rfl, rfl⟩ := arcMon_inj_of_ne huv hij h2
      simp [h1]
    · have hs : s(u, v) ≠ s(i, j) := by
        rw [ne_eq, Sym2.eq_iff]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h2 rfl
        · exact h1 rfl
      simp [h1, h2, hs]

private lemma coeff_edgeParityPoly_other {i j : V} (hij : i ≠ j) {m : V →₀ ℕ}
    (hm0 : m ≠ 0) (hm : ∀ u v : V, u ≠ v → m ≠ arcMon u v) :
    (edgeParityPoly i j).coeff m = 0 := by
  classical
  rw [coeff_edgeParityPoly]
  simp [hm _ _ hij.symm, hm _ _ hij, hm0]

private lemma natCast_zmod2_eq_ite (n : ℕ) :
    (n : ZMod 2) = if n % 2 = 1 then 1 else 0 := by
  have hmod : (n : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) := by
    conv_lhs => rw [← Nat.div_add_mod n 2]
    rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  rw [hmod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private lemma zmod2_eq_ite (a : ZMod 2) : a = if a = 1 then 1 else 0 := by
  rcases (by fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl] : a = 0 ∨ a = 1) with
    rfl | rfl <;> decide

private lemma IsCycleCertElem.adj {G : SimpleGraph V} {c : Finset (V × V)}
    (hc : IsCycleCertElem G c) {a : V × V} (ha : a ∈ c) : G.Adj a.1 a.2 := by
  classical
  rw [isCycleCertElem_def] at hc
  rcases hc with ⟨i, j, k, h3, rfl⟩ | ⟨i, j, k, l, h4, rfl⟩
  · rw [partialThreeArcs_def] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact h3.1
    · exact h3.2.1
  · rw [chordlessFourArcs_def] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact h4.1
    · exact h4.2.1
    · exact h4.2.2.1
    · exact h4.2.2.2.1

private lemma cyclePoly_partialThreeArcs [DecidableEq V] {i j k : V} (hij : i ≠ j) :
    cyclePoly (partialThreeArcs i j k) = X i * X j ^ 2 + X j * X k ^ 2 := by
  have hne : (i, j) ≠ (j, k) := fun h ↦ hij (Prod.ext_iff.mp h).1
  rw [cyclePoly_def, partialThreeArcs_def, Finset.sum_pair hne]

private lemma cyclePoly_chordlessFourArcs [DecidableEq V] {G : SimpleGraph V} {i j k l : V}
    (h : IsOrientedChordlessFourCycle G i j k l) :
    cyclePoly (chordlessFourArcs i j k l) =
      X i * X j ^ 2 + X j * X k ^ 2 + X k * X l ^ 2 + X l * X i ^ 2 := by
  have h12 : (i, j) ≠ (j, k) := fun e ↦ h.1.ne (Prod.ext_iff.mp e).1
  have h13 : (i, j) ≠ (k, l) := fun e ↦ h.2.2.2.2.1 (Prod.ext_iff.mp e).1
  have h14 : (i, j) ≠ (l, i) := fun e ↦ h.2.2.2.1.ne.symm (Prod.ext_iff.mp e).1
  have h23 : (j, k) ≠ (k, l) := fun e ↦ h.2.1.ne (Prod.ext_iff.mp e).1
  have h24 : (j, k) ≠ (l, i) := fun e ↦ h.2.2.2.2.2.1 (Prod.ext_iff.mp e).1
  have h34 : (k, l) ≠ (l, i) := fun e ↦ h.2.2.1.ne (Prod.ext_iff.mp e).1
  rw [cyclePoly_def, chordlessFourArcs_def]
  rw [Finset.sum_insert (by simp [h12, h13, h14]),
    Finset.sum_insert (by simp [h23, h24]), Finset.sum_pair h34]
  ring

private lemma cyclePoly_mem_reducedCycleSystemH {G : SimpleGraph V} {c : Finset (V × V)}
    (hc : IsCycleCertElem G c) : cyclePoly c ∈ reducedCycleSystemH G := by
  classical
  rw [isCycleCertElem_def] at hc
  rcases hc with ⟨i, j, k, h3, rfl⟩ | ⟨i, j, k, l, h4, rfl⟩
  · rw [cyclePoly_partialThreeArcs h3.1.ne]
    exact mem_reducedCycleSystemH_iff.mpr (.inr (.inl ⟨i, j, k, h3, rfl⟩))
  · rw [cyclePoly_chordlessFourArcs h4]
    exact mem_reducedCycleSystemH_iff.mpr (.inr (.inr ⟨i, j, k, l, h4, rfl⟩))

private lemma reducedCycleSystemH_cases {G : SimpleGraph V} {p : MvPolynomial V (ZMod 2)}
    (hp : p ∈ reducedCycleSystemH G) :
    (∃ i j : V, G.Adj i j ∧ p = edgeParityPoly i j) ∨
      (∃ c : Finset (V × V), IsCycleCertElem G c ∧ p = cyclePoly c) := by
  classical
  rcases mem_reducedCycleSystemH_iff.mp hp with
      ⟨i, j, hij, rfl⟩ | ⟨i, j, k, h3, rfl⟩ | ⟨i, j, k, l, h4, rfl⟩
  · exact .inl ⟨i, j, hij, (edgeParityPoly_def i j).symm⟩
  · exact .inr ⟨partialThreeArcs i j k, isCycleCertElem_partialThreeArcs h3,
      (cyclePoly_partialThreeArcs h3.1.ne).symm⟩
  · exact .inr ⟨chordlessFourArcs i j k l, isCycleCertElem_chordlessFourArcs h4,
      (cyclePoly_chordlessFourArcs h4).symm⟩

private lemma coeff_cyclePoly_zero {c : Finset (V × V)} :
    (cyclePoly c).coeff 0 = 0 := by
  classical
  rw [cyclePoly_def, coeff_sum]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [X, X_pow_eq_monomial, monomial_mul_monomial, mul_one, ← arcMon_def, coeff_monomial]
  simp [arcMon_ne_zero a.1 a.2]

private lemma coeff_cyclePoly_arcMon [DecidableEq V] {c : Finset (V × V)}
    (hne : ∀ a ∈ c, a.1 ≠ a.2) {u v : V} (huv : u ≠ v) :
    (cyclePoly c).coeff (arcMon u v) = if (u, v) ∈ c then 1 else 0 := by
  rw [cyclePoly_def, coeff_sum]
  have hterm : ∀ a ∈ c,
      (X a.1 * X a.2 ^ 2 : MvPolynomial V (ZMod 2)).coeff (arcMon u v) =
        if a = (u, v) then 1 else 0 := fun a ha ↦ by
    rw [X, X_pow_eq_monomial, monomial_mul_monomial, mul_one, ← arcMon_def, coeff_monomial]
    by_cases heq : a = (u, v)
    · subst heq; simp
    · have hne_m : arcMon a.1 a.2 ≠ arcMon u v := fun hm ↦ by
        obtain ⟨h1, h2⟩ := arcMon_inj_of_ne (hne a ha) huv hm
        exact heq (Prod.ext h1 h2)
      simp [heq, hne_m]
  rw [Finset.sum_congr rfl hterm]
  simp

private lemma coeff_cyclePoly_other {c : Finset (V × V)}
    (hne : ∀ a ∈ c, a.1 ≠ a.2) {m : V →₀ ℕ} (hm : ∀ u v : V, u ≠ v → m ≠ arcMon u v) :
    (cyclePoly c).coeff m = 0 := by
  classical
  rw [cyclePoly_def, coeff_sum]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [X, X_pow_eq_monomial, monomial_mul_monomial, mul_one, ← arcMon_def, coeff_monomial]
  simp [(hm a.1 a.2 (hne a ha)).symm]

private lemma cyclePoly_injOn {c₁ c₂ : Finset (V × V)}
    (h1 : ∀ a ∈ c₁, a.1 ≠ a.2) (h2 : ∀ a ∈ c₂, a.1 ≠ a.2)
    (heq : cyclePoly c₁ = cyclePoly c₂) : c₁ = c₂ := by
  classical
  ext ⟨u, v⟩
  constructor
  · intro hm
    have hc := congrArg (fun p : MvPolynomial V (ZMod 2) ↦ p.coeff (arcMon u v)) heq
    rw [coeff_cyclePoly_arcMon h1 (h1 (u, v) hm), coeff_cyclePoly_arcMon h2 (h1 (u, v) hm)] at hc
    simp only [hm, ite_true] at hc
    by_contra hnot
    simp [hnot] at hc
  · intro hm
    have hc := congrArg (fun p : MvPolynomial V (ZMod 2) ↦ p.coeff (arcMon u v)) heq
    rw [coeff_cyclePoly_arcMon h1 (h2 (u, v) hm), coeff_cyclePoly_arcMon h2 (h2 (u, v) hm)] at hc
    simp only [hm, ite_true] at hc
    by_contra hnot
    simp [hnot] at hc

/-- **Lemma `lem:deg1equiv2` (`ejc.tex:524–570`)**: There exists a set `C` of oriented partial
3-cycles and oriented chordless 4-cycles satisfying Conditions 1 and 2 of Theorem `thm:non3color`
if and only if `(1 : MvPolynomial V (ZMod 2)) ∈ Submodule.span (ZMod 2) (reducedCycleSystemH G)`.
-/
theorem lem_deg1equiv2 [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    HasCycleCoverParityCond G ↔
      (1 : MvPolynomial V (ZMod 2)) ∈ Submodule.span (ZMod 2) (reducedCycleSystemH G) := by
  classical
  rw [hasCycleCoverParityCond_iff]
  let E₁ : Finset (V × V) := Finset.univ.filter (fun a : V × V ↦ G.Adj a.1 a.2 ∧ a.1 < a.2)
  constructor
  · rintro ⟨C, hC_elem, hC_cond1, hC_cond2⟩
    let E_odd : Finset (V × V) := E₁.filter (fun a ↦ arcIncidenceCount C a.1 a.2 % 2 = 1)
    let TC : Finset (MvPolynomial V (ZMod 2)) := C.image cyclePoly
    let TE : Finset (MvPolynomial V (ZMod 2)) := E_odd.image (fun a ↦ edgeParityPoly a.1 a.2)
    have hdisj : Disjoint TC TE := by
      rw [Finset.disjoint_left]
      intro p hpC hpE
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hpC
      obtain ⟨a, _, heq⟩ := Finset.mem_image.mp hpE
      have h0 := congrArg (fun q : MvPolynomial V (ZMod 2) ↦ q.coeff 0) heq
      rw [coeff_edgeParityPoly_zero, coeff_cyclePoly_zero] at h0
      exact one_ne_zero h0
    have hTC_sum : ∑ p ∈ TC, p = ∑ c ∈ C, cyclePoly c :=
      Finset.sum_image fun c₁ hc₁ c₂ hc₂ heq ↦
        cyclePoly_injOn (fun x hx ↦ G.ne_of_adj ((hC_elem c₁ hc₁).adj hx))
          (fun x hx ↦ G.ne_of_adj ((hC_elem c₂ hc₂).adj hx)) heq
    have hTE_inj : Set.InjOn (fun a : V × V ↦ edgeParityPoly a.1 a.2) E_odd := by
      intro a₁ ha₁ a₂ ha₂ heq
      have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).2
      have ha2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).2
      have hc := congrArg (fun p : MvPolynomial V (ZMod 2) ↦ p.coeff (arcMon a₁.1 a₁.2)) heq
      rw [coeff_edgeParityPoly_arcMon ha1.2.ne ha1.2.ne,
        coeff_edgeParityPoly_arcMon ha2.2.ne ha1.2.ne] at hc
      have hs : s(a₁.1, a₁.2) = s(a₂.1, a₂.2) := by
        by_contra hne
        simp [hne] at hc
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso; exact absurd ha1.2 (lt_asymm (h1 ▸ h2 ▸ ha2.2))
    have hTE_sum : ∑ p ∈ TE, p = ∑ a ∈ E_odd, edgeParityPoly a.1 a.2 :=
      Finset.sum_image hTE_inj
    refine mem_span_zmod2_iff_exists_finset_sum.mpr ⟨TC ∪ TE, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hpC | hpE
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hpC
        exact cyclePoly_mem_reducedCycleSystemH (hC_elem c hc)
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hpE
        have ha_adj : G.Adj a.1 a.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1
        exact mem_reducedCycleSystemH_iff.mpr
          (.inl ⟨a.1, a.2, ha_adj, edgeParityPoly_def a.1 a.2⟩)
    · rw [Finset.sum_union hdisj, hTC_sum, hTE_sum]
      ext m
      change (∑ c ∈ C, cyclePoly c).coeff m + (∑ a ∈ E_odd, edgeParityPoly a.1 a.2).coeff m =
        (1 : MvPolynomial V (ZMod 2)).coeff m
      rw [coeff_sum, coeff_sum, coeff_one]
      by_cases hm0 : m = 0
      · subst hm0
        have hC0 : ∑ c ∈ C, (cyclePoly c).coeff 0 = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ coeff_cyclePoly_zero
        have hE0 : ∑ a ∈ E_odd, (edgeParityPoly a.1 a.2).coeff 0 = (E_odd.card : ZMod 2) := by
          have h1 : ∀ a ∈ E_odd, (edgeParityPoly a.1 a.2).coeff 0 = 1 := fun _ _ ↦
            coeff_edgeParityPoly_zero
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : (E_odd.card : ZMod 2) = 1 := by
          have hsum_cast : ((∑ a ∈ E₁, arcIncidenceCount C a.1 a.2 : ℕ) : ZMod 2) = 1 := by
            rw [natCast_zmod2_eq_ite, hC_cond2]
            simp only [ite_true]
          rw [Nat.cast_sum] at hsum_cast
          have hite : ∑ a ∈ E₁, (arcIncidenceCount C a.1 a.2 : ZMod 2) =
              ∑ a ∈ E₁, (if arcIncidenceCount C a.1 a.2 % 2 = 1 then (1 : ZMod 2) else 0) :=
            Finset.sum_congr rfl fun a _ ↦ natCast_zmod2_eq_ite _
          rw [hite] at hsum_cast
          have hcard_eq : (E_odd.card : ZMod 2) =
              ∑ a ∈ E₁, (if arcIncidenceCount C a.1 a.2 % 2 = 1 then (1 : ZMod 2) else 0) := by
            rw [show E_odd = E₁.filter (fun a ↦ arcIncidenceCount C a.1 a.2 % 2 = 1) from rfl,
              Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            split_ifs <;> simp
          rw [hcard_eq, hsum_cast]
        simp [hC0, hE0, hcard]
      · by_cases hmarc : ∃ u v : V, u ≠ v ∧ m = arcMon u v
        · obtain ⟨u, v, huv, rfl⟩ := hmarc
          have hC_arc : ∑ c ∈ C, (cyclePoly c).coeff (arcMon u v) =
              (arcIncidenceCount C u v : ZMod 2) := by
            rw [arcIncidenceCount_eq_sum C u v, Nat.cast_sum]
            refine Finset.sum_congr rfl fun c hc ↦ ?_
            rw [coeff_cyclePoly_arcMon (fun x hx ↦ G.ne_of_adj ((hC_elem c hc).adj hx)) huv]
            split_ifs <;> simp
          rw [hC_arc]
          simp only [Ne.symm hm0, ite_false]
          by_cases hadj : G.Adj u v
          · have hE_arc : ∑ a ∈ E_odd, (edgeParityPoly a.1 a.2).coeff (arcMon u v) =
                (arcIncidenceCount C u v : ZMod 2) := by
              have hterm : ∀ a ∈ E_odd,
                  (edgeParityPoly a.1 a.2).coeff (arcMon u v) =
                    if s(u, v) = s(a.1, a.2) then (1 : ZMod 2) else 0 := fun a ha ↦
                coeff_edgeParityPoly_arcMon
                  (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2.ne huv
              rw [Finset.sum_congr rfl hterm]
              rcases lt_or_gt_of_ne huv with hlt | hlt
              · have huE : (u, v) ∈ E₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hlt⟩
                have huniq : ∀ a ∈ E_odd, (s(u, v) = s(a.1, a.2)) ↔ a = (u, v) := fun a ha ↦ by
                  have ha_lt := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2
                  rw [Sym2.eq_iff, Prod.ext_iff]
                  constructor
                  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                    · exact ⟨h1.symm, h2.symm⟩
                    · exact absurd hlt (lt_asymm (h1 ▸ h2 ▸ ha_lt))
                  · rintro ⟨rfl, rfl⟩; exact .inl ⟨rfl, rfl⟩
                have hsum_eq : ∑ a ∈ E_odd, (if s(u, v) = s(a.1, a.2) then (1 : ZMod 2) else 0) =
                    if (u, v) ∈ E_odd then 1 else 0 := by
                  have hcong : ∀ a ∈ E_odd,
                      (if s(u, v) = s(a.1, a.2) then (1 : ZMod 2) else 0) =
                        if a = (u, v) then 1 else 0 := fun a ha ↦ by simp [huniq a ha]
                  rw [Finset.sum_congr rfl hcong]
                  simp
                rw [hsum_eq, natCast_zmod2_eq_ite]
                simp [E_odd, huE]
              · have hvE : (v, u) ∈ E₁ :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm, hlt⟩
                have huniq : ∀ a ∈ E_odd, (s(u, v) = s(a.1, a.2)) ↔ a = (v, u) := fun a ha ↦ by
                  have ha_lt := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2
                  rw [Sym2.eq_iff, Prod.ext_iff]
                  constructor
                  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                    · exact absurd hlt (lt_asymm (h1 ▸ h2 ▸ ha_lt))
                    · exact ⟨h2.symm, h1.symm⟩
                  · rintro ⟨rfl, rfl⟩; exact .inr ⟨rfl, rfl⟩
                have hsum_eq : ∑ a ∈ E_odd, (if s(u, v) = s(a.1, a.2) then (1 : ZMod 2) else 0) =
                    if (v, u) ∈ E_odd then 1 else 0 := by
                  have hcong : ∀ a ∈ E_odd,
                      (if s(u, v) = s(a.1, a.2) then (1 : ZMod 2) else 0) =
                        if a = (v, u) then 1 else 0 := fun a ha ↦ by simp [huniq a ha]
                  rw [Finset.sum_congr rfl hcong]
                  simp
                rw [hsum_eq]
                have heqv : (if (v, u) ∈ E_odd then (1 : ZMod 2) else 0) =
                    (arcIncidenceCount C v u : ZMod 2) := by
                  rw [natCast_zmod2_eq_ite]
                  simp [E_odd, hvE]
                rw [heqv]
                have hsum0 : (arcIncidenceCount C u v : ZMod 2) +
                    (arcIncidenceCount C v u : ZMod 2) = 0 := by
                  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
                  exact hC_cond1 u v hadj
                calc
                  (arcIncidenceCount C v u : ZMod 2)
                      = (arcIncidenceCount C u v : ZMod 2) +
                          ((arcIncidenceCount C u v : ZMod 2) +
                            (arcIncidenceCount C v u : ZMod 2)) := by
                          rw [← add_assoc, zmod2_add_self, zero_add]
                  _ = (arcIncidenceCount C u v : ZMod 2) := by rw [hsum0, add_zero]
            rw [hE_arc, zmod2_add_self]
          · have hC0 : (arcIncidenceCount C u v : ZMod 2) = 0 := by
              have hnot : ∀ c ∈ C, (u, v) ∉ c := fun c hc hmem ↦ hadj ((hC_elem c hc).adj hmem)
              have hsum0 : ∑ c ∈ C, (if (u, v) ∈ c then 1 else 0) = 0 :=
                Finset.sum_eq_zero fun c hc ↦ by simp [hnot c hc]
              rw [arcIncidenceCount_eq_sum C u v, hsum0, Nat.cast_zero]
            have hE0 : ∑ a ∈ E_odd, (edgeParityPoly a.1 a.2).coeff (arcMon u v) = 0 := by
              refine Finset.sum_eq_zero fun a ha ↦ ?_
              have ha_adj := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1
              rw [coeff_edgeParityPoly_arcMon (G.ne_of_adj ha_adj) huv]
              have hs : s(u, v) ≠ s(a.1, a.2) := by
                rw [ne_eq, Sym2.eq_iff]
                rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact hadj ha_adj
                · exact hadj ha_adj.symm
              simp [hs]
            rw [hC0, hE0, add_zero]
        · push Not at hmarc
          have hC0 : ∑ c ∈ C, (cyclePoly c).coeff m = 0 :=
            Finset.sum_eq_zero fun c hc ↦
              coeff_cyclePoly_other (fun x hx ↦ G.ne_of_adj ((hC_elem c hc).adj hx)) hmarc
          have hE0 : ∑ a ∈ E_odd, (edgeParityPoly a.1 a.2).coeff m = 0 :=
            Finset.sum_eq_zero fun a ha ↦
              coeff_edgeParityPoly_other
                (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2.ne hm0 hmarc
          simp only [hC0, hE0, add_zero, Ne.symm hm0, ite_false]
  · intro hmem
    obtain ⟨T, hT, hsum⟩ := mem_span_zmod2_iff_exists_finset_sum.mp hmem
    let TC := T.filter (fun p ↦ p.coeff 0 = 0)
    let TE := T.filter (fun p ↦ p.coeff 0 ≠ 0)
    have hsplit : ∑ p ∈ T, p = (∑ p ∈ TC, p) + ∑ p ∈ TE, p := by
      simpa only [TC, TE] using
        (Finset.sum_filter_add_sum_filter_not T (fun p ↦ p.coeff 0 = 0) (fun p ↦ p)).symm
    let extract : MvPolynomial V (ZMod 2) → Finset (V × V) := fun p ↦
      Finset.univ.filter (fun a : V × V ↦ a.1 ≠ a.2 ∧ p.coeff (arcMon a.1 a.2) = 1)
    have hextract_cycle : ∀ {c : Finset (V × V)}, IsCycleCertElem G c →
        extract (cyclePoly c) = c := fun hc ↦ by
      ext ⟨u, v⟩
      simp only [extract, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨huv, hcoeff⟩
        rw [coeff_cyclePoly_arcMon (fun x hx ↦ G.ne_of_adj (hc.adj hx)) huv] at hcoeff
        by_contra hnot
        simp [hnot] at hcoeff
      · intro hm
        have huv : u ≠ v := G.ne_of_adj (hc.adj hm)
        refine ⟨huv, ?_⟩
        rw [coeff_cyclePoly_arcMon (fun x hx ↦ G.ne_of_adj (hc.adj hx)) huv]
        simp only [hm, ite_true]
    have hTC_spec : ∀ p ∈ TC, ∃ c : Finset (V × V), IsCycleCertElem G c ∧ p = cyclePoly c := by
      intro p hp
      have hpin := hT (Finset.mem_filter.mp hp).1
      have hc0 := (Finset.mem_filter.mp hp).2
      rcases reducedCycleSystemH_cases hpin with ⟨_, _, _, rfl⟩ | ⟨c, hc, rfl⟩
      · rw [coeff_edgeParityPoly_zero] at hc0
        exact absurd hc0 one_ne_zero
      · exact ⟨c, hc, rfl⟩
    have hTE_spec : ∀ p ∈ TE, ∃ i j : V, G.Adj i j ∧ p = edgeParityPoly i j := by
      intro p hp
      have hpin := hT (Finset.mem_filter.mp hp).1
      have hc0 := (Finset.mem_filter.mp hp).2
      rcases reducedCycleSystemH_cases hpin with ⟨i, j, hij, rfl⟩ | ⟨_, _, rfl⟩
      · exact ⟨i, j, hij, rfl⟩
      · exact absurd coeff_cyclePoly_zero hc0
    have hextract_inj : Set.InjOn extract TC := by
      intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨c₁, hc₁, rfl⟩ := hTC_spec p₁ hp₁
      obtain ⟨c₂, hc₂, rfl⟩ := hTC_spec p₂ hp₂
      rw [hextract_cycle hc₁, hextract_cycle hc₂] at heq
      rw [heq]
    let C := TC.image extract
    refine ⟨C, ?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨c', hc', rfl⟩ := hTC_spec p hp
      rwa [hextract_cycle hc']
    · have harc_sum : ∀ {u v : V}, u ≠ v →
          (arcIncidenceCount C u v : ZMod 2) = ∑ p ∈ TC, p.coeff (arcMon u v) := by
        intro u v huv
        rw [arcIncidenceCount_eq_sum C u v, Nat.cast_sum]
        have hcast : ∀ c : Finset (V × V),
            ((if (u, v) ∈ c then 1 else 0 : ℕ) : ZMod 2) =
              if (u, v) ∈ c then 1 else 0 := fun c ↦ by
          split_ifs <;> simp
        simp_rw [hcast]
        have himg : ∑ c ∈ TC.image extract, (if (u, v) ∈ c then (1 : ZMod 2) else 0) =
            ∑ p ∈ TC, (if (u, v) ∈ extract p then (1 : ZMod 2) else 0) :=
          Finset.sum_image fun p₁ hp₁ p₂ hp₂ h ↦ hextract_inj hp₁ hp₂ h
        change ∑ c ∈ TC.image extract, (if (u, v) ∈ c then (1 : ZMod 2) else 0) = _
        rw [himg]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hmem : (u, v) ∈ extract p ↔ p.coeff (arcMon u v) = 1 := by
          simp [extract, huv]
        simp only [hmem]
        exact (zmod2_eq_ite _).symm
      have hTE_eq_sum : ∀ {u v : V}, u ≠ v →
          (arcIncidenceCount C u v : ZMod 2) = ∑ p ∈ TE, p.coeff (arcMon u v) := by
        intro u v huv
        have hc := congrArg (fun p : MvPolynomial V (ZMod 2) ↦ p.coeff (arcMon u v)) hsum
        change (∑ p ∈ T, p).coeff (arcMon u v) =
            (1 : MvPolynomial V (ZMod 2)).coeff (arcMon u v) at hc
        rw [hsplit, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum, coeff_sum,
          coeff_one] at hc
        simp only [Ne.symm (arcMon_ne_zero u v), ite_false] at hc
        rw [← harc_sum huv] at hc
        have hadd : (arcIncidenceCount C u v : ZMod 2) =
            (arcIncidenceCount C u v : ZMod 2) +
              ((arcIncidenceCount C u v : ZMod 2) + ∑ p ∈ TE, p.coeff (arcMon u v)) := by
          rw [hc, add_zero]
        calc
          (arcIncidenceCount C u v : ZMod 2)
              = (arcIncidenceCount C u v : ZMod 2) +
                  ((arcIncidenceCount C u v : ZMod 2) + ∑ p ∈ TE, p.coeff (arcMon u v)) := hadd
          _ = ((arcIncidenceCount C u v : ZMod 2) + (arcIncidenceCount C u v : ZMod 2)) +
                  ∑ p ∈ TE, p.coeff (arcMon u v) := by ring
          _ = ∑ p ∈ TE, p.coeff (arcMon u v) := by rw [zmod2_add_self, zero_add]
      refine ?_
      · intro u v huv
        have h1 := hTE_eq_sum (G.ne_of_adj huv)
        have h2 := hTE_eq_sum (G.ne_of_adj huv).symm
        have hcomm : ∑ p ∈ TE, p.coeff (arcMon u v) = ∑ p ∈ TE, p.coeff (arcMon v u) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          obtain ⟨i, j, hij, rfl⟩ := hTE_spec p hp
          rw [coeff_edgeParityPoly_arcMon (G.ne_of_adj hij) (G.ne_of_adj huv),
            coeff_edgeParityPoly_arcMon (G.ne_of_adj hij) (G.ne_of_adj huv).symm,
            Sym2.eq_swap (a := v) (b := u)]
        have hz : ((arcIncidenceCount C u v + arcIncidenceCount C v u : ℕ) : ZMod 2) = 0 := by
          rw [Nat.cast_add, h1, h2, hcomm, zmod2_add_self]
        rwa [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] at hz
    · have harc_sum : ∀ {u v : V}, u ≠ v →
          (arcIncidenceCount C u v : ZMod 2) = ∑ p ∈ TE, p.coeff (arcMon u v) := by
        intro u v huv
        have hc := congrArg (fun p : MvPolynomial V (ZMod 2) ↦ p.coeff (arcMon u v)) hsum
        change (∑ p ∈ T, p).coeff (arcMon u v) =
            (1 : MvPolynomial V (ZMod 2)).coeff (arcMon u v) at hc
        rw [hsplit, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum, coeff_sum,
          coeff_one] at hc
        simp only [Ne.symm (arcMon_ne_zero u v), ite_false] at hc
        have hC_eq : (arcIncidenceCount C u v : ZMod 2) = ∑ p ∈ TC, p.coeff (arcMon u v) := by
          rw [arcIncidenceCount_eq_sum C u v, Nat.cast_sum]
          have hcast : ∀ c : Finset (V × V),
              ((if (u, v) ∈ c then 1 else 0 : ℕ) : ZMod 2) =
                if (u, v) ∈ c then 1 else 0 := fun c ↦ by
            split_ifs <;> simp
          simp_rw [hcast]
          have himg : ∑ c ∈ TC.image extract, (if (u, v) ∈ c then (1 : ZMod 2) else 0) =
              ∑ p ∈ TC, (if (u, v) ∈ extract p then (1 : ZMod 2) else 0) :=
            Finset.sum_image fun p₁ hp₁ p₂ hp₂ h ↦ hextract_inj hp₁ hp₂ h
          change ∑ c ∈ TC.image extract, (if (u, v) ∈ c then (1 : ZMod 2) else 0) = _
          rw [himg]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hmem : (u, v) ∈ extract p ↔ p.coeff (arcMon u v) = 1 := by simp [extract, huv]
          simp only [hmem]
          exact (zmod2_eq_ite _).symm
        rw [← hC_eq] at hc
        calc
          (arcIncidenceCount C u v : ZMod 2)
              = (arcIncidenceCount C u v : ZMod 2) +
                  ((arcIncidenceCount C u v : ZMod 2) + ∑ p ∈ TE, p.coeff (arcMon u v)) := by
                  rw [hc, add_zero]
          _ = ((arcIncidenceCount C u v : ZMod 2) + (arcIncidenceCount C u v : ZMod 2)) +
                  ∑ p ∈ TE, p.coeff (arcMon u v) := by ring
          _ = ∑ p ∈ TE, p.coeff (arcMon u v) := by rw [zmod2_add_self, zero_add]
      have hTE_card : (TE.card : ZMod 2) = 1 := by
        have hc := congrArg (fun p : MvPolynomial V (ZMod 2) ↦ p.coeff 0) hsum
        change (∑ p ∈ T, p).coeff 0 = (1 : MvPolynomial V (ZMod 2)).coeff 0 at hc
        rw [hsplit, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sum, coeff_sum,
          coeff_one] at hc
        simp only [ite_true] at hc
        have hTC0 : ∑ p ∈ TC, p.coeff 0 = 0 := Finset.sum_eq_zero fun p hp ↦ by
          obtain ⟨_, _, rfl⟩ := hTC_spec p hp
          exact coeff_cyclePoly_zero
        have hTE1 : ∑ p ∈ TE, p.coeff 0 = (TE.card : ZMod 2) := by
          have h1 : ∀ p ∈ TE, p.coeff 0 = 1 := fun p hp ↦ by
            obtain ⟨_, _, _, rfl⟩ := hTE_spec p hp
            exact coeff_edgeParityPoly_zero
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hTC0, zero_add, hTE1] at hc
        exact hc
      have hcast : ((∑ a ∈ E₁, arcIncidenceCount C a.1 a.2 : ℕ) : ZMod 2) = 1 := by
        rw [Nat.cast_sum]
        have hstep : ∑ a ∈ E₁, (arcIncidenceCount C a.1 a.2 : ZMod 2) =
            ∑ a ∈ E₁, ∑ p ∈ TE, p.coeff (arcMon a.1 a.2) :=
          Finset.sum_congr rfl fun a ha ↦
            harc_sum (Finset.mem_filter.mp ha).2.2.ne
        rw [hstep, Finset.sum_comm]
        have hinner : ∀ p ∈ TE, ∑ a ∈ E₁, p.coeff (arcMon a.1 a.2) = (1 : ZMod 2) := by
          intro p hp
          obtain ⟨i, j, hij, rfl⟩ := hTE_spec p hp
          have hterm : ∀ a ∈ E₁, (edgeParityPoly i j).coeff (arcMon a.1 a.2) =
              if s(a.1, a.2) = s(i, j) then 1 else 0 := fun a ha ↦
            coeff_edgeParityPoly_arcMon (G.ne_of_adj hij) (Finset.mem_filter.mp ha).2.2.ne
          rw [Finset.sum_congr rfl hterm]
          rcases lt_or_gt_of_ne (G.ne_of_adj hij) with hlt | hlt
          · have hijE : (i, j) ∈ E₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hlt⟩
            have huniq : ∀ a ∈ E₁, (s(a.1, a.2) = s(i, j)) ↔ a = (i, j) := fun a ha ↦ by
              have ha_lt := (Finset.mem_filter.mp ha).2.2
              rw [Sym2.eq_iff, Prod.ext_iff]
              constructor
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨rfl, rfl⟩
                · exact absurd ha_lt (lt_asymm hlt)
              · rintro ⟨rfl, rfl⟩; exact .inl ⟨rfl, rfl⟩
            have hcong : ∀ a ∈ E₁, (if s(a.1, a.2) = s(i, j) then (1 : ZMod 2) else 0) =
                if a = (i, j) then 1 else 0 := fun a ha ↦ by simp [huniq a ha]
            rw [Finset.sum_congr rfl hcong]
            simp [hijE]
          · have hjiE : (j, i) ∈ E₁ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm, hlt⟩
            have huniq : ∀ a ∈ E₁, (s(a.1, a.2) = s(i, j)) ↔ a = (j, i) := fun a ha ↦ by
              have ha_lt := (Finset.mem_filter.mp ha).2.2
              rw [Sym2.eq_iff, Prod.ext_iff]
              constructor
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact absurd ha_lt (lt_asymm hlt)
                · exact ⟨rfl, rfl⟩
              · rintro ⟨rfl, rfl⟩; exact .inr ⟨rfl, rfl⟩
            have hcong : ∀ a ∈ E₁, (if s(a.1, a.2) = s(i, j) then (1 : ZMod 2) else 0) =
                if a = (j, i) then 1 else 0 := fun a ha ↦ by simp [huniq a ha]
            rw [Finset.sum_congr rfl hcong]
            simp [hjiE]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one, hTE_card]
      rw [natCast_zmod2_eq_ite] at hcast
      rcases Nat.mod_two_eq_zero_or_one (∑ a ∈ E₁, arcIncidenceCount C a.1 a.2) with h0 | h1
      · simp [h0] at hcast
      · exact h1

end LemDeg1Equiv2

end Papers.arxiv_1002_4435
