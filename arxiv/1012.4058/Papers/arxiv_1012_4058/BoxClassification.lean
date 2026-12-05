module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun-Ming Zhu, "The number of convex
   pentagons and hexagons in an $n$-triangular net", arXiv:1012.4058 (v1),
   https://arxiv.org/abs/1012.4058v1. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1012_4058.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Grid Box Classification of Convex Net Pentagons and Hexagons

This module proves the geometric classification of convex pentagons and hexagons in an
$n$-triangular net in terms of their bounding grid boxes `GridBox n`, establishes that every
convex net pentagon has a unique acute interior angle while every convex net hexagon has six
obtuse interior angles, derives the cardinality bridge theorems to `GridBox n`, and evaluates
the base cases $n = 0, 1, 2$.

## Main declarations

* `Papers.arxiv_1012_4058.IsConvexNetPolygon.isAcuteCorner_or_isObtuseCorner`: Every interior
  corner of a convex net polygon is either acute ($60^\circ$) or obtuse ($120^\circ$).
* `Papers.arxiv_1012_4058.IsConvexNetPolygon.existsUnique_isAcuteCorner_five`: Every convex net
  pentagon has a unique acute interior corner (`main.tex`,
  lines 253–254).
* `Papers.arxiv_1012_4058.IsConvexNetPolygon.isObtuseCorner_six`: Every interior corner of a
  convex net hexagon is obtuse.
* `Papers.arxiv_1012_4058.pentagonCount_eq_card_pentagonBoxes`,
  `Papers.arxiv_1012_4058.hexagonCount_eq_card_hexagonBoxes`: Bijective cardinality reductions
  of $P(n)$, $f(n)$, $H(n)$, and $g(n)$ to `GridBox n`.
* `Papers.arxiv_1012_4058.pentagonCount_zero` .. `bothSidesHexagonCount_two`: Base cases for
  $n = 0, 1, 2$ (`main.tex`, lines 269–270, 381–382).

## Source correspondence

* Section 2 (`main.tex`, lines 253–270): Unique acute interior angle
  of a convex net pentagon, classification via `GridBox`, and base cases for $P(n)$ and $f(n)$.
* Section 3 (`main.tex`, lines 374–382): Classification of convex
  net hexagons via `GridBox` and base cases for $H(n)$ and $g(n)$.
-/

public section

namespace Papers.arxiv_1012_4058

open Finset

/-! ### Directed grid segments, turns, and interior corner angles -/

private lemma gridDir_cases {P : GridDir → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (d : GridDir) : P d := by
  fin_cases d
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

/-- The counter-clockwise grid direction `GridDir` (`Fin 6`) of a directed net segment `u → v`. -/
private def segDir {n : ℕ} (u v : NetPoint n) : GridDir :=
  if u.z = v.z then
    if u.y < v.y then 0 else 3
  else if u.y = v.y then
    if u.z < v.z then 1 else 4
  else
    if u.z < v.z then 2 else 5

/-- The positive integer lattice length of a directed net segment `u → v`. -/
private def segLen {n : ℕ} (u v : NetPoint n) : ℤ :=
  if u.z = v.z then
    if u.y < v.y then (v.y : ℤ) - u.y else (u.y : ℤ) - v.y
  else if u.y = v.y then
    if u.z < v.z then (v.z : ℤ) - u.z else (u.z : ℤ) - v.z
  else
    if u.z < v.z then (v.z : ℤ) - u.z else (u.z : ℤ) - v.z

private lemma segLen_pos {n : ℕ} {u v : NetPoint n} (h : IsNetSegment u v) :
    0 < segLen u v := by
  rw [isNetSegment_def] at h
  rcases h with ⟨hne, hcoord⟩
  have hxyz : u.x ≠ v.x ∨ u.y ≠ v.y ∨ u.z ≠ v.z := by
    by_contra! h'
    exact hne (NetPoint.ext h'.1 h'.2.1 h'.2.2)
  have hu := u.sum_eq
  have hv := v.sum_eq
  unfold segLen
  split_ifs <;> omega

private lemma segDir_spec {n : ℕ} {u v : NetPoint n} (h : IsNetSegment u v) :
    ((v.x : ℤ) - u.x = segLen u v * (gridDirVec (segDir u v)).1) ∧
    ((v.y : ℤ) - u.y = segLen u v * (gridDirVec (segDir u v)).2.1) ∧
    ((v.z : ℤ) - u.z = segLen u v * (gridDirVec (segDir u v)).2.2) := by
  rw [isNetSegment_def] at h
  rcases h with ⟨_, hcoord⟩
  have hu := u.sum_eq
  have hv := v.sum_eq
  unfold segLen segDir
  split_ifs <;>
    simp only [gridDirVec_zero, gridDirVec_one, gridDirVec_two, gridDirVec_three,
      gridDirVec_four, gridDirVec_five] <;>
    omega

private lemma segDir_spec_x {n : ℕ} {u v : NetPoint n} (h : IsNetSegment u v) :
    (v.x : ℤ) - u.x = segLen u v * (gridDirVec (segDir u v)).1 :=
  (segDir_spec h).1

private lemma segDir_spec_y {n : ℕ} {u v : NetPoint n} (h : IsNetSegment u v) :
    (v.y : ℤ) - u.y = segLen u v * (gridDirVec (segDir u v)).2.1 :=
  (segDir_spec h).2.1

private lemma segDir_spec_z {n : ℕ} {u v : NetPoint n} (h : IsNetSegment u v) :
    (v.z : ℤ) - u.z = segLen u v * (gridDirVec (segDir u v)).2.2 :=
  (segDir_spec h).2.2

/-- Cross product of two unit grid direction vectors in the $(y, z)$ coordinates. -/
private def dirCross (d₁ d₂ : GridDir) : ℤ :=
  (gridDirVec d₁).2.1 * (gridDirVec d₂).2.2 - (gridDirVec d₁).2.2 * (gridDirVec d₂).2.1

/-- Dot product of two unit grid direction vectors in $\mathbb{Z}^3$. -/
private def dirDot (d₁ d₂ : GridDir) : ℤ :=
  (gridDirVec d₁).1 * (gridDirVec d₂).1 +
    (gridDirVec d₁).2.1 * (gridDirVec d₂).2.1 +
    (gridDirVec d₁).2.2 * (gridDirVec d₂).2.2

private lemma turnCross_eq_mul_dirCross {n : ℕ} {u v w : NetPoint n}
    (huv : IsNetSegment u v) (hvw : IsNetSegment v w) :
    turnCross u v w = segLen u v * segLen v w * dirCross (segDir u v) (segDir v w) := by
  have h1 :
      turnCross u v w =
        ((v.y : ℤ) - u.y) * ((w.z : ℤ) - v.z) - ((v.z : ℤ) - u.z) * ((w.y : ℤ) - v.y) := by
    rw [turnCross_def]
    ring
  rw [h1, segDir_spec_y huv, segDir_spec_z huv, segDir_spec_y hvw, segDir_spec_z hvw, dirCross]
  ring

private lemma edgeDot_eq_mul_dirDot {n : ℕ} {u v w : NetPoint n}
    (huv : IsNetSegment u v) (hvw : IsNetSegment v w) :
    edgeDot u v w = segLen u v * segLen v w * dirDot (segDir u v) (segDir v w) := by
  rw [edgeDot_def, segDir_spec_x huv, segDir_spec_y huv, segDir_spec_z huv,
    segDir_spec_x hvw, segDir_spec_y hvw, segDir_spec_z hvw, dirDot]
  ring

private lemma dirCross_pos_iff (d₁ d₂ : GridDir) :
    0 < dirCross d₁ d₂ ↔ d₂ = d₁ + 1 ∨ d₂ = d₁ + 2 := by
  induction d₁ using gridDir_cases <;> induction d₂ using gridDir_cases <;>
    simp [dirCross]

private lemma dirDot_neg_iff_of_dirCross_pos {d₁ d₂ : GridDir} (h : 0 < dirCross d₁ d₂) :
    dirDot d₁ d₂ < 0 ↔ d₂ = d₁ + 2 := by
  induction d₁ using gridDir_cases <;> induction d₂ using gridDir_cases <;>
    simp [dirCross, dirDot] at h ⊢

private lemma dirDot_pos_iff_of_dirCross_pos {d₁ d₂ : GridDir} (h : 0 < dirCross d₁ d₂) :
    0 < dirDot d₁ d₂ ↔ d₂ = d₁ + 1 := by
  induction d₁ using gridDir_cases <;> induction d₂ using gridDir_cases <;>
    simp [dirCross, dirDot] at h ⊢

/-- Coordinate normal to a directed grid direction `d` (constant along any edge of direction `d`
and non-decreasing into the left half-plane). -/
private def dirCoord {n : ℕ} (d : GridDir) (w : NetPoint n) : ℤ :=
  match d with
  | 0 => w.z
  | 1 => -(w.y : ℤ)
  | 2 => w.x
  | 3 => -(w.z : ℤ)
  | 4 => w.y
  | 5 => -(w.x : ℤ)

/-- Coordinate increasing along a directed grid direction `d`. -/
private def alongCoord {n : ℕ} (d : GridDir) (w : NetPoint n) : ℤ :=
  match d with
  | 0 => w.y
  | 1 => w.z
  | 2 => w.z
  | 3 => w.x
  | 4 => w.x
  | 5 => w.y

@[simp] private lemma dirCoord_zero {n : ℕ} (w : NetPoint n) : dirCoord 0 w = w.z := rfl
@[simp] private lemma dirCoord_one {n : ℕ} (w : NetPoint n) : dirCoord 1 w = -(w.y : ℤ) := rfl
@[simp] private lemma dirCoord_two {n : ℕ} (w : NetPoint n) : dirCoord 2 w = w.x := rfl
@[simp] private lemma dirCoord_three {n : ℕ} (w : NetPoint n) : dirCoord 3 w = -(w.z : ℤ) := rfl
@[simp] private lemma dirCoord_four {n : ℕ} (w : NetPoint n) : dirCoord 4 w = w.y := rfl
@[simp] private lemma dirCoord_five {n : ℕ} (w : NetPoint n) : dirCoord 5 w = -(w.x : ℤ) := rfl

@[simp] private lemma alongCoord_zero {n : ℕ} (w : NetPoint n) : alongCoord 0 w = w.y := rfl
@[simp] private lemma alongCoord_one {n : ℕ} (w : NetPoint n) : alongCoord 1 w = w.z := rfl
@[simp] private lemma alongCoord_two {n : ℕ} (w : NetPoint n) : alongCoord 2 w = w.z := rfl
@[simp] private lemma alongCoord_three {n : ℕ} (w : NetPoint n) : alongCoord 3 w = w.x := rfl
@[simp] private lemma alongCoord_four {n : ℕ} (w : NetPoint n) : alongCoord 4 w = w.x := rfl
@[simp] private lemma alongCoord_five {n : ℕ} (w : NetPoint n) : alongCoord 5 w = w.y := rfl

private lemma turnCross_eq_segLen_mul_dirCoord_sub {n : ℕ} {u v : NetPoint n}
    (huv : IsNetSegment u v) (w : NetPoint n) :
    turnCross u v w = segLen u v * (dirCoord (segDir u v) w - dirCoord (segDir u v) u) := by
  have h1 :
      turnCross u v w =
        segLen u v *
          ((gridDirVec (segDir u v)).2.1 * ((w.z : ℤ) - u.z) -
            (gridDirVec (segDir u v)).2.2 * ((w.y : ℤ) - u.y)) := by
    rw [turnCross_def, segDir_spec_y huv, segDir_spec_z huv]
    ring
  rw [h1]
  congr 1
  have hu := u.sum_eq
  have hw := w.sum_eq
  generalize segDir u v = d
  induction d using gridDir_cases <;> simp <;> omega

private lemma turnCross_prev_eq_of_dirCoord_eq {n : ℕ} {u' u : NetPoint n}
    (hu : IsNetSegment u' u) (w : NetPoint n) (d : GridDir)
    (hd : 0 < dirCross (segDir u' u) d) (hw : dirCoord d w = dirCoord d u) :
    turnCross u' u w = segLen u' u * (alongCoord d w - alongCoord d u) := by
  have h1 :
      turnCross u' u w =
        segLen u' u *
          ((gridDirVec (segDir u' u)).2.1 * ((w.z : ℤ) - u.z) -
            (gridDirVec (segDir u' u)).2.2 * ((w.y : ℤ) - u.y)) := by
    have h2 :
        turnCross u' u w =
          ((u.y : ℤ) - u'.y) * ((w.z : ℤ) - u.z) -
            ((u.z : ℤ) - u'.z) * ((w.y : ℤ) - u.y) := by
      rw [turnCross_def]
      ring
    rw [h2, segDir_spec_y hu, segDir_spec_z hu]
    ring
  rw [h1]
  congr 1
  have hu_sum := u.sum_eq
  have hw_sum := w.sum_eq
  generalize segDir u' u = d' at hd ⊢
  induction d' using gridDir_cases <;> induction d using gridDir_cases <;>
    simp [dirCross] at hd hw ⊢ <;>
    omega

/-- The direction of the `i`-th edge `p i → p (finRotate m i)` of a polygon `p`. -/
private def edgeDir {n m : ℕ} (p : Polygon (NetPoint n) m) (i : Fin m) : GridDir :=
  segDir (p i) (p (finRotate m i))

private lemma IsConvexNetPolygon.dirCross_edgeDir_pos {n m : ℕ} {p : Polygon (NetPoint n) m}
    (hp : IsConvexNetPolygon p) (i : Fin m) :
    0 < dirCross (edgeDir p i) (edgeDir p (finRotate m i)) := by
  have hturn := hp.strict_turn i
  rw [turnCross_eq_mul_dirCross (hp.edge_segment i) (hp.edge_segment (finRotate m i))] at hturn
  have hL1 := segLen_pos (hp.edge_segment i)
  have hL2 := segLen_pos (hp.edge_segment (finRotate m i))
  exact pos_of_mul_pos_right hturn (le_of_lt (mul_pos hL1 hL2))

private lemma IsConvexNetPolygon.edgeDir_next_eq {n m : ℕ} {p : Polygon (NetPoint n) m}
    (hp : IsConvexNetPolygon p) (i : Fin m) :
    edgeDir p (finRotate m i) = edgeDir p i + 1 ∨
      edgeDir p (finRotate m i) = edgeDir p i + 2 :=
  (dirCross_pos_iff _ _).mp (hp.dirCross_edgeDir_pos i)

private lemma mul_neg_iff_of_pos {a b : ℤ} (ha : 0 < a) : a * b < 0 ↔ b < 0 := by
  constructor
  · intro h
    by_contra! hb
    have : 0 ≤ a * b := mul_nonneg (le_of_lt ha) hb
    omega
  · exact mul_neg_of_pos_of_neg ha

private lemma mul_pos_iff_of_pos {a b : ℤ} (ha : 0 < a) : 0 < a * b ↔ 0 < b := by
  constructor
  · intro h
    exact pos_of_mul_pos_right h (le_of_lt ha)
  · exact mul_pos ha

private lemma IsConvexNetPolygon.isAcuteCorner_iff_edgeDir {n m : ℕ}
    {p : Polygon (NetPoint n) m} (hp : IsConvexNetPolygon p) (i : Fin m) :
    IsAcuteCorner p i ↔ edgeDir p (finRotate m i) = edgeDir p i + 2 := by
  rw [isAcuteCorner_iff,
    edgeDot_eq_mul_dirDot (hp.edge_segment i) (hp.edge_segment (finRotate m i))]
  have hL :=
    mul_pos (segLen_pos (hp.edge_segment i)) (segLen_pos (hp.edge_segment (finRotate m i)))
  rw [mul_neg_iff_of_pos hL]
  exact dirDot_neg_iff_of_dirCross_pos (hp.dirCross_edgeDir_pos i)

private lemma IsConvexNetPolygon.isObtuseCorner_iff_edgeDir {n m : ℕ}
    {p : Polygon (NetPoint n) m} (hp : IsConvexNetPolygon p) (i : Fin m) :
    IsObtuseCorner p i ↔ edgeDir p (finRotate m i) = edgeDir p i + 1 := by
  rw [isObtuseCorner_iff,
    edgeDot_eq_mul_dirDot (hp.edge_segment i) (hp.edge_segment (finRotate m i))]
  have hL :=
    mul_pos (segLen_pos (hp.edge_segment i)) (segLen_pos (hp.edge_segment (finRotate m i)))
  rw [mul_pos_iff_of_pos hL]
  exact dirDot_pos_iff_of_dirCross_pos (hp.dirCross_edgeDir_pos i)

/-- Every interior corner of a convex net polygon is either acute ($60^\circ$) or obtuse
($120^\circ$). -/
theorem IsConvexNetPolygon.isAcuteCorner_or_isObtuseCorner {n m : ℕ}
    {p : Polygon (NetPoint n) m} (hp : IsConvexNetPolygon p) (i : Fin m) :
    IsAcuteCorner p i ∨ IsObtuseCorner p i := by
  rw [hp.isAcuteCorner_iff_edgeDir, hp.isObtuseCorner_iff_edgeDir]
  exact (hp.edgeDir_next_eq i).symm

/-- No corner of a net polygon is simultaneously acute and obtuse. -/
theorem IsConvexNetPolygon.not_isAcuteCorner_and_isObtuseCorner {n m : ℕ}
    (p : Polygon (NetPoint n) m) (i : Fin m) :
    ¬ (IsAcuteCorner p i ∧ IsObtuseCorner p i) := by
  rw [isAcuteCorner_iff, isObtuseCorner_iff]
  omega

private lemma IsConvexNetPolygon.dirCoord_le {n m : ℕ} {p : Polygon (NetPoint n) m}
    (hp : IsConvexNetPolygon p) (i j : Fin m) :
    dirCoord (edgeDir p i) (p i) ≤ dirCoord (edgeDir p i) (p j) := by
  have hhp := hp.halfplane i j
  rw [turnCross_eq_segLen_mul_dirCoord_sub (hp.edge_segment i)] at hhp
  have hL := segLen_pos (hp.edge_segment i)
  have hsub : 0 ≤ dirCoord (edgeDir p i) (p j) - dirCoord (edgeDir p i) (p i) :=
    nonneg_of_mul_nonneg_right hhp hL
  omega

private lemma IsConvexNetPolygon.alongCoord_le_of_dirCoord_eq {n m : ℕ}
    {p : Polygon (NetPoint n) m} (hp : IsConvexNetPolygon p) {i j : Fin m}
    (h : dirCoord (edgeDir p i) (p j) = dirCoord (edgeDir p i) (p i)) :
    alongCoord (edgeDir p i) (p i) ≤ alongCoord (edgeDir p i) (p j) := by
  let i' := (finRotate m).symm i
  have hi' : finRotate m i' = i := Equiv.apply_symm_apply (finRotate m) i
  have hhp := hp.halfplane i' j
  have hcross : 0 < dirCross (segDir (p i') (p (finRotate m i'))) (edgeDir p i) := by
    simpa only [edgeDir, hi'] using hp.dirCross_edgeDir_pos i'
  have h1 := turnCross_prev_eq_of_dirCoord_eq (hp.edge_segment i') (p j) (edgeDir p i) hcross
    (by simpa only [hi'] using h)
  rw [hi'] at h1
  rw [hi', h1] at hhp
  have hL : 0 < segLen (p i') (p i) := by
    simpa only [hi'] using segLen_pos (hp.edge_segment i')
  have hsub : 0 ≤ alongCoord (edgeDir p i) (p j) - alongCoord (edgeDir p i) (p i) :=
    nonneg_of_mul_nonneg_right hhp hL
  omega

private lemma IsConvexNetPolygon.edgeDir_injective {n m : ℕ} {p : Polygon (NetPoint n) m}
    (hp : IsConvexNetPolygon p) : Function.Injective (edgeDir p) := by
  intro i j hij
  have h1 : dirCoord (edgeDir p i) (p i) ≤ dirCoord (edgeDir p i) (p j) := hp.dirCoord_le i j
  have h2 : dirCoord (edgeDir p i) (p j) ≤ dirCoord (edgeDir p i) (p i) := by
    simpa only [hij] using hp.dirCoord_le j i
  have hdir : dirCoord (edgeDir p i) (p j) = dirCoord (edgeDir p i) (p i) := le_antisymm h2 h1
  have ha1 : alongCoord (edgeDir p i) (p i) ≤ alongCoord (edgeDir p i) (p j) :=
    hp.alongCoord_le_of_dirCoord_eq hdir
  have ha2 : alongCoord (edgeDir p i) (p j) ≤ alongCoord (edgeDir p i) (p i) := by
    have hdir' : dirCoord (edgeDir p j) (p i) = dirCoord (edgeDir p j) (p j) := by
      simpa only [hij] using hdir.symm
    simpa only [hij] using hp.alongCoord_le_of_dirCoord_eq hdir'
  have halong : alongCoord (edgeDir p i) (p j) = alongCoord (edgeDir p i) (p i) :=
    le_antisymm ha2 ha1
  apply hp.injective
  have hi_sum := (p i).sum_eq
  have hj_sum := (p j).sum_eq
  generalize edgeDir p i = d at hdir halong
  induction d using gridDir_cases <;>
    simp at hdir halong <;>
    (ext <;> omega)

/-- Every convex net pentagon has a unique acute ($60^\circ$) interior corner
(`main.tex`, lines 253–254). -/
theorem IsConvexNetPolygon.existsUnique_isAcuteCorner_five {n : ℕ}
    {p : Polygon (NetPoint n) 5} (hp : IsConvexNetPolygon p) :
    ∃! i : Fin 5, IsAcuteCorner p i := by
  simp only [hp.isAcuteCorner_iff_edgeDir]
  have h0 := hp.edgeDir_next_eq 0
  have h1 := hp.edgeDir_next_eq 1
  have h2 := hp.edgeDir_next_eq 2
  have h3 := hp.edgeDir_next_eq 3
  have h4 := hp.edgeDir_next_eq 4
  change edgeDir p 1 = edgeDir p 0 + 1 ∨ edgeDir p 1 = edgeDir p 0 + 2 at h0
  change edgeDir p 2 = edgeDir p 1 + 1 ∨ edgeDir p 2 = edgeDir p 1 + 2 at h1
  change edgeDir p 3 = edgeDir p 2 + 1 ∨ edgeDir p 3 = edgeDir p 2 + 2 at h2
  change edgeDir p 4 = edgeDir p 3 + 1 ∨ edgeDir p 4 = edgeDir p 3 + 2 at h3
  change edgeDir p 0 = edgeDir p 4 + 1 ∨ edgeDir p 0 = edgeDir p 4 + 2 at h4
  have hgoal :
      ∀ d₀ d₁ d₂ d₃ d₄ : GridDir,
        (d₁ = d₀ + 1 ∨ d₁ = d₀ + 2) →
        (d₂ = d₁ + 1 ∨ d₂ = d₁ + 2) →
        (d₃ = d₂ + 1 ∨ d₃ = d₂ + 2) →
        (d₄ = d₃ + 1 ∨ d₄ = d₃ + 2) →
        (d₀ = d₄ + 1 ∨ d₀ = d₄ + 2) →
        ∃! i : Fin 5,
          ![d₁, d₂, d₃, d₄, d₀] i = ![d₀, d₁, d₂, d₃, d₄] i + 2 := by
    intro d₀ d₁ d₂ d₃ d₄ g0 g1 g2 g3 g4
    unfold ExistsUnique
    rcases g0 with rfl | rfl <;>
      rcases g1 with rfl | rfl <;>
      rcases g2 with rfl | rfl <;>
      rcases g3 with rfl | rfl <;>
      revert d₀ g4 <;> decide
  obtain ⟨i, hi, huniq⟩ := hgoal (edgeDir p 0) (edgeDir p 1) (edgeDir p 2)
    (edgeDir p 3) (edgeDir p 4) h0 h1 h2 h3 h4
  have hiff : ∀ j : Fin 5,
      edgeDir p (finRotate 5 j) = edgeDir p j + 2 ↔
        ![edgeDir p 1, edgeDir p 2, edgeDir p 3, edgeDir p 4, edgeDir p 0] j =
          ![edgeDir p 0, edgeDir p 1, edgeDir p 2, edgeDir p 3, edgeDir p 4] j + 2 := by
    intro j
    fin_cases j <;> rfl
  simp only [hiff]
  exact ⟨i, hi, huniq⟩

/-- Every interior corner of a convex net hexagon is obtuse ($120^\circ$). -/
theorem IsConvexNetPolygon.isObtuseCorner_six {n : ℕ}
    {p : Polygon (NetPoint n) 6} (hp : IsConvexNetPolygon p) (i : Fin 6) :
    IsObtuseCorner p i := by
  rw [hp.isObtuseCorner_iff_edgeDir]
  have h0 := hp.edgeDir_next_eq 0
  have h1 := hp.edgeDir_next_eq 1
  have h2 := hp.edgeDir_next_eq 2
  have h3 := hp.edgeDir_next_eq 3
  have h4 := hp.edgeDir_next_eq 4
  have h5 := hp.edgeDir_next_eq 5
  change edgeDir p 1 = edgeDir p 0 + 1 ∨ edgeDir p 1 = edgeDir p 0 + 2 at h0
  change edgeDir p 2 = edgeDir p 1 + 1 ∨ edgeDir p 2 = edgeDir p 1 + 2 at h1
  change edgeDir p 3 = edgeDir p 2 + 1 ∨ edgeDir p 3 = edgeDir p 2 + 2 at h2
  change edgeDir p 4 = edgeDir p 3 + 1 ∨ edgeDir p 4 = edgeDir p 3 + 2 at h3
  change edgeDir p 5 = edgeDir p 4 + 1 ∨ edgeDir p 5 = edgeDir p 4 + 2 at h4
  change edgeDir p 0 = edgeDir p 5 + 1 ∨ edgeDir p 0 = edgeDir p 5 + 2 at h5
  have hne : edgeDir p 3 ≠ edgeDir p 0 := by
    intro heq
    exact absurd (hp.edgeDir_injective heq) (by decide)
  have hgoal :
      ∀ d₀ d₁ d₂ d₃ d₄ d₅ : GridDir,
        (d₁ = d₀ + 1 ∨ d₁ = d₀ + 2) →
        (d₂ = d₁ + 1 ∨ d₂ = d₁ + 2) →
        (d₃ = d₂ + 1 ∨ d₃ = d₂ + 2) →
        (d₄ = d₃ + 1 ∨ d₄ = d₃ + 2) →
        (d₅ = d₄ + 1 ∨ d₅ = d₄ + 2) →
        (d₀ = d₅ + 1 ∨ d₀ = d₅ + 2) →
        d₃ ≠ d₀ →
        ∀ j : Fin 6,
          ![d₁, d₂, d₃, d₄, d₅, d₀] j = ![d₀, d₁, d₂, d₃, d₄, d₅] j + 1 := by
    intro d₀ d₁ d₂ d₃ d₄ d₅ g0 g1 g2 g3 g4 g5 gne
    rcases g0 with rfl | rfl <;>
      rcases g1 with rfl | rfl <;>
      rcases g2 with rfl | rfl <;>
      rcases g3 with rfl | rfl <;>
      rcases g4 with rfl | rfl <;>
      revert d₀ g5 gne <;> decide
  have hi := hgoal (edgeDir p 0) (edgeDir p 1) (edgeDir p 2) (edgeDir p 3)
    (edgeDir p 4) (edgeDir p 5) h0 h1 h2 h3 h4 h5 hne i
  fin_cases i <;> exact hi

/-! ### Finite sets of pentagon and hexagon grid boxes -/

namespace GridBox

/-- The finite set of grid bounding boxes in the $n$-triangular net defining a convex pentagon of
orientation `r : GridDir`. -/
def pentagonBoxesOfDir (r : GridDir) (n : ℕ) : Finset (GridBox n) :=
  Finset.univ.filter (GridBox.IsPentagonBoxOfDir r)

/-- The finite set of grid bounding boxes in the $n$-triangular net defining a convex pentagon. -/
def pentagonBoxes (n : ℕ) : Finset (GridBox n) :=
  Finset.univ.filter GridBox.IsPentagonBox

/-- The finite set of grid bounding boxes in the $n$-triangular net defining a convex hexagon. -/
def hexagonBoxes (n : ℕ) : Finset (GridBox n) :=
  Finset.univ.filter GridBox.IsHexagonBox

/-- The finite set of grid bounding boxes of orientation `r` defining a convex pentagon touching
all three boundary edges ($x_0 = y_0 = z_0 = 0$). -/
def allThreeSidesPentagonBoxesOfDir (r : GridDir) (n : ℕ) : Finset (GridBox n) :=
  (GridBox.pentagonBoxesOfDir r n).filter (fun B ↦ B.x₀ = 0 ∧ B.y₀ = 0 ∧ B.z₀ = 0)

/-- The finite set of grid bounding boxes defining a convex pentagon touching all three boundary
edges ($x_0 = y_0 = z_0 = 0$). -/
def allThreeSidesPentagonBoxes (n : ℕ) : Finset (GridBox n) :=
  (GridBox.pentagonBoxes n).filter (fun B ↦ B.x₀ = 0 ∧ B.y₀ = 0 ∧ B.z₀ = 0)

/-- The finite set of grid bounding boxes defining a convex hexagon touching all three boundary
edges ($x_0 = y_0 = z_0 = 0$). -/
def allThreeSidesHexagonBoxes (n : ℕ) : Finset (GridBox n) :=
  (GridBox.hexagonBoxes n).filter (fun B ↦ B.x₀ = 0 ∧ B.y₀ = 0 ∧ B.z₀ = 0)

@[simp]
lemma mem_pentagonBoxesOfDir {r : GridDir} {n : ℕ} {B : GridBox n} :
    B ∈ pentagonBoxesOfDir r n ↔ B.IsPentagonBoxOfDir r := by
  simp [pentagonBoxesOfDir]

@[simp]
lemma mem_pentagonBoxes {n : ℕ} {B : GridBox n} :
    B ∈ pentagonBoxes n ↔ B.IsPentagonBox := by
  simp [pentagonBoxes]

@[simp]
lemma mem_hexagonBoxes {n : ℕ} {B : GridBox n} :
    B ∈ hexagonBoxes n ↔ B.IsHexagonBox := by
  simp [hexagonBoxes]

@[simp]
lemma mem_allThreeSidesPentagonBoxesOfDir {r : GridDir} {n : ℕ} {B : GridBox n} :
    B ∈ allThreeSidesPentagonBoxesOfDir r n ↔
      B.IsPentagonBoxOfDir r ∧ B.x₀ = 0 ∧ B.y₀ = 0 ∧ B.z₀ = 0 := by
  simp [allThreeSidesPentagonBoxesOfDir]

@[simp]
lemma mem_allThreeSidesPentagonBoxes {n : ℕ} {B : GridBox n} :
    B ∈ allThreeSidesPentagonBoxes n ↔
      B.IsPentagonBox ∧ B.x₀ = 0 ∧ B.y₀ = 0 ∧ B.z₀ = 0 := by
  simp [allThreeSidesPentagonBoxes]

@[simp]
lemma mem_allThreeSidesHexagonBoxes {n : ℕ} {B : GridBox n} :
    B ∈ allThreeSidesHexagonBoxes n ↔
      B.IsHexagonBox ∧ B.x₀ = 0 ∧ B.y₀ = 0 ∧ B.z₀ = 0 := by
  simp [allThreeSidesHexagonBoxes]

/-- Predicate that all 6 boundary side lengths of a grid box are non-negative. -/
private def SideNonneg {n : ℕ} (B : GridBox n) : Prop :=
  ∀ d : GridDir, 0 ≤ B.sideLength d

private lemma IsHexagonBox.sideNonneg {n : ℕ} {B : GridBox n} (hB : B.IsHexagonBox) :
    B.SideNonneg := by
  rw [isHexagonBox_iff] at hB
  exact fun d ↦ le_of_lt (hB d)

private lemma IsPentagonBoxOfDir.sideNonneg {n : ℕ} {r : GridDir} {B : GridBox n}
    (hB : B.IsPentagonBoxOfDir r) : B.SideNonneg := by
  rw [isPentagonBoxOfDir_iff] at hB
  intro d
  by_cases hd : d = r
  · subst hd
    exact le_of_eq hB.1.symm
  · exact le_of_lt (hB.2 d hd)

private lemma IsPentagonBox.sideNonneg {n : ℕ} {B : GridBox n} (hB : B.IsPentagonBox) :
    B.SideNonneg := by
  rw [isPentagonBox_iff] at hB
  rcases hB with ⟨r, hr⟩
  exact hr.sideNonneg

/-- The 6 counter-clockwise boundary corner vertices of a grid box `B` with non-negative side
lengths. -/
private def corner {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) : GridDir → NetPoint n
  | 0 => ⟨B.x₁, n - B.x₁ - B.z₀, B.z₀, by
      have h0 := hB 0; have h5 := hB 5; have hx := B.hx; have hy := B.hy; have hz := B.hz
      simp at h0 h5; omega⟩
  | 1 => ⟨n - B.y₁ - B.z₀, B.y₁, B.z₀, by
      have h0 := hB 0; have h1 := hB 1; have hx := B.hx; have hy := B.hy; have hz := B.hz
      simp at h0 h1; omega⟩
  | 2 => ⟨B.x₀, B.y₁, n - B.x₀ - B.y₁, by
      have h1 := hB 1; have h2 := hB 2; have hx := B.hx; have hy := B.hy; have hz := B.hz
      simp at h1 h2; omega⟩
  | 3 => ⟨B.x₀, n - B.x₀ - B.z₁, B.z₁, by
      have h2 := hB 2; have h3 := hB 3; have hx := B.hx; have hy := B.hy; have hz := B.hz
      simp at h2 h3; omega⟩
  | 4 => ⟨n - B.y₀ - B.z₁, B.y₀, B.z₁, by
      have h3 := hB 3; have h4 := hB 4; have hx := B.hx; have hy := B.hy; have hz := B.hz
      simp at h3 h4; omega⟩
  | 5 => ⟨n - (B.y₀ + (n - B.x₁ - B.y₀)), B.y₀, n - B.x₁ - B.y₀, by
      have h4 := hB 4; have h5 := hB 5; have hx := B.hx; have hy := B.hy; have hz := B.hz
      simp at h4 h5; omega⟩

@[simp] private lemma corner_zero_x {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    (B.corner hB 0).x = B.x₁ := rfl
@[simp] private lemma corner_zero_y {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    (B.corner hB 0).y = n - B.x₁ - B.z₀ := rfl
@[simp] private lemma corner_zero_z {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    (B.corner hB 0).z = B.z₀ := rfl

@[simp] private lemma corner_one_x {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    (B.corner hB 1).x = n - B.y₁ - B.z₀ := rfl
@[simp] private lemma corner_one_y {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    (B.corner hB 1).y = B.y₁ := rfl
@[simp] private lemma corner_one_z {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    (B.corner hB 1).z = B.z₀ := rfl

@[simp] private lemma corner_two_x {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    (B.corner hB 2).x = B.x₀ := rfl
@[simp] private lemma corner_two_y {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    (B.corner hB 2).y = B.y₁ := rfl
@[simp] private lemma corner_two_z {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    (B.corner hB 2).z = n - B.x₀ - B.y₁ := rfl

@[simp] private lemma corner_three_x {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    (B.corner hB 3).x = B.x₀ := rfl
@[simp] private lemma corner_three_y {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    (B.corner hB 3).y = n - B.x₀ - B.z₁ := rfl
@[simp] private lemma corner_three_z {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    (B.corner hB 3).z = B.z₁ := rfl

@[simp] private lemma corner_four_x {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    (B.corner hB 4).x = n - B.y₀ - B.z₁ := rfl
@[simp] private lemma corner_four_y {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    (B.corner hB 4).y = B.y₀ := rfl
@[simp] private lemma corner_four_z {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    (B.corner hB 4).z = B.z₁ := rfl

@[simp] private lemma corner_five_x {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    (B.corner hB 5).x = B.x₁ := by
  have h5 := hB 5; have hx := B.hx; have hy := B.hy; have hz := B.hz
  simp at h5; dsimp [corner]; omega
@[simp] private lemma corner_five_y {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    (B.corner hB 5).y = B.y₀ := rfl
@[simp] private lemma corner_five_z {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    (B.corner hB 5).z = n - B.x₁ - B.y₀ := rfl

/-- The finite set of corner vertices of a grid box `B` with non-negative side lengths. -/
private def cornerSet {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) : Finset (NetPoint n) :=
  Finset.univ.image (B.corner hB)

private lemma corner_x_bounds {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) (d : GridDir) :
    B.x₀ ≤ (B.corner hB d).x ∧ (B.corner hB d).x ≤ B.x₁ := by
  have h0 := hB 0; have h1 := hB 1; have h3 := hB 3; have h4 := hB 4
  have hx := B.hx; have hy := B.hy; have hz := B.hz
  simp at h0 h1 h3 h4
  induction d using gridDir_cases <;> simp <;> omega

private lemma corner_y_bounds {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) (d : GridDir) :
    B.y₀ ≤ (B.corner hB d).y ∧ (B.corner hB d).y ≤ B.y₁ := by
  have h0 := hB 0; have h2 := hB 2; have h3 := hB 3; have h5 := hB 5
  have hx := B.hx; have hy := B.hy; have hz := B.hz
  simp at h0 h2 h3 h5
  induction d using gridDir_cases <;> simp <;> omega

private lemma corner_z_bounds {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) (d : GridDir) :
    B.z₀ ≤ (B.corner hB d).z ∧ (B.corner hB d).z ≤ B.z₁ := by
  have h1 := hB 1; have h2 := hB 2; have h4 := hB 4; have h5 := hB 5
  have hx := B.hx; have hy := B.hy; have hz := B.hz
  simp at h1 h2 h4 h5
  induction d using gridDir_cases <;> simp <;> omega

private lemma cornerSet_injective {n : ℕ} {B₁ B₂ : GridBox n}
    (hB₁ : B₁.SideNonneg) (hB₂ : B₂.SideNonneg)
    (h : B₁.cornerSet hB₁ = B₂.cornerSet hB₂) : B₁ = B₂ := by
  have hmem₁ : ∀ d : GridDir, ∃ d' : GridDir, B₂.corner hB₂ d' = B₁.corner hB₁ d := by
    intro d
    have hd : B₁.corner hB₁ d ∈ B₂.cornerSet hB₂ := by
      rw [← h]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ d)
    simpa [cornerSet] using hd
  have hmem₂ : ∀ d : GridDir, ∃ d' : GridDir, B₁.corner hB₁ d' = B₂.corner hB₂ d := by
    intro d
    have hd : B₂.corner hB₂ d ∈ B₁.cornerSet hB₁ := by
      rw [h]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ d)
    simpa [cornerSet] using hd
  rcases hmem₁ 0 with ⟨a0, ha0⟩
  rcases hmem₁ 1 with ⟨a1, ha1⟩
  rcases hmem₁ 2 with ⟨a2, ha2⟩
  rcases hmem₁ 3 with ⟨a3, ha3⟩
  rcases hmem₁ 4 with ⟨a4, ha4⟩
  rcases hmem₂ 0 with ⟨b0, hb0⟩
  rcases hmem₂ 1 with ⟨b1, hb1⟩
  rcases hmem₂ 2 with ⟨b2, hb2⟩
  rcases hmem₂ 3 with ⟨b3, hb3⟩
  rcases hmem₂ 4 with ⟨b4, hb4⟩
  have hx1 : (B₂.corner hB₂ a0).x ≤ B₂.x₁ := (B₂.corner_x_bounds hB₂ a0).2
  have hx0 : B₂.x₀ ≤ (B₂.corner hB₂ a2).x := (B₂.corner_x_bounds hB₂ a2).1
  have hy1 : (B₂.corner hB₂ a1).y ≤ B₂.y₁ := (B₂.corner_y_bounds hB₂ a1).2
  have hy0 : B₂.y₀ ≤ (B₂.corner hB₂ a4).y := (B₂.corner_y_bounds hB₂ a4).1
  have hz0 : B₂.z₀ ≤ (B₂.corner hB₂ a0).z := (B₂.corner_z_bounds hB₂ a0).1
  have hz1 : (B₂.corner hB₂ a3).z ≤ B₂.z₁ := (B₂.corner_z_bounds hB₂ a3).2
  have hx1' : (B₁.corner hB₁ b0).x ≤ B₁.x₁ := (B₁.corner_x_bounds hB₁ b0).2
  have hx0' : B₁.x₀ ≤ (B₁.corner hB₁ b2).x := (B₁.corner_x_bounds hB₁ b2).1
  have hy1' : (B₁.corner hB₁ b1).y ≤ B₁.y₁ := (B₁.corner_y_bounds hB₁ b1).2
  have hy0' : B₁.y₀ ≤ (B₁.corner hB₁ b4).y := (B₁.corner_y_bounds hB₁ b4).1
  have hz0' : B₁.z₀ ≤ (B₁.corner hB₁ b0).z := (B₁.corner_z_bounds hB₁ b0).1
  have hz1' : (B₁.corner hB₁ b3).z ≤ B₁.z₁ := (B₁.corner_z_bounds hB₁ b3).2
  rw [ha0] at hx1 hz0
  rw [ha1] at hy1
  rw [ha2] at hx0
  rw [ha3] at hz1
  rw [ha4] at hy0
  rw [hb0] at hx1' hz0'
  rw [hb1] at hy1'
  rw [hb2] at hx0'
  rw [hb3] at hz1'
  rw [hb4] at hy0'
  simp at hx1 hx0 hy1 hy0 hz0 hz1 hx1' hx0' hy1' hy0' hz0' hz1'
  ext <;> omega

private lemma touchesLeftSide_cornerSet_iff {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    TouchesLeftSide (B.cornerSet hB) ↔ B.z₀ = 0 := by
  rw [touchesLeftSide_iff]
  constructor
  · rintro ⟨v, hv, hvz⟩
    simp only [cornerSet, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨d, rfl⟩
    have hz := (B.corner_z_bounds hB d).1
    omega
  · intro hz
    refine ⟨B.corner hB 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0), ?_⟩
    simpa using hz

private lemma touchesRightSide_cornerSet_iff {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    TouchesRightSide (B.cornerSet hB) ↔ B.y₀ = 0 := by
  rw [touchesRightSide_iff]
  constructor
  · rintro ⟨v, hv, hvy⟩
    simp only [cornerSet, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨d, rfl⟩
    have hy := (B.corner_y_bounds hB d).1
    omega
  · intro hy
    refine ⟨B.corner hB 4, Finset.mem_image_of_mem _ (Finset.mem_univ 4), ?_⟩
    simpa using hy

private lemma touchesBottomSide_cornerSet_iff {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) :
    TouchesBottomSide (B.cornerSet hB) ↔ B.x₀ = 0 := by
  rw [touchesBottomSide_iff]
  constructor
  · rintro ⟨v, hv, hvx⟩
    simp only [cornerSet, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨d, rfl⟩
    have hx := (B.corner_x_bounds hB d).1
    omega
  · intro hx
    refine ⟨B.corner hB 2, Finset.mem_image_of_mem _ (Finset.mem_univ 2), ?_⟩
    simpa using hx

private lemma corner_next_sub {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) (d : GridDir) :
    (((B.corner hB (d + 1)).x : ℤ) - (B.corner hB d).x = B.sideLength d * (gridDirVec d).1) ∧
    (((B.corner hB (d + 1)).y : ℤ) - (B.corner hB d).y = B.sideLength d * (gridDirVec d).2.1) ∧
    (((B.corner hB (d + 1)).z : ℤ) - (B.corner hB d).z = B.sideLength d * (gridDirVec d).2.2) := by
  have h0 := hB 0; have h1 := hB 1; have h2 := hB 2
  have h3 := hB 3; have h4 := hB 4; have h5 := hB 5
  have hx := B.hx; have hy := B.hy; have hz := B.hz
  simp at h0 h1 h2 h3 h4 h5
  induction d using gridDir_cases <;> simp <;> omega

private lemma corner_next_sub_x {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) (d : GridDir) :
    ((B.corner hB (d + 1)).x : ℤ) - (B.corner hB d).x =
      B.sideLength d * (gridDirVec d).1 :=
  (B.corner_next_sub hB d).1

private lemma corner_next_sub_y {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) (d : GridDir) :
    ((B.corner hB (d + 1)).y : ℤ) - (B.corner hB d).y =
      B.sideLength d * (gridDirVec d).2.1 :=
  (B.corner_next_sub hB d).2.1

private lemma corner_next_sub_z {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) (d : GridDir) :
    ((B.corner hB (d + 1)).z : ℤ) - (B.corner hB d).z =
      B.sideLength d * (gridDirVec d).2.2 :=
  (B.corner_next_sub hB d).2.2

private lemma corner_next_eq_of_sideLength_zero {n : ℕ} (B : GridBox n) (hB : B.SideNonneg)
    {d : GridDir} (hd : B.sideLength d = 0) :
    B.corner hB (d + 1) = B.corner hB d := by
  have hx := B.corner_next_sub_x hB d
  have hy := B.corner_next_sub_y hB d
  have hz := B.corner_next_sub_z hB d
  rw [hd, zero_mul] at hx hy hz
  ext <;> omega

private lemma isNetSegment_corner_next {n : ℕ} (B : GridBox n) (hB : B.SideNonneg)
    {d : GridDir} (hd : 0 < B.sideLength d) :
    IsNetSegment (B.corner hB d) (B.corner hB (d + 1)) := by
  rw [isNetSegment_def]
  have hx := B.corner_next_sub_x hB d
  have hy := B.corner_next_sub_y hB d
  have hz := B.corner_next_sub_z hB d
  refine ⟨?_, ?_⟩
  · intro heq
    rw [heq] at hx hy hz
    induction d using gridDir_cases <;> simp at hx hy hz hd <;> omega
  · induction d using gridDir_cases <;> simp at hx hy hz hd ⊢

private lemma turnCross_corner_next {n : ℕ} (B : GridBox n) (hB : B.SideNonneg)
    (d : GridDir) (w : NetPoint n) :
    turnCross (B.corner hB d) (B.corner hB (d + 1)) w =
      B.sideLength d * (dirCoord d w - dirCoord d (B.corner hB d)) := by
  have h1 :
      turnCross (B.corner hB d) (B.corner hB (d + 1)) w =
        B.sideLength d *
          ((gridDirVec d).2.1 * ((w.z : ℤ) - (B.corner hB d).z) -
            (gridDirVec d).2.2 * ((w.y : ℤ) - (B.corner hB d).y)) := by
    rw [turnCross_def, B.corner_next_sub_y hB d, B.corner_next_sub_z hB d]
    ring
  rw [h1]
  congr 1
  have hu := (B.corner hB d).sum_eq
  have hw := w.sum_eq
  induction d using gridDir_cases <;> simp at hu ⊢ <;> omega

private lemma dirCoord_corner_le {n : ℕ} (B : GridBox n) (hB : B.SideNonneg) (d j : GridDir) :
    dirCoord d (B.corner hB d) ≤ dirCoord d (B.corner hB j) := by
  have hx := B.corner_x_bounds hB j
  have hy := B.corner_y_bounds hB j
  have hz := B.corner_z_bounds hB j
  induction d using gridDir_cases <;> simp <;> omega

private lemma IsHexagonBox.cornerSet_mem_convexHexagons {n : ℕ} {B : GridBox n}
    (hB : B.IsHexagonBox) : B.cornerSet hB.sideNonneg ∈ convexHexagons n := by
  rw [mem_convexHexagons, isConvexNetPolygonSet_def]
  let hB0 := hB.sideNonneg
  have hB' : ∀ d : GridDir, 0 < B.sideLength d := (isHexagonBox_iff B).mp hB
  refine ⟨⟨B.corner hB0⟩, ?_, rfl⟩
  have hrot : ∀ i : Fin 6, finRotate 6 i = i + 1 := by
    intro i; fin_cases i <;> rfl
  refine
    { injective := ?_
      edge_segment := fun i ↦ by
        change IsNetSegment (B.corner hB0 i) (B.corner hB0 (finRotate 6 i))
        rw [hrot i]
        exact B.isNetSegment_corner_next hB0 (hB' i)
      strict_turn := fun i ↦ by
        change 0 < turnCross (B.corner hB0 i) (B.corner hB0 (finRotate 6 i))
          (B.corner hB0 (finRotate 6 (finRotate 6 i)))
        rw [hrot i, hrot (i + 1), B.turnCross_corner_next hB0 i]
        apply mul_pos (hB' i)
        have h0 := hB' 0; have h1 := hB' 1; have h2 := hB' 2
        have h3 := hB' 3; have h4 := hB' 4; have h5 := hB' 5
        have hx := B.hx; have hy := B.hy; have hz := B.hz
        simp at h0 h1 h2 h3 h4 h5
        induction i using gridDir_cases <;> simp <;> omega
      halfplane := fun i j ↦ by
        change 0 ≤ turnCross (B.corner hB0 i) (B.corner hB0 (finRotate 6 i)) (B.corner hB0 j)
        rw [hrot i, B.turnCross_corner_next hB0 i]
        exact mul_nonneg (le_of_lt (hB' i)) (sub_nonneg.mpr (B.dirCoord_corner_le hB0 i j)) }
  intro i j hij
  change B.corner hB0 i = B.corner hB0 j at hij
  have h0 := hB' 0; have h1 := hB' 1; have h2 := hB' 2
  have h3 := hB' 3; have h4 := hB' 4; have h5 := hB' 5
  have hx := B.hx; have hy := B.hy; have hz := B.hz
  have hcx := congrArg NetPoint.x hij
  have hcy := congrArg NetPoint.y hij
  have hcz := congrArg NetPoint.z hij
  simp at h0 h1 h2 h3 h4 h5
  induction i using gridDir_cases <;> induction j using gridDir_cases <;>
    (try rfl) <;>
    (simp at hcx hcy hcz; omega)

private def pentCornerDir (r : GridDir) : Fin 5 → GridDir :=
  ![r + 2, r + 3, r + 4, r + 5, r + 1]

private lemma pentCornerDir_ne (r : GridDir) (i : Fin 5) : pentCornerDir r i ≠ r := by
  revert r i; decide

private lemma pentCornerDir_surj (r d : GridDir) :
    d = r ∨ ∃ i : Fin 5, pentCornerDir r i = d := by
  revert r d; decide

private lemma gridDir_add_ne (r s : GridDir) (hs : s ≠ 0) : r + s ≠ r := by
  revert r s hs; decide

private lemma gridDir_add_assoc (r a b : GridDir) : r + a + b = r + (a + b) := by
  revert r a b; decide

private lemma gridDir_add_zero (r : GridDir) : r + 0 = r := by
  revert r; decide

private lemma IsPentagonBoxOfDir.cornerSet_mem_convexPentagons {n : ℕ} {r : GridDir}
    {B : GridBox n} (hB : B.IsPentagonBoxOfDir r) :
    B.cornerSet hB.sideNonneg ∈ convexPentagons n := by
  rw [mem_convexPentagons, isConvexNetPolygonSet_def]
  let hB0 := hB.sideNonneg
  rcases (isPentagonBoxOfDir_iff r B).mp hB with ⟨hr0, hBpos⟩
  let p : Polygon (NetPoint n) 5 := ⟨fun i ↦ B.corner hB0 (pentCornerDir r i)⟩
  have hcr : B.corner hB0 (r + 1) = B.corner hB0 r :=
    B.corner_next_eq_of_sideLength_zero hB0 hr0
  have hp_apply : ∀ i : Fin 5, p i = B.corner hB0 (pentCornerDir r i) := fun _ ↦ rfl
  have hp_next : ∀ i : Fin 5, p (finRotate 5 i) = B.corner hB0 (pentCornerDir r i + 1) := by
    intro i
    fin_cases i
    · change B.corner hB0 (r + 3) = B.corner hB0 (r + 2 + 1)
      rw [gridDir_add_assoc]; rfl
    · change B.corner hB0 (r + 4) = B.corner hB0 (r + 3 + 1)
      rw [gridDir_add_assoc]; rfl
    · change B.corner hB0 (r + 5) = B.corner hB0 (r + 4 + 1)
      rw [gridDir_add_assoc]; rfl
    · change B.corner hB0 (r + 1) = B.corner hB0 (r + 5 + 1)
      rw [gridDir_add_assoc r 5 1]
      change B.corner hB0 (r + 1) = B.corner hB0 (r + 0)
      rw [gridDir_add_zero, hcr]
    · change B.corner hB0 (r + 2) = B.corner hB0 (r + 1 + 1)
      rw [gridDir_add_assoc]; rfl
  have hdir_ne : ∀ i : Fin 5, pentCornerDir r i ≠ r := pentCornerDir_ne r
  have hp1 := hBpos (r + 1) (gridDir_add_ne r 1 (by decide))
  have hp2 := hBpos (r + 2) (gridDir_add_ne r 2 (by decide))
  have hp3 := hBpos (r + 3) (gridDir_add_ne r 3 (by decide))
  have hp4 := hBpos (r + 4) (gridDir_add_ne r 4 (by decide))
  have hp5 := hBpos (r + 5) (gridDir_add_ne r 5 (by decide))
  refine ⟨p, ?_, ?_⟩
  · refine
      { injective := ?_
        edge_segment := fun i ↦ by
          rw [hp_next i, hp_apply i]
          exact B.isNetSegment_corner_next hB0 (hBpos _ (hdir_ne i))
        strict_turn := fun i ↦ by
          rw [hp_next i, hp_next (finRotate 5 i), hp_apply i,
            B.turnCross_corner_next hB0 (pentCornerDir r i)]
          apply mul_pos (hBpos _ (hdir_ne i))
          have hx := B.hx; have hy := B.hy; have hz := B.hz
          induction r using gridDir_cases <;> fin_cases i <;>
            simp [pentCornerDir] at hr0 hp1 hp2 hp3 hp4 hp5 ⊢ <;>
            omega
        halfplane := fun i j ↦ by
          rw [hp_next i, hp_apply i, hp_apply j, B.turnCross_corner_next hB0 (pentCornerDir r i)]
          exact mul_nonneg (le_of_lt (hBpos _ (hdir_ne i)))
            (sub_nonneg.mpr (B.dirCoord_corner_le hB0 (pentCornerDir r i) (pentCornerDir r j))) }
    intro i j hij
    rw [hp_apply i, hp_apply j] at hij
    have hx := B.hx; have hy := B.hy; have hz := B.hz
    have hcx := congrArg NetPoint.x hij
    have hcy := congrArg NetPoint.y hij
    have hcz := congrArg NetPoint.z hij
    induction r using gridDir_cases <;> fin_cases i <;> fin_cases j <;>
      (try rfl) <;>
      (simp [pentCornerDir] at hr0 hp1 hp2 hp3 hp4 hp5 hcx hcy hcz; omega)
  · ext v
    simp only [cornerSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨pentCornerDir r i, rfl⟩
    · rintro ⟨d, rfl⟩
      rcases pentCornerDir_surj r d with rfl | ⟨i, rfl⟩
      · exact ⟨4, hcr⟩
      · exact ⟨i, rfl⟩

end GridBox

/-! ### Reverse construction of a grid bounding box from a convex net polygon -/

private lemma exists_gridBox_of_cornerLoop {n : ℕ}
    (q : GridDir → NetPoint n) (L : GridDir → ℤ)
    (hL : ∀ d : GridDir, 0 ≤ L d)
    (hqx : ∀ d : GridDir, ((q (d + 1)).x : ℤ) - (q d).x = L d * (gridDirVec d).1)
    (hqy : ∀ d : GridDir, ((q (d + 1)).y : ℤ) - (q d).y = L d * (gridDirVec d).2.1)
    (hqz : ∀ d : GridDir, ((q (d + 1)).z : ℤ) - (q d).z = L d * (gridDirVec d).2.2) :
    ∃ (B : GridBox n) (hB : B.SideNonneg),
      (∀ d : GridDir, B.sideLength d = L d) ∧
      (∀ d : GridDir, B.corner hB d = q d) ∧
      B.cornerSet hB = Finset.univ.image q := by
  have hx0 := hqx 0; have hx1 := hqx 1; have hx2 := hqx 2
  have hx3 := hqx 3; have hx4 := hqx 4; have hx5 := hqx 5
  have hy0 := hqy 0; have hy1 := hqy 1; have hy2 := hqy 2
  have hy3 := hqy 3; have hy4 := hqy 4; have hy5 := hqy 5
  have hz0 := hqz 0; have hz1 := hqz 1; have hz2 := hqz 2
  have hz3 := hqz 3; have hz4 := hqz 4; have hz5 := hqz 5
  have hL0 := hL 0; have hL1 := hL 1; have hL2 := hL 2
  have hL3 := hL 3; have hL4 := hL 4; have hL5 := hL 5
  have hs0 := (q 0).sum_eq; have hs1 := (q 1).sum_eq; have hs2 := (q 2).sum_eq
  have hs3 := (q 3).sum_eq; have hs4 := (q 4).sum_eq; have hs5 := (q 5).sum_eq
  simp only [gridDirVec_zero, gridDirVec_one, gridDirVec_two, gridDirVec_three,
    gridDirVec_four, gridDirVec_five] at hx0 hx1 hx2 hx3 hx4 hx5
  simp only [gridDirVec_zero, gridDirVec_one, gridDirVec_two, gridDirVec_three,
    gridDirVec_four, gridDirVec_five] at hy0 hy1 hy2 hy3 hy4 hy5
  simp only [gridDirVec_zero, gridDirVec_one, gridDirVec_two, gridDirVec_three,
    gridDirVec_four, gridDirVec_five] at hz0 hz1 hz2 hz3 hz4 hz5
  dsimp at hx0 hx1 hx2 hx3 hx4 hx5 hy0 hy1 hy2 hy3 hy4 hy5 hz0 hz1 hz2 hz3 hz4 hz5
  let B : GridBox n :=
    { x₀ := (q 2).x
      x₁ := (q 5).x
      y₀ := (q 4).y
      y₁ := (q 1).y
      z₀ := (q 0).z
      z₁ := (q 3).z
      hx := by omega
      hy := by omega
      hz := by omega }
  have hside : ∀ d : GridDir, B.sideLength d = L d := by
    intro d
    induction d using gridDir_cases <;> simp [B] <;> omega
  have hB : B.SideNonneg := fun d ↦ by
    rw [hside d]
    exact hL d
  have hcorner : ∀ d : GridDir, B.corner hB d = q d := by
    intro d
    induction d using gridDir_cases <;> (ext <;> simp [B] <;> omega)
  refine ⟨B, hB, hside, hcorner, ?_⟩
  simp [GridBox.cornerSet, funext hcorner]

private lemma hex_add_sub_cancel (d d₀ : GridDir) : d₀ + (d - d₀) = d := by
  revert d d₀; decide

private lemma hex_sub_add_cancel (d₀ i : GridDir) : (d₀ + i) - d₀ = i := by
  revert d₀ i; decide

private lemma hex_idx_next (d d₀ : GridDir) : d + 1 - d₀ = finRotate 6 (d - d₀) := by
  revert d d₀; decide

private lemma exists_hexagonBox_of_mem_convexHexagons {n : ℕ} {V : Finset (NetPoint n)}
    (hV : V ∈ convexHexagons n) :
    ∃ (B : GridBox n) (hB : B.IsHexagonBox), B.cornerSet hB.sideNonneg = V := by
  rw [mem_convexHexagons, isConvexNetPolygonSet_def] at hV
  rcases hV with ⟨p, hp, rfl⟩
  have hnext : ∀ i : Fin 6, edgeDir p (finRotate 6 i) = edgeDir p i + 1 :=
    fun i ↦ (hp.isObtuseCorner_iff_edgeDir i).mp (hp.isObtuseCorner_six i)
  have h0 : edgeDir p 1 = edgeDir p 0 + 1 := hnext 0
  have h1 : edgeDir p 2 = edgeDir p 1 + 1 := hnext 1
  have h2 : edgeDir p 3 = edgeDir p 2 + 1 := hnext 2
  have h3 : edgeDir p 4 = edgeDir p 3 + 1 := hnext 3
  have h4 : edgeDir p 5 = edgeDir p 4 + 1 := hnext 4
  have hdir : ∀ i : Fin 6, edgeDir p i = edgeDir p 0 + i := by
    intro i
    induction i using gridDir_cases
    · exact (GridBox.gridDir_add_zero _).symm
    · exact h0
    · rw [h1, h0, GridBox.gridDir_add_assoc]; rfl
    · rw [h2, h1, h0, GridBox.gridDir_add_assoc, GridBox.gridDir_add_assoc]; rfl
    · rw [h3, h2, h1, h0, GridBox.gridDir_add_assoc, GridBox.gridDir_add_assoc,
        GridBox.gridDir_add_assoc]; rfl
    · rw [h4, h3, h2, h1, h0, GridBox.gridDir_add_assoc, GridBox.gridDir_add_assoc,
        GridBox.gridDir_add_assoc, GridBox.gridDir_add_assoc]; rfl
  let idx : GridDir → Fin 6 := fun d ↦ d - edgeDir p 0
  have hidx_dir : ∀ d : GridDir, edgeDir p (idx d) = d := by
    intro d
    rw [hdir (idx d)]
    exact hex_add_sub_cancel d (edgeDir p 0)
  have hidx_next : ∀ d : GridDir, idx (d + 1) = finRotate 6 (idx d) :=
    fun d ↦ hex_idx_next d (edgeDir p 0)
  let q : GridDir → NetPoint n := fun d ↦ p (idx d)
  let L : GridDir → ℤ := fun d ↦ segLen (p (idx d)) (p (finRotate 6 (idx d)))
  have hL_pos : ∀ d : GridDir, 0 < L d := fun d ↦ segLen_pos (hp.edge_segment (idx d))
  obtain ⟨B, hB, hside, _, hset⟩ :=
    exists_gridBox_of_cornerLoop q L (fun d ↦ le_of_lt (hL_pos d))
      (fun d ↦ by
        have hx := segDir_spec_x (hp.edge_segment (idx d))
        change ((p (finRotate 6 (idx d))).x : ℤ) - (p (idx d)).x =
          L d * (gridDirVec (edgeDir p (idx d))).1 at hx
        rw [hidx_dir d] at hx
        dsimp [q]
        rw [hidx_next d]
        exact hx)
      (fun d ↦ by
        have hy := segDir_spec_y (hp.edge_segment (idx d))
        change ((p (finRotate 6 (idx d))).y : ℤ) - (p (idx d)).y =
          L d * (gridDirVec (edgeDir p (idx d))).2.1 at hy
        rw [hidx_dir d] at hy
        dsimp [q]
        rw [hidx_next d]
        exact hy)
      (fun d ↦ by
        have hz := segDir_spec_z (hp.edge_segment (idx d))
        change ((p (finRotate 6 (idx d))).z : ℤ) - (p (idx d)).z =
          L d * (gridDirVec (edgeDir p (idx d))).2.2 at hz
        rw [hidx_dir d] at hz
        dsimp [q]
        rw [hidx_next d]
        exact hz)
  have hHex : B.IsHexagonBox := by
    rw [GridBox.isHexagonBox_iff]
    intro d
    rw [hside d]
    exact hL_pos d
  refine ⟨B, hHex, ?_⟩
  have hq : Finset.univ.image q = Finset.univ.image p := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨idx d, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨edgeDir p 0 + i, ?_⟩
      dsimp [q, idx]
      rw [hex_sub_add_cancel]
  exact hset.trans hq

private def pentLoopIdx : GridDir → Fin 5
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4

private lemma pentLoop_rot (i₀ m : Fin 5) :
    i₀ + 1 + finRotate 5 m = finRotate 5 (i₀ + 1 + m) := by
  revert i₀ m; decide

private lemma pentLoop_idx_eq (r : GridDir) :
    pentLoopIdx (r + 1 - r) = pentLoopIdx (r - r) := by
  revert r; decide

private lemma pentLoop_idx_next (d r : GridDir) (hd : d ≠ r) :
    pentLoopIdx (d + 1 - r) = finRotate 5 (pentLoopIdx (d - r)) := by
  revert d r hd; decide

private lemma pentLoop_surj (r : GridDir) (i₀ j : Fin 5) :
    ∃ d : GridDir, i₀ + 1 + pentLoopIdx (d - r) = j := by
  revert r i₀ j; decide

private lemma fin5_rot_step (i₀ : Fin 5) :
    i₀ + 1 + (0 : Fin 5) = finRotate 5 i₀ ∧
    i₀ + 1 + (1 : Fin 5) = finRotate 5 (i₀ + 1 + 0) ∧
    i₀ + 1 + (2 : Fin 5) = finRotate 5 (i₀ + 1 + 1) ∧
    i₀ + 1 + (3 : Fin 5) = finRotate 5 (i₀ + 1 + 2) ∧
    i₀ + 1 + (4 : Fin 5) = i₀ ∧
    i₀ + 1 + (0 : Fin 5) ≠ i₀ ∧
    i₀ + 1 + (1 : Fin 5) ≠ i₀ ∧
    i₀ + 1 + (2 : Fin 5) ≠ i₀ := by
  revert i₀; decide

private lemma pentLoop_edgeDir_eq (d : Fin 5 → GridDir) (i₀ : Fin 5)
    (hac : d (finRotate 5 i₀) = d i₀ + 2)
    (hob : ∀ j : Fin 5, j ≠ i₀ → d (finRotate 5 j) = d j + 1)
    (s : GridDir) (hs : s ≠ 0) :
    d (i₀ + 1 + pentLoopIdx s) = (d i₀ + 1) + s := by
  rcases fin5_rot_step i₀ with ⟨hrot0, hrot1, hrot2, hrot3, hrot4, hne0, hne1, hne2⟩
  have hk0 : d (i₀ + 1 + 0) = d i₀ + 2 := by rw [hrot0, hac]
  have hk1 : d (i₀ + 1 + 1) = d i₀ + 2 + 1 := by rw [hrot1, hob _ hne0, hk0]
  have hk2 : d (i₀ + 1 + 2) = d i₀ + 2 + 1 + 1 := by rw [hrot2, hob _ hne1, hk1]
  have hk3 : d (i₀ + 1 + 3) = d i₀ + 2 + 1 + 1 + 1 := by rw [hrot3, hob _ hne2, hk2]
  have hk4 : d (i₀ + 1 + 4) = d i₀ := by rw [hrot4]
  induction s using gridDir_cases
  · exact absurd rfl hs
  · change d (i₀ + 1 + 0) = (d i₀ + 1) + 1
    rw [hk0, GridBox.gridDir_add_assoc]; rfl
  · change d (i₀ + 1 + 1) = (d i₀ + 1) + 2
    rw [hk1, GridBox.gridDir_add_assoc, GridBox.gridDir_add_assoc]; rfl
  · change d (i₀ + 1 + 2) = (d i₀ + 1) + 3
    rw [hk2, GridBox.gridDir_add_assoc, GridBox.gridDir_add_assoc, GridBox.gridDir_add_assoc]; rfl
  · change d (i₀ + 1 + 3) = (d i₀ + 1) + 4
    rw [hk3, GridBox.gridDir_add_assoc, GridBox.gridDir_add_assoc, GridBox.gridDir_add_assoc,
      GridBox.gridDir_add_assoc]; rfl
  · change d (i₀ + 1 + 4) = (d i₀ + 1) + 5
    rw [hk4, GridBox.gridDir_add_assoc (d i₀) 1 5]
    exact (GridBox.gridDir_add_zero (d i₀)).symm

private lemma exists_pentagonBox_of_mem_convexPentagons {n : ℕ} {V : Finset (NetPoint n)}
    (hV : V ∈ convexPentagons n) :
    ∃ (B : GridBox n) (hB : B.IsPentagonBox), B.cornerSet hB.sideNonneg = V := by
  rw [mem_convexPentagons, isConvexNetPolygonSet_def] at hV
  rcases hV with ⟨p, hp, rfl⟩
  obtain ⟨i₀, hi₀, huniq⟩ := hp.existsUnique_isAcuteCorner_five
  have h_acute : edgeDir p (finRotate 5 i₀) = edgeDir p i₀ + 2 :=
    (hp.isAcuteCorner_iff_edgeDir i₀).mp hi₀
  have h_obtuse : ∀ j : Fin 5, j ≠ i₀ → edgeDir p (finRotate 5 j) = edgeDir p j + 1 := by
    intro j hj
    rcases hp.isAcuteCorner_or_isObtuseCorner j with hac | hob
    · exact absurd (huniq j hac) hj
    · exact (hp.isObtuseCorner_iff_edgeDir j).mp hob
  let r : GridDir := edgeDir p i₀ + 1
  let k : Fin 5 → Fin 5 := fun m ↦ i₀ + 1 + m
  let idx : GridDir → Fin 5 := fun d ↦ k (pentLoopIdx (d - r))
  have hidx_eq : idx (r + 1) = idx r := by
    dsimp [idx, k]
    rw [pentLoop_idx_eq r]
  have hidx_next : ∀ d : GridDir, d ≠ r → idx (d + 1) = finRotate 5 (idx d) := by
    intro d hd
    dsimp [idx, k]
    rw [pentLoop_idx_next d r hd, pentLoop_rot i₀ (pentLoopIdx (d - r))]
  have hidx_dir : ∀ d : GridDir, d ≠ r → edgeDir p (idx d) = d := by
    intro d hd
    have hs : d - r ≠ 0 := sub_ne_zero.mpr hd
    have h1 := pentLoop_edgeDir_eq (edgeDir p) i₀ h_acute h_obtuse (d - r) hs
    change edgeDir p (idx d) = r + (d - r) at h1
    rw [h1, hex_add_sub_cancel d r]
  let q : GridDir → NetPoint n := fun d ↦ p (idx d)
  let L : GridDir → ℤ := fun d ↦
    if d = r then 0 else segLen (p (idx d)) (p (finRotate 5 (idx d)))
  have hL_nonneg : ∀ d : GridDir, 0 ≤ L d := by
    intro d
    dsimp [L]
    split_ifs with hd
    · exact le_rfl
    · exact le_of_lt (segLen_pos (hp.edge_segment (idx d)))
  obtain ⟨B, hB, hside, _, hset⟩ :=
    exists_gridBox_of_cornerLoop q L hL_nonneg
      (fun d ↦ by
        dsimp [q, L]
        split_ifs with hd
        · subst hd
          rw [hidx_eq, sub_self, zero_mul]
        · have hx := segDir_spec_x (hp.edge_segment (idx d))
          change ((p (finRotate 5 (idx d))).x : ℤ) - (p (idx d)).x =
            segLen (p (idx d)) (p (finRotate 5 (idx d))) *
              (gridDirVec (edgeDir p (idx d))).1 at hx
          rw [hidx_dir d hd] at hx
          rw [hidx_next d hd]
          exact hx)
      (fun d ↦ by
        dsimp [q, L]
        split_ifs with hd
        · subst hd
          rw [hidx_eq, sub_self, zero_mul]
        · have hy := segDir_spec_y (hp.edge_segment (idx d))
          change ((p (finRotate 5 (idx d))).y : ℤ) - (p (idx d)).y =
            segLen (p (idx d)) (p (finRotate 5 (idx d))) *
              (gridDirVec (edgeDir p (idx d))).2.1 at hy
          rw [hidx_dir d hd] at hy
          rw [hidx_next d hd]
          exact hy)
      (fun d ↦ by
        dsimp [q, L]
        split_ifs with hd
        · subst hd
          rw [hidx_eq, sub_self, zero_mul]
        · have hz := segDir_spec_z (hp.edge_segment (idx d))
          change ((p (finRotate 5 (idx d))).z : ℤ) - (p (idx d)).z =
            segLen (p (idx d)) (p (finRotate 5 (idx d))) *
              (gridDirVec (edgeDir p (idx d))).2.2 at hz
          rw [hidx_dir d hd] at hz
          rw [hidx_next d hd]
          exact hz)
  have hPent : B.IsPentagonBox := by
    rw [GridBox.isPentagonBox_iff]
    refine ⟨r, (GridBox.isPentagonBoxOfDir_iff r B).mpr ⟨?_, ?_⟩⟩
    · rw [hside r]
      simp [L]
    · intro d hd
      rw [hside d]
      dsimp [L]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
      exact segLen_pos (hp.edge_segment (idx d))
  refine ⟨B, hPent, ?_⟩
  have hq : Finset.univ.image q = Finset.univ.image p := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨idx d, rfl⟩
    · rintro ⟨j, rfl⟩
      rcases pentLoop_surj r i₀ j with ⟨d, hd⟩
      exact ⟨d, congrArg p hd⟩
  exact hset.trans hq

/-! ### Public cardinality bridge theorems to `GridBox n` -/

/-- The number $P(n)$ of convex pentagons in the $n$-triangular net equals the number of pentagon
grid bounding boxes. -/
theorem pentagonCount_eq_card_pentagonBoxes (n : ℕ) :
    pentagonCount n = (GridBox.pentagonBoxes n).card := by
  rw [pentagonCount_def]
  symm
  refine Finset.card_bij (fun B hB ↦ B.cornerSet (GridBox.mem_pentagonBoxes.mp hB).sideNonneg)
    ?_ ?_ ?_
  · intro B hB
    rcases (GridBox.isPentagonBox_iff B).mp (GridBox.mem_pentagonBoxes.mp hB) with ⟨r, hr⟩
    exact hr.cornerSet_mem_convexPentagons
  · intro B₁ hB₁ B₂ hB₂ h
    exact GridBox.cornerSet_injective _ _ h
  · intro V hV
    obtain ⟨B, hB, rfl⟩ := exists_pentagonBox_of_mem_convexPentagons hV
    exact ⟨B, GridBox.mem_pentagonBoxes.mpr hB, rfl⟩

/-- The number $f(n)$ of convex pentagons touching both $O A_n$ and $O B_n$ equals the number of
pentagon grid bounding boxes with $z_0 = 0$ and $y_0 = 0$. -/
theorem bothSidesPentagonCount_eq_card_box (n : ℕ) :
    bothSidesPentagonCount n =
      ((GridBox.pentagonBoxes n).filter (fun B ↦ B.z₀ = 0 ∧ B.y₀ = 0)).card := by
  rw [bothSidesPentagonCount_def]
  symm
  refine Finset.card_bij
    (fun B hB ↦
      B.cornerSet (GridBox.mem_pentagonBoxes.mp (Finset.mem_filter.mp hB).1).sideNonneg)
    ?_ ?_ ?_
  · intro B hB
    rcases Finset.mem_filter.mp hB with ⟨hBp, hz0, hy0⟩
    rcases (GridBox.isPentagonBox_iff B).mp (GridBox.mem_pentagonBoxes.mp hBp) with ⟨r, hr⟩
    rw [mem_bothSidesPentagons]
    refine ⟨hr.cornerSet_mem_convexPentagons, ?_, ?_⟩
    · exact (B.touchesLeftSide_cornerSet_iff hr.sideNonneg).mpr hz0
    · exact (B.touchesRightSide_cornerSet_iff hr.sideNonneg).mpr hy0
  · intro B₁ hB₁ B₂ hB₂ h
    exact GridBox.cornerSet_injective _ _ h
  · intro V hV
    rcases mem_bothSidesPentagons.mp hV with ⟨hVp, hleft, hright⟩
    obtain ⟨B, hB, rfl⟩ := exists_pentagonBox_of_mem_convexPentagons hVp
    refine ⟨B, Finset.mem_filter.mpr ⟨GridBox.mem_pentagonBoxes.mpr hB, ?_, ?_⟩, rfl⟩
    · exact (B.touchesLeftSide_cornerSet_iff hB.sideNonneg).mp hleft
    · exact (B.touchesRightSide_cornerSet_iff hB.sideNonneg).mp hright

/-- The number of convex pentagons touching all three boundary sides $O A_n$, $O B_n$, and
$A_n B_n$ equals the cardinality of `GridBox.allThreeSidesPentagonBoxes n`. -/
theorem card_allThreeSidesPentagons_eq_card_box (n : ℕ) :
    (allThreeSidesPentagons n).card = (GridBox.allThreeSidesPentagonBoxes n).card := by
  symm
  refine Finset.card_bij
    (fun B hB ↦
      B.cornerSet (GridBox.mem_allThreeSidesPentagonBoxes.mp hB).1.sideNonneg)
    ?_ ?_ ?_
  · intro B hB
    rcases GridBox.mem_allThreeSidesPentagonBoxes.mp hB with ⟨hBp, hx0, hy0, hz0⟩
    rcases (GridBox.isPentagonBox_iff B).mp hBp with ⟨r, hr⟩
    rw [mem_allThreeSidesPentagons]
    refine ⟨hr.cornerSet_mem_convexPentagons, ?_, ?_, ?_⟩
    · exact (B.touchesLeftSide_cornerSet_iff hr.sideNonneg).mpr hz0
    · exact (B.touchesRightSide_cornerSet_iff hr.sideNonneg).mpr hy0
    · exact (B.touchesBottomSide_cornerSet_iff hr.sideNonneg).mpr hx0
  · intro B₁ hB₁ B₂ hB₂ h
    exact GridBox.cornerSet_injective _ _ h
  · intro V hV
    rcases mem_allThreeSidesPentagons.mp hV with ⟨hVp, hleft, hright, hbot⟩
    obtain ⟨B, hB, rfl⟩ := exists_pentagonBox_of_mem_convexPentagons hVp
    refine ⟨B, GridBox.mem_allThreeSidesPentagonBoxes.mpr ⟨hB, ?_, ?_, ?_⟩, rfl⟩
    · exact (B.touchesBottomSide_cornerSet_iff hB.sideNonneg).mp hbot
    · exact (B.touchesRightSide_cornerSet_iff hB.sideNonneg).mp hright
    · exact (B.touchesLeftSide_cornerSet_iff hB.sideNonneg).mp hleft

/-- Partition of `GridBox.allThreeSidesPentagonBoxes n` by the unique degenerate side direction
`r : GridDir`. -/
theorem card_allThreeSidesPentagonBoxes_eq_sum (n : ℕ) :
    (GridBox.allThreeSidesPentagonBoxes n).card =
      ∑ r : GridDir, (GridBox.allThreeSidesPentagonBoxesOfDir r n).card := by
  have hbi :
      GridBox.allThreeSidesPentagonBoxes n =
        Finset.univ.biUnion (fun r ↦ GridBox.allThreeSidesPentagonBoxesOfDir r n) := by
    ext B
    simp only [GridBox.mem_allThreeSidesPentagonBoxes, GridBox.isPentagonBox_iff,
      Finset.mem_biUnion, Finset.mem_univ, true_and,
      GridBox.mem_allThreeSidesPentagonBoxesOfDir]
    tauto
  rw [hbi, Finset.card_biUnion]
  intro r₁ _ r₂ _ hr
  change Disjoint (GridBox.allThreeSidesPentagonBoxesOfDir r₁ n)
    (GridBox.allThreeSidesPentagonBoxesOfDir r₂ n)
  rw [Finset.disjoint_left]
  intro B h1 h2
  rcases GridBox.mem_allThreeSidesPentagonBoxesOfDir.mp h1 with ⟨hB1, _⟩
  rcases GridBox.mem_allThreeSidesPentagonBoxesOfDir.mp h2 with ⟨hB2, _⟩
  rcases (GridBox.isPentagonBoxOfDir_iff r₁ B).mp hB1 with ⟨hs1, _⟩
  rcases (GridBox.isPentagonBoxOfDir_iff r₂ B).mp hB2 with ⟨_, hpos2⟩
  have hpos := hpos2 r₁ hr
  omega

/-- The number $H(n)$ of convex hexagons in the $n$-triangular net equals the number of hexagon
grid bounding boxes. -/
theorem hexagonCount_eq_card_hexagonBoxes (n : ℕ) :
    hexagonCount n = (GridBox.hexagonBoxes n).card := by
  rw [hexagonCount_def]
  symm
  refine Finset.card_bij (fun B hB ↦ B.cornerSet (GridBox.mem_hexagonBoxes.mp hB).sideNonneg)
    ?_ ?_ ?_
  · intro B hB
    exact (GridBox.mem_hexagonBoxes.mp hB).cornerSet_mem_convexHexagons
  · intro B₁ hB₁ B₂ hB₂ h
    exact GridBox.cornerSet_injective _ _ h
  · intro V hV
    obtain ⟨B, hB, rfl⟩ := exists_hexagonBox_of_mem_convexHexagons hV
    exact ⟨B, GridBox.mem_hexagonBoxes.mpr hB, rfl⟩

/-- The number $g(n)$ of convex hexagons touching both $O A_n$ and $O B_n$ equals the number of
hexagon grid bounding boxes with $z_0 = 0$ and $y_0 = 0$. -/
theorem bothSidesHexagonCount_eq_card_box (n : ℕ) :
    bothSidesHexagonCount n =
      ((GridBox.hexagonBoxes n).filter (fun B ↦ B.z₀ = 0 ∧ B.y₀ = 0)).card := by
  rw [bothSidesHexagonCount_def]
  symm
  refine Finset.card_bij
    (fun B hB ↦
      B.cornerSet (GridBox.mem_hexagonBoxes.mp (Finset.mem_filter.mp hB).1).sideNonneg)
    ?_ ?_ ?_
  · intro B hB
    rcases Finset.mem_filter.mp hB with ⟨hBh, hz0, hy0⟩
    have hHex := GridBox.mem_hexagonBoxes.mp hBh
    rw [mem_bothSidesHexagons]
    refine ⟨hHex.cornerSet_mem_convexHexagons, ?_, ?_⟩
    · exact (B.touchesLeftSide_cornerSet_iff hHex.sideNonneg).mpr hz0
    · exact (B.touchesRightSide_cornerSet_iff hHex.sideNonneg).mpr hy0
  · intro B₁ hB₁ B₂ hB₂ h
    exact GridBox.cornerSet_injective _ _ h
  · intro V hV
    rcases mem_bothSidesHexagons.mp hV with ⟨hVh, hleft, hright⟩
    obtain ⟨B, hB, rfl⟩ := exists_hexagonBox_of_mem_convexHexagons hVh
    refine ⟨B, Finset.mem_filter.mpr ⟨GridBox.mem_hexagonBoxes.mpr hB, ?_, ?_⟩, rfl⟩
    · exact (B.touchesLeftSide_cornerSet_iff hB.sideNonneg).mp hleft
    · exact (B.touchesRightSide_cornerSet_iff hB.sideNonneg).mp hright

/-- The number of convex hexagons touching all three boundary sides $O A_n$, $O B_n$, and
$A_n B_n$ equals the cardinality of `GridBox.allThreeSidesHexagonBoxes n`. -/
theorem card_allThreeSidesHexagons_eq_card_box (n : ℕ) :
    (allThreeSidesHexagons n).card = (GridBox.allThreeSidesHexagonBoxes n).card := by
  symm
  refine Finset.card_bij
    (fun B hB ↦
      B.cornerSet (GridBox.mem_allThreeSidesHexagonBoxes.mp hB).1.sideNonneg)
    ?_ ?_ ?_
  · intro B hB
    rcases GridBox.mem_allThreeSidesHexagonBoxes.mp hB with ⟨hHex, hx0, hy0, hz0⟩
    rw [mem_allThreeSidesHexagons]
    refine ⟨hHex.cornerSet_mem_convexHexagons, ?_, ?_, ?_⟩
    · exact (B.touchesLeftSide_cornerSet_iff hHex.sideNonneg).mpr hz0
    · exact (B.touchesRightSide_cornerSet_iff hHex.sideNonneg).mpr hy0
    · exact (B.touchesBottomSide_cornerSet_iff hHex.sideNonneg).mpr hx0
  · intro B₁ hB₁ B₂ hB₂ h
    exact GridBox.cornerSet_injective _ _ h
  · intro V hV
    rcases mem_allThreeSidesHexagons.mp hV with ⟨hVh, hleft, hright, hbot⟩
    obtain ⟨B, hB, rfl⟩ := exists_hexagonBox_of_mem_convexHexagons hVh
    refine ⟨B, GridBox.mem_allThreeSidesHexagonBoxes.mpr ⟨hB, ?_, ?_, ?_⟩, rfl⟩
    · exact (B.touchesBottomSide_cornerSet_iff hB.sideNonneg).mp hbot
    · exact (B.touchesRightSide_cornerSet_iff hB.sideNonneg).mp hright
    · exact (B.touchesLeftSide_cornerSet_iff hB.sideNonneg).mp hleft

/-! ### Base cases $n = 0, 1, 2$ (`main.tex`, lines 269–270, 381–382) -/

private lemma not_isPentagonBoxOfDir_of_le_two {n : ℕ} (hn : n ≤ 2) (r : GridDir)
    (B : GridBox n) : ¬ B.IsPentagonBoxOfDir r := by
  rw [GridBox.isPentagonBoxOfDir_iff]
  rintro ⟨hr0, hpos⟩
  have hp1 := hpos (r + 1) (GridBox.gridDir_add_ne r 1 (by decide))
  have hp2 := hpos (r + 2) (GridBox.gridDir_add_ne r 2 (by decide))
  have hp3 := hpos (r + 3) (GridBox.gridDir_add_ne r 3 (by decide))
  have hp4 := hpos (r + 4) (GridBox.gridDir_add_ne r 4 (by decide))
  have hp5 := hpos (r + 5) (GridBox.gridDir_add_ne r 5 (by decide))
  have hx := B.hx; have hy := B.hy; have hz := B.hz
  induction r using gridDir_cases <;>
    simp at hr0 hp1 hp2 hp3 hp4 hp5 <;>
    omega

private lemma not_isPentagonBox_of_le_two {n : ℕ} (hn : n ≤ 2) (B : GridBox n) :
    ¬ B.IsPentagonBox := by
  rw [GridBox.isPentagonBox_iff]
  rintro ⟨r, hr⟩
  exact not_isPentagonBoxOfDir_of_le_two hn r B hr

private lemma not_isHexagonBox_of_le_two {n : ℕ} (hn : n ≤ 2) (B : GridBox n) :
    ¬ B.IsHexagonBox := by
  rw [GridBox.isHexagonBox_iff]
  intro hB
  have h0 := hB 0; have h1 := hB 1; have h2 := hB 2
  have h3 := hB 3; have h4 := hB 4; have h5 := hB 5
  have hx := B.hx; have hy := B.hy; have hz := B.hz
  simp at h0 h1 h2 h3 h4 h5
  omega

theorem pentagonCount_eq_zero_of_le_two {n : ℕ} (hn : n ≤ 2) : pentagonCount n = 0 := by
  rw [pentagonCount_eq_card_pentagonBoxes, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro B hB
  exact not_isPentagonBox_of_le_two hn B (GridBox.mem_pentagonBoxes.mp hB)

theorem bothSidesPentagonCount_eq_zero_of_le_two {n : ℕ} (hn : n ≤ 2) :
    bothSidesPentagonCount n = 0 := by
  rw [bothSidesPentagonCount_eq_card_box, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro B hB
  exact not_isPentagonBox_of_le_two hn B (GridBox.mem_pentagonBoxes.mp (Finset.mem_filter.mp hB).1)

theorem hexagonCount_eq_zero_of_le_two {n : ℕ} (hn : n ≤ 2) : hexagonCount n = 0 := by
  rw [hexagonCount_eq_card_hexagonBoxes, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro B hB
  exact not_isHexagonBox_of_le_two hn B (GridBox.mem_hexagonBoxes.mp hB)

theorem bothSidesHexagonCount_eq_zero_of_le_two {n : ℕ} (hn : n ≤ 2) :
    bothSidesHexagonCount n = 0 := by
  rw [bothSidesHexagonCount_eq_card_box, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro B hB
  exact not_isHexagonBox_of_le_two hn B (GridBox.mem_hexagonBoxes.mp (Finset.mem_filter.mp hB).1)

@[simp]
theorem pentagonCount_zero : pentagonCount 0 = 0 :=
  pentagonCount_eq_zero_of_le_two (by omega)

@[simp]
theorem pentagonCount_one : pentagonCount 1 = 0 :=
  pentagonCount_eq_zero_of_le_two (by omega)

@[simp]
theorem pentagonCount_two : pentagonCount 2 = 0 :=
  pentagonCount_eq_zero_of_le_two (by omega)

@[simp]
theorem bothSidesPentagonCount_zero : bothSidesPentagonCount 0 = 0 :=
  bothSidesPentagonCount_eq_zero_of_le_two (by omega)

@[simp]
theorem bothSidesPentagonCount_one : bothSidesPentagonCount 1 = 0 :=
  bothSidesPentagonCount_eq_zero_of_le_two (by omega)

@[simp]
theorem bothSidesPentagonCount_two : bothSidesPentagonCount 2 = 0 :=
  bothSidesPentagonCount_eq_zero_of_le_two (by omega)

@[simp]
theorem hexagonCount_zero : hexagonCount 0 = 0 :=
  hexagonCount_eq_zero_of_le_two (by omega)

@[simp]
theorem hexagonCount_one : hexagonCount 1 = 0 :=
  hexagonCount_eq_zero_of_le_two (by omega)

@[simp]
theorem hexagonCount_two : hexagonCount 2 = 0 :=
  hexagonCount_eq_zero_of_le_two (by omega)

@[simp]
theorem bothSidesHexagonCount_zero : bothSidesHexagonCount 0 = 0 :=
  bothSidesHexagonCount_eq_zero_of_le_two (by omega)

@[simp]
theorem bothSidesHexagonCount_one : bothSidesHexagonCount 1 = 0 :=
  bothSidesHexagonCount_eq_zero_of_le_two (by omega)

@[simp]
theorem bothSidesHexagonCount_two : bothSidesHexagonCount 2 = 0 :=
  bothSidesHexagonCount_eq_zero_of_le_two (by omega)

end Papers.arxiv_1012_4058
