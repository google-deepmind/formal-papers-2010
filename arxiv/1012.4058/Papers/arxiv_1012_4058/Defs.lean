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

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Polygon.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The $n$-Triangular Net and Convex Polygons

This module formalizes Definition 1.1 and the geometric setup of Jun-Ming Zhu,
"The number of convex pentagons and hexagons in an $n$-triangular net" (`arXiv:1012.4058v1`).

An $n$-triangular net is obtained by dividing each edge of a triangle $O A_n B_n$ into $n$
($n \ge 1$) equal parts and constructing $n - 1$ segments between dividing points on each pair
of edges parallel to the third edge. In homogeneous triangular grid coordinates, each vertex of
the $n$-triangular net is a triple $(x, y, z) \in \mathbb{N}^3$ with $x + y + z = n$, and the
grid lines of the net are the level lines $x = c$, $y = c$, and $z = c$.

## Main declarations

* `Papers.arxiv_1012_4058.NetPoint`: Vertices $(x, y, z) \in \mathbb{N}^3$ with $x + y + z = n$
  of an $n$-triangular net (Definition 1.1).
* `Papers.arxiv_1012_4058.NetPoint.toTriangle`: Affine realization of an $n$-triangular net
  inside any real triangle `Affine.Triangle ℝ P`, together with affine invariance.
* `Papers.arxiv_1012_4058.IsConvexNetPolygon`: A counter-clockwise strictly convex polygon
  `Polygon (NetPoint n) m` whose edges lie along segments of the $n$-triangular net.
* `Papers.arxiv_1012_4058.convexPentagons`, `Papers.arxiv_1012_4058.pentagonCount`:
  The finite set and count $P(n)$ of convex pentagons in an $n$-triangular net.
* `Papers.arxiv_1012_4058.convexHexagons`, `Papers.arxiv_1012_4058.hexagonCount`:
  The finite set and count $H(n)$ of convex hexagons in an $n$-triangular net.
* `Papers.arxiv_1012_4058.bothSidesPentagonCount`,
  `Papers.arxiv_1012_4058.bothSidesHexagonCount`: The auxiliary counts $f(n)$ and $g(n)$ of
  convex pentagons and hexagons having vertices on both $O A_n$ and $O B_n$.
* `Papers.arxiv_1012_4058.GridBox`: Bounding grid line intervals
  $x_0 \le x \le x_1$, $y_0 \le y \le y_1$, $z_0 \le z \le z_1$ in the $n$-triangular net.

## Source correspondence

* Definition 1.1 (`main.tex`, lines 58–75): `NetPoint`,
  `NetPoint.toTriangle`, `NetPoint.map_toTriangle`, `IsNetSegment`, `IsConvexNetPolygon`.
* Figures 1–3 (`main.tex`, lines 77–230): `apexO`,
  `innerApexOPrime`, `leftVertexA`, `rightVertexB`, `bottomVertexP`, `leftSubNetEmbed`,
  `rightSubNetEmbed`, `innerSubNetEmbed`, `topSubNetEmbed`.
-/

public section

namespace Papers.arxiv_1012_4058

open Finset

/-! ### Vertices of the $n$-triangular net (Definition 1.1) -/

/-- A vertex of the $n$-triangular net $O A_n B_n$ (Definition 1.1), represented by its integer
grid distances $(x, y, z) \in \mathbb{N}^3$ from the three sides $A_n B_n$, $O B_n$, and $O A_n$
satisfying $x + y + z = n$. -/
@[ext]
structure NetPoint (n : ℕ) where
  /-- Lattice distance from the bottom edge $A_n B_n$. -/
  x : ℕ
  /-- Lattice distance from the right edge $O B_n$. -/
  y : ℕ
  /-- Lattice distance from the left edge $O A_n$. -/
  z : ℕ
  /-- Homogeneous triangular coordinate constraint $x + y + z = n$. -/
  sum_eq : x + y + z = n
  deriving DecidableEq

namespace NetPoint

variable {n : ℕ}

lemma x_le (v : NetPoint n) : v.x ≤ n := by
  have := v.sum_eq
  omega

lemma y_le (v : NetPoint n) : v.y ≤ n := by
  have := v.sum_eq
  omega

lemma z_le (v : NetPoint n) : v.z ≤ n := by
  have := v.sum_eq
  omega

/-- Canonical equivalence between `NetPoint n` and a subtype of
`Fin (n + 1) × Fin (n + 1) × Fin (n + 1)`. -/
def equivFinSubtype (n : ℕ) :
    NetPoint n ≃
      { p : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) //
        p.1.1 + p.2.1.1 + p.2.2.1 = n } where
  toFun v :=
    ⟨(⟨v.x, Nat.lt_succ_of_le v.x_le⟩,
      ⟨v.y, Nat.lt_succ_of_le v.y_le⟩,
      ⟨v.z, Nat.lt_succ_of_le v.z_le⟩), v.sum_eq⟩
  invFun p := ⟨p.1.1.1, p.1.2.1.1, p.1.2.2.1, p.2⟩
  left_inv v := by cases v; rfl
  right_inv p := by rcases p with ⟨⟨a, b, c⟩, h⟩; rfl

instance instFintype (n : ℕ) : Fintype (NetPoint n) :=
  Fintype.ofEquiv _ (equivFinSubtype n).symm

/-- The top vertex $O = (n, 0, 0)$ of the $n$-triangular net $O A_n B_n$. -/
def apexO (n : ℕ) : NetPoint n :=
  ⟨n, 0, 0, by omega⟩

/-- The dividing point $A_m = (n - m, m, 0)$ ($0 \le m \le n$) along the left edge $O A_n$. -/
def leftVertexA (n m : ℕ) (hm : m ≤ n) : NetPoint n :=
  ⟨n - m, m, 0, by omega⟩

/-- The dividing point $B_m = (n - m, 0, m)$ ($0 \le m \le n$) along the right edge $O B_n$. -/
def rightVertexB (n m : ℕ) (hm : m ≤ n) : NetPoint n :=
  ⟨n - m, 0, m, by omega⟩

/-- The dividing point $P_m = (0, n - m, m)$ ($0 \le m \le n$) along the bottom edge $A_n B_n$. -/
def bottomVertexP (n m : ℕ) (hm : m ≤ n) : NetPoint n :=
  ⟨0, n - m, m, by omega⟩

/-- The interior apex $O' = (n - 2, 1, 1)$ of the $(n - 2)$-triangular sub-net $O' P_1 P_{n-1}$
for $n \ge 2$ (Figures 1–3). -/
def innerApexOPrime (n : ℕ) (hn : 2 ≤ n) : NetPoint n :=
  ⟨n - 2, 1, 1, by omega⟩

@[simp] lemma apexO_x (n : ℕ) : (apexO n).x = n := by rfl
@[simp] lemma apexO_y (n : ℕ) : (apexO n).y = 0 := by rfl
@[simp] lemma apexO_z (n : ℕ) : (apexO n).z = 0 := by rfl

@[simp] lemma leftVertexA_x (n m : ℕ) (hm : m ≤ n) : (leftVertexA n m hm).x = n - m := by rfl
@[simp] lemma leftVertexA_y (n m : ℕ) (hm : m ≤ n) : (leftVertexA n m hm).y = m := by rfl
@[simp] lemma leftVertexA_z (n m : ℕ) (hm : m ≤ n) : (leftVertexA n m hm).z = 0 := by rfl

@[simp] lemma rightVertexB_x (n m : ℕ) (hm : m ≤ n) : (rightVertexB n m hm).x = n - m := by rfl
@[simp] lemma rightVertexB_y (n m : ℕ) (hm : m ≤ n) : (rightVertexB n m hm).y = 0 := by rfl
@[simp] lemma rightVertexB_z (n m : ℕ) (hm : m ≤ n) : (rightVertexB n m hm).z = m := by rfl

@[simp] lemma bottomVertexP_x (n m : ℕ) (hm : m ≤ n) : (bottomVertexP n m hm).x = 0 := by rfl
@[simp] lemma bottomVertexP_y (n m : ℕ) (hm : m ≤ n) : (bottomVertexP n m hm).y = n - m := by rfl
@[simp] lemma bottomVertexP_z (n m : ℕ) (hm : m ≤ n) : (bottomVertexP n m hm).z = m := by rfl

@[simp] lemma innerApexOPrime_x (n : ℕ) (hn : 2 ≤ n) : (innerApexOPrime n hn).x = n - 2 := by rfl
@[simp] lemma innerApexOPrime_y (n : ℕ) (hn : 2 ≤ n) : (innerApexOPrime n hn).y = 1 := by rfl
@[simp] lemma innerApexOPrime_z (n : ℕ) (hn : 2 ≤ n) : (innerApexOPrime n hn).z = 1 := by rfl

/-- When $n = 1$, the $1$-triangular net consists of the three vertices $O = (1, 0, 0)$,
$A_1 = (0, 1, 0)$, and $B_1 = (0, 0, 1)$ (`main.tex`, line 66). -/
theorem univ_netPoint_one :
    (Finset.univ : Finset (NetPoint 1)) =
      {apexO 1, leftVertexA 1 1 le_rfl, rightVertexB 1 1 le_rfl} := by
  ext v
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hsum := v.sum_eq
  rcases v with ⟨x, y, z, hsum⟩
  have hx : x = 1 ∨ x = 0 := by omega
  rcases hx with rfl | rfl
  · have hy : y = 0 := by omega
    have hz : z = 0 := by omega
    subst hy hz
    left; rfl
  · have hy : y = 1 ∨ y = 0 := by omega
    rcases hy with rfl | rfl
    · have hz : z = 0 := by omega
      subst hz
      right; left; rfl
    · have hz : z = 1 := by omega
      subst hz
      right; right; rfl

/-- When $n = 1$, the $1$-triangular net has exactly $3$ vertices, reducing to a single triangle
(`main.tex`, line 66). -/
theorem card_netPoint_one : Fintype.card (NetPoint 1) = 3 := by
  change (Finset.univ : Finset (NetPoint 1)).card = 3
  rw [univ_netPoint_one]
  decide

/-- Predicate stating that a net vertex lies on the left boundary edge $O A_n$ ($z = 0$). -/
def IsOnLeftSide (v : NetPoint n) : Prop :=
  v.z = 0

/-- Predicate stating that a net vertex lies on the right boundary edge $O B_n$ ($y = 0$). -/
def IsOnRightSide (v : NetPoint n) : Prop :=
  v.y = 0

/-- Predicate stating that a net vertex lies on the bottom boundary edge $A_n B_n$ ($x = 0$). -/
def IsOnBottomSide (v : NetPoint n) : Prop :=
  v.x = 0

@[simp] lemma isOnLeftSide_iff (v : NetPoint n) : v.IsOnLeftSide ↔ v.z = 0 := by rfl
@[simp] lemma isOnRightSide_iff (v : NetPoint n) : v.IsOnRightSide ↔ v.y = 0 := by rfl
@[simp] lemma isOnBottomSide_iff (v : NetPoint n) : v.IsOnBottomSide ↔ v.x = 0 := by rfl

instance instDecidableIsOnLeftSide (v : NetPoint n) : Decidable v.IsOnLeftSide :=
   inferInstanceAs (Decidable (v.z = 0))

instance instDecidableIsOnRightSide (v : NetPoint n) : Decidable v.IsOnRightSide :=
  inferInstanceAs (Decidable (v.y = 0))

instance instDecidableIsOnBottomSide (v : NetPoint n) : Decidable v.IsOnBottomSide :=
  inferInstanceAs (Decidable (v.x = 0))

/-! ### Sub-net embeddings (Figures 1–3) -/

/-- Embedding of the $(n - 1)$-triangular sub-net $A_1 A_n P_{n-1}$ (`y ≥ 1`) into the
$n$-triangular net $O A_n B_n$. -/
def leftSubNetEmbed (n : ℕ) : NetPoint n ↪ NetPoint (n + 1) where
  toFun v := ⟨v.x, v.y + 1, v.z, by have := v.sum_eq; omega⟩
  inj' u v h := by
    dsimp only at h
    have hx := congrArg NetPoint.x h
    have hy := congrArg NetPoint.y h
    have hz := congrArg NetPoint.z h
    dsimp only at hx hy hz
    ext <;> omega

/-- Embedding of the $(n - 1)$-triangular sub-net $B_1 P_1 B_n$ (`z ≥ 1`) into the
$n$-triangular net $O A_n B_n$. -/
def rightSubNetEmbed (n : ℕ) : NetPoint n ↪ NetPoint (n + 1) where
  toFun v := ⟨v.x, v.y, v.z + 1, by have := v.sum_eq; omega⟩
  inj' u v h := by
    dsimp only at h
    have hx := congrArg NetPoint.x h
    have hy := congrArg NetPoint.y h
    have hz := congrArg NetPoint.z h
    dsimp only at hx hy hz
    ext <;> omega

/-- Embedding of the $(n - 2)$-triangular sub-net $O' P_1 P_{n-1}$ (`y ≥ 1` and `z ≥ 1`) into the
$n$-triangular net $O A_n B_n$. -/
def innerSubNetEmbed (n : ℕ) : NetPoint n ↪ NetPoint (n + 2) where
  toFun v := ⟨v.x, v.y + 1, v.z + 1, by have := v.sum_eq; omega⟩
  inj' u v h := by
    dsimp only at h
    have hx := congrArg NetPoint.x h
    have hy := congrArg NetPoint.y h
    have hz := congrArg NetPoint.z h
    dsimp only at hx hy hz
    ext <;> omega

/-- Embedding of the upper $(n - 1)$-triangular sub-net $O A_{n-1} B_{n-1}$ (`x ≥ 1`) into the
$n$-triangular net $O A_n B_n$. -/
def topSubNetEmbed (n : ℕ) : NetPoint n ↪ NetPoint (n + 1) where
  toFun v := ⟨v.x + 1, v.y, v.z, by have := v.sum_eq; omega⟩
  inj' u v h := by
    dsimp only at h
    have hx := congrArg NetPoint.x h
    have hy := congrArg NetPoint.y h
    have hz := congrArg NetPoint.z h
    dsimp only at hx hy hz
    ext <;> omega

@[simp] lemma leftSubNetEmbed_x (v : NetPoint n) : (leftSubNetEmbed n v).x = v.x := by rfl
@[simp] lemma leftSubNetEmbed_y (v : NetPoint n) : (leftSubNetEmbed n v).y = v.y + 1 := by rfl
@[simp] lemma leftSubNetEmbed_z (v : NetPoint n) : (leftSubNetEmbed n v).z = v.z := by rfl

@[simp] lemma rightSubNetEmbed_x (v : NetPoint n) : (rightSubNetEmbed n v).x = v.x := by rfl
@[simp] lemma rightSubNetEmbed_y (v : NetPoint n) : (rightSubNetEmbed n v).y = v.y := by rfl
@[simp] lemma rightSubNetEmbed_z (v : NetPoint n) : (rightSubNetEmbed n v).z = v.z + 1 := by rfl

@[simp] lemma innerSubNetEmbed_x (v : NetPoint n) : (innerSubNetEmbed n v).x = v.x := by rfl
@[simp] lemma innerSubNetEmbed_y (v : NetPoint n) : (innerSubNetEmbed n v).y = v.y + 1 := by rfl
@[simp] lemma innerSubNetEmbed_z (v : NetPoint n) : (innerSubNetEmbed n v).z = v.z + 1 := by rfl

@[simp] lemma topSubNetEmbed_x (v : NetPoint n) : (topSubNetEmbed n v).x = v.x + 1 := by rfl
@[simp] lemma topSubNetEmbed_y (v : NetPoint n) : (topSubNetEmbed n v).y = v.y := by rfl
@[simp] lemma topSubNetEmbed_z (v : NetPoint n) : (topSubNetEmbed n v).z = v.z := by rfl

/-! ### Real affine realization and affine invariance (Definition 1.1) -/

/-- Barycentric weights `![x / n, y / n, z / n]` of a vertex in the $n$-triangular net. -/
noncomputable def barycentricWeights (v : NetPoint n) : Fin 3 → ℝ :=
  ![(v.x : ℝ) / (n : ℝ), (v.y : ℝ) / (n : ℝ), (v.z : ℝ) / (n : ℝ)]

@[simp]
lemma barycentricWeights_zero (v : NetPoint n) :
    v.barycentricWeights 0 = (v.x : ℝ) / (n : ℝ) := by rfl

@[simp]
lemma barycentricWeights_one (v : NetPoint n) :
    v.barycentricWeights 1 = (v.y : ℝ) / (n : ℝ) := by rfl

@[simp]
lemma barycentricWeights_two (v : NetPoint n) :
    v.barycentricWeights 2 = (v.z : ℝ) / (n : ℝ) := by rfl

/-- For $n \ge 1$, the barycentric weights of any vertex in the $n$-triangular net sum to $1$. -/
theorem sum_barycentricWeights {n : ℕ} (hn : 1 ≤ n) (v : NetPoint n) :
    ∑ i : Fin 3, v.barycentricWeights i = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : (v.x : ℝ) + (v.y : ℝ) + (v.z : ℝ) = (n : ℝ) := by
    exact_mod_cast v.sum_eq
  rw [Fin.sum_univ_three]
  simp only [barycentricWeights_zero, barycentricWeights_one, barycentricWeights_two]
  rw [← add_div, ← add_div, hsum, div_self hn0]

section AffineRealization

variable {V P V' P' : Type*}
variable [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
variable [AddCommGroup V'] [Module ℝ V'] [AddTorsor V' P']

/-- Realization of a vertex of the $n$-triangular net as a point in any real triangle
`T : Affine.Triangle ℝ P` via affine combination of the three vertices of `T`. -/
noncomputable def toTriangle (T : Affine.Triangle ℝ P) (v : NetPoint n) : P :=
  Finset.univ.affineCombination ℝ T.points v.barycentricWeights

lemma toTriangle_def (T : Affine.Triangle ℝ P) (v : NetPoint n) :
    v.toTriangle T = Finset.univ.affineCombination ℝ T.points v.barycentricWeights := by rfl

/-- Any affine map `f : P →ᵃ[ℝ] P'` maps the $n$-triangular net of a triangle `T` to the
$n$-triangular net of the image triangle. -/
theorem map_toTriangle {n : ℕ} (hn : 1 ≤ n) (T : Affine.Triangle ℝ P)
    (f : P →ᵃ[ℝ] P') (v : NetPoint n) :
    f (v.toTriangle T) =
      Finset.univ.affineCombination ℝ (f ∘ T.points) v.barycentricWeights := by
  unfold toTriangle
  exact Finset.univ.map_affineCombination T.points v.barycentricWeights
    (v.sum_barycentricWeights hn) f

/-- Because the vertices of `T : Affine.Triangle ℝ P` are affinely independent, distinct net
vertices realize to distinct points in `P` for $n \ge 1$. -/
theorem toTriangle_injective {n : ℕ} (hn : 1 ≤ n) (T : Affine.Triangle ℝ P) :
    Function.Injective (fun v : NetPoint n ↦ v.toTriangle T) := by
  intro u v huv
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw :=
    (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ T.points).mp
      T.independent u.barycentricWeights v.barycentricWeights
      (u.sum_barycentricWeights hn) (v.sum_barycentricWeights hn) huv
  have hx : (u.x : ℝ) = (v.x : ℝ) := by
    have h0 := congrFun hw 0
    simp only [barycentricWeights_zero, div_left_inj₀ hn0] at h0
    exact h0
  have hy : (u.y : ℝ) = (v.y : ℝ) := by
    have h1 := congrFun hw 1
    simp only [barycentricWeights_one, div_left_inj₀ hn0] at h1
    exact h1
  have hz : (u.z : ℝ) = (v.z : ℝ) := by
    have h2 := congrFun hw 2
    simp only [barycentricWeights_two, div_left_inj₀ hn0] at h2
    exact h2
  ext
  · exact Nat.cast_injective hx
  · exact Nat.cast_injective hy
  · exact Nat.cast_injective hz

end AffineRealization

end NetPoint

/-! ### Segments, turns, and convex polygons in the $n$-triangular net -/

/-- Two vertices `u` and `v` of the $n$-triangular net form a positive-length segment along one
of the three parallel families of grid lines if `u ≠ v` and they share their `x`-, `y`-, or
`z`-coordinate. -/
def IsNetSegment {n : ℕ} (u v : NetPoint n) : Prop :=
  u ≠ v ∧ (u.x = v.x ∨ u.y = v.y ∨ u.z = v.z)

lemma isNetSegment_def {n : ℕ} (u v : NetPoint n) :
    IsNetSegment u v ↔ u ≠ v ∧ (u.x = v.x ∨ u.y = v.y ∨ u.z = v.z) := by rfl

instance instDecidableIsNetSegment {n : ℕ} (u v : NetPoint n) :
    Decidable (IsNetSegment u v) :=
  inferInstanceAs (Decidable (u ≠ v ∧ (u.x = v.x ∨ u.y = v.y ∨ u.z = v.z)))

/-- Twice the signed counter-clockwise triangle area (2D cross product) of three net vertices
`u`, `v`, `w` in the plane $x + y + z = n$. -/
def turnCross {n : ℕ} (u v w : NetPoint n) : ℤ :=
  ((v.y : ℤ) - (u.y : ℤ)) * ((w.z : ℤ) - (u.z : ℤ)) -
    ((v.z : ℤ) - (u.z : ℤ)) * ((w.y : ℤ) - (u.y : ℤ))

lemma turnCross_def {n : ℕ} (u v w : NetPoint n) :
    turnCross u v w =
      ((v.y : ℤ) - (u.y : ℤ)) * ((w.z : ℤ) - (u.z : ℤ)) -
        ((v.z : ℤ) - (u.z : ℤ)) * ((w.y : ℤ) - (u.y : ℤ)) := by rfl

@[simp]
lemma turnCross_self_left {n : ℕ} (u v : NetPoint n) : turnCross u u v = 0 := by
  simp [turnCross]

@[simp]
lemma turnCross_self_mid {n : ℕ} (u v : NetPoint n) : turnCross u v u = 0 := by
  simp [turnCross]

@[simp]
lemma turnCross_self_right {n : ℕ} (u v : NetPoint n) : turnCross u v v = 0 := by
  unfold turnCross
  ring

/-- Euclidean dot product of consecutive displacement vectors `v - u` and `w - v` on the regular
triangular plane $x + y + z = n$. For consecutive edges of a convex polygon in a regular
triangular net, `edgeDot u v w < 0` holds when the interior angle at `v` is acute ($60^\circ$),
and `0 < edgeDot u v w` holds when the interior angle at `v` is obtuse ($120^\circ$). -/
def edgeDot {n : ℕ} (u v w : NetPoint n) : ℤ :=
  ((v.x : ℤ) - (u.x : ℤ)) * ((w.x : ℤ) - (v.x : ℤ)) +
    ((v.y : ℤ) - (u.y : ℤ)) * ((w.y : ℤ) - (v.y : ℤ)) +
    ((v.z : ℤ) - (u.z : ℤ)) * ((w.z : ℤ) - (v.z : ℤ))

lemma edgeDot_def {n : ℕ} (u v w : NetPoint n) :
    edgeDot u v w =
      ((v.x : ℤ) - (u.x : ℤ)) * ((w.x : ℤ) - (v.x : ℤ)) +
        ((v.y : ℤ) - (u.y : ℤ)) * ((w.y : ℤ) - (v.y : ℤ)) +
        ((v.z : ℤ) - (u.z : ℤ)) * ((w.z : ℤ) - (v.z : ℤ)) := by rfl

/-- A polygon `p : Polygon (NetPoint n) m` with $m$ vertices in the $n$-triangular net is a
counter-clockwise strictly convex net polygon if:
1. All $m$ vertices of `p` are distinct (`Function.Injective p`);
2. Each edge from `p i` to `p (finRotate m i)` lies along a grid line segment of the
   $n$-triangular net (`IsNetSegment`);
3. At every vertex `p (finRotate m i)`, the turn from `p i` through `p (finRotate m i)` to
   `p (finRotate m (finRotate m i))` is strictly counter-clockwise (`0 < turnCross`);
4. Every vertex `p j` lies in the closed left half-plane of every directed edge
   `p i → p (finRotate m i)` (`0 ≤ turnCross`). -/
structure IsConvexNetPolygon {n m : ℕ} (p : Polygon (NetPoint n) m) : Prop where
  /-- The $m$ vertices of the polygon are pairwise distinct. -/
  injective : Function.Injective p
  /-- Every edge of the polygon is a segment along one of the three grid line directions. -/
  edge_segment : ∀ i : Fin m, IsNetSegment (p i) (p (finRotate m i))
  /-- Every consecutive triple of vertices makes a strictly positive counter-clockwise turn. -/
  strict_turn : ∀ i : Fin m,
    0 < turnCross (p i) (p (finRotate m i)) (p (finRotate m (finRotate m i)))
  /-- Every vertex lies in the closed interior half-plane of every directed edge. -/
  halfplane : ∀ i j : Fin m, 0 ≤ turnCross (p i) (p (finRotate m i)) (p j)

lemma IsConvexNetPolygon.hasNondegenerateEdges {n m : ℕ} {p : Polygon (NetPoint n) m}
    (hp : IsConvexNetPolygon p) : p.HasNondegenerateEdges :=
  fun i ↦ (hp.edge_segment i).1

/-- Predicate stating that the corner at `p (finRotate m i)` of a polygon `p` in the
$n$-regular triangular net has an acute ($60^\circ$) interior angle. -/
def IsAcuteCorner {n m : ℕ} (p : Polygon (NetPoint n) m) (i : Fin m) : Prop :=
  edgeDot (p i) (p (finRotate m i)) (p (finRotate m (finRotate m i))) < 0

/-- Predicate stating that the corner at `p (finRotate m i)` of a polygon `p` in the
$n$-regular triangular net has an obtuse ($120^\circ$) interior angle. -/
def IsObtuseCorner {n m : ℕ} (p : Polygon (NetPoint n) m) (i : Fin m) : Prop :=
  0 < edgeDot (p i) (p (finRotate m i)) (p (finRotate m (finRotate m i)))

@[simp]
lemma isAcuteCorner_iff {n m : ℕ} (p : Polygon (NetPoint n) m) (i : Fin m) :
    IsAcuteCorner p i ↔
      edgeDot (p i) (p (finRotate m i)) (p (finRotate m (finRotate m i))) < 0 := by rfl

@[simp]
lemma isObtuseCorner_iff {n m : ℕ} (p : Polygon (NetPoint n) m) (i : Fin m) :
    IsObtuseCorner p i ↔
      0 < edgeDot (p i) (p (finRotate m i)) (p (finRotate m (finRotate m i))) := by rfl

/-- A vertex set `V : Finset (NetPoint n)` forms a convex $m$-gon in the $n$-triangular net if
`V` is the set of vertices of a counter-clockwise strictly convex net polygon
`p : Polygon (NetPoint n) m`. -/
def IsConvexNetPolygonSet (m n : ℕ) (V : Finset (NetPoint n)) : Prop :=
  ∃ p : Polygon (NetPoint n) m, IsConvexNetPolygon p ∧ Finset.univ.image p = V

lemma isConvexNetPolygonSet_def (m n : ℕ) (V : Finset (NetPoint n)) :
    IsConvexNetPolygonSet m n V ↔
      ∃ p : Polygon (NetPoint n) m, IsConvexNetPolygon p ∧ Finset.univ.image p = V := by rfl

lemma IsConvexNetPolygonSet.card_eq {m n : ℕ} {V : Finset (NetPoint n)}
    (hV : IsConvexNetPolygonSet m n V) : V.card = m := by
  rcases hV with ⟨p, hp, rfl⟩
  rw [Finset.card_image_of_injective _ hp.injective, Finset.card_univ, Fintype.card_fin]

/-- The finite set of all convex $m$-gons (represented by their extreme vertex sets) in an
$n$-triangular net. -/
noncomputable def convexNetPolygons (m n : ℕ) : Finset (Finset (NetPoint n)) :=
  by
    classical
    exact Finset.univ.filter (IsConvexNetPolygonSet m n)

@[simp]
lemma mem_convexNetPolygons {m n : ℕ} {V : Finset (NetPoint n)} :
    V ∈ convexNetPolygons m n ↔ IsConvexNetPolygonSet m n V := by
  classical
  simp [convexNetPolygons]

/-- The finite set of convex pentagons in an $n$-triangular net. -/
noncomputable def convexPentagons (n : ℕ) : Finset (Finset (NetPoint n)) :=
  convexNetPolygons 5 n

/-- The number $P(n)$ of convex pentagons in an $n$-triangular net (Section 2). -/
noncomputable def pentagonCount (n : ℕ) : ℕ :=
  (convexPentagons n).card

/-- The finite set of convex hexagons in an $n$-triangular net. -/
noncomputable def convexHexagons (n : ℕ) : Finset (Finset (NetPoint n)) :=
  convexNetPolygons 6 n

/-- The number $H(n)$ of convex hexagons in an $n$-triangular net (Section 3). -/
noncomputable def hexagonCount (n : ℕ) : ℕ :=
  (convexHexagons n).card

@[simp]
lemma mem_convexPentagons {n : ℕ} {V : Finset (NetPoint n)} :
    V ∈ convexPentagons n ↔ IsConvexNetPolygonSet 5 n V :=
  mem_convexNetPolygons

@[simp]
lemma mem_convexHexagons {n : ℕ} {V : Finset (NetPoint n)} :
    V ∈ convexHexagons n ↔ IsConvexNetPolygonSet 6 n V :=
  mem_convexNetPolygons

lemma pentagonCount_def (n : ℕ) : pentagonCount n = (convexPentagons n).card := by rfl

lemma hexagonCount_def (n : ℕ) : hexagonCount n = (convexHexagons n).card := by rfl

/-! ### Boundary-touching polygon sets $f(n)$ and $g(n)$ -/

/-- A polygon vertex set `V` touches the left boundary edge $O A_n$ if it contains a vertex with
$z = 0$. -/
def TouchesLeftSide {n : ℕ} (V : Finset (NetPoint n)) : Prop :=
  ∃ v ∈ V, v.IsOnLeftSide

/-- A polygon vertex set `V` touches the right boundary edge $O B_n$ if it contains a vertex with
$y = 0$. -/
def TouchesRightSide {n : ℕ} (V : Finset (NetPoint n)) : Prop :=
  ∃ v ∈ V, v.IsOnRightSide

/-- A polygon vertex set `V` touches the bottom boundary edge $A_n B_n$ if it contains a vertex
with $x = 0$. -/
def TouchesBottomSide {n : ℕ} (V : Finset (NetPoint n)) : Prop :=
  ∃ v ∈ V, v.IsOnBottomSide

@[simp]
lemma touchesLeftSide_iff {n : ℕ} (V : Finset (NetPoint n)) :
    TouchesLeftSide V ↔ ∃ v ∈ V, v.z = 0 := by rfl

@[simp]
lemma touchesRightSide_iff {n : ℕ} (V : Finset (NetPoint n)) :
    TouchesRightSide V ↔ ∃ v ∈ V, v.y = 0 := by rfl

@[simp]
lemma touchesBottomSide_iff {n : ℕ} (V : Finset (NetPoint n)) :
    TouchesBottomSide V ↔ ∃ v ∈ V, v.x = 0 := by rfl

/-- The finite set of convex pentagons in the $n$-triangular net having vertices both on $O A_n$
and on $O B_n$. -/
noncomputable def bothSidesPentagons (n : ℕ) : Finset (Finset (NetPoint n)) :=
  by
    classical
    exact (convexPentagons n).filter (fun V ↦ TouchesLeftSide V ∧ TouchesRightSide V)

/-- The number $f(n)$ of convex pentagons in the $n$-triangular net having vertices both on
$O A_n$ and on $O B_n$ (`main.tex`, lines 262–266). -/
noncomputable def bothSidesPentagonCount (n : ℕ) : ℕ :=
  (bothSidesPentagons n).card

/-- The finite set of convex pentagons in the $n$-triangular net having vertices on all three
boundary edges $O A_n$, $O B_n$, and $A_n B_n$. -/
noncomputable def allThreeSidesPentagons (n : ℕ) : Finset (Finset (NetPoint n)) :=
  by
    classical
    exact (convexPentagons n).filter
      (fun V ↦ TouchesLeftSide V ∧ TouchesRightSide V ∧ TouchesBottomSide V)

/-- The finite set of convex hexagons in the $n$-triangular net having vertices both on $O A_n$
and on $O B_n$. -/
noncomputable def bothSidesHexagons (n : ℕ) : Finset (Finset (NetPoint n)) :=
  by
    classical
    exact (convexHexagons n).filter (fun V ↦ TouchesLeftSide V ∧ TouchesRightSide V)

/-- The number $g(n)$ of convex hexagons in the $n$-triangular net having vertices both on
$O A_n$ and on $O B_n$ (`main.tex`, lines 376–380). -/
noncomputable def bothSidesHexagonCount (n : ℕ) : ℕ :=
  (bothSidesHexagons n).card

/-- The finite set of convex hexagons in the $n$-triangular net having vertices on all three
boundary edges $O A_n$, $O B_n$, and $A_n B_n$. -/
noncomputable def allThreeSidesHexagons (n : ℕ) : Finset (Finset (NetPoint n)) :=
  by
    classical
    exact (convexHexagons n).filter
      (fun V ↦ TouchesLeftSide V ∧ TouchesRightSide V ∧ TouchesBottomSide V)

@[simp]
lemma mem_bothSidesPentagons {n : ℕ} {V : Finset (NetPoint n)} :
    V ∈ bothSidesPentagons n ↔
      V ∈ convexPentagons n ∧ TouchesLeftSide V ∧ TouchesRightSide V := by
  classical
  simp [bothSidesPentagons]

@[simp]
lemma mem_allThreeSidesPentagons {n : ℕ} {V : Finset (NetPoint n)} :
    V ∈ allThreeSidesPentagons n ↔
      V ∈ convexPentagons n ∧
        TouchesLeftSide V ∧ TouchesRightSide V ∧ TouchesBottomSide V := by
  classical
  simp [allThreeSidesPentagons]

@[simp]
lemma mem_bothSidesHexagons {n : ℕ} {V : Finset (NetPoint n)} :
    V ∈ bothSidesHexagons n ↔
      V ∈ convexHexagons n ∧ TouchesLeftSide V ∧ TouchesRightSide V := by
  classical
  simp [bothSidesHexagons]

@[simp]
lemma mem_allThreeSidesHexagons {n : ℕ} {V : Finset (NetPoint n)} :
    V ∈ allThreeSidesHexagons n ↔
      V ∈ convexHexagons n ∧
        TouchesLeftSide V ∧ TouchesRightSide V ∧ TouchesBottomSide V := by
  classical
  simp [allThreeSidesHexagons]

lemma bothSidesPentagonCount_def (n : ℕ) :
    bothSidesPentagonCount n = (bothSidesPentagons n).card := by rfl

lemma bothSidesHexagonCount_def (n : ℕ) :
    bothSidesHexagonCount n = (bothSidesHexagons n).card := by rfl

/-! ### Grid bounding boxes and the 6 directed grid directions -/

/-- The 6 counter-clockwise unit directions along the grid lines of the $n$-triangular net. -/
abbrev GridDir : Type := Fin 6

/-- The unit displacement vector $(\Delta x, \Delta y, \Delta z) \in \mathbb{Z}^3$ of each of the
6 counter-clockwise grid directions in the plane $x + y + z = n$. -/
def gridDirVec : GridDir → ℤ × ℤ × ℤ
  | 0 => (-1, 1, 0)
  | 1 => (-1, 0, 1)
  | 2 => (0, -1, 1)
  | 3 => (1, -1, 0)
  | 4 => (1, 0, -1)
  | 5 => (0, 1, -1)

@[simp] lemma gridDirVec_zero : gridDirVec 0 = (-1, 1, 0) := by rfl
@[simp] lemma gridDirVec_one : gridDirVec 1 = (-1, 0, 1) := by rfl
@[simp] lemma gridDirVec_two : gridDirVec 2 = (0, -1, 1) := by rfl
@[simp] lemma gridDirVec_three : gridDirVec 3 = (1, -1, 0) := by rfl
@[simp] lemma gridDirVec_four : gridDirVec 4 = (1, 0, -1) := by rfl
@[simp] lemma gridDirVec_five : gridDirVec 5 = (0, 1, -1) := by rfl

/-- A grid bounding box in the $n$-triangular net specified by lower and upper grid line bounds
$x_0 \le x_1 \le n$, $y_0 \le y_1 \le n$, and $z_0 \le z_1 \le n$. -/
@[ext]
structure GridBox (n : ℕ) where
  /-- Lower bound on the $x$-coordinate. -/
  x₀ : ℕ
  /-- Upper bound on the $x$-coordinate. -/
  x₁ : ℕ
  /-- Lower bound on the $y$-coordinate. -/
  y₀ : ℕ
  /-- Upper bound on the $y$-coordinate. -/
  y₁ : ℕ
  /-- Lower bound on the $z$-coordinate. -/
  z₀ : ℕ
  /-- Upper bound on the $z$-coordinate. -/
  z₁ : ℕ
  /-- Coordinate interval bounds within $[0, n]$. -/
  hx : x₀ ≤ x₁ ∧ x₁ ≤ n
  /-- Coordinate interval bounds within $[0, n]$. -/
  hy : y₀ ≤ y₁ ∧ y₁ ≤ n
  /-- Coordinate interval bounds within $[0, n]$. -/
  hz : z₀ ≤ z₁ ∧ z₁ ≤ n
  deriving DecidableEq

namespace GridBox

variable {n : ℕ}

/-- Canonical equivalence between `GridBox n` and a subtype of a 6-fold product of `Fin (n + 1)`. -/
def equivFinSubtype (n : ℕ) :
    GridBox n ≃
      { b : (Fin 6 → Fin (n + 1)) //
        (b 0).1 ≤ (b 1).1 ∧ (b 2).1 ≤ (b 3).1 ∧ (b 4).1 ≤ (b 5).1 } where
  toFun B :=
    ⟨![⟨B.x₀, Nat.lt_succ_of_le (B.hx.1.trans B.hx.2)⟩,
       ⟨B.x₁, Nat.lt_succ_of_le B.hx.2⟩,
       ⟨B.y₀, Nat.lt_succ_of_le (B.hy.1.trans B.hy.2)⟩,
       ⟨B.y₁, Nat.lt_succ_of_le B.hy.2⟩,
       ⟨B.z₀, Nat.lt_succ_of_le (B.hz.1.trans B.hz.2)⟩,
       ⟨B.z₁, Nat.lt_succ_of_le B.hz.2⟩],
     ⟨B.hx.1, B.hy.1, B.hz.1⟩⟩
  invFun b :=
    ⟨(b.1 0).1, (b.1 1).1, (b.1 2).1, (b.1 3).1, (b.1 4).1, (b.1 5).1,
     ⟨b.2.1, Nat.le_of_lt_succ (b.1 1).2⟩,
     ⟨b.2.2.1, Nat.le_of_lt_succ (b.1 3).2⟩,
     ⟨b.2.2.2, Nat.le_of_lt_succ (b.1 5).2⟩⟩
  left_inv B := by cases B; rfl
  right_inv b := by
    rcases b with ⟨f, hf⟩
    ext i
    fin_cases i <;> rfl

instance instFintype (n : ℕ) : Fintype (GridBox n) :=
  Fintype.ofEquiv _ (equivFinSubtype n).symm

/-- Signed length of the 6 boundary edges of a grid bounding box along the lines
$z = z_0$, $y = y_1$, $x = x_0$, $z = z_1$, $y = y_0$, and $x = x_1$. -/
def sideLength (B : GridBox n) : GridDir → ℤ
  | 0 => (B.x₁ : ℤ) + B.y₁ + B.z₀ - n
  | 1 => (n : ℤ) - B.x₀ - B.y₁ - B.z₀
  | 2 => (B.x₀ : ℤ) + B.y₁ + B.z₁ - n
  | 3 => (n : ℤ) - B.x₀ - B.y₀ - B.z₁
  | 4 => (B.x₁ : ℤ) + B.y₀ + B.z₁ - n
  | 5 => (n : ℤ) - B.x₁ - B.y₀ - B.z₀

@[simp]
lemma sideLength_zero (B : GridBox n) :
    B.sideLength 0 = (B.x₁ : ℤ) + B.y₁ + B.z₀ - n := by rfl

@[simp]
lemma sideLength_one (B : GridBox n) :
    B.sideLength 1 = (n : ℤ) - B.x₀ - B.y₁ - B.z₀ := by rfl

@[simp]
lemma sideLength_two (B : GridBox n) :
    B.sideLength 2 = (B.x₀ : ℤ) + B.y₁ + B.z₁ - n := by rfl

@[simp]
lemma sideLength_three (B : GridBox n) :
    B.sideLength 3 = (n : ℤ) - B.x₀ - B.y₀ - B.z₁ := by rfl

@[simp]
lemma sideLength_four (B : GridBox n) :
    B.sideLength 4 = (B.x₁ : ℤ) + B.y₀ + B.z₁ - n := by rfl

@[simp]
lemma sideLength_five (B : GridBox n) :
    B.sideLength 5 = (n : ℤ) - B.x₁ - B.y₀ - B.z₀ := by rfl

/-- A grid bounding box defines a convex hexagon if all 6 boundary edge lengths are strictly
positive. -/
def IsHexagonBox (B : GridBox n) : Prop :=
  ∀ d : GridDir, 0 < B.sideLength d

/-- A grid bounding box defines a convex pentagon of orientation `r : GridDir` if the `r`-th
boundary edge degenerates to length `0` (forming the unique acute corner) while the other 5
boundary edge lengths are strictly positive. -/
def IsPentagonBoxOfDir (r : GridDir) (B : GridBox n) : Prop :=
  B.sideLength r = 0 ∧ ∀ d : GridDir, d ≠ r → 0 < B.sideLength d

/-- A grid bounding box defines a convex pentagon if one of its 6 boundary edges has length `0`
and the other 5 have strictly positive length. -/
def IsPentagonBox (B : GridBox n) : Prop :=
  ∃ r : GridDir, B.IsPentagonBoxOfDir r

@[simp]
lemma isHexagonBox_iff (B : GridBox n) :
    B.IsHexagonBox ↔ ∀ d : GridDir, 0 < B.sideLength d := by rfl

@[simp]
lemma isPentagonBoxOfDir_iff (r : GridDir) (B : GridBox n) :
    B.IsPentagonBoxOfDir r ↔
      B.sideLength r = 0 ∧ ∀ d : GridDir, d ≠ r → 0 < B.sideLength d := by rfl

@[simp]
lemma isPentagonBox_iff (B : GridBox n) :
    B.IsPentagonBox ↔ ∃ r : GridDir, B.IsPentagonBoxOfDir r := by rfl

instance instDecidableIsHexagonBox (B : GridBox n) : Decidable B.IsHexagonBox :=
  inferInstanceAs (Decidable (∀ d : GridDir, 0 < B.sideLength d))

instance instDecidableIsPentagonBoxOfDir (r : GridDir) (B : GridBox n) :
    Decidable (B.IsPentagonBoxOfDir r) :=
  inferInstanceAs (Decidable (B.sideLength r = 0 ∧ ∀ d : GridDir, d ≠ r → 0 < B.sideLength d))

instance instDecidableIsPentagonBox (B : GridBox n) : Decidable B.IsPentagonBox :=
  inferInstanceAs (Decidable (∃ r : GridDir, B.IsPentagonBoxOfDir r))

end GridBox

end Papers.arxiv_1012_4058
