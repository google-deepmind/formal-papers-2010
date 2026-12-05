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

import Mathlib.Tactic.Ring

/-!
# Sub-Net Embeddings and Second-Order Inclusion-Exclusion Recurrences

This module formalizes the sub-net inclusion-exclusion recurrences (Equations (2) and (4))
and the boundary difference identities for $f(n) - f(n - 1)$ and $g(n) - g(n - 1)$ in
Jun-Ming Zhu, "The number of convex pentagons and hexagons in an $n$-triangular net"
(`arXiv:1012.4058v1`).

By embedding the $(n - 1)$-triangular sub-nets $A_1 A_n P_{n-1}$ (`y ≥ 1`) and $B_1 P_1 B_n$
(`z ≥ 1`) and their intersection, the $(n - 2)$-triangular sub-net $O' P_1 P_{n-1}$ (`y ≥ 1` and
`z ≥ 1`), into the $n$-triangular net $O A_n B_n$, any convex $m$-gon in $O A_n B_n$ either lies
in at least one of the two $(n - 1)$-triangular sub-nets or has vertices on both $O A_n$ (`z = 0`)
and $O B_n$ (`y = 0`). Inclusion-exclusion yields
$$P(n) = 2 P(n - 1) - P(n - 2) + f(n), \qquad H(n) = 2 H(n - 1) - H(n - 2) + g(n).$$

Similarly, embedding the upper $(n - 1)$-triangular sub-net $O A_{n-1} B_{n-1}$ (`x ≥ 1`) into
$O A_n B_n$ identifies the polygons counted by $f(n)$ (resp. $g(n)$) that do not touch the bottom
edge $A_n B_n$ (`x = 0`) with the polygons counted by $f(n - 1)$ (resp. $g(n - 1)$), yielding that
$f(n) - f(n - 1)$ (resp. $g(n) - g(n - 1)$) counts convex pentagons (resp. hexagons) with vertices
on all three boundary edges $O A_n$, $O B_n$, and $A_n B_n$.

## Main declarations

* `Papers.arxiv_1012_4058.card_convexNetPolygons_add_two`: Inclusion-exclusion recurrence for
  convex $m$-gons in an $(n + 2)$-triangular net.
* `Papers.arxiv_1012_4058.pentagonCount_add_two`,
  `Papers.arxiv_1012_4058.pentagonCount_recurrence`,
  `Papers.arxiv_1012_4058.pentagonCount_diff_recurrence`: Equation (2)
  $P(n) = 2 P(n - 1) - P(n - 2) + f(n)$ and its first-difference form
  $P(n) - P(n - 1) = P(n - 1) - P(n - 2) + f(n)$.
* `Papers.arxiv_1012_4058.hexagonCount_add_two`,
  `Papers.arxiv_1012_4058.hexagonCount_recurrence`,
  `Papers.arxiv_1012_4058.hexagonCount_diff_recurrence`: Equation (4)
  $H(n) = 2 H(n - 1) - H(n - 2) + g(n)$ and its first-difference form.
* `Papers.arxiv_1012_4058.bothSidesPentagonCount_succ`,
  `Papers.arxiv_1012_4058.bothSidesPentagonCount_sub`: The difference $f(n) - f(n - 1)$ equals
  the number of convex pentagons touching all three sides $O A_n$, $O B_n$, and $A_n B_n$.
* `Papers.arxiv_1012_4058.bothSidesHexagonCount_succ`,
  `Papers.arxiv_1012_4058.bothSidesHexagonCount_sub`: The difference $g(n) - g(n - 1)$ equals
  the number of convex hexagons touching all three sides $O A_n$, $O B_n$, and $A_n B_n$.

## Source correspondence

* Section 2, Proof of Theorem 2.1 (`main.tex`, lines 256–277,
  327–332): `pentagonCount_add_two`, `pentagonCount_recurrence`,
  `pentagonCount_diff_recurrence`, `bothSidesPentagonCount_succ`, `bothSidesPentagonCount_sub`.
* Section 3, Proof of Theorem 3.1 (`main.tex`, lines 374–385):
  `hexagonCount_add_two`, `hexagonCount_recurrence`, `hexagonCount_diff_recurrence`,
  `bothSidesHexagonCount_succ`, `bothSidesHexagonCount_sub`.
-/

public section

namespace Papers.arxiv_1012_4058

open Finset NetPoint

/-! ### Geometric invariance under sub-net embeddings -/

/-- Embedding a finite vertex set along an injective net map. -/
private def finsetMapEmbedding {α β : Type*} (e : α ↪ β) : Finset α ↪ Finset β where
  toFun s := s.map e
  inj' := Finset.map_injective e

@[simp]
private lemma finsetMapEmbedding_apply {α β : Type*} (e : α ↪ β) (s : Finset α) :
    finsetMapEmbedding e s = s.map e := by rfl

private lemma isConvexNetPolygon_comp_iff {n n' m : ℕ} (e : NetPoint n ↪ NetPoint n')
    (hseg : ∀ u v : NetPoint n, IsNetSegment (e u) (e v) ↔ IsNetSegment u v)
    (hturn : ∀ u v w : NetPoint n, turnCross (e u) (e v) (e w) = turnCross u v w)
    (p : Polygon (NetPoint n) m) :
    IsConvexNetPolygon ⟨e ∘ p⟩ ↔ IsConvexNetPolygon p := by
  constructor
  · intro hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      exact hp.injective (congrArg e hij)
    · intro i
      exact (hseg (p i) (p (finRotate m i))).mp (hp.edge_segment i)
    · intro i
      have h := hp.strict_turn i
      change 0 < turnCross (e (p i)) (e (p (finRotate m i)))
        (e (p (finRotate m (finRotate m i)))) at h
      rwa [hturn] at h
    · intro i j
      have h := hp.halfplane i j
      change 0 ≤ turnCross (e (p i)) (e (p (finRotate m i))) (e (p j)) at h
      rwa [hturn] at h
  · intro hp
    refine ⟨e.injective.comp hp.injective, ?_, ?_, ?_⟩
    · intro i
      exact (hseg (p i) (p (finRotate m i))).mpr (hp.edge_segment i)
    · intro i
      change 0 < turnCross (e (p i)) (e (p (finRotate m i)))
        (e (p (finRotate m (finRotate m i))))
      rw [hturn]
      exact hp.strict_turn i
    · intro i j
      change 0 ≤ turnCross (e (p i)) (e (p (finRotate m i))) (e (p j))
      rw [hturn]
      exact hp.halfplane i j

private lemma isConvexNetPolygonSet_map_iff {m n n' : ℕ} (e : NetPoint n ↪ NetPoint n')
    (hpoly : ∀ p : Polygon (NetPoint n) m, IsConvexNetPolygon ⟨e ∘ p⟩ ↔ IsConvexNetPolygon p)
    (V : Finset (NetPoint n)) :
    IsConvexNetPolygonSet m n' (V.map e) ↔ IsConvexNetPolygonSet m n V := by
  rw [isConvexNetPolygonSet_def, isConvexNetPolygonSet_def]
  constructor
  · rintro ⟨p', hp', himg⟩
    have hmem : ∀ i : Fin m, p' i ∈ V.map e := by
      intro i
      rw [← himg]
      exact Finset.mem_image_of_mem p' (Finset.mem_univ i)
    let p : Polygon (NetPoint n) m := ⟨fun i ↦ (Finset.mem_map.mp (hmem i)).choose⟩
    have hep : (⟨e ∘ p⟩ : Polygon (NetPoint n') m) = p' := by
      cases p' with
      | mk v' =>
        exact congrArg Polygon.mk (funext fun i ↦ (Finset.mem_map.mp (hmem i)).choose_spec.2)
    have hp : IsConvexNetPolygon p := (hpoly p).mp (hep.symm ▸ hp')
    refine ⟨p, hp, ?_⟩
    apply Finset.map_injective e
    rw [← himg, ← hep]
    ext v
    simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨p i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨e ∘ p⟩, (hpoly p).mpr hp, ?_⟩
    ext v
    simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨p i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩

/-- The embedding `leftSubNetEmbed n` preserves grid segments. -/
@[simp]
theorem isNetSegment_leftSubNetEmbed {n : ℕ} (u v : NetPoint n) :
    IsNetSegment (leftSubNetEmbed n u) (leftSubNetEmbed n v) ↔ IsNetSegment u v := by
  rw [isNetSegment_def, isNetSegment_def, (leftSubNetEmbed n).injective.ne_iff]
  simp only [leftSubNetEmbed_x, leftSubNetEmbed_y, leftSubNetEmbed_z, add_left_inj]

/-- The embedding `rightSubNetEmbed n` preserves grid segments. -/
@[simp]
theorem isNetSegment_rightSubNetEmbed {n : ℕ} (u v : NetPoint n) :
    IsNetSegment (rightSubNetEmbed n u) (rightSubNetEmbed n v) ↔ IsNetSegment u v := by
  rw [isNetSegment_def, isNetSegment_def, (rightSubNetEmbed n).injective.ne_iff]
  simp only [rightSubNetEmbed_x, rightSubNetEmbed_y, rightSubNetEmbed_z, add_left_inj]

/-- The embedding `innerSubNetEmbed n` preserves grid segments. -/
@[simp]
theorem isNetSegment_innerSubNetEmbed {n : ℕ} (u v : NetPoint n) :
    IsNetSegment (innerSubNetEmbed n u) (innerSubNetEmbed n v) ↔ IsNetSegment u v := by
  rw [isNetSegment_def, isNetSegment_def, (innerSubNetEmbed n).injective.ne_iff]
  simp only [innerSubNetEmbed_x, innerSubNetEmbed_y, innerSubNetEmbed_z, add_left_inj]

/-- The embedding `topSubNetEmbed n` preserves grid segments. -/
@[simp]
theorem isNetSegment_topSubNetEmbed {n : ℕ} (u v : NetPoint n) :
    IsNetSegment (topSubNetEmbed n u) (topSubNetEmbed n v) ↔ IsNetSegment u v := by
  rw [isNetSegment_def, isNetSegment_def, (topSubNetEmbed n).injective.ne_iff]
  simp only [topSubNetEmbed_x, topSubNetEmbed_y, topSubNetEmbed_z, add_left_inj]

/-- The embedding `leftSubNetEmbed n` preserves signed triangle area (`turnCross`). -/
@[simp]
theorem turnCross_leftSubNetEmbed {n : ℕ} (u v w : NetPoint n) :
    turnCross (leftSubNetEmbed n u) (leftSubNetEmbed n v) (leftSubNetEmbed n w) =
      turnCross u v w := by
  rw [turnCross_def, turnCross_def]
  simp only [leftSubNetEmbed_y, leftSubNetEmbed_z, Nat.cast_add, Nat.cast_one]
  ring

/-- The embedding `rightSubNetEmbed n` preserves signed triangle area (`turnCross`). -/
@[simp]
theorem turnCross_rightSubNetEmbed {n : ℕ} (u v w : NetPoint n) :
    turnCross (rightSubNetEmbed n u) (rightSubNetEmbed n v) (rightSubNetEmbed n w) =
      turnCross u v w := by
  rw [turnCross_def, turnCross_def]
  simp only [rightSubNetEmbed_y, rightSubNetEmbed_z, Nat.cast_add, Nat.cast_one]
  ring

/-- The embedding `innerSubNetEmbed n` preserves signed triangle area (`turnCross`). -/
@[simp]
theorem turnCross_innerSubNetEmbed {n : ℕ} (u v w : NetPoint n) :
    turnCross (innerSubNetEmbed n u) (innerSubNetEmbed n v) (innerSubNetEmbed n w) =
      turnCross u v w := by
  rw [turnCross_def, turnCross_def]
  simp only [innerSubNetEmbed_y, innerSubNetEmbed_z, Nat.cast_add, Nat.cast_one]
  ring

/-- The embedding `topSubNetEmbed n` preserves signed triangle area (`turnCross`). -/
@[simp]
theorem turnCross_topSubNetEmbed {n : ℕ} (u v w : NetPoint n) :
    turnCross (topSubNetEmbed n u) (topSubNetEmbed n v) (topSubNetEmbed n w) =
      turnCross u v w := by
  rw [turnCross_def, turnCross_def]
  simp only [topSubNetEmbed_y, topSubNetEmbed_z]

/-- The embedding `leftSubNetEmbed n` preserves consecutive edge dot products (`edgeDot`). -/
@[simp]
theorem edgeDot_leftSubNetEmbed {n : ℕ} (u v w : NetPoint n) :
    edgeDot (leftSubNetEmbed n u) (leftSubNetEmbed n v) (leftSubNetEmbed n w) =
      edgeDot u v w := by
  rw [edgeDot_def, edgeDot_def]
  simp only [leftSubNetEmbed_x, leftSubNetEmbed_y, leftSubNetEmbed_z, Nat.cast_add, Nat.cast_one]
  ring

/-- The embedding `rightSubNetEmbed n` preserves consecutive edge dot products (`edgeDot`). -/
@[simp]
theorem edgeDot_rightSubNetEmbed {n : ℕ} (u v w : NetPoint n) :
    edgeDot (rightSubNetEmbed n u) (rightSubNetEmbed n v) (rightSubNetEmbed n w) =
      edgeDot u v w := by
  rw [edgeDot_def, edgeDot_def]
  simp only [rightSubNetEmbed_x, rightSubNetEmbed_y, rightSubNetEmbed_z, Nat.cast_add, Nat.cast_one]
  ring

/-- The embedding `innerSubNetEmbed n` preserves consecutive edge dot products (`edgeDot`). -/
@[simp]
theorem edgeDot_innerSubNetEmbed {n : ℕ} (u v w : NetPoint n) :
    edgeDot (innerSubNetEmbed n u) (innerSubNetEmbed n v) (innerSubNetEmbed n w) =
      edgeDot u v w := by
  rw [edgeDot_def, edgeDot_def]
  simp only [innerSubNetEmbed_x, innerSubNetEmbed_y, innerSubNetEmbed_z, Nat.cast_add,
    Nat.cast_one]
  ring

/-- The embedding `topSubNetEmbed n` preserves consecutive edge dot products (`edgeDot`). -/
@[simp]
theorem edgeDot_topSubNetEmbed {n : ℕ} (u v w : NetPoint n) :
    edgeDot (topSubNetEmbed n u) (topSubNetEmbed n v) (topSubNetEmbed n w) =
      edgeDot u v w := by
  rw [edgeDot_def, edgeDot_def]
  simp only [topSubNetEmbed_x, topSubNetEmbed_y, topSubNetEmbed_z, Nat.cast_add, Nat.cast_one]
  ring

/-- Composition with `leftSubNetEmbed n` preserves convex net polygons. -/
@[simp]
theorem isConvexNetPolygon_comp_leftSubNetEmbed {n m : ℕ} (p : Polygon (NetPoint n) m) :
    IsConvexNetPolygon ⟨leftSubNetEmbed n ∘ p⟩ ↔ IsConvexNetPolygon p :=
  isConvexNetPolygon_comp_iff (leftSubNetEmbed n)
    (fun _ _ ↦ isNetSegment_leftSubNetEmbed _ _)
    (fun _ _ _ ↦ turnCross_leftSubNetEmbed _ _ _) p

/-- Composition with `rightSubNetEmbed n` preserves convex net polygons. -/
@[simp]
theorem isConvexNetPolygon_comp_rightSubNetEmbed {n m : ℕ} (p : Polygon (NetPoint n) m) :
    IsConvexNetPolygon ⟨rightSubNetEmbed n ∘ p⟩ ↔ IsConvexNetPolygon p :=
  isConvexNetPolygon_comp_iff (rightSubNetEmbed n)
    (fun _ _ ↦ isNetSegment_rightSubNetEmbed _ _)
    (fun _ _ _ ↦ turnCross_rightSubNetEmbed _ _ _) p

/-- Composition with `innerSubNetEmbed n` preserves convex net polygons. -/
@[simp]
theorem isConvexNetPolygon_comp_innerSubNetEmbed {n m : ℕ} (p : Polygon (NetPoint n) m) :
    IsConvexNetPolygon ⟨innerSubNetEmbed n ∘ p⟩ ↔ IsConvexNetPolygon p :=
  isConvexNetPolygon_comp_iff (innerSubNetEmbed n)
    (fun _ _ ↦ isNetSegment_innerSubNetEmbed _ _)
    (fun _ _ _ ↦ turnCross_innerSubNetEmbed _ _ _) p

/-- Composition with `topSubNetEmbed n` preserves convex net polygons. -/
@[simp]
theorem isConvexNetPolygon_comp_topSubNetEmbed {n m : ℕ} (p : Polygon (NetPoint n) m) :
    IsConvexNetPolygon ⟨topSubNetEmbed n ∘ p⟩ ↔ IsConvexNetPolygon p :=
  isConvexNetPolygon_comp_iff (topSubNetEmbed n)
    (fun _ _ ↦ isNetSegment_topSubNetEmbed _ _)
    (fun _ _ _ ↦ turnCross_topSubNetEmbed _ _ _) p

/-- Mapping a vertex set by `leftSubNetEmbed n` preserves `IsConvexNetPolygonSet`. -/
@[simp]
theorem isConvexNetPolygonSet_map_leftSubNetEmbed {m n : ℕ} (V : Finset (NetPoint n)) :
    IsConvexNetPolygonSet m (n + 1) (V.map (leftSubNetEmbed n)) ↔ IsConvexNetPolygonSet m n V :=
  isConvexNetPolygonSet_map_iff (leftSubNetEmbed n)
    (fun p ↦ isConvexNetPolygon_comp_leftSubNetEmbed p) V

/-- Mapping a vertex set by `rightSubNetEmbed n` preserves `IsConvexNetPolygonSet`. -/
@[simp]
theorem isConvexNetPolygonSet_map_rightSubNetEmbed {m n : ℕ} (V : Finset (NetPoint n)) :
    IsConvexNetPolygonSet m (n + 1) (V.map (rightSubNetEmbed n)) ↔ IsConvexNetPolygonSet m n V :=
  isConvexNetPolygonSet_map_iff (rightSubNetEmbed n)
    (fun p ↦ isConvexNetPolygon_comp_rightSubNetEmbed p) V

/-- Mapping a vertex set by `innerSubNetEmbed n` preserves `IsConvexNetPolygonSet`. -/
@[simp]
theorem isConvexNetPolygonSet_map_innerSubNetEmbed {m n : ℕ} (V : Finset (NetPoint n)) :
    IsConvexNetPolygonSet m (n + 2) (V.map (innerSubNetEmbed n)) ↔ IsConvexNetPolygonSet m n V :=
  isConvexNetPolygonSet_map_iff (innerSubNetEmbed n)
    (fun p ↦ isConvexNetPolygon_comp_innerSubNetEmbed p) V

/-- Mapping a vertex set by `topSubNetEmbed n` preserves `IsConvexNetPolygonSet`. -/
@[simp]
theorem isConvexNetPolygonSet_map_topSubNetEmbed {m n : ℕ} (V : Finset (NetPoint n)) :
    IsConvexNetPolygonSet m (n + 1) (V.map (topSubNetEmbed n)) ↔ IsConvexNetPolygonSet m n V :=
  isConvexNetPolygonSet_map_iff (topSubNetEmbed n)
    (fun p ↦ isConvexNetPolygon_comp_topSubNetEmbed p) V

/-! ### Characterization of sub-net image sets -/

private lemma exists_leftSubNetEmbed_eq_iff {n : ℕ} (v : NetPoint (n + 1)) :
    (∃ u : NetPoint n, leftSubNetEmbed n u = v) ↔ v.y ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    simp
  · intro hy
    refine ⟨⟨v.x, v.y - 1, v.z, by have := v.sum_eq; omega⟩, ?_⟩
    ext
    · simp
    · simp; omega
    · simp

private lemma exists_rightSubNetEmbed_eq_iff {n : ℕ} (v : NetPoint (n + 1)) :
    (∃ u : NetPoint n, rightSubNetEmbed n u = v) ↔ v.z ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    simp
  · intro hz
    refine ⟨⟨v.x, v.y, v.z - 1, by have := v.sum_eq; omega⟩, ?_⟩
    ext
    · simp
    · simp
    · simp; omega

private lemma exists_innerSubNetEmbed_eq_iff {n : ℕ} (v : NetPoint (n + 2)) :
    (∃ u : NetPoint n, innerSubNetEmbed n u = v) ↔ v.z ≠ 0 ∧ v.y ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    simp
  · rintro ⟨hz, hy⟩
    refine ⟨⟨v.x, v.y - 1, v.z - 1, by have := v.sum_eq; omega⟩, ?_⟩
    ext
    · simp
    · simp; omega
    · simp; omega

private lemma exists_topSubNetEmbed_eq_iff {n : ℕ} (v : NetPoint (n + 1)) :
    (∃ u : NetPoint n, topSubNetEmbed n u = v) ↔ v.x ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    simp
  · intro hx
    refine ⟨⟨v.x - 1, v.y, v.z, by have := v.sum_eq; omega⟩, ?_⟩
    ext
    · simp; omega
    · simp
    · simp

private lemma exists_map_eq_iff {n n' : ℕ}
    (e : NetPoint n ↪ NetPoint n') (P : NetPoint n' → Prop)
    (hP : ∀ v : NetPoint n', (∃ u : NetPoint n, e u = v) ↔ P v) (V : Finset (NetPoint n')) :
    (∃ V₀ : Finset (NetPoint n), V₀.map e = V) ↔ ∀ v ∈ V, P v := by
  constructor
  · rintro ⟨V₀, rfl⟩ v hv
    rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩
    exact (hP (e u)).mp ⟨u, rfl⟩
  · intro hV
    refine ⟨Finset.univ.filter (fun u ↦ e u ∈ V), ?_⟩
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hv
      rcases (hP v).mpr (hV v hv) with ⟨u, rfl⟩
      exact ⟨u, hv, rfl⟩

/-- A convex $m$-gon in the $(n + 1)$-triangular net does not touch the right boundary edge
$O B_{n+1}$ ($y = 0$) if and only if it is the image under `leftSubNetEmbed n` of a convex $m$-gon
in the $n$-triangular sub-net $A_1 A_{n+1} P_n$. -/
theorem mem_convexNetPolygons_not_touchesRightSide_iff {m n : ℕ}
    {V : Finset (NetPoint (n + 1))} :
    V ∈ convexNetPolygons m (n + 1) ∧ ¬ TouchesRightSide V ↔
      ∃ V₀ ∈ convexNetPolygons m n, V₀.map (leftSubNetEmbed n) = V := by
  constructor
  · rintro ⟨hV, hnr⟩
    have hforall : ∀ v ∈ V, v.y ≠ 0 := by
      intro v hv hy
      exact hnr (by rw [touchesRightSide_iff]; exact ⟨v, hv, hy⟩)
    rcases (exists_map_eq_iff (leftSubNetEmbed n) (fun v ↦ v.y ≠ 0)
      exists_leftSubNetEmbed_eq_iff V).mpr hforall with ⟨V₀, rfl⟩
    rw [mem_convexNetPolygons, isConvexNetPolygonSet_map_leftSubNetEmbed] at hV
    exact ⟨V₀, mem_convexNetPolygons.mpr hV, rfl⟩
  · rintro ⟨V₀, hV₀, rfl⟩
    rw [mem_convexNetPolygons] at hV₀ ⊢
    refine ⟨(isConvexNetPolygonSet_map_leftSubNetEmbed V₀).mpr hV₀, ?_⟩
    rw [touchesRightSide_iff]
    rintro ⟨v, hv, hy⟩
    rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩
    simp at hy

/-- A convex $m$-gon in the $(n + 1)$-triangular net does not touch the left boundary edge
$O A_{n+1}$ ($z = 0$) if and only if it is the image under `rightSubNetEmbed n` of a convex $m$-gon
in the $n$-triangular sub-net $B_1 P_1 B_{n+1}$. -/
theorem mem_convexNetPolygons_not_touchesLeftSide_iff {m n : ℕ}
    {V : Finset (NetPoint (n + 1))} :
    V ∈ convexNetPolygons m (n + 1) ∧ ¬ TouchesLeftSide V ↔
      ∃ V₀ ∈ convexNetPolygons m n, V₀.map (rightSubNetEmbed n) = V := by
  constructor
  · rintro ⟨hV, hnl⟩
    have hforall : ∀ v ∈ V, v.z ≠ 0 := by
      intro v hv hz
      exact hnl (by rw [touchesLeftSide_iff]; exact ⟨v, hv, hz⟩)
    rcases (exists_map_eq_iff (rightSubNetEmbed n) (fun v ↦ v.z ≠ 0)
      exists_rightSubNetEmbed_eq_iff V).mpr hforall with ⟨V₀, rfl⟩
    rw [mem_convexNetPolygons, isConvexNetPolygonSet_map_rightSubNetEmbed] at hV
    exact ⟨V₀, mem_convexNetPolygons.mpr hV, rfl⟩
  · rintro ⟨V₀, hV₀, rfl⟩
    rw [mem_convexNetPolygons] at hV₀ ⊢
    refine ⟨(isConvexNetPolygonSet_map_rightSubNetEmbed V₀).mpr hV₀, ?_⟩
    rw [touchesLeftSide_iff]
    rintro ⟨v, hv, hz⟩
    rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩
    simp at hz

/-- A convex $m$-gon in the $(n + 2)$-triangular net touches neither $O A_{n+2}$ ($z = 0$) nor
$O B_{n+2}$ ($y = 0$) if and only if it is the image under `innerSubNetEmbed n` of a convex $m$-gon
in the $n$-triangular sub-net $O' P_1 P_{n+1}$. -/
theorem mem_convexNetPolygons_not_touchesLeft_not_touchesRight_iff {m n : ℕ}
    {V : Finset (NetPoint (n + 2))} :
    V ∈ convexNetPolygons m (n + 2) ∧ ¬ TouchesLeftSide V ∧ ¬ TouchesRightSide V ↔
      ∃ V₀ ∈ convexNetPolygons m n, V₀.map (innerSubNetEmbed n) = V := by
  constructor
  · rintro ⟨hV, hnl, hnr⟩
    have hforall : ∀ v ∈ V, v.z ≠ 0 ∧ v.y ≠ 0 := by
      intro v hv
      refine ⟨fun hz ↦ hnl (by rw [touchesLeftSide_iff]; exact ⟨v, hv, hz⟩),
        fun hy ↦ hnr (by rw [touchesRightSide_iff]; exact ⟨v, hv, hy⟩)⟩
    rcases (exists_map_eq_iff (innerSubNetEmbed n) (fun v ↦ v.z ≠ 0 ∧ v.y ≠ 0)
      exists_innerSubNetEmbed_eq_iff V).mpr hforall with ⟨V₀, rfl⟩
    rw [mem_convexNetPolygons, isConvexNetPolygonSet_map_innerSubNetEmbed] at hV
    exact ⟨V₀, mem_convexNetPolygons.mpr hV, rfl⟩
  · rintro ⟨V₀, hV₀, rfl⟩
    rw [mem_convexNetPolygons] at hV₀ ⊢
    refine ⟨(isConvexNetPolygonSet_map_innerSubNetEmbed V₀).mpr hV₀, ?_, ?_⟩
    · rw [touchesLeftSide_iff]
      rintro ⟨v, hv, hz⟩
      rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩
      simp at hz
    · rw [touchesRightSide_iff]
      rintro ⟨v, hv, hy⟩
      rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩
      simp at hy

private lemma touchesLeftSide_map_topSubNetEmbed {n : ℕ} (V₀ : Finset (NetPoint n)) :
    TouchesLeftSide (V₀.map (topSubNetEmbed n)) ↔ TouchesLeftSide V₀ := by
  simp [touchesLeftSide_iff]

private lemma touchesRightSide_map_topSubNetEmbed {n : ℕ} (V₀ : Finset (NetPoint n)) :
    TouchesRightSide (V₀.map (topSubNetEmbed n)) ↔ TouchesRightSide V₀ := by
  simp [touchesRightSide_iff]

/-- A convex $m$-gon in the $(n + 1)$-triangular net touches both $O A_{n+1}$ and $O B_{n+1}$
without touching the bottom edge $A_{n+1} B_{n+1}$ ($x = 0$) if and only if it is the image under
`topSubNetEmbed n` of a convex $m$-gon in $O A_n B_n$ touching both $O A_n$ and $O B_n$. -/
theorem mem_convexNetPolygons_touchesLeft_touchesRight_not_touchesBottom_iff {m n : ℕ}
    {V : Finset (NetPoint (n + 1))} :
    V ∈ convexNetPolygons m (n + 1) ∧
        TouchesLeftSide V ∧ TouchesRightSide V ∧ ¬ TouchesBottomSide V ↔
      ∃ V₀ ∈ convexNetPolygons m n,
        (TouchesLeftSide V₀ ∧ TouchesRightSide V₀) ∧ V₀.map (topSubNetEmbed n) = V := by
  constructor
  · rintro ⟨hV, hl, hr, hnb⟩
    have hforall : ∀ v ∈ V, v.x ≠ 0 := by
      intro v hv hx
      exact hnb (by rw [touchesBottomSide_iff]; exact ⟨v, hv, hx⟩)
    rcases (exists_map_eq_iff (topSubNetEmbed n) (fun v ↦ v.x ≠ 0)
      exists_topSubNetEmbed_eq_iff V).mpr hforall with ⟨V₀, rfl⟩
    rw [mem_convexNetPolygons, isConvexNetPolygonSet_map_topSubNetEmbed] at hV
    rw [touchesLeftSide_map_topSubNetEmbed] at hl
    rw [touchesRightSide_map_topSubNetEmbed] at hr
    exact ⟨V₀, mem_convexNetPolygons.mpr hV, ⟨hl, hr⟩, rfl⟩
  · rintro ⟨V₀, hV₀, ⟨hl, hr⟩, rfl⟩
    rw [mem_convexNetPolygons] at hV₀ ⊢
    refine ⟨(isConvexNetPolygonSet_map_topSubNetEmbed V₀).mpr hV₀,
      (touchesLeftSide_map_topSubNetEmbed V₀).mpr hl,
      (touchesRightSide_map_topSubNetEmbed V₀).mpr hr, ?_⟩
    rw [touchesBottomSide_iff]
    rintro ⟨v, hv, hx⟩
    rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩
    simp at hx

instance instDecidableTouchesLeftSide {n : ℕ} (V : Finset (NetPoint n)) :
    Decidable (TouchesLeftSide V) :=
  decidable_of_iff (∃ v ∈ V, v.z = 0) (touchesLeftSide_iff V).symm

instance instDecidableTouchesRightSide {n : ℕ} (V : Finset (NetPoint n)) :
    Decidable (TouchesRightSide V) :=
  decidable_of_iff (∃ v ∈ V, v.y = 0) (touchesRightSide_iff V).symm

instance instDecidableTouchesBottomSide {n : ℕ} (V : Finset (NetPoint n)) :
    Decidable (TouchesBottomSide V) :=
  decidable_of_iff (∃ v ∈ V, v.x = 0) (touchesBottomSide_iff V).symm

/-- The number of convex $m$-gons in the $(n + 1)$-triangular net not touching $O B_{n+1}$ equals
the number of convex $m$-gons in the $n$-triangular net. -/
theorem card_filter_not_touchesRightSide_convexNetPolygons (m n : ℕ) :
    ((convexNetPolygons m (n + 1)).filter (fun V ↦ ¬ TouchesRightSide V)).card =
      (convexNetPolygons m n).card := by
  have hEq :
      (convexNetPolygons m (n + 1)).filter (fun V ↦ ¬ TouchesRightSide V) =
        (convexNetPolygons m n).map (finsetMapEmbedding (leftSubNetEmbed n)) := by
    ext V
    simp only [Finset.mem_filter, Finset.mem_map, finsetMapEmbedding_apply]
    exact mem_convexNetPolygons_not_touchesRightSide_iff
  rw [hEq, Finset.card_map]

/-- The number of convex $m$-gons in the $(n + 1)$-triangular net not touching $O A_{n+1}$ equals
the number of convex $m$-gons in the $n$-triangular net. -/
theorem card_filter_not_touchesLeftSide_convexNetPolygons (m n : ℕ) :
    ((convexNetPolygons m (n + 1)).filter (fun V ↦ ¬ TouchesLeftSide V)).card =
      (convexNetPolygons m n).card := by
  have hEq :
      (convexNetPolygons m (n + 1)).filter (fun V ↦ ¬ TouchesLeftSide V) =
        (convexNetPolygons m n).map (finsetMapEmbedding (rightSubNetEmbed n)) := by
    ext V
    simp only [Finset.mem_filter, Finset.mem_map, finsetMapEmbedding_apply]
    exact mem_convexNetPolygons_not_touchesLeftSide_iff
  rw [hEq, Finset.card_map]

/-- The number of convex $m$-gons in the $(n + 2)$-triangular net touching neither $O A_{n+2}$ nor
$O B_{n+2}$ equals the number of convex $m$-gons in the $n$-triangular net. -/
theorem card_filter_not_touchesLeft_not_touchesRight_convexNetPolygons (m n : ℕ) :
    ((convexNetPolygons m (n + 2)).filter
      (fun V ↦ ¬ TouchesLeftSide V ∧ ¬ TouchesRightSide V)).card =
      (convexNetPolygons m n).card := by
  have hEq :
      (convexNetPolygons m (n + 2)).filter
          (fun V ↦ ¬ TouchesLeftSide V ∧ ¬ TouchesRightSide V) =
        (convexNetPolygons m n).map (finsetMapEmbedding (innerSubNetEmbed n)) := by
    ext V
    simp only [Finset.mem_filter, Finset.mem_map, finsetMapEmbedding_apply]
    exact mem_convexNetPolygons_not_touchesLeft_not_touchesRight_iff
  rw [hEq, Finset.card_map]

/-- The number of convex $m$-gons in an $n$-triangular net is monotonically non-decreasing in
$n$. -/
theorem card_convexNetPolygons_le_succ (m n : ℕ) :
    (convexNetPolygons m n).card ≤ (convexNetPolygons m (n + 1)).card := by
  rw [← card_filter_not_touchesRightSide_convexNetPolygons m n]
  exact Finset.card_filter_le _ _

/-! ### Inclusion-exclusion recurrences (Equations (2) and (4)) -/

private lemma card_add_filter_not_and_not {α : Type*} (S : Finset α) (L R : α → Prop)
    [DecidablePred L] [DecidablePred R] :
    S.card + (S.filter (fun x ↦ ¬ L x ∧ ¬ R x)).card =
      (S.filter (fun x ↦ ¬ R x)).card + (S.filter (fun x ↦ ¬ L x)).card +
        (S.filter (fun x ↦ L x ∧ R x)).card := by
  have h1 : S.card = (S.filter R).card + (S.filter (fun x ↦ ¬ R x)).card :=
    (Finset.card_filter_add_card_filter_not R).symm
  have h2 : (S.filter R).card =
      ((S.filter R).filter L).card + ((S.filter R).filter (fun x ↦ ¬ L x)).card :=
    (Finset.card_filter_add_card_filter_not L).symm
  have h3 : (S.filter (fun x ↦ ¬ L x)).card =
      ((S.filter (fun x ↦ ¬ L x)).filter R).card +
        ((S.filter (fun x ↦ ¬ L x)).filter (fun x ↦ ¬ R x)).card :=
    (Finset.card_filter_add_card_filter_not R).symm
  have hRL : (S.filter R).filter L = S.filter (fun x ↦ L x ∧ R x) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hx, hR⟩, hL⟩ ↦ ⟨hx, hL, hR⟩, fun ⟨hx, hL, hR⟩ ↦ ⟨⟨hx, hR⟩, hL⟩⟩
  have hRnL : (S.filter R).filter (fun x ↦ ¬ L x) =
      (S.filter (fun x ↦ ¬ L x)).filter R := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hx, hR⟩, hnL⟩ ↦ ⟨⟨hx, hnL⟩, hR⟩, fun ⟨⟨hx, hnL⟩, hR⟩ ↦ ⟨⟨hx, hR⟩, hnL⟩⟩
  have hnLnR : (S.filter (fun x ↦ ¬ L x)).filter (fun x ↦ ¬ R x) =
      S.filter (fun x ↦ ¬ L x ∧ ¬ R x) := by
    ext x
    simp only [Finset.mem_filter, and_assoc]
  rw [hRL, hRnL] at h2
  rw [hnLnR] at h3
  omega

/-- Second-order inclusion-exclusion identity for convex $m$-gons in an $(n + 2)$-triangular net:
splitting polygons according to whether they lie in the left $(n + 1)$-sub-net, the right
$(n + 1)$-sub-net, their intersection $n$-sub-net, or touch both $O A_{n+2}$ and $O B_{n+2}$. -/
theorem card_convexNetPolygons_add_two (m n : ℕ) :
    (convexNetPolygons m (n + 2)).card + (convexNetPolygons m n).card =
      2 * (convexNetPolygons m (n + 1)).card +
        ((convexNetPolygons m (n + 2)).filter
          (fun V ↦ TouchesLeftSide V ∧ TouchesRightSide V)).card := by
  have hIE := card_add_filter_not_and_not (convexNetPolygons m (n + 2))
    TouchesLeftSide TouchesRightSide
  rw [card_filter_not_touchesLeft_not_touchesRight_convexNetPolygons m n,
    card_filter_not_touchesRightSide_convexNetPolygons m (n + 1),
    card_filter_not_touchesLeftSide_convexNetPolygons m (n + 1)] at hIE
  omega

private lemma convexPentagons_eq (n : ℕ) : convexPentagons n = convexNetPolygons 5 n := by
  ext V
  rw [mem_convexPentagons, mem_convexNetPolygons]

private lemma convexHexagons_eq (n : ℕ) : convexHexagons n = convexNetPolygons 6 n := by
  ext V
  rw [mem_convexHexagons, mem_convexNetPolygons]

private lemma bothSidesPentagons_eq (n : ℕ) :
    bothSidesPentagons n =
      (convexNetPolygons 5 n).filter (fun V ↦ TouchesLeftSide V ∧ TouchesRightSide V) := by
  ext V
  rw [mem_bothSidesPentagons, Finset.mem_filter, convexPentagons_eq]

private lemma bothSidesHexagons_eq (n : ℕ) :
    bothSidesHexagons n =
      (convexNetPolygons 6 n).filter (fun V ↦ TouchesLeftSide V ∧ TouchesRightSide V) := by
  ext V
  rw [mem_bothSidesHexagons, Finset.mem_filter, convexHexagons_eq]

private lemma allThreeSidesPentagons_eq (n : ℕ) :
    allThreeSidesPentagons n =
      (convexNetPolygons 5 n).filter
        (fun V ↦ TouchesLeftSide V ∧ TouchesRightSide V ∧ TouchesBottomSide V) := by
  ext V
  rw [mem_allThreeSidesPentagons, Finset.mem_filter, convexPentagons_eq]

private lemma allThreeSidesHexagons_eq (n : ℕ) :
    allThreeSidesHexagons n =
      (convexNetPolygons 6 n).filter
        (fun V ↦ TouchesLeftSide V ∧ TouchesRightSide V ∧ TouchesBottomSide V) := by
  ext V
  rw [mem_allThreeSidesHexagons, Finset.mem_filter, convexHexagons_eq]

/-- Additive form of Equation (2):
$P(n + 2) + P(n) = 2 P(n + 1) + f(n + 2)$ (`main.tex`,
lines 256–267). -/
theorem pentagonCount_add_two (n : ℕ) :
    pentagonCount (n + 2) + pentagonCount n =
      2 * pentagonCount (n + 1) + bothSidesPentagonCount (n + 2) := by
  simp only [pentagonCount_def, convexPentagons_eq, bothSidesPentagonCount_def,
    bothSidesPentagons_eq]
  exact card_convexNetPolygons_add_two 5 n

/-- The number $P(n)$ of convex pentagons in an $n$-triangular net is non-decreasing in $n$. -/
theorem pentagonCount_le_succ (n : ℕ) : pentagonCount n ≤ pentagonCount (n + 1) := by
  simp only [pentagonCount_def, convexPentagons_eq]
  exact card_convexNetPolygons_le_succ 5 n

/-- The first difference $P(n + 1) - P(n)$ is non-decreasing in $n$. -/
theorem pentagonCount_sub_le (n : ℕ) :
    pentagonCount (n + 1) - pentagonCount n ≤ pentagonCount (n + 2) - pentagonCount (n + 1) := by
  have hadd := pentagonCount_add_two n
  have hle := pentagonCount_le_succ n
  omega

/-- Equation (2): for $n \ge 2$,
$P(n) = 2 P(n - 1) - P(n - 2) + f(n)$ (`main.tex`, lines 265–267). -/
theorem pentagonCount_recurrence {n : ℕ} (hn : 2 ≤ n) :
    pentagonCount n = 2 * pentagonCount (n - 1) - pentagonCount (n - 2) +
      bothSidesPentagonCount n := by
  have hadd := pentagonCount_add_two (n - 2)
  have hle := pentagonCount_le_succ (n - 2)
  have h1 : n - 2 + 2 = n := by omega
  have h2 : n - 2 + 1 = n - 1 := by omega
  rw [h1, h2] at hadd
  rw [h2] at hle
  omega

/-- First-difference form of Equation (2): for $n \ge 2$,
$P(n) - P(n - 1) = (P(n - 1) - P(n - 2)) + f(n)$ (`main.tex`,
line 327). -/
theorem pentagonCount_diff_recurrence {n : ℕ} (hn : 2 ≤ n) :
    pentagonCount n - pentagonCount (n - 1) =
      (pentagonCount (n - 1) - pentagonCount (n - 2)) + bothSidesPentagonCount n := by
  have hadd := pentagonCount_add_two (n - 2)
  have hle1 := pentagonCount_le_succ (n - 2)
  have hle2 := pentagonCount_le_succ (n - 1)
  have h1 : n - 2 + 2 = n := by omega
  have h2 : n - 2 + 1 = n - 1 := by omega
  have h3 : n - 1 + 1 = n := by omega
  rw [h1, h2] at hadd
  rw [h2] at hle1
  rw [h3] at hle2
  omega

/-- Additive form of Equation (4):
$H(n + 2) + H(n) = 2 H(n + 1) + g(n + 2)$ (`main.tex`,
lines 374–380). -/
theorem hexagonCount_add_two (n : ℕ) :
    hexagonCount (n + 2) + hexagonCount n =
      2 * hexagonCount (n + 1) + bothSidesHexagonCount (n + 2) := by
  simp only [hexagonCount_def, convexHexagons_eq, bothSidesHexagonCount_def,
    bothSidesHexagons_eq]
  exact card_convexNetPolygons_add_two 6 n

/-- The number $H(n)$ of convex hexagons in an $n$-triangular net is non-decreasing in $n$. -/
theorem hexagonCount_le_succ (n : ℕ) : hexagonCount n ≤ hexagonCount (n + 1) := by
  simp only [hexagonCount_def, convexHexagons_eq]
  exact card_convexNetPolygons_le_succ 6 n

/-- The first difference $H(n + 1) - H(n)$ is non-decreasing in $n$. -/
theorem hexagonCount_sub_le (n : ℕ) :
    hexagonCount (n + 1) - hexagonCount n ≤ hexagonCount (n + 2) - hexagonCount (n + 1) := by
  have hadd := hexagonCount_add_two n
  have hle := hexagonCount_le_succ n
  omega

/-- Equation (4): for $n \ge 2$,
$H(n) = 2 H(n - 1) - H(n - 2) + g(n)$ (`main.tex`, lines 375–377). -/
theorem hexagonCount_recurrence {n : ℕ} (hn : 2 ≤ n) :
    hexagonCount n = 2 * hexagonCount (n - 1) - hexagonCount (n - 2) +
      bothSidesHexagonCount n := by
  have hadd := hexagonCount_add_two (n - 2)
  have hle := hexagonCount_le_succ (n - 2)
  have h1 : n - 2 + 2 = n := by omega
  have h2 : n - 2 + 1 = n - 1 := by omega
  rw [h1, h2] at hadd
  rw [h2] at hle
  omega

/-- First-difference form of Equation (4): for $n \ge 2$,
$H(n) - H(n - 1) = (H(n - 1) - H(n - 2)) + g(n)$ (`main.tex`,
lines 375–385). -/
theorem hexagonCount_diff_recurrence {n : ℕ} (hn : 2 ≤ n) :
    hexagonCount n - hexagonCount (n - 1) =
      (hexagonCount (n - 1) - hexagonCount (n - 2)) + bothSidesHexagonCount n := by
  have hadd := hexagonCount_add_two (n - 2)
  have hle1 := hexagonCount_le_succ (n - 2)
  have hle2 := hexagonCount_le_succ (n - 1)
  have h1 : n - 2 + 2 = n := by omega
  have h2 : n - 2 + 1 = n - 1 := by omega
  have h3 : n - 1 + 1 = n := by omega
  rw [h1, h2] at hadd
  rw [h2] at hle1
  rw [h3] at hle2
  omega

/-! ### Boundary difference equations for $f(n) - f(n - 1)$ and $g(n) - g(n - 1)$ -/

private lemma card_filter_touchesLeft_touchesRight_succ (m n : ℕ) :
    ((convexNetPolygons m (n + 1)).filter
        (fun V ↦ TouchesLeftSide V ∧ TouchesRightSide V)).card =
      ((convexNetPolygons m n).filter
        (fun V ↦ TouchesLeftSide V ∧ TouchesRightSide V)).card +
      ((convexNetPolygons m (n + 1)).filter
        (fun V ↦ TouchesLeftSide V ∧ TouchesRightSide V ∧ TouchesBottomSide V)).card := by
  let S := (convexNetPolygons m (n + 1)).filter
    (fun V ↦ TouchesLeftSide V ∧ TouchesRightSide V)
  have hsplit : S.card =
      (S.filter TouchesBottomSide).card +
        (S.filter (fun V ↦ ¬ TouchesBottomSide V)).card :=
    (Finset.card_filter_add_card_filter_not TouchesBottomSide).symm
  have hnot :
      S.filter (fun V ↦ ¬ TouchesBottomSide V) =
        ((convexNetPolygons m n).filter
          (fun V ↦ TouchesLeftSide V ∧ TouchesRightSide V)).map
          (finsetMapEmbedding (topSubNetEmbed n)) := by
    ext V
    simp only [S, Finset.mem_filter, Finset.mem_map, finsetMapEmbedding_apply]
    rw [and_assoc, and_assoc, mem_convexNetPolygons_touchesLeft_touchesRight_not_touchesBottom_iff]
    constructor
    · rintro ⟨V₀, hV₀, ⟨hl, hr⟩, rfl⟩
      exact ⟨V₀, ⟨hV₀, hl, hr⟩, rfl⟩
    · rintro ⟨V₀, ⟨hV₀, hl, hr⟩, rfl⟩
      exact ⟨V₀, hV₀, ⟨hl, hr⟩, rfl⟩
  have hbot :
      S.filter TouchesBottomSide =
        (convexNetPolygons m (n + 1)).filter
          (fun V ↦ TouchesLeftSide V ∧ TouchesRightSide V ∧ TouchesBottomSide V) := by
    ext V
    simp only [S, Finset.mem_filter, and_assoc]
  rw [hnot, Finset.card_map, hbot] at hsplit
  change S.card = _
  omega

/-- The count $f(n + 1)$ of convex pentagons touching both $O A_{n+1}$ and $O B_{n+1}$ equals
$f(n)$ plus the number of convex pentagons touching all three sides $O A_{n+1}$, $O B_{n+1}$, and
$A_{n+1} B_{n+1}$ (`main.tex`, lines 272–277). -/
theorem bothSidesPentagonCount_succ (n : ℕ) :
    bothSidesPentagonCount (n + 1) =
      bothSidesPentagonCount n + (allThreeSidesPentagons (n + 1)).card := by
  simp only [bothSidesPentagonCount_def, bothSidesPentagons_eq, allThreeSidesPentagons_eq]
  exact card_filter_touchesLeft_touchesRight_succ 5 n

/-- The boundary pentagon count $f(n)$ is non-decreasing in $n$. -/
theorem bothSidesPentagonCount_le_succ (n : ℕ) :
    bothSidesPentagonCount n ≤ bothSidesPentagonCount (n + 1) := by
  have h := bothSidesPentagonCount_succ n
  omega

/-- For $n \ge 1$, $f(n) - f(n - 1)$ equals the number of convex pentagons in the $n$-triangular
net having vertices on all three boundary edges $O A_n$, $O B_n$, and $A_n B_n$
(`main.tex`, lines 272–277). -/
theorem bothSidesPentagonCount_sub {n : ℕ} (hn : 1 ≤ n) :
    bothSidesPentagonCount n - bothSidesPentagonCount (n - 1) =
      (allThreeSidesPentagons n).card := by
  have h := bothSidesPentagonCount_succ (n - 1)
  have h1 : n - 1 + 1 = n := by omega
  rw [h1] at h
  omega

/-- The count $g(n + 1)$ of convex hexagons touching both $O A_{n+1}$ and $O B_{n+1}$ equals
$g(n)$ plus the number of convex hexagons touching all three sides $O A_{n+1}$, $O B_{n+1}$, and
$A_{n+1} B_{n+1}$ (`main.tex`, lines 378–389). -/
theorem bothSidesHexagonCount_succ (n : ℕ) :
    bothSidesHexagonCount (n + 1) =
      bothSidesHexagonCount n + (allThreeSidesHexagons (n + 1)).card := by
  simp only [bothSidesHexagonCount_def, bothSidesHexagons_eq, allThreeSidesHexagons_eq]
  exact card_filter_touchesLeft_touchesRight_succ 6 n

/-- The boundary hexagon count $g(n)$ is non-decreasing in $n$. -/
theorem bothSidesHexagonCount_le_succ (n : ℕ) :
    bothSidesHexagonCount n ≤ bothSidesHexagonCount (n + 1) := by
  have h := bothSidesHexagonCount_succ n
  omega

/-- For $n \ge 1$, $g(n) - g(n - 1)$ equals the number of convex hexagons in the $n$-triangular
net having vertices on all three boundary edges $O A_n$, $O B_n$, and $A_n B_n$
(`main.tex`, lines 378–389). -/
theorem bothSidesHexagonCount_sub {n : ℕ} (hn : 1 ≤ n) :
    bothSidesHexagonCount n - bothSidesHexagonCount (n - 1) =
      (allThreeSidesHexagons n).card := by
  have h := bothSidesHexagonCount_succ (n - 1)
  have h1 : n - 1 + 1 = n := by omega
  rw [h1] at h
  omega

end Papers.arxiv_1012_4058
