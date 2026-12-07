module

public import PaperLib.Geometry.Hyperbolic.ComplexHyperbolic.PicardModular
public import Papers.arxiv_1006_3331.Stabilizers

/-!
# Cone-Polygons, Star-Convexity, and Spinal-Sphere Covering for `d = 11`

This module formalizes Section 5.3 of Zhao (`arXiv:1006.3331v2`) for the Euclidean Picard modular
group $\Gamma_{11} = \mathrm{PU}(2, 1; \mathcal{O}_{11})$: closed polygonal chains, cones, and
cone-polygons $\mathbb{D}_v(X)$ with star-convexity properties; the covering of the fundamental
prism $\mathbf{\Sigma}_{11}$ by ten open spinal balls via exact integer arithmetic over
$\frac{1}{4}(\mathbb{Z} \oplus \mathbb{Z} i\sqrt{11} \oplus \mathbb{Z}\sqrt{11})$ and three
tetrahedral subdivision trees; and exact Heisenberg coordinate equations and counterexample
witnesses for the translated spinal spheres.

## Main declarations

- **Cone-polygons and star-convexity**: `Papers.arxiv_1006_3331.closedPolygonalChain`,
  `Papers.arxiv_1006_3331.coneOver`, `Papers.arxiv_1006_3331.conePolygon`,
  `Papers.arxiv_1006_3331.starConvex_coneOver`,
  `Papers.arxiv_1006_3331.starConvex_conePolygon`,
  `Papers.arxiv_1006_3331.conePolygon_subset_of_convex`,
  `Papers.arxiv_1006_3331.starConvex_iUnion_of_common_mem`.
- **Spinal-sphere covering of $\mathbf{\Sigma}_{11}$**:
  `Papers.arxiv_1006_3331.prismSigma11_subset_spinalCover11`,
  `Papers.arxiv_1006_3331.spinalCover11Generators`,
  `Papers.arxiv_1006_3331.prismSigma11_subset_iUnion_openSpinalInterior`.
- **Translated spinal-sphere equations and discrepancy witnesses**:
  `Papers.arxiv_1006_3331.mem_tHeis11_smul_spinalSphere_iff`,
  `Papers.arxiv_1006_3331.mem_r3Heis11_smul_spinalSphere_iff`,
  `Papers.arxiv_1006_3331.mem_r3Heis11_inv_smul_spinalSphere_iff`,
  `Papers.arxiv_1006_3331.tHeis11_spinalSphere_counterexample`,
  `Papers.arxiv_1006_3331.r3Heis11_spinalSphere_counterexample`,
  `Papers.arxiv_1006_3331.r3Heis11_inv_spinalSphere_counterexample`.

## Source correspondence

- Section 5.3, Definition 5.3, and Proposition 5.4 (`arXiv:1006.3331v2`,
  `generators-version.tex`, lines 859–999): cone-polygons
  $\mathbb{D}_v(X)$, star-convexity of unions of open spinal interiors with common points, and
  covering of $\mathbf{\Sigma}_{11}$ by ten open spinal balls.

## Formalization Notes

- In `generators-version.tex` (Section 5.3, lines 864–872, `arXiv:1006.3331v2`), the displayed
  Heisenberg coordinate equations for the nine translated spinal spheres write `= 4` on the
  right-hand side in place of $r^2 = 2$ (compare Equation (5.1) on line 644); in addition, line 864
  for $T^{(11)}(\mathcal{S}_0)$ includes an extraneous $+2i\,\mathrm{Im}\,\zeta$ term, and lines
  868–869 for $R_3^{(11)}(\mathcal{S}_0)$ and $(R_3^{(11)})^{-1}(\mathcal{S}_0)$ write
  $-2i\,\mathrm{Im}(\overline{\omega}_{11}\zeta)$ in place of
  $+2i\,\mathrm{Im}(\overline{\omega}_{11}\zeta)$. Repaired coordinate characterizations are proved
  in `mem_tHeis11_smul_spinalSphere_iff`, `mem_r3Heis11_smul_spinalSphere_iff`, and
  `mem_r3Heis11_inv_smul_spinalSphere_iff`, with explicit counterexample points in
  `tHeis11_spinalSphere_counterexample`, `r3Heis11_spinalSphere_counterexample`, and
  `r3Heis11_inv_spinalSphere_counterexample`; Proposition 5.4 (`prismSigma11_subset_spinalCover11`)
  itself holds as stated.
-/

@[expose] public section

namespace Papers.arxiv_1006_3331

open PaperLib PaperLib.ComplexHyperbolic
open scoped ComplexConjugate Pointwise

/-! ### 1. Cone-Polygons and Star-Convexity -/

section ConePolygons

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Closed polygonal chain in a real vector space `V` formed by the closed line segments joining
consecutive vertices `pts i` and `pts ((i + 1) mod n)`. -/
def closedPolygonalChain {n : ℕ} (pts : Fin n → V) : Set V :=
  ⋃ i : Fin n, segment ℝ (pts i) (pts ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩)

theorem closedPolygonalChain_def {n : ℕ} (pts : Fin n → V) :
    closedPolygonalChain pts =
      ⋃ i : Fin n, segment ℝ (pts i) (pts ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩) := rfl

@[simp, grind =] theorem mem_closedPolygonalChain_iff {n : ℕ} {pts : Fin n → V} {x : V} :
    x ∈ closedPolygonalChain pts ↔
      ∃ i : Fin n, x ∈ segment ℝ (pts i) (pts ⟨(i.val + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩) := by
  rw [closedPolygonalChain_def, Set.mem_iUnion]

/-- Cone over a subset `X ⊆ V` with apex `v : V`, defined as the union of all closed line segments
from `v` to points of `X`. -/
def coneOver (v : V) (X : Set V) : Set V := ⋃ x ∈ X, segment ℝ v x

theorem coneOver_def (v : V) (X : Set V) : coneOver v X = ⋃ x ∈ X, segment ℝ v x := rfl

@[simp, grind =] theorem mem_coneOver_iff {v : V} {X : Set V} {y : V} :
    y ∈ coneOver v X ↔ ∃ x ∈ X, y ∈ segment ℝ v x := by simp [coneOver_def]

/-- Cone-polygon $\mathbb{D}_v(X)$ with apex `v : V` over the closed polygonal chain determined by
`pts : Fin n → V`. -/
def conePolygon {n : ℕ} (v : V) (pts : Fin n → V) : Set V := coneOver v (closedPolygonalChain pts)

theorem conePolygon_def {n : ℕ} (v : V) (pts : Fin n → V) :
    conePolygon v pts = coneOver v (closedPolygonalChain pts) := rfl

@[simp, grind =] theorem mem_conePolygon_iff {n : ℕ} {v : V} {pts : Fin n → V} {y : V} :
    y ∈ conePolygon v pts ↔ ∃ x ∈ closedPolygonalChain pts, y ∈ segment ℝ v x := mem_coneOver_iff

/-- Every cone `coneOver v X` is star-convex about its apex `v`. -/
theorem starConvex_coneOver (v : V) (X : Set V) : StarConvex ℝ v (coneOver v X) :=
  starConvex_iUnion₂ fun x _ ↦ (convex_segment v x).starConvex (left_mem_segment ℝ v x)

/-- Every cone-polygon `conePolygon v pts` is star-convex about its apex `v`. -/
theorem starConvex_conePolygon {n : ℕ} (v : V) (pts : Fin n → V) :
    StarConvex ℝ v (conePolygon v pts) :=
  starConvex_coneOver v (closedPolygonalChain pts)

/-- If a convex set `C` contains the apex `v` and every vertex `pts i`, then `C` contains the entire
cone-polygon `conePolygon v pts`. -/
theorem conePolygon_subset_of_convex {n : ℕ} {v : V} {pts : Fin n → V} {C : Set V}
    (hC : Convex ℝ C) (hv : v ∈ C) (hpts : ∀ i, pts i ∈ C) : conePolygon v pts ⊆ C := fun _ hy ↦ by
  obtain ⟨x, hx, hyv⟩ := mem_conePolygon_iff.mp hy
  obtain ⟨i, hxi⟩ := mem_closedPolygonalChain_iff.mp hx
  exact hC.segment_subset hv (hC.segment_subset (hpts i) (hpts _) hxi) hyv

/-- Any union of convex sets whose intersection contains a common point `q` is star-convex about
`q`. -/
theorem starConvex_iUnion_of_common_mem {ι : Type*} {U : ι → Set V} {q : V}
    (hconv : ∀ i, Convex ℝ (U i)) (hq : q ∈ ⋂ i, U i) : StarConvex ℝ q (⋃ i, U i) :=
  starConvex_iUnion fun i ↦ (hconv i).starConvex (Set.mem_iInter.mp hq i)

end ConePolygons

/-! ### 2. Translated Spinal Balls and Centers for `d = 11` -/

section SpinalBalls11

private lemma smul_openCyganBall (S : IsomHeisenberg) (c : Heisenberg) (r : ℝ) :
    S • openCyganBall c r = openCyganBall (S • c) r := by
  ext p; rw [Set.mem_smul_set_iff_inv_smul_mem, mem_openCyganBall_iff, mem_openCyganBall_iff,
    ← cyganDist_smul S c (S⁻¹ • p), smul_inv_smul]

private lemma I0_center_radius :
    U21.mat I0 2 0 ≠ 0 ∧ isometricCenter I0 = ⟨0, 0⟩ ∧ isometricRadius I0 = Real.sqrt 2 :=
  ⟨show (1 : ℂ) ≠ 0 from one_ne_zero,
   by rw [isometricCenter_def]
      change (⟨star (0 : ℂ) / star (1 : ℂ), 2 * (star (0 : ℂ) / star (1 : ℂ)).im⟩ : Heisenberg) = _
      simp,
   by rw [isometricRadius_def]; change √(2 / ‖(1 : ℂ)‖) = Real.sqrt 2; simp⟩

private lemma openSpinalInterior_mk_I0_eq :
    openSpinalInterior (PU21.mk I0) = openCyganBall ⟨0, 0⟩ (Real.sqrt 2) := by
  obtain ⟨h20, hc, hr⟩ := I0_center_radius
  rw [openSpinalInterior_eq_openCyganBall rfl h20, hc, hr]

private lemma tHeis11_inv_smul (p : Heisenberg) :
    tHeis11⁻¹ • p = ⟨p.zeta, p.t - 2 * Real.sqrt 11⟩ := by
  rw [inv_smul_eq_iff, tHeis11_smul]; exact Heisenberg.ext rfl (by dsimp only; ring)

private lemma r2Heis11_inv_eq : r2Heis11⁻¹ = tHeis11⁻¹ * r2Heis11 :=
  inv_eq_of_mul_eq_one_left (by rw [mul_assoc, ← sq, r2Heis11_sq_eq_T_11, inv_mul_cancel])

private lemma r3Heis11_inv_eq : r3Heis11⁻¹ = tHeis11⁻¹ * r3Heis11 :=
  inv_eq_of_mul_eq_one_left (by rw [mul_assoc, ← sq, r3Heis11_sq_eq_T_11, inv_mul_cancel])

private def balls11 : Fin 10 → ℤ × ℤ × ℤ × ℕ
  | 0 => (0, 0, 0, 4) | 1 => (0, 0, 8, 4) | 2 => (4, 0, 4, 4) | 3 => (4, 0, -4, 4)
  | 4 => (2, 2, 4, 4) | 5 => (2, 2, -4, 4) | 6 => (2, -2, -4, 4) | 7 => (2, -2, 4, 4)
  | 8 => (-4, 0, 4, 4) | 9 => (-2, 2, 4, 4)

private noncomputable def ballCenter11 (idx : Fin 10) : Heisenberg :=
  let b := balls11 idx
  ⟨((b.1 : ℝ) + (b.2.1 : ℝ) * Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)) / 4,
    (b.2.2.1 : ℝ) * Real.sqrt 11 / 4⟩

private noncomputable def ballSet11 (idx : Fin 10) : Set (ℂ × ℝ) :=
  { p : ℂ × ℝ | (⟨p.1, p.2⟩ : Heisenberg) ∈ openCyganBall (ballCenter11 idx) (Real.sqrt 2) }

private def ballPred11 (idx : Fin 10) (den : ℕ) (p : ℤ × ℤ × ℤ) : Bool :=
  let b := balls11 idx; checkCyganBallGrid 11 b.1 b.2.1 b.2.2.1 b.2.2.2 den p

private lemma r3Heis11_mul_r2Heis11_smul_origin :
    (r3Heis11 * r2Heis11) • (⟨0, 0⟩ : Heisenberg) = ballCenter11 9 := by
  rw [mul_smul, r2Heis11_smul, r3Heis11_smul]
  refine Heisenberg.ext (by dsimp only [ballCenter11, balls11]; rw [omega11_def]; push_cast; ring)
    ?_
  dsimp only [ballCenter11, balls11]
  simp only [neg_zero, zero_add, mul_zero, Complex.zero_im, mul_one, Complex.star_def,
    Complex.conj_im, omega11_im]; push_cast; ring

private lemma ballCenter11_eq_smul :
    ballCenter11 0 = ⟨0, 0⟩ ∧ ballCenter11 1 = tHeis11 • ⟨0, 0⟩ ∧
    ballCenter11 2 = r2Heis11 • ⟨0, 0⟩ ∧ ballCenter11 3 = r2Heis11⁻¹ • ⟨0, 0⟩ ∧
    ballCenter11 4 = r3Heis11 • ⟨0, 0⟩ ∧ ballCenter11 5 = r3Heis11⁻¹ • ⟨0, 0⟩ ∧
    ballCenter11 6 = (r1Heis11 * r3Heis11⁻¹ * r2Heis11) • ⟨0, 0⟩ ∧
    ballCenter11 7 = (r1Heis11 * r3Heis11 * r2Heis11) • ⟨0, 0⟩ ∧
    ballCenter11 8 = (r1Heis11 * r2Heis11) • ⟨0, 0⟩ ∧
    ballCenter11 9 = (r3Heis11 * r2Heis11) • ⟨0, 0⟩ := by
  refine ⟨Heisenberg.ext (by dsimp [ballCenter11, balls11]; norm_num)
      (by dsimp [ballCenter11, balls11]; norm_num), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    r3Heis11_mul_r2Heis11_smul_origin.symm⟩
  · rw [tHeis11_smul]; apply Heisenberg.ext <;> (dsimp [ballCenter11, balls11]; push_cast; ring)
  · rw [r2Heis11_smul]
    exact Heisenberg.ext (by dsimp [ballCenter11, balls11]; norm_num)
      (by simp [ballCenter11, balls11])
  · rw [r2Heis11_inv_eq, mul_smul, r2Heis11_smul, tHeis11_inv_smul]
    refine Heisenberg.ext (by dsimp [ballCenter11, balls11]; norm_num) ?_
    dsimp [ballCenter11, balls11]; simp only [mul_zero, add_zero, zero_add]; push_cast; ring
  · rw [r3Heis11_smul]
    exact Heisenberg.ext (by dsimp [ballCenter11, balls11]; rw [omega11_def]; push_cast; ring)
      (by simp [ballCenter11, balls11])
  · rw [r3Heis11_inv_eq, mul_smul, r3Heis11_smul, tHeis11_inv_smul]
    refine Heisenberg.ext (by dsimp [ballCenter11, balls11]; rw [omega11_def]; push_cast; ring) ?_
    dsimp [ballCenter11, balls11]
    simp only [mul_zero, Complex.zero_im, zero_add]; push_cast; ring
  · rw [r3Heis11_inv_eq, mul_assoc r1Heis11, mul_assoc, mul_smul, mul_smul,
      r3Heis11_mul_r2Heis11_smul_origin, tHeis11_inv_smul, r1Heis11_smul]
    apply Heisenberg.ext <;> (dsimp [ballCenter11, balls11]; push_cast; ring)
  · rw [mul_assoc, mul_smul, r3Heis11_mul_r2Heis11_smul_origin, r1Heis11_smul]
    exact Heisenberg.ext (by dsimp [ballCenter11, balls11]; push_cast; ring) rfl
  · rw [mul_smul, r2Heis11_smul, r1Heis11_smul]
    exact Heisenberg.ext (by dsimp [ballCenter11, balls11]; norm_num)
      (by simp [ballCenter11, balls11])

end SpinalBalls11

/-! ### 3. Subdivision Certificate Trees and Covering of `prismSigma11` -/

section SpinalCover11

private def prismTree11A : Convex.TetTree 10 :=
  .split 0 3 1 1 (.split 0 2 1 2 (.split 0 3 1 1 (.split 0 3 1 1 (.split 0 2 1 1 (.split 0 1 1 1
    (.split 0 3 1 1 (.split 0 2 1 1 (.split 0 1 1 1 (.leaf 6) (.leaf 3)) (.leaf 3)) (.leaf 3))
    (.split 1 3 1 1 (.split 1 2 1 1 (.split 0 1 1 1 (.split 0 3 1 1 (.split 0 2 1 1 (.split 0 1 1
    1 (.leaf 3) (.split 1 3 1 1 (.split 1 2 1 1 (.split 0 1 1 1 (.leaf 3) (.split 1 3 1 1 (.leaf
    5) (.leaf 3))) (.leaf 3)) (.leaf 3))) (.split 1 3 1 1 (.split 0 1 1 1 (.leaf 3) (.split 1 2 1
    1 (.split 1 3 1 1 (.leaf 5) (.split 2 3 1 1 (.leaf 5) (.leaf 3))) (.split 0 2 1 1 (.split 1 3
    1 1 (.leaf 5) (.leaf 3)) (.split 2 3 1 1 (.leaf 5) (.split 1 3 1 1 (.leaf 5) (.leaf 3))))))
    (.leaf 3))) (.split 1 3 1 1 (.split 0 1 1 1 (.leaf 3) (.split 1 2 1 1 (.split 1 3 1 1 (.split
    0 1 1 1 (.split 0 2 1 1 (.leaf 3) (.leaf 5)) (.leaf 5)) (.split 0 2 1 1 (.leaf 3) (.leaf 5)))
    (.split 0 2 1 1 (.split 0 1 1 1 (.leaf 3) (.leaf 5)) (.leaf 5)))) (.leaf 3))) (.split 1 3 1 1
    (.leaf 5) (.split 0 3 1 1 (.leaf 5) (.split 1 3 1 1 (.leaf 5) (.split 0 3 1 1 (.split 1 2 1 1
    (.split 0 1 1 1 (.split 0 2 1 1 (.leaf 3) (.leaf 0)) (.leaf 0)) (.split 0 2 1 1 (.split 0 1 1
    1 (.leaf 3) (.leaf 0)) (.leaf 0))) (.leaf 0)))))) (.leaf 3)) (.leaf 3))) (.split 1 3 1 1
    (.split 0 1 1 1 (.split 0 2 1 1 (.leaf 3) (.leaf 0)) (.split 1 2 1 1 (.split 1 3 1 1 (.leaf
    5) (.leaf 0)) (.leaf 0))) (.split 2 3 1 1 (.split 0 2 1 1 (.leaf 3) (.leaf 0)) (.leaf 3))))
    (.split 1 3 1 1 (.split 0 1 1 1 (.split 0 2 1 1 (.split 0 3 1 1 (.leaf 3) (.leaf 0)) (.leaf
    0)) (.split 1 2 1 1 (.split 1 3 1 1 (.split 0 1 1 1 (.leaf 0) (.leaf 5)) (.leaf 0)) (.leaf
    0))) (.split 0 2 1 1 (.split 0 3 1 1 (.split 0 1 1 1 (.leaf 3) (.leaf 0)) (.leaf 0)) (.leaf
    0)))) (.split 1 3 1 1 (.split 1 3 1 1 (.split 0 1 1 1 (.leaf 0) (.split 1 2 1 1 (.split 1 3 1
    1 (.split 0 1 1 1 (.leaf 0) (.leaf 5)) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.split
    1 3 1 1 (.split 1 2 1 1 (.split 1 3 1 1 (.split 0 1 1 1 (.leaf 0) (.split 1 2 1 1 (.leaf 5)
    (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.split 0 3 1 1 (.split 1 3 1 1 (.split 0 1 1 1
    (.leaf 0) (.split 1 3 1 1 (.split 1 2 1 1 (.split 0 1 1 1 (.leaf 0) (.split 1 3 1 1 (.split 1
    2 1 1 (.leaf 5) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.split 2 3 1 1 (.split 2 3 1 1
    (.leaf 0) (.split 2 3 1 1 (.leaf 0) (.leaf 2))) (.split 1 3 1 1 (.leaf 2) (.split 0 3 1 1
    (.leaf 2) (.split 2 3 1 1 (.leaf 2) (.split 1 3 1 1 (.leaf 2) (.leaf 8))))))) (.split 1 3 1 1
    (.split 0 1 1 1 (.split 0 2 1 1 (.split 0 1 1 1 (.split 0 2 1 1 (.split 0 3 1 1 (.split 0 1 1
    1 (.leaf 8) (.leaf 2)) (.leaf 2)) (.leaf 2)) (.leaf 2)) (.split 2 3 1 1 (.split 0 2 1 1
    (.split 0 2 1 1 (.leaf 2) (.leaf 0)) (.leaf 0)) (.leaf 2))) (.split 1 3 1 1 (.split 0 1 1 1
    (.leaf 0) (.split 1 3 1 1 (.split 1 2 1 1 (.split 0 1 1 1 (.leaf 0) (.split 1 3 1 1 (.split 1
    2 1 1 (.leaf 5) (.leaf 0)) (.leaf 0))) (.leaf 0)) (.leaf 0))) (.split 2 3 1 1 (.leaf 0)
    (.leaf 2)))) (.split 2 3 1 1 (.split 0 2 1 1 (.split 0 2 1 1 (.split 0 1 1 1 (.leaf 9)
    (.split 1 3 1 1 (.leaf 4) (.leaf 9))) (.split 2 3 1 1 (.leaf 4) (.split 1 3 1 1 (.leaf 4)
    (.leaf 9)))) (.split 2 3 1 1 (.split 1 2 1 1 (.leaf 4) (.split 0 2 1 1 (.leaf 4) (.leaf 0)))
    (.split 2 3 1 1 (.leaf 4) (.split 0 3 1 1 (.leaf 4) (.split 1 3 1 1 (.leaf 4) (.leaf 9))))))
    (.split 1 3 1 1 (.split 1 3 1 1 (.split 0 1 1 1 (.leaf 9) (.split 1 3 1 1 (.split 1 2 1 1
    (.leaf 4) (.split 2 3 1 1 (.leaf 9) (.leaf 4))) (.split 1 2 1 1 (.leaf 4) (.leaf 9)))) (.leaf
    9)) (.split 2 3 1 1 (.leaf 9) (.split 0 3 1 1 (.leaf 8) (.split 1 3 1 1 (.leaf 8) (.leaf
    1))))))))

private def prismTree11B : Convex.TetTree 10 :=
  .split 1 3 2 1 (.split 0 2 1 2 (.split 0 2 1 1 (.split 0 3 1 1 (.split 0 2 1 1 (.split 0 1 1 1
    (.split 0 3 1 1 (.split 0 2 1 1 (.split 0 1 1 1 (.split 0 3 1 1 (.leaf 6) (.leaf 3)) (.leaf
    3)) (.leaf 3)) (.split 1 3 1 1 (.leaf 3) (.split 0 3 1 1 (.leaf 3) (.leaf 0)))) (.split 1 2 1
    1 (.split 0 3 1 1 (.split 0 1 1 1 (.split 0 2 1 1 (.split 0 3 1 1 (.split 0 1 1 1 (.leaf 3)
    (.split 1 3 1 1 (.split 1 2 1 1 (.split 0 1 1 1 (.leaf 3) (.split 1 3 1 1 (.split 1 2 1 1
    (.leaf 5) (.leaf 3)) (.leaf 3))) (.leaf 3)) (.leaf 3))) (.split 1 3 1 1 (.split 0 1 1 1
    (.leaf 3) (.split 1 2 1 1 (.split 1 3 1 1 (.split 0 1 1 1 (.leaf 3) (.split 1 2 1 1 (.leaf 5)
    (.leaf 3))) (.leaf 3)) (.leaf 3))) (.leaf 3))) (.split 1 3 1 1 (.split 1 2 1 1 (.split 0 1 1
    1 (.leaf 3) (.split 1 3 1 1 (.split 1 2 1 1 (.split 0 1 1 1 (.split 0 2 1 1 (.leaf 3) (.leaf
    5)) (.leaf 5)) (.split 0 2 1 1 (.split 0 1 1 1 (.leaf 3) (.leaf 5)) (.leaf 5))) (.leaf 3)))
    (.leaf 3)) (.leaf 3))) (.split 1 3 1 1 (.split 1 2 1 1 (.leaf 5) (.split 0 2 1 1 (.leaf 5)
    (.leaf 0))) (.split 0 3 1 1 (.split 0 2 1 1 (.split 0 1 1 1 (.split 0 3 1 1 (.leaf 5) (.split
    1 3 1 1 (.leaf 5) (.split 0 3 1 1 (.leaf 5) (.split 1 3 1 1 (.leaf 5) (.leaf 3))))) (.leaf
    0)) (.leaf 0)) (.leaf 0)))) (.split 1 3 1 1 (.split 0 1 1 1 (.leaf 0) (.split 1 2 1 1 (.leaf
    5) (.leaf 0))) (.leaf 0))) (.split 0 3 1 1 (.leaf 3) (.leaf 0)))) (.split 1 2 1 1 (.split 0 1
    1 1 (.leaf 0) (.split 1 3 1 1 (.split 1 2 1 1 (.split 0 1 1 1 (.leaf 0) (.leaf 5)) (.leaf 0))
    (.leaf 0))) (.leaf 0))) (.split 1 3 1 1 (.split 1 2 1 1 (.split 1 3 1 1 (.split 0 1 1 1
    (.leaf 0) (.leaf 5)) (.leaf 0)) (.leaf 0)) (.leaf 0))) (.split 1 2 1 1 (.split 1 3 1 1
    (.split 1 2 1 1 (.split 0 1 1 1 (.leaf 0) (.split 1 3 1 1 (.leaf 5) (.leaf 0))) (.leaf 0))
    (.leaf 0)) (.split 0 2 1 1 (.leaf 0) (.split 1 2 1 1 (.leaf 0) (.split 0 2 1 1 (.leaf 0)
    (.leaf 2)))))) (.split 1 2 1 1 (.split 0 1 1 1 (.leaf 2) (.split 1 2 1 1 (.split 1 3 1 1
    (.split 0 1 1 1 (.leaf 0) (.split 1 2 1 1 (.split 1 3 1 1 (.leaf 5) (.leaf 0)) (.leaf 0)))
    (.leaf 0)) (.leaf 2))) (.split 2 3 1 1 (.split 1 2 1 1 (.leaf 2) (.split 0 2 1 1 (.leaf 2)
    (.leaf 4))) (.leaf 2)))) (.split 0 3 1 1 (.split 0 2 1 1 (.split 0 3 1 1 (.split 0 1 1 1
    (.split 0 2 1 1 (.split 0 3 1 1 (.split 0 1 1 1 (.split 0 2 1 1 (.split 0 3 1 1 (.split 0 1 1
    1 (.leaf 6) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.split 0 1 1 1 (.leaf 3) (.split 1 3 1 1 (.leaf
    0) (.leaf 3)))) (.split 0 3 1 1 (.split 0 1 1 1 (.leaf 3) (.leaf 0)) (.leaf 0))) (.leaf 0))
    (.leaf 0)) (.leaf 0)) (.split 0 2 1 1 (.split 0 2 1 1 (.leaf 0) (.leaf 2)) (.split 1 2 1 1
    (.leaf 2) (.split 2 3 1 1 (.split 0 2 1 1 (.leaf 2) (.leaf 4)) (.leaf 2))))) (.split 1 3 1 1
    (.split 1 2 1 1 (.split 1 3 1 1 (.leaf 2) (.split 0 3 1 1 (.leaf 2) (.leaf 4))) (.split 0 2 1
    1 (.split 0 3 1 1 (.leaf 2) (.leaf 4)) (.leaf 4))) (.split 0 3 1 1 (.split 0 2 1 1 (.split 0
    3 1 1 (.split 0 1 1 1 (.leaf 2) (.split 0 1 1 1 (.leaf 2) (.split 1 3 1 1 (.leaf 4) (.leaf
    2)))) (.split 0 3 1 1 (.split 0 1 1 1 (.leaf 2) (.split 1 2 1 1 (.leaf 9) (.leaf 2))) (.split
    2 3 1 1 (.split 1 2 1 1 (.leaf 9) (.leaf 2)) (.leaf 9)))) (.split 0 2 1 1 (.split 0 3 1 1
    (.leaf 4) (.split 2 3 1 1 (.leaf 4) (.leaf 9))) (.split 1 2 1 1 (.split 2 3 1 1 (.leaf 4)
    (.split 0 3 1 1 (.leaf 4) (.leaf 9))) (.split 2 3 1 1 (.leaf 4) (.split 1 3 1 1 (.leaf 4)
    (.split 0 3 1 1 (.leaf 4) (.leaf 9))))))) (.split 1 3 1 1 (.split 1 3 1 1 (.split 1 2 1 1
    (.leaf 9) (.split 0 2 1 1 (.leaf 9) (.split 2 3 1 1 (.leaf 4) (.leaf 9)))) (.split 0 2 1 1
    (.leaf 9) (.split 2 3 1 1 (.split 1 2 1 1 (.leaf 9) (.leaf 4)) (.leaf 9)))) (.split 0 3 1 1
    (.split 0 2 1 1 (.split 0 3 1 1 (.split 0 1 1 1 (.split 0 2 1 1 (.leaf 8) (.split 2 3 1 1
    (.leaf 9) (.leaf 8))) (.split 1 2 1 1 (.leaf 1) (.split 2 3 1 1 (.leaf 9) (.leaf 1))))
    (.split 2 3 1 1 (.split 1 2 1 1 (.leaf 1) (.split 0 2 1 1 (.leaf 1) (.leaf 9))) (.leaf 1)))
    (.split 2 3 1 1 (.split 1 2 1 1 (.leaf 9) (.leaf 4)) (.split 0 3 1 1 (.leaf 9) (.leaf 1))))
    (.split 2 3 1 1 (.split 0 2 1 1 (.leaf 1) (.split 2 3 1 1 (.split 1 2 1 1 (.leaf 1) (.leaf
    4)) (.leaf 1))) (.leaf 1)))))))

private def prismTree11C : Convex.TetTree 10 :=
  .split 0 2 1 2 (.split 0 3 1 1 (.split 0 1 1 1 (.split 0 2 1 1 (.split 0 3 1 1 (.split 0 1 1 1
    (.split 0 2 1 1 (.split 0 3 1 1 (.split 0 1 1 1 (.split 0 2 1 1 (.leaf 6) (.leaf 3)) (.leaf
    3)) (.leaf 3)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.split 0 2 1 1 (.leaf 0) (.split 1 2 1 1
    (.leaf 0) (.split 0 2 1 1 (.leaf 0) (.split 1 2 1 1 (.leaf 0) (.leaf 2)))))) (.split 0 1 1 1
    (.split 0 2 1 1 (.leaf 0) (.split 1 2 1 1 (.leaf 0) (.split 0 2 1 1 (.leaf 0) (.leaf 2))))
    (.split 1 3 1 1 (.split 0 1 1 1 (.split 0 2 1 1 (.leaf 7) (.split 1 2 1 1 (.leaf 7) (.leaf
    2))) (.split 1 2 1 1 (.leaf 7) (.split 0 2 1 1 (.leaf 7) (.leaf 2)))) (.split 0 2 1 1 (.split
    1 3 1 1 (.split 0 1 1 1 (.split 0 3 1 1 (.split 0 2 1 1 (.split 0 1 1 1 (.leaf 0) (.split 1 2
    1 1 (.split 1 3 1 1 (.leaf 7) (.split 0 3 1 1 (.leaf 7) (.leaf 8))) (.leaf 0))) (.split 1 2 1
    1 (.split 0 1 1 1 (.split 0 2 1 1 (.leaf 0) (.split 2 3 1 1 (.leaf 7) (.leaf 0))) (.leaf 8))
    (.split 2 3 1 1 (.leaf 7) (.split 0 1 1 1 (.leaf 0) (.split 1 3 1 1 (.leaf 7) (.leaf 0))))))
    (.split 1 2 1 1 (.leaf 8) (.split 2 3 1 1 (.split 0 2 1 1 (.leaf 8) (.split 1 2 1 1 (.split 1
    3 1 1 (.leaf 7) (.split 0 3 1 1 (.split 0 1 1 1 (.leaf 0) (.split 2 3 1 1 (.leaf 7) (.leaf
    8))) (.split 2 3 1 1 (.split 0 2 1 1 (.leaf 8) (.leaf 7)) (.leaf 8)))) (.split 2 3 1 1 (.leaf
    0) (.split 0 3 1 1 (.leaf 0) (.split 1 3 1 1 (.leaf 0) (.split 2 3 1 1 (.leaf 0) (.leaf
    8))))))) (.leaf 8)))) (.split 1 2 1 1 (.leaf 8) (.split 0 2 1 1 (.leaf 8) (.split 2 3 1 1
    (.split 1 2 1 1 (.split 1 3 1 1 (.split 0 1 1 1 (.split 0 3 1 1 (.leaf 7) (.split 1 2 1 1
    (.leaf 8) (.split 2 3 1 1 (.leaf 7) (.leaf 8)))) (.split 1 2 1 1 (.leaf 8) (.split 0 2 1 1
    (.leaf 8) (.split 2 3 1 1 (.leaf 7) (.leaf 8))))) (.split 0 3 1 1 (.split 0 1 1 1 (.leaf 7)
    (.split 1 3 1 1 (.split 1 2 1 1 (.leaf 8) (.leaf 7)) (.leaf 7))) (.split 2 3 1 1 (.split 0 1
    1 1 (.split 0 2 1 1 (.leaf 8) (.split 1 2 1 1 (.leaf 8) (.split 2 3 1 1 (.leaf 7) (.leaf
    8)))) (.split 1 2 1 1 (.leaf 8) (.split 0 2 1 1 (.leaf 8) (.leaf 2)))) (.leaf 8)))) (.split 0
    2 1 1 (.split 0 3 1 1 (.leaf 7) (.split 2 3 1 1 (.leaf 7) (.split 1 3 1 1 (.split 0 1 1 1
    (.leaf 8) (.split 1 2 1 1 (.split 1 3 1 1 (.leaf 7) (.leaf 8)) (.leaf 8))) (.leaf 8))))
    (.split 2 3 1 1 (.split 1 2 1 1 (.split 1 3 1 1 (.leaf 7) (.split 0 3 1 1 (.leaf 7) (.split 2
    3 1 1 (.leaf 7) (.split 1 3 1 1 (.split 0 1 1 1 (.split 0 3 1 1 (.leaf 7) (.leaf 2)) (.leaf
    2)) (.split 0 3 1 1 (.split 0 1 1 1 (.leaf 0) (.leaf 2)) (.leaf 2)))))) (.split 0 2 1 1
    (.split 0 3 1 1 (.leaf 7) (.split 2 3 1 1 (.leaf 7) (.split 1 3 1 1 (.leaf 7) (.leaf 0))))
    (.split 2 3 1 1 (.leaf 7) (.split 0 3 1 1 (.leaf 7) (.leaf 2))))) (.split 0 3 1 1 (.split 1 2
    1 1 (.leaf 7) (.split 0 2 1 1 (.leaf 7) (.split 1 2 1 1 (.split 0 1 1 1 (.split 0 3 1 1
    (.split 0 2 1 1 (.leaf 7) (.split 2 3 1 1 (.leaf 2) (.leaf 7))) (.split 2 3 1 1 (.split 0 2 1
    1 (.leaf 7) (.leaf 2)) (.leaf 7))) (.split 1 3 1 1 (.leaf 2) (.split 2 3 1 1 (.leaf 2) (.leaf
    7)))) (.split 2 3 1 1 (.split 0 2 1 1 (.split 0 1 1 1 (.leaf 0) (.leaf 2)) (.leaf 2)) (.split
    0 3 1 1 (.split 0 1 1 1 (.leaf 0) (.split 1 3 1 1 (.leaf 2) (.leaf 0))) (.split 1 3 1 1
    (.split 0 1 1 1 (.leaf 0) (.leaf 2)) (.leaf 0))))))) (.split 1 3 1 1 (.split 1 2 1 1 (.split
    0 1 1 1 (.split 0 3 1 1 (.split 0 2 1 1 (.leaf 8) (.leaf 2)) (.leaf 2)) (.leaf 2)) (.split 2
    3 1 1 (.split 1 2 1 1 (.split 0 1 1 1 (.split 0 2 1 1 (.leaf 8) (.leaf 2)) (.leaf 2)) (.split
    0 2 1 1 (.split 0 1 1 1 (.leaf 8) (.leaf 2)) (.leaf 2))) (.split 0 3 1 1 (.split 0 1 1 1
    (.leaf 8) (.leaf 2)) (.leaf 2)))) (.split 2 3 1 1 (.split 1 2 1 1 (.leaf 8) (.split 0 2 1 1
    (.leaf 8) (.leaf 2))) (.leaf 8))))))) (.leaf 8))))) (.split 0 3 1 1 (.split 0 1 1 1 (.leaf 0)
    (.split 1 3 1 1 (.split 1 2 1 1 (.leaf 8) (.split 0 2 1 1 (.leaf 8) (.split 2 3 1 1 (.split 1
    2 1 1 (.split 0 1 1 1 (.leaf 0) (.split 1 3 1 1 (.split 1 2 1 1 (.leaf 8) (.leaf 0)) (.leaf
    0))) (.leaf 0)) (.leaf 8)))) (.leaf 0))) (.split 2 3 1 1 (.split 0 1 1 1 (.leaf 0) (.split 1
    2 1 1 (.leaf 8) (.split 0 2 1 1 (.leaf 8) (.split 2 3 1 1 (.split 1 2 1 1 (.split 1 3 1 1
    (.split 0 1 1 1 (.leaf 0) (.split 1 2 1 1 (.leaf 8) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.split
    1 3 1 1 (.split 1 2 1 1 (.leaf 8) (.leaf 0)) (.leaf 0)))))) (.leaf 8)))) (.leaf 2)))))
    (.split 0 3 1 1 (.split 0 3 1 1 (.split 0 1 1 1 (.leaf 2) (.split 1 2 1 1 (.split 1 3 1 1
    (.leaf 7) (.leaf 2)) (.leaf 2))) (.split 2 3 1 1 (.split 1 2 1 1 (.split 1 3 1 1 (.split 0 1
    1 1 (.leaf 2) (.split 1 2 1 1 (.split 1 3 1 1 (.leaf 7) (.leaf 2)) (.leaf 2))) (.leaf 2))
    (.leaf 2)) (.split 1 3 1 1 (.split 1 2 1 1 (.split 0 1 1 1 (.leaf 2) (.split 1 3 1 1 (.split
    1 2 1 1 (.leaf 7) (.leaf 2)) (.leaf 2))) (.leaf 2)) (.leaf 8)))) (.split 2 3 1 1 (.split 2 3
    1 1 (.split 0 2 1 1 (.split 0 1 1 1 (.split 0 2 1 1 (.split 0 3 1 1 (.leaf 8) (.leaf 2))
    (.leaf 2)) (.split 1 3 1 1 (.split 1 2 1 1 (.split 0 1 1 1 (.leaf 2) (.split 1 3 1 1 (.split
    1 2 1 1 (.leaf 7) (.leaf 2)) (.leaf 2))) (.leaf 2)) (.leaf 2))) (.split 1 2 1 1 (.split 1 3 1
    1 (.split 0 1 1 1 (.leaf 2) (.split 1 2 1 1 (.split 1 3 1 1 (.split 0 1 1 1 (.leaf 2) (.leaf
    7)) (.leaf 2)) (.leaf 2))) (.leaf 2)) (.leaf 2))) (.split 1 3 1 1 (.split 0 1 1 1 (.split 0 2
    1 1 (.leaf 8) (.leaf 2)) (.split 1 2 1 1 (.split 1 3 1 1 (.split 0 1 1 1 (.leaf 2) (.split 1
    2 1 1 (.leaf 7) (.leaf 2))) (.leaf 2)) (.leaf 2))) (.split 2 3 1 1 (.split 0 2 1 1 (.leaf 8)
    (.leaf 2)) (.leaf 8)))) (.split 1 3 1 1 (.split 1 3 1 1 (.split 1 2 1 1 (.split 0 1 1 1
    (.split 0 3 1 1 (.leaf 8) (.leaf 2)) (.split 1 3 1 1 (.split 1 2 1 1 (.split 0 1 1 1 (.leaf
    2) (.leaf 7)) (.leaf 2)) (.leaf 2))) (.split 2 3 1 1 (.leaf 8) (.split 0 3 1 1 (.leaf 8)
    (.leaf 2)))) (.split 1 2 1 1 (.split 1 3 1 1 (.split 0 1 1 1 (.split 0 3 1 1 (.leaf 8) (.leaf
    2)) (.leaf 2)) (.split 0 3 1 1 (.split 0 1 1 1 (.leaf 8) (.split 1 3 1 1 (.leaf 2) (.leaf
    8))) (.split 2 3 1 1 (.split 0 1 1 1 (.leaf 8) (.leaf 2)) (.split 1 3 1 1 (.split 0 1 1 1
    (.leaf 8) (.leaf 2)) (.leaf 8))))) (.leaf 8))) (.split 0 3 1 1 (.leaf 8) (.split 2 3 1 1
    (.leaf 8) (.leaf 1))))))) (.split 0 3 1 1 (.split 0 2 1 1 (.split 0 3 1 1 (.split 0 1 1 1
    (.leaf 2) (.split 1 2 1 1 (.split 1 3 1 1 (.split 0 1 1 1 (.leaf 2) (.split 1 2 1 1 (.split 1
    3 1 1 (.leaf 7) (.leaf 2)) (.leaf 2))) (.leaf 2)) (.leaf 2))) (.split 1 3 1 1 (.split 1 2 1 1
    (.split 0 1 1 1 (.leaf 2) (.split 1 3 1 1 (.split 1 2 1 1 (.split 0 1 1 1 (.leaf 2) (.leaf
    7)) (.leaf 2)) (.leaf 2))) (.leaf 2)) (.split 0 3 1 1 (.leaf 2) (.split 2 3 1 1 (.leaf 2)
    (.split 1 3 1 1 (.leaf 2) (.split 0 3 1 1 (.split 1 2 1 1 (.leaf 8) (.leaf 4)) (.split 2 3 1
    1 (.split 1 2 1 1 (.leaf 8) (.leaf 4)) (.leaf 8)))))))) (.split 1 2 1 1 (.split 1 3 1 1
    (.split 0 1 1 1 (.leaf 2) (.split 1 2 1 1 (.split 1 3 1 1 (.split 0 1 1 1 (.leaf 2) (.leaf
    7)) (.leaf 2)) (.leaf 2))) (.split 0 3 1 1 (.leaf 2) (.split 1 3 1 1 (.leaf 2) (.split 2 3 1
    1 (.leaf 2) (.split 0 3 1 1 (.split 0 1 1 1 (.leaf 4) (.leaf 8)) (.leaf 8)))))) (.split 0 2 1
    1 (.split 0 3 1 1 (.split 0 1 1 1 (.split 0 2 1 1 (.leaf 2) (.split 1 2 1 1 (.leaf 2) (.leaf
    4))) (.split 1 2 1 1 (.leaf 2) (.split 0 2 1 1 (.leaf 2) (.leaf 4)))) (.split 1 2 1 1 (.split
    1 3 1 1 (.leaf 2) (.leaf 4)) (.leaf 4))) (.split 1 2 1 1 (.split 0 1 1 1 (.leaf 4) (.split 1
    3 1 1 (.split 1 2 1 1 (.leaf 2) (.split 2 3 1 1 (.split 0 2 1 1 (.leaf 2) (.split 1 2 1 1
    (.leaf 2) (.leaf 4))) (.leaf 2))) (.leaf 4))) (.leaf 4))))) (.split 1 3 1 1 (.split 1 2 1 1
    (.split 1 3 1 1 (.split 0 1 1 1 (.split 0 3 1 1 (.split 0 1 1 1 (.split 0 2 1 1 (.leaf 8)
    (.leaf 2)) (.leaf 2)) (.leaf 2)) (.split 1 2 1 1 (.split 1 3 1 1 (.split 0 1 1 1 (.leaf 2)
    (.leaf 7)) (.leaf 2)) (.leaf 2))) (.split 0 1 1 1 (.split 2 3 1 1 (.split 0 2 1 1 (.leaf 8)
    (.leaf 2)) (.leaf 8)) (.leaf 2))) (.split 1 2 1 1 (.split 1 3 1 1 (.split 0 1 1 1 (.split 0 3
    1 1 (.split 0 2 1 1 (.split 0 1 1 1 (.split 0 3 1 1 (.leaf 4) (.split 2 3 1 1 (.leaf 4)
    (.leaf 8))) (.split 1 2 1 1 (.split 1 3 1 1 (.split 0 1 1 1 (.split 0 3 1 1 (.leaf 4) (.leaf
    2)) (.leaf 2)) (.split 2 3 1 1 (.split 0 1 1 1 (.leaf 4) (.leaf 2)) (.leaf 8))) (.split 2 3 1
    1 (.leaf 4) (.split 1 3 1 1 (.leaf 4) (.leaf 8))))) (.split 2 3 1 1 (.leaf 4) (.split 0 1 1 1
    (.split 0 3 1 1 (.leaf 4) (.split 2 3 1 1 (.leaf 4) (.split 1 3 1 1 (.leaf 4) (.leaf 8))))
    (.leaf 2)))) (.split 2 3 1 1 (.split 0 2 1 1 (.leaf 2) (.split 1 2 1 1 (.leaf 2) (.split 2 3
    1 1 (.leaf 4) (.leaf 2)))) (.leaf 2))) (.split 1 2 1 1 (.leaf 2) (.split 2 3 1 1 (.split 0 2
    1 1 (.leaf 2) (.split 1 2 1 1 (.leaf 2) (.split 2 3 1 1 (.leaf 4) (.leaf 2)))) (.leaf 2))))
    (.split 2 3 1 1 (.split 0 1 1 1 (.split 0 3 1 1 (.split 0 2 1 1 (.split 0 1 1 1 (.leaf 4)
    (.split 1 2 1 1 (.leaf 8) (.leaf 4))) (.split 1 2 1 1 (.split 0 1 1 1 (.leaf 4) (.split 1 2 1
    1 (.leaf 8) (.leaf 4))) (.leaf 4))) (.split 1 2 1 1 (.split 1 3 1 1 (.split 1 2 1 1 (.leaf 8)
    (.split 2 3 1 1 (.leaf 4) (.leaf 8))) (.split 2 3 1 1 (.split 1 2 1 1 (.split 0 3 1 1 (.leaf
    8) (.split 1 3 1 1 (.leaf 8) (.split 0 3 1 1 (.split 1 2 1 1 (.split 0 1 1 1 (.split 0 2 1 1
    (.leaf 4) (.leaf 2)) (.leaf 2)) (.split 0 2 1 1 (.split 0 1 1 1 (.leaf 4) (.leaf 2)) (.leaf
    2))) (.leaf 2)))) (.leaf 4)) (.split 0 3 1 1 (.split 0 2 1 1 (.leaf 8) (.split 1 2 1 1 (.leaf
    8) (.split 2 3 1 1 (.split 0 2 1 1 (.split 0 1 1 1 (.split 0 3 1 1 (.leaf 4) (.split 1 3 1 1
    (.leaf 4) (.split 2 3 1 1 (.leaf 4) (.leaf 1)))) (.leaf 2)) (.leaf 2)) (.leaf 8)))) (.split 1
    3 1 1 (.split 1 2 1 1 (.leaf 8) (.split 2 3 1 1 (.split 0 2 1 1 (.split 0 3 1 1 (.leaf 8)
    (.leaf 2)) (.leaf 2)) (.split 1 3 1 1 (.split 0 2 1 1 (.leaf 8) (.leaf 2)) (.leaf 1))))
    (.leaf 1))))) (.split 2 3 1 1 (.leaf 4) (.split 1 3 1 1 (.leaf 4) (.split 0 3 1 1 (.split 0 2
    1 1 (.split 0 1 1 1 (.split 0 3 1 1 (.leaf 4) (.split 2 3 1 1 (.leaf 4) (.leaf 8))) (.split 2
    3 1 1 (.leaf 4) (.split 1 3 1 1 (.split 0 1 1 1 (.split 0 3 1 1 (.leaf 4) (.split 1 3 1 1
    (.leaf 4) (.leaf 1))) (.split 1 2 1 1 (.split 1 3 1 1 (.leaf 4) (.split 0 3 1 1 (.leaf 4)
    (.leaf 1))) (.split 0 3 1 1 (.leaf 4) (.leaf 1)))) (.leaf 8)))) (.split 2 3 1 1 (.leaf 4)
    (.split 0 3 1 1 (.leaf 4) (.leaf 1)))) (.leaf 1)))))) (.split 1 2 1 1 (.leaf 2) (.split 0 2 1
    1 (.leaf 2) (.split 2 3 1 1 (.split 1 2 1 1 (.split 0 3 1 1 (.leaf 2) (.split 1 3 1 1 (.leaf
    2) (.leaf 4))) (.leaf 4)) (.split 0 3 1 1 (.split 0 2 1 1 (.leaf 2) (.split 1 2 1 1 (.leaf 2)
    (.leaf 4))) (.split 1 3 1 1 (.split 1 2 1 1 (.leaf 2) (.split 2 3 1 1 (.leaf 4) (.leaf 2)))
    (.leaf 1))))))) (.split 0 3 1 1 (.split 0 1 1 1 (.split 0 2 1 1 (.leaf 8) (.split 1 2 1 1
    (.leaf 8) (.split 0 2 1 1 (.leaf 8) (.split 2 3 1 1 (.split 1 2 1 1 (.leaf 8) (.leaf 1))
    (.leaf 8))))) (.split 1 3 1 1 (.leaf 2) (.split 0 2 1 1 (.leaf 8) (.split 2 3 1 1 (.split 1 2
    1 1 (.leaf 8) (.split 0 2 1 1 (.leaf 8) (.leaf 1))) (.leaf 8))))) (.split 1 3 1 1 (.split 0 1
    1 1 (.split 0 3 1 1 (.split 0 2 1 1 (.leaf 8) (.split 2 3 1 1 (.split 1 2 1 1 (.leaf 8)
    (.leaf 1)) (.leaf 8))) (.leaf 2)) (.leaf 2)) (.leaf 1))))) (.split 2 3 1 1 (.leaf 4) (.split
    1 3 1 1 (.split 0 2 1 1 (.split 0 3 1 1 (.leaf 4) (.split 1 3 1 1 (.leaf 4) (.split 2 3 1 1
    (.leaf 4) (.split 0 3 1 1 (.split 0 1 1 1 (.split 0 2 1 1 (.split 0 3 1 1 (.leaf 4) (.split 1
    3 1 1 (.leaf 4) (.leaf 8))) (.split 1 2 1 1 (.split 1 3 1 1 (.leaf 4) (.leaf 1)) (.leaf 1)))
    (.split 1 3 1 1 (.leaf 4) (.split 0 2 1 1 (.split 0 3 1 1 (.leaf 4) (.leaf 1)) (.leaf 1))))
    (.leaf 1))))) (.split 1 2 1 1 (.split 1 3 1 1 (.leaf 4) (.leaf 1)) (.leaf 1))) (.split 0 3 1
    1 (.split 0 2 1 1 (.split 0 1 1 1 (.leaf 8) (.split 1 2 1 1 (.split 0 1 1 1 (.leaf 8) (.leaf
    1)) (.leaf 8))) (.leaf 1)) (.leaf 1)))))) (.split 0 3 1 1 (.split 0 3 1 1 (.split 1 2 1 1
    (.split 0 1 1 1 (.split 0 2 1 1 (.leaf 8) (.leaf 1)) (.leaf 1)) (.split 0 2 1 1 (.split 0 1 1
    1 (.split 0 3 1 1 (.split 0 2 1 1 (.leaf 9) (.split 2 3 1 1 (.leaf 4) (.leaf 9))) (.split 2 3
    1 1 (.split 0 2 1 1 (.leaf 1) (.leaf 4)) (.leaf 1))) (.split 2 3 1 1 (.leaf 4) (.leaf 1)))
    (.split 2 3 1 1 (.leaf 4) (.split 0 3 1 1 (.leaf 4) (.leaf 1))))) (.split 1 2 1 1 (.leaf 1)
    (.split 2 3 1 1 (.split 0 2 1 1 (.leaf 1) (.leaf 4)) (.leaf 1)))) (.split 2 3 1 1 (.split 1 3
    1 1 (.split 1 2 1 1 (.leaf 1) (.split 0 2 1 1 (.leaf 1) (.split 2 3 1 1 (.leaf 4) (.leaf
    1)))) (.split 0 2 1 1 (.leaf 1) (.split 2 3 1 1 (.split 1 2 1 1 (.leaf 1) (.leaf 4)) (.leaf
    1)))) (.leaf 1)))))

private lemma checkPrismTrees_11 :
    Convex.checkPrismTrees ballPred11 4 (1, -1, -4) (3, 1, -2) (-1, 1, 0) (0, 0, 8)
      prismTree11A prismTree11B prismTree11C = true := by decide

private lemma eval_prism11 (p : ℤ × ℤ × ℤ) :
    Convex.evalScaledPoint quadBasis0 (quadBasis1 11) (quadBasis2 11) 4 p =
      (((p.1 : ℝ) + (p.2.1 : ℝ) * Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)) / 4,
        (p.2.2 : ℝ) * Real.sqrt 11 / 4) := by
  rw [Convex.evalScaledPoint_def, quadBasis0_def, quadBasis1_def, quadBasis2_def]
  exact Prod.ext
    (by simp only [Prod.smul_fst, Prod.fst_add, smul_zero, add_zero, Complex.real_smul,
          Nat.cast_ofNat, Complex.ofReal_inv, Complex.ofReal_ofNat]; ring)
    (by simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_zero, zero_add, Nat.cast_ofNat]
        ring)

/-- Covering of the fundamental prism $\mathbf{\Sigma}_{11}$ by the open spinal interiors of
$\mathcal{S}_0$ and nine $(\Gamma_{11})_\infty$-translates of $\mathcal{S}_0$. -/
theorem prismSigma11_subset_spinalCover11 :
    prismSigma11 ⊆
      openSpinalInterior (PU21.mk I0) ∪ tHeis11 • openSpinalInterior (PU21.mk I0) ∪
      r2Heis11 • openSpinalInterior (PU21.mk I0) ∪ r2Heis11⁻¹ • openSpinalInterior (PU21.mk I0) ∪
      r3Heis11 • openSpinalInterior (PU21.mk I0) ∪ r3Heis11⁻¹ • openSpinalInterior (PU21.mk I0) ∪
      (r1Heis11 * r3Heis11⁻¹ * r2Heis11) • openSpinalInterior (PU21.mk I0) ∪
      (r1Heis11 * r3Heis11 * r2Heis11) • openSpinalInterior (PU21.mk I0) ∪
      (r1Heis11 * r2Heis11) • openSpinalInterior (PU21.mk I0) ∪
      (r3Heis11 * r2Heis11) • openSpinalInterior (PU21.mk I0) := by
  have hr2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr4 : ∀ idx : Fin 10, Real.sqrt 2 ^ 4 = ((balls11 idx).2.2.2 : ℝ) := by
    have h4 : Real.sqrt 2 ^ 4 = 4 := by
      calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
        _ = 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    intro idx; fin_cases idx <;> simpa [balls11] using h4
  have hcov := Convex.verticalPrismSet_subset_iUnion_of_checkPrismTrees
    (e₀ := quadBasis0) (e₁ := quadBasis1 11) (e₂ := quadBasis2 11)
    (S := ballSet11) (fun idx ↦ convex_openCyganBall (ballCenter11 idx) (Real.sqrt 2))
    (fun idx den p hden hchk ↦ evalScaledPoint_mem_openCyganBall_of_checkCyganBallGrid
      hr2 (hr4 idx) hden hchk) checkPrismTrees_11
  rw [show Convex.evalScaledPoint quadBasis0 (quadBasis1 11) (quadBasis2 11) 4 (1, -1, -4) =
        prismBase11A by
        rw [eval_prism11, prismBase11A_def]
        exact Prod.ext (by push_cast; ring) (by push_cast; ring),
      show Convex.evalScaledPoint quadBasis0 (quadBasis1 11) (quadBasis2 11) 4 (3, 1, -2) =
        prismBase11B by
        rw [eval_prism11, prismBase11B_def]
        exact Prod.ext (by push_cast; ring) (by push_cast; ring),
      show Convex.evalScaledPoint quadBasis0 (quadBasis1 11) (quadBasis2 11) 4 (-1, 1, 0) =
        prismBase11C by
        rw [eval_prism11, prismBase11C_def]
        exact Prod.ext (by push_cast; ring) (by push_cast; ring),
      show Convex.evalScaledPoint quadBasis0 (quadBasis1 11) (quadBasis2 11) 4 (0, 0, 8) =
        prismDelta11 by
        rw [eval_prism11, prismDelta11_def]
        exact Prod.ext (by push_cast; ring) (by push_cast; ring)] at hcov
  intro p hp
  obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp (hcov (mem_prismSigma11_iff.mp hp))
  change p ∈ openCyganBall (ballCenter11 idx) (Real.sqrt 2) at hidx
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := ballCenter11_eq_smul
  have hS (S : IsomHeisenberg) {c : Heisenberg} (hc : c = S • ⟨0, 0⟩)
      (hm : p ∈ openCyganBall c (Real.sqrt 2)) : p ∈ S • openSpinalInterior (PU21.mk I0) := by
    rwa [openSpinalInterior_mk_I0_eq, smul_openCyganBall, ← hc]
  fin_cases idx
  · left; left; left; left; left; left; left; left; left; rwa [openSpinalInterior_mk_I0_eq, ← c0]
  · left; left; left; left; left; left; left; left; right; exact hS _ c1 hidx
  · left; left; left; left; left; left; left; right; exact hS _ c2 hidx
  · left; left; left; left; left; left; right; exact hS _ c3 hidx
  · left; left; left; left; left; right; exact hS _ c4 hidx
  · left; left; left; left; right; exact hS _ c5 hidx
  · left; left; left; right; exact hS _ c6 hidx
  · left; left; right; exact hS _ c7 hidx
  · left; right; exact hS _ c8 hidx
  · right; exact hS _ c9 hidx

/-- The 10 projective unitary group elements whose open spinal interiors cover `prismSigma11`. -/
noncomputable def spinalCover11Generators : Set PU21 :=
  {PU21.mk I0, PU21.mk I0 * (tHeis11 : PU21)⁻¹, PU21.mk I0 * (r2Heis11 : PU21)⁻¹,
   PU21.mk I0 * ((r2Heis11⁻¹ : IsomHeisenberg) : PU21)⁻¹, PU21.mk I0 * (r3Heis11 : PU21)⁻¹,
   PU21.mk I0 * ((r3Heis11⁻¹ : IsomHeisenberg) : PU21)⁻¹,
   PU21.mk I0 * ((r1Heis11 * r3Heis11⁻¹ * r2Heis11 : IsomHeisenberg) : PU21)⁻¹,
   PU21.mk I0 * ((r1Heis11 * r3Heis11 * r2Heis11 : IsomHeisenberg) : PU21)⁻¹,
   PU21.mk I0 * ((r1Heis11 * r2Heis11 : IsomHeisenberg) : PU21)⁻¹,
   PU21.mk I0 * ((r3Heis11 * r2Heis11 : IsomHeisenberg) : PU21)⁻¹}

theorem spinalCover11Generators_def :
    spinalCover11Generators =
      {PU21.mk I0, PU21.mk I0 * (tHeis11 : PU21)⁻¹, PU21.mk I0 * (r2Heis11 : PU21)⁻¹,
       PU21.mk I0 * ((r2Heis11⁻¹ : IsomHeisenberg) : PU21)⁻¹, PU21.mk I0 * (r3Heis11 : PU21)⁻¹,
       PU21.mk I0 * ((r3Heis11⁻¹ : IsomHeisenberg) : PU21)⁻¹,
       PU21.mk I0 * ((r1Heis11 * r3Heis11⁻¹ * r2Heis11 : IsomHeisenberg) : PU21)⁻¹,
       PU21.mk I0 * ((r1Heis11 * r3Heis11 * r2Heis11 : IsomHeisenberg) : PU21)⁻¹,
       PU21.mk I0 * ((r1Heis11 * r2Heis11 : IsomHeisenberg) : PU21)⁻¹,
       PU21.mk I0 * ((r3Heis11 * r2Heis11 : IsomHeisenberg) : PU21)⁻¹} := rfl

/-- Indexed-union form of `prismSigma11_subset_spinalCover11` over `spinalCover11Generators`,
obtained by rewriting each `S • openSpinalInterior (PU21.mk I0)` via `smul_openSpinalInterior`. -/
theorem prismSigma11_subset_iUnion_openSpinalInterior :
    prismSigma11 ⊆ ⋃ g ∈ spinalCover11Generators, openSpinalInterior g := by
  intro p hp
  have hmem := prismSigma11_subset_spinalCover11 hp
  simp only [smul_openSpinalInterior] at hmem; rw [Set.mem_iUnion₂]
  rcases hmem with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    exact ⟨_, by simp [spinalCover11Generators_def], h⟩

end SpinalCover11

/-! ### 4. Repaired Spinal-Sphere Coordinate Equations and Discrepancy Witnesses -/

section SpinalSphereNotes11

private lemma mem_smul_spinalSphere_mk_I0_iff (S : IsomHeisenberg) {p : Heisenberg} :
    p ∈ S • spinalSphere (PU21.mk I0) ↔
      ‖((‖p.zeta - (S • (⟨0, 0⟩ : Heisenberg)).zeta‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((p.t - (S • (⟨0, 0⟩ : Heisenberg)).t +
          2 * (p.zeta * star (S • (⟨0, 0⟩ : Heisenberg)).zeta).im : ℝ) : ℂ)‖ = 2 := by
  obtain ⟨h20, hc, hr⟩ := I0_center_radius
  have him : ∀ z w : ℂ, -2 * (z * star w).im = 2 * (w * star z).im := fun z w ↦ by
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [spinalSphere_eq_cyganSphere rfl h20, hc, hr, Set.mem_smul_set_iff_inv_smul_mem,
    Set.mem_ofPred_eq, ← cyganDist_smul S ⟨0, 0⟩ (S⁻¹ • p), smul_inv_smul, cyganDist_def]
  set c := S • (⟨0, 0⟩ : Heisenberg)
  rw [Real.sqrt_inj (cyganSqDist_nonneg c p) (by norm_num), cyganSqDist_eq,
    show p.t - c.t - 2 * (c.zeta * star p.zeta).im =
      p.t - c.t + 2 * (p.zeta * star c.zeta).im by linarith [him c.zeta p.zeta]]

/-- Exact Heisenberg coordinate equation of $T^{(11)}(\mathcal{S}_0)$:
$\bigl\| \|\zeta\|^2 + i(t - 2\sqrt{11}) \bigr\| = 2$. -/
theorem mem_tHeis11_smul_spinalSphere_iff {p : Heisenberg} :
    p ∈ tHeis11 • spinalSphere (PU21.mk I0) ↔
      ‖((‖p.zeta‖ ^ 2 : ℝ) : ℂ) + Complex.I * ((p.t - 2 * Real.sqrt 11 : ℝ) : ℂ)‖ = 2 := by
  rw [mem_smul_spinalSphere_mk_I0_iff, tHeis11_smul]; simp

/-- Exact Heisenberg coordinate equation of $R_3^{(11)}(\mathcal{S}_0)$:
$\bigl\| \|\zeta - \omega_{11}\|^2 + i\bigl(t - \sqrt{11} +
2\,\mathrm{Im}(\overline{\omega}_{11}\zeta)\bigr) \bigr\| = 2$. -/
theorem mem_r3Heis11_smul_spinalSphere_iff {p : Heisenberg} :
    p ∈ r3Heis11 • spinalSphere (PU21.mk I0) ↔
      ‖((‖p.zeta - omega11‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((p.t - Real.sqrt 11 + 2 * (star omega11 * p.zeta).im : ℝ) : ℂ)‖ = 2 := by
  rw [mem_smul_spinalSphere_mk_I0_iff, r3Heis11_smul]
  simp only [neg_zero, zero_add, mul_zero, Complex.zero_im, add_zero,
    mul_comm p.zeta (star omega11)]

/-- Exact Heisenberg coordinate equation of $(R_3^{(11)})^{-1}(\mathcal{S}_0)$:
$\bigl\| \|\zeta - \omega_{11}\|^2 + i\bigl(t + \sqrt{11} +
2\,\mathrm{Im}(\overline{\omega}_{11}\zeta)\bigr) \bigr\| = 2$. -/
theorem mem_r3Heis11_inv_smul_spinalSphere_iff {p : Heisenberg} :
    p ∈ r3Heis11⁻¹ • spinalSphere (PU21.mk I0) ↔
      ‖((‖p.zeta - omega11‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((p.t + Real.sqrt 11 + 2 * (star omega11 * p.zeta).im : ℝ) : ℂ)‖ = 2 := by
  rw [mem_smul_spinalSphere_mk_I0_iff, r3Heis11_inv_eq, mul_smul, r3Heis11_smul, tHeis11_inv_smul]
  simp only [neg_zero, zero_add, mul_zero, Complex.zero_im, add_zero,
    mul_comm p.zeta (star omega11)]
  rw [show p.t - (Real.sqrt 11 - 2 * Real.sqrt 11) = p.t + Real.sqrt 11 by ring]

private lemma norm_ofReal_add_I_mul_ofReal_sq (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]; ring

/-- Counterexample witness for $T^{(11)}(\mathcal{S}_0)$: $p = (i\sqrt{2}, 2\sqrt{11})$ lies on
$T^{(11)}(\mathcal{S}_0)$, whereas adding $+2i\,\mathrm{Im}\,\zeta$ yields norm $\sqrt{12}$
(neither $4$ nor $2$). -/
theorem tHeis11_spinalSphere_counterexample :
    let p : Heisenberg := ⟨Complex.I * ((Real.sqrt 2 : ℝ) : ℂ), 2 * Real.sqrt 11⟩
    p ∈ tHeis11 • spinalSphere (PU21.mk I0) ∧
      ‖((‖p.zeta‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((p.t - 2 * Real.sqrt 11 + 2 * p.zeta.im : ℝ) : ℂ)‖ ≠ 4 ∧
      ‖((‖p.zeta‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((p.t - 2 * Real.sqrt 11 + 2 * p.zeta.im : ℝ) : ℂ)‖ ≠ 2 := by
  intro p
  have hnorm_p : ‖p.zeta‖ ^ 2 = 2 := by
    dsimp only [p]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]
  have hlhs_sq : ‖((‖p.zeta‖ ^ 2 : ℝ) : ℂ) +
      Complex.I * ((p.t - 2 * Real.sqrt 11 + 2 * p.zeta.im : ℝ) : ℂ)‖ ^ 2 = 12 := by
    rw [norm_ofReal_add_I_mul_ofReal_sq, hnorm_p, show p.zeta.im = Real.sqrt 2 by simp [p]]
    dsimp only [p]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨by rw [mem_tHeis11_smul_spinalSphere_iff, hnorm_p]; dsimp only [p]; norm_num,
    fun h4 ↦ by rw [h4] at hlhs_sq; norm_num at hlhs_sq,
    fun h2 ↦ by rw [h2] at hlhs_sq; norm_num at hlhs_sq⟩

private lemma sqrt2_origin_mem_spinalSphere :
    (⟨((Real.sqrt 2 : ℝ) : ℂ), 0⟩ : Heisenberg) ∈ spinalSphere (PU21.mk I0) := by
  have hmem : (⟨((Real.sqrt 2 : ℝ) : ℂ), 0⟩ : Heisenberg) ∈
      (1 : IsomHeisenberg) • spinalSphere (PU21.mk I0) := by
    rw [mem_smul_spinalSphere_mk_I0_iff, one_smul]
    simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simpa [one_smul] using hmem

/-- Counterexample witness for $R_3^{(11)}(\mathcal{S}_0)$: $p = R_3^{(11)}(\sqrt{2}, 0)$ lies on
$R_3^{(11)}(\mathcal{S}_0)$, whereas subtracting $2\,\mathrm{Im}(\overline{\omega}_{11}\zeta)$ in
the vertical coordinate yields norm $\sqrt{92}$ (neither $2$ nor $4$). -/
theorem r3Heis11_spinalSphere_counterexample :
    let p : Heisenberg := r3Heis11 • ⟨((Real.sqrt 2 : ℝ) : ℂ), 0⟩
    p ∈ r3Heis11 • spinalSphere (PU21.mk I0) ∧
      p.t - Real.sqrt 11 - 2 * (star omega11 * p.zeta).im ≠ 0 ∧
      ‖((‖p.zeta - omega11‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((p.t - Real.sqrt 11 - 2 * (star omega11 * p.zeta).im : ℝ) : ℂ)‖ ≠ 2 ∧
      ‖((‖p.zeta - omega11‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((p.t - Real.sqrt 11 - 2 * (star omega11 * p.zeta).im : ℝ) : ℂ)‖ ≠ 4 := by
  intro p
  have hdiff_sq : ‖p.zeta - omega11‖ ^ 2 = 2 := by
    dsimp only [p]; rw [r3Heis11_smul]; simp only [add_sub_cancel_right, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have him_val : p.t - Real.sqrt 11 - 2 * (star omega11 * p.zeta).im =
      -2 * Real.sqrt 11 * Real.sqrt 2 := by
    dsimp only [p]; rw [r3Heis11_smul]; dsimp only
    have hconj : (star omega11 * (-((Real.sqrt 2 : ℝ) : ℂ) + omega11)).im =
        -(star omega11 * ((Real.sqrt 2 : ℝ) : ℂ)).im := by
      rw [mul_add, mul_neg, Complex.add_im, Complex.neg_im,
        show (star omega11 * omega11).im = 0 by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im], add_zero]
    have hs : (star omega11 * ((Real.sqrt 2 : ℝ) : ℂ)).im = -Real.sqrt 11 * Real.sqrt 2 / 2 := by
      rw [star_omega11, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
      simp only [div_mul_eq_mul_div, Complex.div_ofReal_im, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hconj, hs]; ring
  have hlhs_sq : ‖((‖p.zeta - omega11‖ ^ 2 : ℝ) : ℂ) +
      Complex.I * ((p.t - Real.sqrt 11 - 2 * (star omega11 * p.zeta).im : ℝ) : ℂ)‖ ^ 2 = 92 := by
    rw [norm_ofReal_add_I_mul_ofReal_sq, hdiff_sq, him_val]
    calc (2 : ℝ) ^ 2 + (-2 * Real.sqrt 11 * Real.sqrt 2) ^ 2
        = 4 + 4 * Real.sqrt 11 ^ 2 * Real.sqrt 2 ^ 2 := by ring
      _ = 92 := by rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨Set.smul_mem_smul_set sqrt2_origin_mem_spinalSphere,
    by rw [him_val]; linarith [show 0 < Real.sqrt 11 * Real.sqrt 2 by positivity],
    fun h2 ↦ by rw [h2] at hlhs_sq; norm_num at hlhs_sq,
    fun h4 ↦ by rw [h4] at hlhs_sq; norm_num at hlhs_sq⟩

/-- Counterexample witness for $(R_3^{(11)})^{-1}(\mathcal{S}_0)$:
$p = (R_3^{(11)})^{-1}(\sqrt{2}, 0)$ lies on $(R_3^{(11)})^{-1}(\mathcal{S}_0)$, whereas
subtracting $2\,\mathrm{Im}(\overline{\omega}_{11}\zeta)$ in the vertical coordinate yields norm
$\sqrt{92}$ (neither $2$ nor $4$). -/
theorem r3Heis11_inv_spinalSphere_counterexample :
    let p : Heisenberg := r3Heis11⁻¹ • ⟨((Real.sqrt 2 : ℝ) : ℂ), 0⟩
    p ∈ r3Heis11⁻¹ • spinalSphere (PU21.mk I0) ∧
      p.t + Real.sqrt 11 - 2 * (star omega11 * p.zeta).im ≠ 0 ∧
      ‖((‖p.zeta - omega11‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((p.t + Real.sqrt 11 - 2 * (star omega11 * p.zeta).im : ℝ) : ℂ)‖ ≠ 2 ∧
      ‖((‖p.zeta - omega11‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((p.t + Real.sqrt 11 - 2 * (star omega11 * p.zeta).im : ℝ) : ℂ)‖ ≠ 4 := by
  intro p; let q : Heisenberg := r3Heis11 • ⟨((Real.sqrt 2 : ℝ) : ℂ), 0⟩
  have hpq : p = tHeis11⁻¹ • q := by dsimp only [p, q]; rw [r3Heis11_inv_eq, mul_smul]
  have hpz : p.zeta = q.zeta := by rw [hpq, tHeis11_inv_smul]
  have hpt : p.t + Real.sqrt 11 = q.t - Real.sqrt 11 := by
    rw [hpq, tHeis11_inv_smul]; dsimp only; ring
  have hmain := r3Heis11_spinalSphere_counterexample; dsimp only at hmain
  obtain ⟨_, him_ne, h2, h4⟩ := hmain; rw [hpz, hpt]
  exact ⟨Set.smul_mem_smul_set sqrt2_origin_mem_spinalSphere, him_ne, h2, h4⟩

end SpinalSphereNotes11

end Papers.arxiv_1006_3331
