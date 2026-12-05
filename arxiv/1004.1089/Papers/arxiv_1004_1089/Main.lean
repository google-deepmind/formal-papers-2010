module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catalin Barbu, "Smarandache's Cevian
   Triangle Theorem in The Einstein Relativistic Velocity Model of Hyperbolic Geometry",
   arXiv:1004.1089 (v1), https://arxiv.org/abs/1004.1089v1. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1004_1089.Basic

/-!
# Smarandache's Cevian Triangle Theorem in the Einstein Velocity Model (`arXiv:1004.1089v1`)

Complete formalization of Section 2 of Cătălin Barbu, *Smarandache's Cevian Triangle Theorem in
The Einstein Relativistic Velocity Model of Hyperbolic Geometry* (`arXiv:1004.1089v1`, 2010):
- Hyperbolic Ceva identity (eq. `(1)`),
- Hyperbolic Menelaus identities on sub-gyrotriangles $AA_1B$, $BB_1C$, $CC_1A$ (eqs. `(2)`–`(4)`),
- Individual cevian-segment ratios $\frac{\gamma_{|PA|}|PA|}{\gamma_{|PA_1|}|PA_1|}$ and its
  cyclic counterparts (eqs. `(5)`–`(7)`),
- Product factorization and cancellation via Ceva's relation (eqs. `(8)`–`(9)`),
- **Theorem 3** (`smarandache_cevian_triangle_einstein`): Smarandache's cevian triangle theorem in
  the Einstein relativistic velocity model of hyperbolic geometry,
- Non-vacuity witness (`exists_cevian_gyrotriangle_witness`) in the unit planar Einstein ball.

## Main declarations

- `Papers.arxiv_1004_1089.ceva_relation`: equation `(1)`.
- `Papers.arxiv_1004_1089.menelaus_relation_AA1B`,
  `Papers.arxiv_1004_1089.menelaus_relation_BB1C`,
  `Papers.arxiv_1004_1089.menelaus_relation_CC1A`: equations `(2)`, `(3)`, `(4)`.
- `Papers.arxiv_1004_1089.cevian_ratio_PA`,
  `Papers.arxiv_1004_1089.cevian_ratio_PB`,
  `Papers.arxiv_1004_1089.cevian_ratio_PC`: equations `(5)`, `(6)`, `(7)`.
- `Papers.arxiv_1004_1089.cevian_ratio_prod_unreduced`,
  `Papers.arxiv_1004_1089.cevian_side_prod_eq_one`: equations `(8)` and `(9)`.
- `Papers.arxiv_1004_1089.smarandache_cevian_triangle_einstein`: **Theorem 3**.
- `Papers.arxiv_1004_1089.exists_cevian_gyrotriangle_witness`: non-vacuity witness in
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Read against `main.tex` (`arXiv:1004.1089v1`):
- Section 2, Equation `(1)` (lines 287–294): `ceva_relation`.
- Section 2, Equations `(2)`–`(4)` (lines 298–325): `menelaus_relation_AA1B`,
  `menelaus_relation_BB1C`, `menelaus_relation_CC1A`.
- Section 2, Equations `(5)`–`(7)` (lines 327–355): `cevian_ratio_PA`, `cevian_ratio_PB`,
  `cevian_ratio_PC`.
- Section 2, Equations `(8)`–`(9)` (lines 357–388): `cevian_ratio_prod_unreduced`,
  `cevian_side_prod_eq_one`.
- Section 2, Theorem 3 (lines 266–283, 390–404): `smarandache_cevian_triangle_einstein`.

## Formalization notes

- Section 2 (lines 286, 296, 306, 316): the proof prose swaps the labels "theorem 2" and
  "theorem 1" (equation `(1)` is the hyperbolic theorem of Ceva; equations `(2)`–`(4)` are the
  hyperbolic theorem of Menelaus).
- Section 2 (line 286): the text cites `(see Figure)`, though no figure file is included in
  `arXiv:1004.1089v1`.
-/

@[expose] public section

open PaperLib Set
open scoped Affine

namespace Papers.arxiv_1004_1089

section MainTheorems

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Equation `(1)`** (Hyperbolic Ceva relation for the cevian gyrotriangle $A_1 B_1 C_1$):
$$\gamma_{|AC_1|}|AC_1| \cdot \gamma_{|BA_1|}|BA_1| \cdot \gamma_{|CB_1|}|CB_1| =
  \gamma_{|AB_1|}|AB_1| \cdot \gamma_{|BC_1|}|BC_1| \cdot \gamma_{|CA_1|}|CA_1|.$$ -/
theorem ceva_relation {s : ℝ} {A B C P A₁ B₁ C₁ : V}
    (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    gyroLength s A C₁ * gyroLength s B A₁ * gyroLength s C B₁ =
      gyroLength s A B₁ * gyroLength s B C₁ * gyroLength s C A₁ := by
  have hceva := EinsteinBall.hyperbolic_ceva h.pos_s
    h.norm_A_lt h.norm_B_lt h.norm_C_lt
    h.norm_A₁_lt h.norm_B₁_lt h.norm_C₁_lt
    h.not_collinear_ABC h.mem_affineSpan_ABC
    h.not_collinear_ABP h.not_collinear_BCP h.not_collinear_CAP
    h.collinear_APA₁ h.collinear_BCA₁
    h.collinear_BPB₁ h.collinear_CAB₁
    h.collinear_CPC₁ h.collinear_ABC₁
  change ((gyroLength s A C₁ / gyroLength s B C₁) *
      (gyroLength s B A₁ / gyroLength s C A₁)) *
    (gyroLength s C B₁ / gyroLength s A B₁) = 1 at hceva
  have hd1 : 0 < gyroLength s B C₁ :=
    gyroLength_pos h.pos_s h.norm_B_lt h.norm_C₁_lt h.C₁_ne_B.symm
  have hd2 : 0 < gyroLength s C A₁ :=
    gyroLength_pos h.pos_s h.norm_C_lt h.norm_A₁_lt h.A₁_ne_C.symm
  have hd3 : 0 < gyroLength s A B₁ :=
    gyroLength_pos h.pos_s h.norm_A_lt h.norm_B₁_lt h.B₁_ne_A.symm
  rw [div_mul_div_comm, div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero hd1.ne' hd2.ne') hd3.ne')] at hceva
  calc gyroLength s A C₁ * gyroLength s B A₁ * gyroLength s C B₁
      = gyroLength s B C₁ * gyroLength s C A₁ * gyroLength s A B₁ := hceva
    _ = gyroLength s A B₁ * gyroLength s B C₁ * gyroLength s C A₁ := by ring

/-- **Equation `(2)`** (Hyperbolic Menelaus relation on gyrotriangle $AA_1B$ cut by $CC_1$):
$$\gamma_{|AC_1|}|AC_1| \cdot \gamma_{|BC|}|BC| \cdot \gamma_{|A_1P|}|A_1P| =
  \gamma_{|AP|}|AP| \cdot \gamma_{|A_1C|}|A_1C| \cdot \gamma_{|BC_1|}|BC_1|.$$ -/
theorem menelaus_relation_AA1B {s : ℝ} {A B C P A₁ B₁ C₁ : V}
    (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    gyroLength s A C₁ * gyroLength s B C * gyroLength s A₁ P =
      gyroLength s A P * gyroLength s A₁ C * gyroLength s B C₁ := by
  have hmen := EinsteinBall.hyperbolic_menelaus h.pos_s
    h.norm_A_lt h.norm_A₁_lt h.norm_B_lt
    h.norm_P_lt h.norm_C_lt h.norm_C₁_lt
    h.not_collinear_AA1B
    h.collinear_AA1_P h.ne_AP.symm h.P_ne_A₁
    h.collinear_A1B_C h.A₁_ne_C.symm h.ne_BC.symm
    h.collinear_AB_C1 h.C₁_ne_A h.C₁_ne_B
    h.collinear_P_C_C1
  change ((gyroLength s A P / gyroLength s A₁ P) *
      (gyroLength s A₁ C / gyroLength s B C)) *
    (gyroLength s B C₁ / gyroLength s A C₁) = 1 at hmen
  have hd1 : 0 < gyroLength s A₁ P :=
    gyroLength_pos h.pos_s h.norm_A₁_lt h.norm_P_lt h.P_ne_A₁.symm
  have hd2 : 0 < gyroLength s B C :=
    gyroLength_pos h.pos_s h.norm_B_lt h.norm_C_lt h.ne_BC
  have hd3 : 0 < gyroLength s A C₁ :=
    gyroLength_pos h.pos_s h.norm_A_lt h.norm_C₁_lt h.C₁_ne_A.symm
  rw [div_mul_div_comm, div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero hd1.ne' hd2.ne') hd3.ne')] at hmen
  calc gyroLength s A C₁ * gyroLength s B C * gyroLength s A₁ P
      = gyroLength s A₁ P * gyroLength s B C * gyroLength s A C₁ := by ring
    _ = gyroLength s A P * gyroLength s A₁ C * gyroLength s B C₁ := hmen.symm

/-- **Equation `(3)`** (Hyperbolic Menelaus relation on gyrotriangle $BB_1C$ cut by $AA_1$):
$$\gamma_{|BA_1|}|BA_1| \cdot \gamma_{|CA|}|CA| \cdot \gamma_{|B_1P|}|B_1P| =
  \gamma_{|BP|}|BP| \cdot \gamma_{|B_1A|}|B_1A| \cdot \gamma_{|CA_1|}|CA_1|.$$ -/
theorem menelaus_relation_BB1C {s : ℝ} {A B C P A₁ B₁ C₁ : V}
    (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    gyroLength s B A₁ * gyroLength s C A * gyroLength s B₁ P =
      gyroLength s B P * gyroLength s B₁ A * gyroLength s C A₁ :=
  menelaus_relation_AA1B h.rotate

/-- **Equation `(4)`** (Hyperbolic Menelaus relation on gyrotriangle $CC_1A$ cut by $BB_1$):
$$\gamma_{|CB_1|}|CB_1| \cdot \gamma_{|AB|}|AB| \cdot \gamma_{|C_1P|}|C_1P| =
  \gamma_{|CP|}|CP| \cdot \gamma_{|C_1B|}|C_1B| \cdot \gamma_{|AB_1|}|AB_1|.$$ -/
theorem menelaus_relation_CC1A {s : ℝ} {A B C P A₁ B₁ C₁ : V}
    (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    gyroLength s C B₁ * gyroLength s A B * gyroLength s C₁ P =
      gyroLength s C P * gyroLength s C₁ B * gyroLength s A B₁ :=
  menelaus_relation_AA1B h.rotate.rotate

/-- **Equation `(5)`** (Cevian ratio along $AP$):
$$\frac{\gamma_{|PA|}|PA|}{\gamma_{|PA_1|}|PA_1|} =
  \frac{\gamma_{|BC|}|BC|}{\gamma_{|BA_1|}|BA_1|} \cdot
  \frac{\gamma_{|B_1A|}|B_1A|}{\gamma_{|B_1C|}|B_1C|}.$$ -/
theorem cevian_ratio_PA {s : ℝ} {A B C P A₁ B₁ C₁ : V}
    (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    gyroLength s P A / gyroLength s P A₁ =
      (gyroLength s B C / gyroLength s B A₁) *
        (gyroLength s B₁ A / gyroLength s B₁ C) := by
  have h1 := ceva_relation h
  have h2 := menelaus_relation_AA1B h
  rw [gyroLength_comm h.pos_s h.norm_P_lt h.norm_A_lt,
    gyroLength_comm h.pos_s h.norm_P_lt h.norm_A₁_lt,
    gyroLength_comm h.pos_s h.norm_B₁_lt h.norm_A_lt,
    gyroLength_comm h.pos_s h.norm_B₁_lt h.norm_C_lt,
    div_mul_div_comm]
  have hd_l : 0 < gyroLength s A₁ P :=
    gyroLength_pos h.pos_s h.norm_A₁_lt h.norm_P_lt h.P_ne_A₁.symm
  have hd_r1 : 0 < gyroLength s B A₁ :=
    gyroLength_pos h.pos_s h.norm_B_lt h.norm_A₁_lt h.A₁_ne_B.symm
  have hd_r2 : 0 < gyroLength s C B₁ :=
    gyroLength_pos h.pos_s h.norm_C_lt h.norm_B₁_lt h.B₁_ne_C.symm
  rw [div_eq_div_iff hd_l.ne' (mul_ne_zero hd_r1.ne' hd_r2.ne')]
  have hscale1 : 0 < gyroLength s A C₁ :=
    gyroLength_pos h.pos_s h.norm_A_lt h.norm_C₁_lt h.C₁_ne_A.symm
  have hscale2 : 0 < gyroLength s B C₁ :=
    gyroLength_pos h.pos_s h.norm_B_lt h.norm_C₁_lt h.C₁_ne_B.symm
  have hscale3 : 0 < gyroLength s C A₁ :=
    gyroLength_pos h.pos_s h.norm_C_lt h.norm_A₁_lt h.A₁_ne_C.symm
  have hscale : 0 < gyroLength s A C₁ * gyroLength s B C₁ * gyroLength s C A₁ := by positivity
  apply mul_right_cancel₀ hscale.ne'
  rw [gyroLength_comm h.pos_s h.norm_A₁_lt h.norm_C_lt] at h2
  calc (gyroLength s A P * (gyroLength s B A₁ * gyroLength s C B₁)) *
          (gyroLength s A C₁ * gyroLength s B C₁ * gyroLength s C A₁)
      = (gyroLength s A P * gyroLength s C A₁ * gyroLength s B C₁) *
          (gyroLength s A C₁ * gyroLength s B A₁ * gyroLength s C B₁) := by ring
    _ = (gyroLength s A C₁ * gyroLength s B C * gyroLength s A₁ P) *
          (gyroLength s A B₁ * gyroLength s B C₁ * gyroLength s C A₁) := by rw [← h2, h1]
    _ = (gyroLength s B C * gyroLength s A B₁ * gyroLength s A₁ P) *
          (gyroLength s A C₁ * gyroLength s B C₁ * gyroLength s C A₁) := by ring

/-- **Equation `(6)`** (Cevian ratio along $BP$):
$$\frac{\gamma_{|PB|}|PB|}{\gamma_{|PB_1|}|PB_1|} =
  \frac{\gamma_{|CA|}|CA|}{\gamma_{|CB_1|}|CB_1|} \cdot
  \frac{\gamma_{|C_1B|}|C_1B|}{\gamma_{|C_1A|}|C_1A|}.$$ -/
theorem cevian_ratio_PB {s : ℝ} {A B C P A₁ B₁ C₁ : V}
    (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    gyroLength s P B / gyroLength s P B₁ =
      (gyroLength s C A / gyroLength s C B₁) *
        (gyroLength s C₁ B / gyroLength s C₁ A) :=
  cevian_ratio_PA h.rotate

/-- **Equation `(7)`** (Cevian ratio along $CP$):
$$\frac{\gamma_{|PC|}|PC|}{\gamma_{|PC_1|}|PC_1|} =
  \frac{\gamma_{|AB|}|AB|}{\gamma_{|AC_1|}|AC_1|} \cdot
  \frac{\gamma_{|A_1C|}|A_1C|}{\gamma_{|A_1B|}|A_1B|}.$$ -/
theorem cevian_ratio_PC {s : ℝ} {A B C P A₁ B₁ C₁ : V}
    (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    gyroLength s P C / gyroLength s P C₁ =
      (gyroLength s A B / gyroLength s A C₁) *
        (gyroLength s A₁ C / gyroLength s A₁ B) :=
  cevian_ratio_PA h.rotate.rotate

/-- **Equation `(8)`** (Product of the three cevian ratios before cancelling the cyclic side
ratio):
$$\frac{\gamma_{|PA|}|PA|}{\gamma_{|PA_1|}|PA_1|} \cdot
  \frac{\gamma_{|PB|}|PB|}{\gamma_{|PB_1|}|PB_1|} \cdot
  \frac{\gamma_{|PC|}|PC|}{\gamma_{|PC_1|}|PC_1|} =
  \frac{\gamma_{|AB|}|AB| \cdot \gamma_{|BC|}|BC| \cdot \gamma_{|CA|}|CA|}
    {\gamma_{|A_1B|}|A_1B| \cdot \gamma_{|B_1C|}|B_1C| \cdot \gamma_{|C_1A|}|C_1A|} \cdot
  \frac{\gamma_{|B_1A|}|B_1A| \cdot \gamma_{|C_1B|}|C_1B| \cdot \gamma_{|A_1C|}|A_1C|}
    {\gamma_{|A_1B|}|A_1B| \cdot \gamma_{|B_1C|}|B_1C| \cdot \gamma_{|C_1A|}|C_1A|}.$$ -/
theorem cevian_ratio_prod_unreduced {s : ℝ} {A B C P A₁ B₁ C₁ : V}
    (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    (gyroLength s P A / gyroLength s P A₁) *
        (gyroLength s P B / gyroLength s P B₁) *
        (gyroLength s P C / gyroLength s P C₁) =
      ((gyroLength s A B * gyroLength s B C * gyroLength s C A) /
          (gyroLength s A₁ B * gyroLength s B₁ C * gyroLength s C₁ A)) *
        ((gyroLength s B₁ A * gyroLength s C₁ B * gyroLength s A₁ C) /
          (gyroLength s A₁ B * gyroLength s B₁ C * gyroLength s C₁ A)) := by
  rw [cevian_ratio_PA h, cevian_ratio_PB h, cevian_ratio_PC h,
    div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
    div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
  congr 1
  · ring
  · rw [gyroLength_comm h.pos_s h.norm_B_lt h.norm_A₁_lt,
      gyroLength_comm h.pos_s h.norm_C_lt h.norm_B₁_lt,
      gyroLength_comm h.pos_s h.norm_A_lt h.norm_C₁_lt]
    ring

/-- **Equation `(9)`** (Unit ratio of cyclic cevian-foot segments):
$$\frac{\gamma_{|B_1A|}|B_1A| \cdot \gamma_{|C_1B|}|C_1B| \cdot \gamma_{|A_1C|}|A_1C|}
  {\gamma_{|A_1B|}|A_1B| \cdot \gamma_{|B_1C|}|B_1C| \cdot \gamma_{|C_1A|}|C_1A|} = 1.$$ -/
theorem cevian_side_prod_eq_one {s : ℝ} {A B C P A₁ B₁ C₁ : V}
    (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    (gyroLength s B₁ A * gyroLength s C₁ B * gyroLength s A₁ C) /
      (gyroLength s A₁ B * gyroLength s B₁ C * gyroLength s C₁ A) = 1 := by
  have h1 := ceva_relation h
  rw [gyroLength_comm h.pos_s h.norm_B₁_lt h.norm_A_lt,
    gyroLength_comm h.pos_s h.norm_C₁_lt h.norm_B_lt,
    gyroLength_comm h.pos_s h.norm_A₁_lt h.norm_C_lt,
    gyroLength_comm h.pos_s h.norm_A₁_lt h.norm_B_lt,
    gyroLength_comm h.pos_s h.norm_B₁_lt h.norm_C_lt,
    gyroLength_comm h.pos_s h.norm_C₁_lt h.norm_A_lt]
  have hd1 : 0 < gyroLength s B A₁ :=
    gyroLength_pos h.pos_s h.norm_B_lt h.norm_A₁_lt h.A₁_ne_B.symm
  have hd2 : 0 < gyroLength s C B₁ :=
    gyroLength_pos h.pos_s h.norm_C_lt h.norm_B₁_lt h.B₁_ne_C.symm
  have hd3 : 0 < gyroLength s A C₁ :=
    gyroLength_pos h.pos_s h.norm_A_lt h.norm_C₁_lt h.C₁_ne_A.symm
  rw [div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero hd1.ne' hd2.ne') hd3.ne')]
  calc gyroLength s A B₁ * gyroLength s B C₁ * gyroLength s C A₁
      = gyroLength s A C₁ * gyroLength s B A₁ * gyroLength s C B₁ := h1.symm
    _ = gyroLength s B A₁ * gyroLength s C B₁ * gyroLength s A C₁ := by ring

/-- **Theorem 3** (**Smarandache's Cevian Triangle Theorem in the Einstein Relativistic Velocity
Model of Hyperbolic Geometry**, Barbu 2010):
If $A_1 B_1 C_1$ is the cevian gyrotriangle of a gyropoint $P$ with respect to the gyrotriangle
$ABC$ in the Einstein gyrovector space $B_V(0, s)$, then
$$\frac{\gamma_{|PA|}|PA|}{\gamma_{|PA_1|}|PA_1|} \cdot
  \frac{\gamma_{|PB|}|PB|}{\gamma_{|PB_1|}|PB_1|} \cdot
  \frac{\gamma_{|PC|}|PC|}{\gamma_{|PC_1|}|PC_1|} =
  \frac{\gamma_{|AB|}|AB| \cdot \gamma_{|BC|}|BC| \cdot \gamma_{|CA|}|CA|}
    {\gamma_{|AB_1|}|AB_1| \cdot \gamma_{|BC_1|}|BC_1| \cdot \gamma_{|CA_1|}|CA_1|}.$$ -/
theorem smarandache_cevian_triangle_einstein {s : ℝ} {A B C P A₁ B₁ C₁ : V}
    (h : IsCevianGyrotriangle s A B C P A₁ B₁ C₁) :
    (gyroLength s P A / gyroLength s P A₁) *
        (gyroLength s P B / gyroLength s P B₁) *
        (gyroLength s P C / gyroLength s P C₁) =
      (gyroLength s A B * gyroLength s B C * gyroLength s C A) /
        (gyroLength s A B₁ * gyroLength s B C₁ * gyroLength s C A₁) := by
  rw [cevian_ratio_prod_unreduced h, cevian_side_prod_eq_one h, mul_one,
    gyroLength_comm h.pos_s h.norm_A₁_lt h.norm_B_lt,
    gyroLength_comm h.pos_s h.norm_B₁_lt h.norm_C_lt,
    gyroLength_comm h.pos_s h.norm_C₁_lt h.norm_A_lt,
    ← ceva_relation h]
  congr 1
  ring

end MainTheorems

section NonVacuity

private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x, y]

private lemma norm_pt2_lt_one {x y : ℝ} (hxy : x ^ 2 + y ^ 2 < 1) : ‖pt2 x y‖ < 1 := by
  have hsq : ‖pt2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, pt2, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (pt2 x y)]

private lemma gyrocollinear_of_affine_combo {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {s : ℝ} (hs : 0 < s) {u v w : V}
    (hu : ‖u‖ < s) (hv : ‖v‖ < s) (hw : ‖w‖ < s) (t : ℝ)
    (ht : w = (1 - t) • u + t • v) :
    EinsteinBall.Gyrocollinear s ({u, v, w} : Set V) := by
  refine (EinsteinBall.gyrocollinear_iff_collinear hs ?_).mpr ?_
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hu
    · exact hv
    · exact hw
  · have hmem : w ∈ line[ℝ, u, v] := by
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨t, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ht]; module
    have hset : ({w, u, v} : Set V) = {u, v, w} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [← hset]
    exact collinear_insert_of_mem_affineSpan_pair hmem

private lemma not_collinear_pt2 {x₁ y₁ x₂ y₂ x₃ y₃ : ℝ}
    (hdet : (x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁) ≠ 0) :
    ¬ Collinear ℝ ({pt2 x₁ y₁, pt2 x₂ y₂, pt2 x₃ y₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  have hne : pt2 x₁ y₁ ≠ pt2 x₂ y₂ := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp only [pt2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    exact hdet (by rw [h0, h1]; ring)
  have hmem : pt2 x₃ y₃ ∈ line[ℝ, pt2 x₁ y₁, pt2 x₂ y₂] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
  have hr0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hr
  have hr1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hr
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, pt2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hr0 hr1
  apply hdet
  rw [← hr0, ← hr1]; ring

private lemma not_gyrocollinear_pt2 {x₁ y₁ x₂ y₂ x₃ y₃ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 < 1) (h2 : x₂ ^ 2 + y₂ ^ 2 < 1) (h3 : x₃ ^ 2 + y₃ ^ 2 < 1)
    (hdet : (x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁) ≠ 0) :
    ¬ EinsteinBall.Gyrocollinear 1
      ({pt2 x₁ y₁, pt2 x₂ y₂, pt2 x₃ y₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  refine not_collinear_pt2 hdet
    ((EinsteinBall.gyrocollinear_iff_collinear zero_lt_one ?_).mp hcol)
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact norm_pt2_lt_one h1
  · exact norm_pt2_lt_one h2
  · exact norm_pt2_lt_one h3

/-- Concrete non-vacuity witness in the planar unit Einstein ball (`EuclideanSpace ℝ (Fin 2)`,
$s = 1$): $A = (0, 0)$, $B = (1/2, 0)$, $C = (0, 1/2)$, $P = (1/8, 1/8)$, $A_1 = (1/4, 1/4)$,
$B_1 = (0, 1/6)$, $C_1 = (1/6, 0)$ satisfy `IsCevianGyrotriangle 1 A B C P A₁ B₁ C₁` and hence
the full hypotheses of `smarandache_cevian_triangle_einstein`. -/
theorem exists_cevian_gyrotriangle_witness :
    ∃ A B C P A₁ B₁ C₁ : EuclideanSpace ℝ (Fin 2),
      IsCevianGyrotriangle 1 A B C P A₁ B₁ C₁ := by
  let A := pt2 0 0
  let B := pt2 (1 / 2) 0
  let C := pt2 0 (1 / 2)
  let P := pt2 (1 / 8) (1 / 8)
  let A₁ := pt2 (1 / 4) (1 / 4)
  let B₁ := pt2 0 (1 / 6)
  let C₁ := pt2 (1 / 6) 0
  refine ⟨A, B, C, P, A₁, B₁, C₁, zero_lt_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact norm_pt2_lt_one (by norm_num)
  · exact norm_pt2_lt_one (by norm_num)
  · exact norm_pt2_lt_one (by norm_num)
  · exact norm_pt2_lt_one (by norm_num)
  · exact norm_pt2_lt_one (by norm_num)
  · exact norm_pt2_lt_one (by norm_num)
  · exact norm_pt2_lt_one (by norm_num)
  · exact not_gyrocollinear_pt2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hA₁_eq : A₁ = (1 - (1 / 2 : ℝ)) • B + (1 / 2 : ℝ) • C := by
      ext i; fin_cases i <;> simp [A₁, B, C, pt2] <;> norm_num
    have hP_eq : P = (1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • A₁ := by
      ext i; fin_cases i <;> simp [P, A, A₁, pt2] <;> norm_num
    have hA_mem : A ∈ affineSpan ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_affineSpan ℝ _ (by simp)
    have hA₁_mem : A₁ ∈ affineSpan ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hmem : A₁ ∈ line[ℝ, B, C] := by
        rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
        refine ⟨1 / 2, ?_⟩
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hA₁_eq]; module
      exact affineSpan_mono ℝ (by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        tauto) hmem
    have hmem : P ∈ line[ℝ, A, A₁] := by
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨1 / 2, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hP_eq]; module
    exact affineSpan_pair_le_of_mem_of_mem hA_mem hA₁_mem hmem
  · exact not_gyrocollinear_pt2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_gyrocollinear_pt2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact not_gyrocollinear_pt2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine gyrocollinear_of_affine_combo zero_lt_one
      (norm_pt2_lt_one (by norm_num)) (norm_pt2_lt_one (by norm_num))
      (norm_pt2_lt_one (by norm_num)) 2 ?_
    ext i; fin_cases i <;> simp [A₁, A, P, pt2] <;> norm_num
  · refine gyrocollinear_of_affine_combo zero_lt_one
      (norm_pt2_lt_one (by norm_num)) (norm_pt2_lt_one (by norm_num))
      (norm_pt2_lt_one (by norm_num)) (1 / 2) ?_
    ext i; fin_cases i <;> simp [A₁, B, C, pt2] <;> norm_num
  · refine gyrocollinear_of_affine_combo zero_lt_one
      (norm_pt2_lt_one (by norm_num)) (norm_pt2_lt_one (by norm_num))
      (norm_pt2_lt_one (by norm_num)) (4 / 3) ?_
    ext i; fin_cases i <;> simp [B₁, B, P, pt2] <;> norm_num
  · refine gyrocollinear_of_affine_combo zero_lt_one
      (norm_pt2_lt_one (by norm_num)) (norm_pt2_lt_one (by norm_num))
      (norm_pt2_lt_one (by norm_num)) (2 / 3) ?_
    ext i; fin_cases i <;> simp [B₁, C, A, pt2]; norm_num
  · refine gyrocollinear_of_affine_combo zero_lt_one
      (norm_pt2_lt_one (by norm_num)) (norm_pt2_lt_one (by norm_num))
      (norm_pt2_lt_one (by norm_num)) (4 / 3) ?_
    ext i; fin_cases i <;> simp [C₁, C, P, pt2] <;> norm_num
  · refine gyrocollinear_of_affine_combo zero_lt_one
      (norm_pt2_lt_one (by norm_num)) (norm_pt2_lt_one (by norm_num))
      (norm_pt2_lt_one (by norm_num)) (1 / 3) ?_
    ext i; fin_cases i <;> simp [C₁, A, B, pt2]; norm_num

end NonVacuity

end Papers.arxiv_1004_1089
