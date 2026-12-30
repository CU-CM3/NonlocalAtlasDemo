module

public import NonLocalLib.Application.P4MatrixRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P4 · Uniform control of the matrix, eigenvalues and inverse in Lemma 5

Use a continuous scalar minorant on the closure and unit sphere.
Lemma 5 follows for both endpoint conventions with the same constants.
The proof requires no continuity of the matrix as a function of the centre.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open InnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {x : V}

/-- The directional integral multiplying the second copy of the shear
coefficient in the printed convention. -/
def axisMass (s : Set V) (w : V → V → ℝ) (x v : V) : ℝ :=
  ∫ y, w x y * ⟪v, direction x y⟫ ^ 2 ∂dom s

theorem axis_int (H : Coefficients s w κ η) (hx : x ∈ s) (v : V) :
    Integrable (fun y => w x y * ⟪v, direction x y⟫ ^ 2) (dom s) := by
  have hm := (innerSL ℝ v).continuous.measurable.comp (direction_meas x)
  refine ((H.mass_int hx).mul_const (‖v‖^2)).mono'
    ((H.mass_int hx).aestronglyMeasurable.mul (hm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with y hy
  have hp := H.rows.nn x hx y hy
  rw [Real.norm_of_nonneg (mul_nonneg hp (sq_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ hp
  have h := (abs_real_inner_le_norm v (direction x y)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (direction_norm x y))
  simpa using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem sample_axis (H : Coefficients s w κ η) (hx : x ∈ s)
    {y : V} (hy : y ∈ s) (v : V) :
    H.l * (1 * sample H.r x v y) ≤ H.r ^ 2 * (w x y * ⟪v,direction x y⟫ ^ 2) := by
  have hp := H.rows.nn x hx y hy
  rw [one_mul]
  rcases le_total H.r (dist x y) with hr|hr
  · rw [sample_off hr,mul_zero]
    positivity
  have hq := sample_le H.r x v y
  rw [show y-x = -(x-y) by abel,inner_neg_right,neg_sq,← direction_mul,mul_pow] at hq
  have ht := mul_le_mul_of_nonneg_left hq H.rows.lower_pos.le
  have hd := pow_le_pow_left₀ dist_nonneg hr 2
  apply ht.trans
  calc
    _ = (dist x y) ^ 2 * (H.l * ⟪v,direction x y⟫ ^ 2) := by ring
    _ ≤ _ := mul_le_mul hd (mul_le_mul_of_nonneg_right (H.rows.strong x hx y hy hr)
      (sq_nonneg _)) (mul_nonneg H.rows.lower_pos.le (sq_nonneg _)) (sq_nonneg _)

-- claim: P4-result-4@1
/-- The lower scalar bound serves in place of a minimum of matrices in
(30). It is uniform both in the centre and in the unit direction. -/
theorem axis_lower (H : Coefficients s w κ η) :
    ∃ b > 0, ∀ x ∈ s, ∀ v : V, b * ‖v‖ ^ 2 ≤ axisMass s w x v := by
  have ha : Damping s (fun _ => 1) :=
    ⟨aestronglyMeasurable_const,fun _ => one_pos,fun _ => le_rfl⟩
  have hr := H.rows.range_pos
  obtain ⟨c,hc,h⟩ := sample_frame ha H.rows.opened H.rows.bounded hr
    H.rows.bounded.isCompact_closure (fun x hx => by
      obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx H.r hr
      exact ⟨y,hy,mem_ball.mpr ((dist_comm y x).trans_lt hd)⟩)
  have hl := H.rows.lower_pos
  refine ⟨H.l*c/H.r^2,by positivity,fun x hx v => ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hr),mul_assoc,mul_comm _ (H.r^2)]
  apply (mul_le_mul_of_nonneg_left (h x (subset_closure hx) v) hl.le).trans
  rw [axisMass,← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae ((sample_integrable ha H.rows.bounded hr x v).const_mul _)
    ((axis_int H hx v).const_mul _)
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with y hy
  exact sample_axis H hx hy v

#print axioms axis_int
#print axioms sample_axis
#print axioms axis_lower

end NonLocalLib.Application.P4.Body

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open InnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {x : V}

/-- The weighted Cauchy estimate uses the actual integrals of (10). -/
theorem first_axis (H : Coefficients s w κ η) (hx : x ∈ s) (v : V) :
    ⟪v,firstRow s w x⟫ ^ 2 ≤ 3 * moment (dom s) w x * axisMass s w x v := by
  let f := fun y => ⟪v,direction x y⟫
  have hw := cut_row (w:=w) H.rows.opened.measurableSet hx
  have hf : (fun y => cut s w x y * f y ^ 2) =ᵐ[dom s]
      (fun y => w x y * ⟪v,direction x y⟫ ^ 2) :=
    hw.mono fun y hy => congrArg (· * f y ^ 2) hy
  have hg : (fun y => cut s w x y * dist x y ^ 2) =ᵐ[dom s] momentDensity w x := by
    filter_upwards [hw] with y hy
    rw [momentDensity,hy,mul_comm]
  have hfg : (fun y => cut s w x y * (f y * dist x y)) =ᵐ[dom s]
      (fun y => ⟪v,rowVector w x y⟫) := by
    filter_upwards [hw] with y hy
    rw [hy,rowVector,real_inner_smul_right,direction_mul]
  have he : (∫ y, cut s w x y * dist x y ^ 2 ∂dom s) = 3 * moment (dom s) w x := by
    rw [integral_congr_ae hg,moment]
    ring
  obtain ⟨d,hd,hm⟩ := H.rows.lower
  have hp : 0 < moment (dom s) w x := hd.trans_le (hm x hx)
  have ht := Kernel.Interaction.weighted_square_bound (w:=cut s w x) (f:=f) (g:=dist x)
    (mul_pos (by norm_num) hp) (H.extend.nn x)
    ((integrable_congr hf).mpr (axis_int H hx v)) ((integrable_congr hg).mpr (H.rows.second hx))
    ((integrable_congr hfg).mpr ((H.vector_int hx).const_inner v)) he.le
  rw [integral_congr_ae hf,integral_congr_ae hfg,integral_inner (H.vector_int hx)] at ht
  exact ht

theorem spare_share {a k m q b : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hm : 0 < m)
    (hb : b ^ 2 ≤ 3 * m * q) :
    0 ≤ a * q + (k - a * m / 3) / m ^ 2 * b ^ 2 := by
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg ha hm.le),
    mul_nonneg hk (sq_nonneg b)]

theorem shear_reserve (e : Endpoints) (H : Coefficients s w κ η) (hx : x ∈ s) (v : V) :
    (η x + H.a₀) * axisMass s w x v ≤ ⟪(∫ y, phiOne e w η x y ∂dom s) v,v⟫ := by
  rw [axisMass,← integral_const_mul,test_operator_integral (phiOne_int e H hx)]
  apply integral_mono_ae ((axis_int H hx v).const_mul _)
    (((phiOne_int e H hx).apply_continuousLinearMap v).inner_const v)
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with y hy
  rw [phiOne,op_scale,rankOne_apply,real_inner_smul_left,real_inner_smul_left,
    real_inner_comm v (direction x y),← sq, mul_assoc]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (e.bounds H hx hy).1)
    (mul_nonneg (H.rows.nn x hx y hy) (sq_nonneg _))

-- claim: P4-result-4@1
/-- Uniformly in the two conventions, the negative part costs at most
one copy of η(x). In particular no positivity of σ or τ is required. -/
theorem matrix29_lower (H : Coefficients s w κ η) :
    ∃ c > 0, ∀ e : Endpoints, ∀ x ∈ s, ∀ v : V,
      c * ‖v‖ ^ 2 ≤ ⟪matrix29 e s w κ η x v,v⟫ := by
  obtain ⟨b,hb,hf⟩ := axis_lower H
  obtain ⟨d,hd,hm⟩ := H.rows.lower
  refine ⟨H.a₀*b,mul_pos H.ap hb,fun e x hx v => ?_⟩
  have hs := spare_share (H.ap.le.trans (H.shear x hx).1)
    (H.kp.le.trans (H.bulk x hx).1) (hd.trans_le (hm x hx)) (first_axis H hx v)
  change 0 ≤ η x * axisMass s w x v +
    tau s w κ η x * ⟪v,firstRow s w x⟫ ^ 2 at hs
  rw [matrix29_split e H hx,op_add,inner_add_left,op_scale,rankOne_apply,
    real_inner_smul_left,real_inner_smul_left,real_inner_comm v (firstRow s w x),← sq]
  nlinarith only [hs,shear_reserve e H hx v,mul_le_mul_of_nonneg_left (hf x hx v) H.ap.le]

#print axioms first_axis
#print axioms spare_share
#print axioms shear_reserve
#print axioms matrix29_lower

end NonLocalLib.Application.P4.Body

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open InnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {x : V}

theorem matrix29_upper (H : Coefficients s w κ η) :
    ∃ C > 0, ∀ e : Endpoints, ∀ x ∈ s, ‖matrix29 e s w κ η x‖ ≤ C := by
  obtain ⟨T,hT,ht⟩ := H.tau_bound
  let m := rowCap s H.M
  refine ⟨max 1 (2 * H.a₁ * m + T * ((diam s * m) * (diam s * m))),
    one_pos.trans_le (le_max_left ..),fun e x hx => ?_⟩
  rw [matrix29_split e H hx]
  apply le_trans _ (le_max_right ..)
  apply (norm_add_le ..).trans
  refine add_le_add (phiOne_norm e H hx) ?_
  rw [norm_smul,Real.norm_eq_abs,norm_rankOne]
  have hb := H.first_bound hx
  exact mul_le_mul (ht x hx)
    (mul_le_mul hb hb (norm_nonneg _) ((norm_nonneg _).trans hb))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hT

/-- Test real eigenpairs directly, without choosing a continuous eigenbasis. -/
theorem rayleigh_interval {T : Op3} {c C t : ℝ} {v : V}
    (hl : ∀ u, c * ‖u‖ ^ 2 ≤ ⟪T u,u⟫) (hu : ‖T‖ ≤ C)
    (hv : v ≠ 0) (he : T v = t • v) : t ∈ Icc c C := by
  have hn := norm_pos_iff.mpr hv
  have ha := hl v
  rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq] at ha
  have hb := (T.le_of_opNorm_le hu v)
  rw [he,norm_smul,Real.norm_eq_abs] at hb
  exact ⟨le_of_mul_le_mul_right ha (sq_pos_of_pos hn),
    (le_abs_self _).trans (le_of_mul_le_mul_right hb hn)⟩

-- claim: P4-result-4@1
/-- Lemma 5, matrix (29). The printed convention uses twice η(x).
The paired convention uses η(x)+η(y), with the same constants.
The inverse is both a left and a right inverse. The lower bound is
uniform at every point of the body. -/
theorem body_matrix (H : Coefficients s w κ η) :
    ∃ c > 0, ∃ C > 0, ∀ e : Endpoints, ∀ x ∈ s,
      (∀ y ∈ s, Integrable (threeTerms s w κ η x y) (dom s)) ∧
      Integrable (fun y => phiOne e w η x y + phiTwo s w κ η x y) (dom s) ∧
      (∀ u v, ⟪matrix29 e s w κ η x u,v⟫ = ⟪u,matrix29 e s w κ η x v⟫) ∧
      ‖matrix29 e s w κ η x‖ ≤ C ∧
      (∀ v, c * ‖v‖ ^ 2 ≤ ⟪matrix29 e s w κ η x v,v⟫) ∧
      (∀ t : ℝ, ∀ v : V, v ≠ 0 → matrix29 e s w κ η x v = t • v → t ∈ Icc c C) ∧
      ∃ S : Op3, (∀ v, S (matrix29 e s w κ η x v) = v) ∧
        (∀ v, matrix29 e s w κ η x (S v) = v) ∧ ‖S‖ ≤ 1 / c := by
  obtain ⟨c,hc,hl⟩ := matrix29_lower H
  obtain ⟨C,hC,hu⟩ := matrix29_upper H
  exact ⟨c,hc,C,hC,fun e x hx =>
    ⟨fun _ hy => threeTerms_int H hx hy,(phiOne_int e H hx).add (phiTwo_int H hx),
      matrix29_symmetric e H hx,hu e x hx,hl e x hx,
      fun _ _ hv he => rayleigh_interval (hl e x hx) (hu e x hx) hv he,
      Kernel.Coercivity.inverse hc (hl e x hx)⟩⟩

#print axioms matrix29_upper
#print axioms rayleigh_interval
#print axioms body_matrix

end NonLocalLib.Application.P4.Body
