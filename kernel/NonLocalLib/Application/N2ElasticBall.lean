module

public import NonLocalLib.Application.N2ElasticMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace ContDiff NNReal Classical

namespace NonLocalLib.Application.N2
open Isotropic BondScale SourceForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ : ℝ} {u v : E → ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

namespace Elastic

local notation "I" => Fin (finrank ℝ E)

variable {r : ℝ}

omit [Nontrivial E] in
section

theorem integ_ball {F : Type*} [NormedAddCommGroup F] {f : E → F} (c : Continuous f)
    (a : ℝ) : IntegrableOn f (ball 0 a) :=
  (c.continuousOn.integrableOn_compact (isCompact_closedBall (0:E) a)).mono_set
    ball_subset_closedBall

theorem translated_bound {f : E → ℝ} (c : Continuous f) (pos : ∀ x, 0 ≤ f x)
    (a : ℝ) (z : E) (hz : ‖z‖ ≤ a) :
    (∫ w in ball (0:E) a, f (w+z)) ≤ ∫ w in ball (0:E) (2*a), f w := by
  have shift : Continuous (fun w => f (w+z)) := c.comp (continuous_id.add continuous_const)
  have bd := (integ_ball c (2*a)).integrable_indicator measurableSet_ball
  have li := (integ_ball shift a).integrable_indicator measurableSet_ball
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  conv_rhs => rw [← integral_add_right_eq_self _ z]
  apply integral_mono li (bd.comp_add_right _)
  intro w
  dsimp only
  by_cases hw : w ∈ ball (0:E) a
  · have near : w+z ∈ ball (0:E) (2*a) := by
      rw [mem_ball_zero_iff]
      exact (norm_add_le w z).trans_lt ((add_lt_add_of_lt_of_le
        (mem_ball_zero_iff.mp hw) hz).trans_eq (two_mul a).symm)
    rw [indicator_of_mem hw, indicator_of_mem near]
  · rw [indicator_of_notMem hw]
    exact indicator_nonneg (fun x _ => pos x) _

variable (U : VectorField E) (r : ℝ)

theorem mixed_lower (a : ℝ) (ha : 0 < a) (i : I) (z : E) :
    volume.real (ball (0:E) (a/2)) * (a/2)^2 * ‖diff r z (U i)‖ ^ 2 ≤
      4 * (∫ w in ball (0:E) a, ‖mixed U r z w‖ ^ 2) := by
  let F := fun w => ‖mixed U r z w‖ ^ 2
  have c : Continuous F :=
    ((mixed_cont U r).comp (f := fun w => (z,w)) (continuous_const.prodMk continuous_id)).norm.pow 2
  let t := (a/2) • axis (E := E) i
  have norm : ‖t‖ = a/2 := by
    unfold t
    rw [norm_smul, Real.norm_of_nonneg (by positivity), axis,
      (stdOrthonormalBasis ℝ E).norm_eq_one, mul_one]
  have left := translated_bound c (fun _ => sq_nonneg _) (a/2) t norm.le
  have right := translated_bound c (fun _ => sq_nonneg _) (a/2) 0
    (by rw [norm_zero]; positivity)
  rw [show 2 * (a/2) = a by ring] at left right
  simp only [add_zero] at right
  have eq (w : E) : mixed U r z (w+t) - mixed U r z w = (a/2) • diff r z (U i) := by
    have b := project_sub U (w+t) w
    rw [add_sub_cancel_left, show t = (a/2) • axis i from rfl, project_smul, project_axis] at b
    simp only [mixed, diff, smul_sub]
    rw [← map_smul, b, map_sub]
    unfold t
    abel
  have bd (w : E) : (a/2)^2 * ‖diff r z (U i)‖ ^ 2 ≤ 2 * (F (w+t) + F w) := by
    rw [← mul_pow, ← Real.norm_of_nonneg (by positivity : 0 ≤ a/2),
      ← norm_smul, ← eq]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    unfold F
    nlinarith only [sq_nonneg (‖mixed U r z (w+t)‖ - ‖mixed U r z w‖)]
  have h₁ := integ_ball (show Continuous (fun w => F (w+t)) from
    c.comp (continuous_id.add continuous_const)) (a/2)
  have h₂ := integ_ball c (a/2)
  have sum : IntegrableOn (fun w => F (w+t) + F w) (ball (0:E) (a/2)) := h₁.add h₂
  have h := integral_mono (integrableOn_const measure_ball_lt_top.ne) (sum.const_mul 2) bd
  rw [setIntegral_const, smul_eq_mul, integral_const_mul, integral_add h₁ h₂] at h
  change _ ≤ 4 * (∫ w in ball (0:E) a, F w)
  linarith only [h,left,right]

end

omit [Nontrivial E] in
section

variable (U : VectorField E) (r : ℝ)

theorem mixed_upper (a : ℝ) (ha : 0 < a) (z : E) (hz : z ∈ ball (0:E) a) :
    (∫ w in ball (0:E) a, ‖mixed U r z w‖ ^ 2) +
      2 * ⟪∫ w in ball (0:E) a, mixed U r (-w) (-w),mixed U r (-z) (-z)⟫ ≤
      3 * (volume.real (ball (0:E) a) * ‖mixed U r z z‖ ^ 2 +
        2 * (∫ w in ball (0:E) (2*a), ‖mixed U r w w‖ ^ 2)) := by
  let F := fun w => ‖mixed U r w w‖ ^ 2
  have c : Continuous F := (diag_cont U r).norm.pow 2
  have t : Continuous (fun w => mixed U r (-w) (-w)) :=
    (diag_cont U r).comp continuous_neg
  have l₁ : IntegrableOn (fun w => ‖mixed U r z w‖ ^ 2) (ball (0:E) a) := integ_ball (((mixed_cont U r).comp
    (f := fun w => (z,w)) (continuous_const.prodMk continuous_id)).norm.pow 2) a
  have l₂ := integ_ball (show Continuous (fun w => ⟪mixed U r (-z) (-z),mixed U r (-w) (-w)⟫)
    from continuous_const.inner (𝕜 := ℝ) t) a
  have r₁ : IntegrableOn (fun _ : E => F z) (ball (0:E) a) :=
    integrableOn_const measure_ball_lt_top.ne
  have r₂ := integ_ball c a
  have r₃ : IntegrableOn (fun w => F (w-z)) (ball (0:E) a) := integ_ball (c.comp (f := fun w => w-z) (continuous_id.sub continuous_const)) a
  have b := setIntegral_mono_on (l₁.add (l₂.const_mul 2))
    (((r₁.add r₂).add r₃).const_mul 3) measurableSet_ball (by
      intro w _
      have h := triangle_bound U r z w
      rw [mixed_swap, real_inner_comm] at h
      exact h)
  simp only [Pi.add_apply] at b
  have s : IntegrableOn (fun w => F z + F w) (ball (0:E) a) := r₁.add r₂
  rw [integral_add l₁ (l₂.const_mul 2), integral_const_mul, integral_inner (integ_ball t a),
    real_inner_comm, integral_const_mul, integral_add s r₃, integral_add r₁ r₂,
    setIntegral_const, smul_eq_mul] at b
  have shift := translated_bound c (fun _ => sq_nonneg _) a (-z)
    (by rw [norm_neg]; exact (mem_ball_zero_iff.mp hz).le)
  simp only [← sub_eq_add_neg] at shift
  have weak := translated_bound c (fun _ => sq_nonneg _) a 0 (by simp [ha.le])
  simp only [add_zero] at weak
  change _ ≤ 3 * (volume.real (ball (0:E) a) * F z + 2 * (∫ w in ball (0:E) (2*a), F w))
  linarith only [b,shift,weak]

end

omit [Nontrivial E] in
/-- A uniform Korn comparison on every interaction scale. The mixed
term has a nonnegative double integral, by translation adjointness.
This estimate uses no differentiability of the displacement. -/
theorem angular_control (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : VectorField E) (r : ℝ) (i : I),
      (∫ z in ball (0:E) a, ‖diff r z (U i)‖ ^ 2) ≤
        C * (∫ z in ball (0:E) (2*a), ‖mixed U r z z‖ ^ 2) := by
  let B := ball (0:E) a
  let V := volume.real B
  let A := volume.real (ball (0:E) (a/2)) * (a/2)^2
  have av : 0 < A := mul_pos (ball_pos 0 (by positivity)) (by positivity)
  have bp : 0 < V := ball_pos _ ha
  refine ⟨36*V / A, by positivity, fun U r i => ?_⟩
  let F := fun z => ‖mixed U r z z‖ ^ 2
  let J := ∫ z in ball (0:E) (2*a), F z
  let G := fun z => mixed U r (-z) (-z)
  let Y := ∫ z in B, G z
  let H := fun z => ‖diff r z (U i)‖ ^ 2
  have fc : Continuous F := (diag_cont U r).norm.pow 2
  have gc : Continuous G := (diag_cont U r).comp continuous_neg
  have hc : Continuous H :=
    (((move_cont (U i)).comp (f := fun z => r • z)
      (continuous_const.smul continuous_id)).sub continuous_const).norm.pow 2
  have t (z) (hz : z ∈ B) :
      A * H z + 8 * ⟪Y,G z⟫ ≤ 12 * (V * F z + 2 * J) := by
    have hi := mixed_upper U r a ha z hz
    have lo := mixed_lower U r a ha i z
    dsimp only [A,H,Y,B,G,V,F,J]
    linarith only [hi,lo]
  have l := (integ_ball hc a).const_mul A
  have l' := (integ_ball (show Continuous (fun z => ⟪Y,G z⟫) from
    continuous_const.inner (𝕜 := ℝ) gc) a).const_mul 8
  have h := (integ_ball fc a).const_mul V
  have h' : IntegrableOn (fun _ : E => 2 * J) B := integrableOn_const measure_ball_lt_top.ne
  have b := setIntegral_mono_on (l.add l') ((h.add h').const_mul 12) measurableSet_ball t
  simp only [Pi.add_apply] at b
  rw [integral_add l l', integral_const_mul, integral_const_mul, integral_inner (integ_ball gc a),
    integral_const_mul, integral_add h h', integral_const_mul, setIntegral_const, smul_eq_mul] at b
  change A * (∫ z in B, H z) + 8 * ⟪Y,Y⟫ ≤
    12 * (V * (∫ z in B, F z) + V * (2*J)) at b
  have weak : (∫ z in B, F z) ≤ J := by
    simpa only [add_zero] using translated_bound fc (fun _ => sq_nonneg _) a 0 (by simp [ha.le])
  change (∫ z in B, H z) ≤ 36 * V / A * J
  rw [div_mul_eq_mul_div, le_div_iff₀ av]
  rw [real_inner_self_eq_norm_sq] at b
  linarith only [b, sq_nonneg ‖Y‖, mul_le_mul_of_nonneg_left weak bp.le]

#print axioms angular_control

end Elastic

end NonLocalLib.Application.N2
