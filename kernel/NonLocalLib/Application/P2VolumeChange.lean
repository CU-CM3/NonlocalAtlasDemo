module

public import NonLocalLib.Application.P2CollectiveSets
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 — a fluid response on unaltered bonds

An explicit injective stretch increases the length contribution on
the upper half of the horizon and fixes every lower bond. At constant
influence the weighted volume and the change in dilation are strictly
positive for every positive horizon radius.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Constitutive

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.EdgeKernel
open NonLocalLib.Application.P2Isotropy

open UpperTwist

variable {δ k : ℝ}

def uniform : ℝ → ℝ := fun _ => 1

theorem uniform_radial (hd : 0 < δ) : Radial δ uniform 1 := by
  have hc : Continuous (fun x : Vec3 => uniform ‖x‖ * ‖x‖^2) := by
    unfold uniform
    fun_prop
  refine ⟨⟨Eventually.of_forall fun _ => zero_le_one,?_,?_⟩,
    ⟨zero_le_one,aestronglyMeasurable_const,Eventually.of_forall fun _ => ⟨zero_le_one,le_rfl⟩⟩⟩
  · have he := isOpen_ball.measure_pos (volume : Measure Vec3)
      (show (ball 0 δ : Set Vec3).Nonempty from ⟨0,mem_ball_self hd⟩)
    simpa [bonds,uniform] using he
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0:Vec3) δ)).mono_set
    ball_subset_closedBall

theorem stretch_contribution (x : Vec3) :
    0 ≤ contribution uniform stretch x ∧
    (0 < x 2 → 0 < contribution uniform stretch x) := by
  by_cases hx : 0 < x 2
  · have hn : x ≠ 0 := by
      intro he
      simp [he] at hx
    have hp := mul_pos (mul_pos zero_lt_one (norm_pos_iff.mpr hn))
      (sub_pos.mpr (stretch_growth hx))
    exact ⟨hp.le,fun _ => hp⟩
  simp [hx,contribution,stretch_fixed (le_of_not_gt hx)]

theorem dilation_stretch (hd : 0 < δ) : 0 < dilation δ uniform stretch := by
  have hm := (uniform_radial hd).influence.pos
  have hc : Continuous (contribution uniform stretch) := by
    have ht := stretch_continuous
    unfold contribution uniform
    fun_prop
  have hi : Integrable (contribution uniform stretch) (bonds δ) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0:Vec3) δ)).mono_set
      ball_subset_closedBall
  refine mul_pos (div_pos (by norm_num) hm) ?_
  rw [integral_pos_iff_support_of_nonneg (fun x => (stretch_contribution x).1) hi]
  rw [bonds,Measure.restrict_apply' measurableSet_ball]
  exact lt_of_lt_of_le (above_pos hd) (measure_mono fun x hx =>
    ⟨((stretch_contribution x).2 hx.2).ne',hx.1⟩)

theorem reference_force (δ k α : ℝ) (w : ℝ → ℝ) (x : Vec3) :
    force δ k α w id x = 0 := by
  simp [force,intensity,deviation,dilation,contribution]

theorem same_length (δ k α : ℝ) (w : ℝ → ℝ) (x : Vec3) :
    force δ k α w twist x = 0 := by
  simp [force,intensity,deviation,dilation,contribution,twist_norm]

theorem fluid_affected (hd : 0 < δ) (hk : 0 < k) {x : Vec3} (hx : x ∈ below δ) :
    force δ k 0 uniform stretch x ≠ 0 := by
  have hz : x 2 < 0 := hx.1.2
  have hn : x ≠ 0 := by
    intro he
    simp [he] at hz
  have hp := norm_pos_iff.mpr hn
  have hm := (uniform_radial hd).influence.pos
  have ht := dilation_stretch hd
  rw [force,stretch_fixed hz.le]
  apply smul_ne_zero _ (smul_ne_zero (inv_ne_zero hp.ne') hn)
  simp only [intensity,zero_mul,add_zero,show uniform ‖x‖ = 1 from rfl,one_mul]
  exact ne_of_gt (by positivity)

#print axioms uniform_radial
#print axioms dilation_stretch
#print axioms fluid_affected

end NonLocalLib.Application.P2.Constitutive
