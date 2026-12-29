module

public import NonLocalLib.Application.P4Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P4 · An upper bound from the integrated jump inequality

Uniform L² control of rows implies integrability at both ends of
each bond. Symmetry gives the same bound for the second endpoint.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ## From square-integrable displacements to finite bonds -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

def rowCap (s : Set V) (M : ℝ) := Real.sqrt (volume.real s) * Real.sqrt M

theorem endpoint_integrable (H : Material s w κ η) (hu : MemLp u 2 (dom s)) :
    Integrable (fun z : V × V => w z.1 z.2 * ‖u z.1‖ ^ 2) ((dom s).prod (dom s)) := by
  have := H.rows.finite
  have hi := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hm := H.weight.mul hi.aestronglyMeasurable.comp_fst
  refine (integrable_prod_iff hm).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with x hx
    exact ((H.rows.square x hx).integrable (by norm_num)).mul_const (‖u x‖ ^ 2)
  refine (hi.const_mul (rowCap s H.M)).mono_nonneg hm.norm.integral_prod_right'
    (ae_of_all _ fun x => integral_nonneg fun y => norm_nonneg _) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with x hx
  calc
    _ = ∫ y in s, w x y * ‖u x‖ ^ 2 := integral_congr_ae
      (ae_of_all _ fun y => (Real.norm_of_nonneg (mul_nonneg (H.nn x y) (sq_nonneg _))))
    _ ≤ _ := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (H.rows.mass hx) (sq_nonneg _)

theorem jump_integrable (H : Material s w κ η) (hu : MemLp u 2 (dom s)) :
    Integrable (fun z : V × V => w z.1 z.2 * projected u z.1 z.2 ^ 2)
      ((dom s).prod (dom s)) := by
  have := H.rows.finite
  have hi := endpoint_integrable H hu
  refine ((hi.add hi.swap).const_mul 2).mono_nonneg
    (H.weight.mul ((projected_meas hu.aestronglyMeasurable).aemeasurable.pow_const 2).aestronglyMeasurable)
    (ae_of_all _ fun z => mul_nonneg (H.nn z.1 z.2) (sq_nonneg _)) ?_
  filter_upwards with z
  obtain ⟨x,y⟩ := z
  change w x y * projected u x y ^ 2 ≤ 2 * (w x y * ‖u x‖ ^ 2 + w y x * ‖u y‖ ^ 2)
  rw [H.symm x y,← mul_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (H.nn x y)
  have hp := (projected_bound u x y).trans (norm_sub_le _ _)
  have hq := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at hq
  nlinarith [sq_nonneg (‖u x‖ - ‖u y‖)]

theorem jump_estimate (H : Material s w κ η) (hu : MemLp u 2 (dom s)) :
    longitudinal s w u ≤ 4 * rowCap s H.M * squared s u := by
  have := H.rows.finite
  apply Kernel.Interaction.jump_bound H.symm H.nn _ (projected_bound u)
    ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu)
    (endpoint_integrable H hu) (jump_integrable H hu)
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with x hx
  exact H.rows.mass hx

#print axioms endpoint_integrable
#print axioms jump_integrable
#print axioms jump_estimate

end

/-! ## The upper bound for the physical energy -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

theorem upper_energy (H : Material s w κ η) (F : Sandwich s w κ η)
    (h : MemLp u 2 (dom s)) :
    EnergyClass s w κ η u ∧ energy s w κ η u ≤ F.U * longitudinal s w u := by
  have := H.rows.finite
  have hi := jump_integrable H h
  have hr : FiniteRows s w u := (integrable_prod_iff hi.aestronglyMeasurable).mp hi |>.1
  have he := F.estimates h.aestronglyMeasurable hr
  have hj : Integrable (strain (dom s) w (projected u)) (dom s) := hi.integral_prod_left
  have hb : Integrable (density s w κ η u) (dom s) := by
    apply (hj.const_mul F.U).mono_nonneg (density_meas H h.aestronglyMeasurable) _
      (he.mono fun _ h' => h'.2)
    exact he.mono fun x hx => (mul_nonneg F.pos.le (strain_nonneg H u x)).trans hx.1
  refine ⟨⟨h.aestronglyMeasurable,hr,hb⟩,?_⟩
  unfold longitudinal energy
  rw [← integral_const_mul]
  exact integral_mono_ae hb (hj.const_mul _) (he.mono fun _ h' => h'.2)

/-- (33) in squared form. The material constants are independent of u.
All bond integrals on the left were justified from L², including at the
diagonal, and no bound on the sign of σ was needed. -/
theorem squared_upper (H : Material s w κ η) (hs : s.Nonempty) :
    ∃ C > 0, ∀ u, MemLp u 2 (dom s) →
      EnergyClass s w κ η u ∧ energy s w κ η u ≤ C * squared s u := by
  obtain ⟨F⟩ := factors H hs
  have hp : 0 ≤ rowCap s H.M := by unfold rowCap; positivity
  have hu := F.up
  refine ⟨F.U * (4 * rowCap s H.M) + 1,by positivity,fun u h => ?_⟩
  obtain ⟨he,hi⟩ := upper_energy H F h
  have hq := mul_le_mul_of_nonneg_left (jump_estimate H h) F.up.le
  rw [← mul_assoc] at hq
  exact ⟨he,(hi.trans hq).trans (mul_le_mul_of_nonneg_right (by linarith)
    (integral_nonneg fun _ => sq_nonneg _))⟩

#print axioms upper_energy
#print axioms squared_upper

end

end NonLocalLib.Application.P4.Body
