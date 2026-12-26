module

public import NonLocalLib.Application.E6ContinueStrip
public import NonLocalLib.Application.E6ContinueTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Continuity of the energy potential at bounded data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Initial

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m a h k t s b B : ℝ} {J : Resolver μ} {T : Flow (bounded μ)}
    {u v : bounded μ}

theorem one_sided (hm : 0 < m) (hu : Cap μ u.val B) (v : bounded μ) :
    storage μ m u.val - storage μ m v.val ≤ ‖u.val-v.val‖ * B^m := by
  unfold storage
  rw [← integral_sub (potential_int hm _) (potential_int hm _),
    L1.norm_eq_integral_norm,← integral_mul_const]
  apply integral_mono_ae ((potential_int hm u).sub (potential_int hm v))
    ((L1.integrable_coeFn _).norm.mul_const _)
  filter_upwards [hu,Lp.coeFn_sub u.val v.val] with x hx hd
  simp only [Pi.sub_apply,hd,Real.norm_eq_abs]
  refine (ImplicitFlow.support hm _ _).trans ((le_abs_self _).trans ?_)
  rw [abs_mul,magnitude hm]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) hx hm.le) (abs_nonneg _)

theorem potential_limit (hm : 0 < m) {ι : Type*} {l : Filter ι} {U : ι → bounded μ}
    (hu : ∀ i, Cap μ (U i).val B) (hv : Cap μ v.val B)
    (ht : Tendsto (fun i => (U i).val) l (𝓝 v.val)) :
    Tendsto (fun i => storage μ m (U i).val) l (𝓝 (storage μ m v.val)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hn := (tendsto_iff_norm_sub_tendsto_zero.mp ht).mul_const (B^m)
  rw [zero_mul] at hn
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hn
  rw [Real.norm_eq_abs]
  refine abs_sub_le_iff.mpr ⟨one_sided hm (hu i) _,?_⟩
  rw [norm_sub_rev]
  exact one_sided hm hv _

#print axioms potential_limit

end Initial

end NonLocalLib.Application.E6Continue
