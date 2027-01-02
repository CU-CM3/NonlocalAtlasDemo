module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulseContraction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · The time test in the energy-dual formulation
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E8.Pulse

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm NonLocalLib.Kernel.MintyStep
open NonLocalLib.Application.B8.Jump NonLocalLib.Application.B7.Flow

variable {α c M T r : ℝ}

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {J : X →L[ℝ] H}

open NonLocalLib.Application.E8.Boundary (clip clip_bound clip_eq clip_lip)
open Real (sinh arsinh)
variable {k : ℕ} {a b : ℝ}

variable {x y p q : X} {u w : ℝ → X} {g f : H}

omit [CompleteSpace X] in
theorem represented {v : ℝ → X} (hu : Ascending.Path T u v) (hv : MemLp v 2 (clock T))
    {t : ℝ} (ht : t ∈ Icc 0 T) : u t = u 0 + past (hv.toLp v) t := by
  rw [hu.start t ht,past,intervalIntegral.integral_of_le ht.1,← integral_until ht.2]
  exact congrArg _ (integral_congr_ae (ae_restrict_of_ae hv.coeFn_toLp.symm))

theorem integrate {v z : ℝ → X} (ht : 0 < T)
    (hu : Ascending.Path T u v) (hv : MemLp v 2 (clock T))
    (hw : Ascending.Path T w z) (hz : MemLp z 2 (clock T)) (h₀ : w 0 = 0) (hT : w T = 0) :
    (∫ t, ⟪u t,z t⟫ ∂clock T) = ∫ t, ⟪-v t,w t⟫ ∂clock T := by
  let V := hv.toLp v
  let Z := hz.toLp z
  have hZ : total Z = 0 := by
    have ha := hw.start T ⟨ht.le,le_rfl⟩
    rw [hT,h₀,zero_add,intervalIntegral.integral_of_le ht.le] at ha
    exact (integral_congr_ae hz.coeFn_toLp).trans ha.symm
  have hp : (∫ t, ⟪u t,z t⟫ ∂clock T) = ⟪fixed T (u 0) + left V,Z⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (fixed T (u 0)) (left V),fixed_ae (T := T) (u 0),left_ae V,
      hz.coeFn_toLp,ae_restrict_mem measurableSet_Ioc] with t ha hb hc hd he
    rw [ha,Pi.add_apply,hb,hc,represented hu hv (Ioc_subset_Icc_self he)]
    change _ = ⟪_,hz.toLp z t⟫
    rw [hd]
  have hq : (∫ t, ⟪-v t,w t⟫ ∂clock T) = -⟪V,left Z⟫ := by
    rw [L2.inner_def,← integral_neg]
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp,left_ae Z,ae_restrict_mem measurableSet_Ioc] with t ha hb hc
    change _ = -⟪hv.toLp v t,left Z t⟫
    rw [ha,hb,inner_neg_left,represented hw hz (Ioc_subset_Icc_self hc),h₀,zero_add]
  have he := by_parts V Z
  rw [hZ,inner_zero_right] at he
  rw [hp,hq,inner_add_left,fixed_pair,hZ,inner_zero_right,zero_add]
  exact eq_neg_of_add_eq_zero_left he

end NonLocalLib.Application.E8.Pulse
