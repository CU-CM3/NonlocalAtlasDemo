module

public import NonLocalLib.Kernel.RayleighFlow
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import NonLocalLib.Kernel.ProfileShift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The free solution plus one application of the gain operator
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ProfileFlow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Semigroup Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : E →L[ℝ] E} {u v : ℝ → E}

variable [CompleteSpace E]

theorem Orbit.primitive (hu : Orbit D u) (t : ℝ) :
    u t = u 0 + D (∫ s in (0:ℝ)..t, u s) := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun s => (hu s).continuousAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=u) (f':=fun s => D (u s)) (a:=0) (b:=t) (fun s _ => hu s)
    ((D.continuous.comp hc).intervalIntegrable 0 t)
  rw [← D.intervalIntegral_comp_comm (hc.intervalIntegrable 0 t),h,add_comm,sub_add_cancel]

theorem Orbit.free (hu : Orbit D u) (b t : ℝ) :
    normalized b u t = u 0 + shift D b (∫ s in (0:ℝ)..t, normalized b u s) := by
  have hv : Orbit (shift D b) (normalized b u) := boosted hu
  rw [hv.primitive t,show normalized b u 0 = u 0 by simp [normalized]]

theorem Orbit.frozen (hu : Orbit D u) {b : ℝ} (hd : ∀ x, shift D b x = 0) :
    normalized b u = fun _ => u 0 := by
  funext t
  rw [hu.free,hd,add_zero]

end NonLocalLib.Kernel.ProfileFlow
