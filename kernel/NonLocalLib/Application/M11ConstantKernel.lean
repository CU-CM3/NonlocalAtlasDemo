module

public import NonLocalLib.Application.M11Kernels
public import NonLocalLib.Kernel.UniformBonds
public import NonLocalLib.Kernel.EvenRadialMass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M11, a fixed positive interaction on the unit ball

Choose the member at ε = 2 of a single family satisfying §2.1. Its
radial cutoff covers the whole diameter. On distinct pairs in the ball
the normalized kernel is a strictly positive constant.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M11.Stability

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase ViscousPhase RegionField RadialMass
open NonLocalLib.Application.M11.Limit

variable {d : ℕ}

def chosen (i : Fin d) := reflect (profile d 2 (target i))
def strength (i : Fin d) := target i / moment d 2
def coefficient (i : Fin d) := strength i * (vol (ballRegion d)).real univ

theorem normalized (i : Fin d) (hi : i.val = 0) : Normal d (chosen i) :=
  ⟨i,hi,even_family (profile_family d (by norm_num : (0:ℝ)<2) (target_pos i))⟩

theorem positive_coefficient (i : Fin d) : 0 < coefficient i := by
  exact mul_pos (div_pos (target_pos i) (by unfold moment; positivity)) (FinitePhase.mass_pos _)

theorem uniform (i : Fin d) :
    UniformKernel (vol (ballRegion d)) (kernel d (chosen i) 2) (strength i)
      (ballRegion d).domain := by
  refine ⟨ae_restrict_mem (ballRegion d).top.measurableSet,?_⟩
  intro x hx y hy hxy
  have hx' : ‖x‖ < 1 := by simpa [ballRegion] using hx
  have hy' : ‖y‖ < 1 := by simpa [ballRegion] using hy
  have h : ‖x-y‖ ∈ Ioc (0:ℝ) (min 2 2) := by
    rw [min_self]
    exact ⟨norm_sub_pos_iff.mpr hxy,(norm_sub_le x y).trans (by linarith)⟩
  have hn : -‖x-y‖ ∉ Ioc (0:ℝ) (min 2 2) :=
    fun hz => not_lt_of_ge (neg_nonpos.mpr (norm_nonneg _)) hz.1
  rw [kernel,chosen,reflect,profile,indicator_of_mem h,indicator_of_notMem hn,
    add_zero,min_self,mul_div_cancel_right₀ _ (pow_ne_zero _ h.1.ne')]
  rfl

theorem action (i : Fin d) (u : Field (ballRegion d))
    (hu : ∫ x, u x ∂vol (ballRegion d) = 0) :
    Bonds (kernel d (chosen i) 2) u (coefficient i • u) :=
  (uniform i).bonds u hu

end NonLocalLib.Application.M11.Stability
