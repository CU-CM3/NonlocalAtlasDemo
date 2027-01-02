module

public import NonLocalLib.Application.B7FlowTrace
public import NonLocalLib.Application.B7FlowEvolution
public import NonLocalLib.Application.B7FlowFactor
public import NonLocalLib.Kernel.MintyStepStair
public import NonLocalLib.Kernel.AscendingContract
public import NonLocalLib.Application.E8PathsVolterra
public import NonLocalLib.Kernel.MintyStepDefect
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · An admissible path at each time step
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E8.Paths

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.B7.Flow
open NonLocalLib.Kernel NonLocalLib.Kernel.MintyStep

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {F : X → X} {L : ℝ≥0} {K T : ℝ} {S : Set X} {x y : X}

theorem approximate (ht : 0 < T) (hm : Ordered F) (hl : LipschitzWith L F) (h₀ : F 0 = 0)
    (hs : Stable F S) (hx : x ∈ S) {h : ℝ} (hh : 0 < h) :
    ∃ u ∈ tube T S, ‖u‖ ≤ Real.sqrt T * ‖x‖ ∧
      ‖operator T hl h₀ u - fixed T (F x)‖ ≤ Real.sqrt T * (h*‖x‖) := by
  obtain ⟨q,hq,he,hb⟩ := steps hm hl hs hx hh
  have hw : MemLp (stair h q) 2 (clock T) :=
    MemLp.of_bound (stair_meas q h).aestronglyMeasurable ‖x‖ (ae_of_all _ fun _ => (hb _).2)
  let u : Paths T X := hw.toLp _
  have hue : ∀ᵐ t ∂clock T, u t = stair h q t := hw.coeFn_toLp
  refine ⟨u,hue.mono (fun _ ha => ha.symm ▸ (hb _).1),bounded ht _ (norm_nonneg x) ?_,
    bounded ht _ (by positivity) ?_⟩
  · filter_upwards [hue] with t h'
    rw [h']
    exact (hb _).2
  filter_upwards [Lp.coeFn_sub (operator T hl h₀ u) (fixed T (F x)),
    operator_ae T hl h₀ u,hue,fixed_ae (T := T) (F x),ae_restrict_mem measurableSet_Ioc]
    with t h₁ h₂ h₃ h₄ h₅
  have hp : past u t = ∫ s in (0:ℝ)..t, stair h q s := by
    rw [past,intervalIntegral.integral_of_le h₅.1.le,← integral_until h₅.2]
    exact integral_congr_ae (ae_restrict_of_ae hue)
  rw [h₁,Pi.sub_apply,h₂,h₃,h₄,hp,← hq]
  exact he.defect hh (fun n => hq.symm ▸ (hb n).2) h₅.1.le

end NonLocalLib.Application.E8.Paths
