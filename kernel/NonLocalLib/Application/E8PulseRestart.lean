module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulseWeak
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Restarting at every time in the energy dual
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

theorem Solution.restart (hu : Solution J T x u) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : b+a ≤ T) :
    Solution J b (u a) (fun t => u (t+a)) := by
  obtain ⟨_,v,U,hv,hm,hp⟩ := hu
  have hs := (measurePreserving_add_right (volume : Measure ℝ) a).restrict_preimage
    (measurableSet_Ioc (a := (0:ℝ)) (b := T))
  have hd : clock b ≤ volume.restrict ((fun t : ℝ => t+a) ⁻¹' Ioc (0:ℝ) T) := by
    apply Measure.restrict_mono _ le_rfl
    exact fun _ h => ⟨add_pos_of_pos_of_nonneg h.1 ha,(add_le_add_left h.2 a).trans he⟩
  have hU := ((Lp.memLp U).comp_measurePreserving hs).mono_measure hd
  have hV := (hm.comp_measurePreserving hs).mono_measure hd
  refine ⟨by simp,fun t => v (t+a),hU.toLp _,⟨?_,?_⟩,hV,?_⟩
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr (hV.integrable (by norm_num))
  · intro t ht
    rw [zero_add,intervalIntegral.integral_comp_add_right,zero_add,← hv.difference
      (show t+a ∈ Icc 0 T from ⟨add_nonneg ht.1 ha,by linarith [ht.2]⟩)
      (show a ∈ Icc 0 T from ⟨ha,by linarith⟩)]
    abel
  · filter_upwards [hU.coeFn_toLp,ae_mono hd (hs.quasiMeasurePreserving.ae hp)] with t ht ht'
    rw [ht]
    exact ht'

theorem Solution.compare (hu : Solution J T x u) (hw : Solution J b y w)
    (ht : a ∈ Icc 0 T) (ht' : a ∈ Icc 0 b) :
    dist (u a) (w a) ≤ dist x y := by
  have h := (hu.restart le_rfl ht.1 (by simpa using ht.2)).contract
    (hw.restart le_rfl ht.1 (by simpa using ht'.2)) (show a ∈ Icc 0 a from ⟨ht.1,le_rfl⟩)
  simpa only [add_zero,hu.1,hw.1,dist_eq_norm] using h

end NonLocalLib.Application.E8.Pulse
