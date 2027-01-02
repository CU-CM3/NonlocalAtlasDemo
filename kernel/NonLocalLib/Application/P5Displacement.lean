module

public import NonLocalLib.Application.P5SmoothLift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P5 · A nonzero admissible displacement on every open interior patch
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.BondMinimum

variable {d : ℕ} {Ω U : Set (V d)} {ρ : ℝ → ℝ}

theorem Region.nonzero [NeZero d] (h : Region Ω U ρ) (hu : (interior U).Nonempty) :
    ∃ v, disp Ω U ρ v ≠ 0 := by
  obtain ⟨z,hz⟩ := hu
  obtain ⟨w,hw⟩ := exists_ne (0:V d)
  obtain ⟨f,hf,hk,hs,he,_⟩ := smooth_values (fun _ : Fin 1 => z)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hz) w 0
  have hm : MemLp f 2 (fieldMeasure Ω) := hf.continuous.memLp_of_hasCompactSupport hk
  obtain ⟨v,hv⟩ := h.lift_test (u:=hm.toLp f) ⟨f,hf,hk,hs,hm.coeFn_toLp⟩
  refine ⟨v,?_⟩
  rw [hv]
  intro h0
  have hg : f =ᵐ[fieldMeasure Ω] fun _ => (0:V d) :=
    (hm.coeFn_toLp.symm.trans (by rw [h0]; exact Lp.coeFn_zero _ _ _))
  exact hw (he.symm.trans (Measure.eqOn_open_of_ae_eq hg h.domain
    hf.continuous.continuousOn continuous_const.continuousOn
    (h.inside (subset_closure (interior_subset hz)))))

end NonLocalLib.Application.P5
