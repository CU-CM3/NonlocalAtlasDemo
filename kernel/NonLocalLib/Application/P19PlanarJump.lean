module
public import NonLocalLib.Application.P19TraceBall
public import NonLocalLib.Application.P19StepDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The jump set of a flat cut in an open domain
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {k : ℕ} {D B J : Set E} {b : E → E}

variable {v x n : E}

def cut (n v : E) : E → E := (positiveSide n).indicator (fun _ => v)

def disk (D : Set E) (n : E) := D ∩ {x | ⟪n,x⟫ = 0}

omit [FiniteDimensional ℝ E] in
theorem disk_borel (hD : MeasurableSet D) (n : E) : MeasurableSet (disk D n) :=
  hD.inter (measurableSet_eq_fun (by fun_prop) measurable_const)

theorem flat_traces (hx : ⟪n,x⟫ = 0) (v : E) :
    traceAt (cut n v) x n v ∧ traceAt (cut n v) x (-n) 0 := by
  constructor
  · apply tendsto_const_nhds.congr
    intro r
    have h : EqOn (fun y => ‖cut n v y - v‖) (fun _ => (0:ℝ)) (half x n r) := by
      intro y hy
      have h : 0 < ⟪n,y-x⟫ := hy.2
      rw [inner_sub_right,hx,sub_zero] at h
      simp [cut,positiveSide,h]
    rw [setIntegral_congr_fun (half_borel x n r) h,integral_zero,zero_div]
  · apply tendsto_const_nhds.congr
    intro r
    have h : EqOn (fun y => ‖cut n v y - 0‖) (fun _ => (0:ℝ)) (half x (-n) r) := by
      intro y hy
      have h : 0 < ⟪-n,y-x⟫ := hy.2
      rw [inner_neg_left,inner_sub_right,hx,sub_zero,neg_pos] at h
      simp [cut,positiveSide,h.not_gt]
    rw [setIntegral_congr_fun (half_borel x (-n) r) h,integral_zero,zero_div]

theorem flat_jumps (D : Set E) (hn : ‖n‖ = 1) (hv : v ≠ 0) :
    jumpSet D (cut n v) = disk D n := by
  ext x
  constructor
  · rintro ⟨hx,m,p,q,hm,hpq,hp,hq⟩
    refine ⟨hx,?_⟩
    by_contra h
    have he : ∀ᶠ y in 𝓝 x, cut n v y = cut n v x := by
      have ht : Tendsto (fun y => ⟪n,y⟫) (𝓝 x) (𝓝 ⟪n,x⟫) :=
        (show Continuous (fun y => ⟪n,y⟫) by fun_prop).continuousAt
      rcases lt_or_gt_of_ne (show ⟪n,x⟫ ≠ 0 from h) with hh|hh
      · filter_upwards [ht.eventually (gt_mem_nhds hh)] with y hy
        simp [cut,positiveSide,hh.not_gt,(show ⟪n,y⟫ < 0 from hy).not_gt]
      filter_upwards [ht.eventually (lt_mem_nhds hh)] with y hy
      simp [cut,positiveSide,hh,show 0 < ⟪n,y⟫ from hy]
    exact hpq ((trace_local hm he hp).symm.trans (trace_local (by rwa [norm_neg]) he hq))
  rintro ⟨hx,h⟩
  exact ⟨hx,n,v,0,hn,hv,flat_traces h v⟩

#print axioms disk_borel
#print axioms flat_traces
#print axioms flat_jumps

end NonLocalLib.Application.P19.IntegralGeometry
