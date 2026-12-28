module

public import NonLocalLib.Application.H4FifthGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# A pointwise time derivative gives strong differentiability
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real
namespace Unique
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u v d e : ℝ → E} {β a t : ℝ} {μ : ℕ → ℝ} {J : ℕ → E →L[ℝ] ℝ}

omit [CompleteSpace E] in
theorem projected_good (L : E →L[ℝ] ℝ) (hd : Growth β d) (hβ : 0 < β) :
    Good (fun t => L (d t)) := probe_good L (hd.good hβ)

theorem project_primitive (L : E →L[ℝ] ℝ) (hd : Good d) (ht : 0 < t) :
    L (prim d t) = prim (fun s => L (d s)) t := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (finite_interval hd t)
  exact (L.intervalIntegral_comp_comm hi).symm

theorem project_caputo (L : E →L[ℝ] ℝ) (hd : Growth β d) (hβ : β ∈ Ioo (0:ℝ) 1)
    (ht : 0 < t) : L (conv (kernel β) d t) =
      conv (kernel β) (fun s => L (d s)) t := by
  rw [conv,conv,← L.intervalIntegral_comp_comm (hd.integrable hβ ht)]
  simp only [map_smul]

theorem lift_derivative {I : Type*} {j : I → E →L[ℝ] ℝ}
    (hj : ∀ x y : E, (∀ i, j i x = j i y) → x = y)
    (hu : Continuous u) (hd : Growth β d) (hβ : 0 < β)
    (he : ∀ i s, 0 < s → HasDerivAt (fun r => j i (u r)) (j i (d s)) s)
    (ht : 0 < t) : HasDerivAt u (d t) t := by
  have hgood := hd.good hβ
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (finite_interval hgood t)
  have hm : StronglyMeasurableAtFilter d (𝓝 t) := by
    have hc : ContinuousOn d (Ioi 0) := fun r hr => (hd.cont _ hr).continuousWithinAt
    exact ⟨Ioi 0,Ioi_mem_nhds ht,hc.aestronglyMeasurable measurableSet_Ioi⟩
  have h : HasDerivAt (prim d) (d t) t :=
    intervalIntegral.integral_hasDerivAt_right hi hm (hd.cont t ht)
  refine (h.add_const (u 0)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with r hr
  apply hj
  intro i
  rw [map_add,project_primitive _ hgood hr,
    integral_derivative ((j i).continuous.comp hu) (projected_good _ hd hβ) (he i) hr,
    Function.comp_apply,Function.comp_apply,sub_add_cancel]

#print axioms lift_derivative

end Unique

end NonLocalLib.Application.H4.Fifth
