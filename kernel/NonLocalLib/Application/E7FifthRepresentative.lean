module

public import NonLocalLib.Application.E7FifthSlices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Measure.Support

/-!
# E7 · Fixing a single pointwise representative

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–20.
Keep the value wherever every strict rational lower level has
positive-measure witnesses in every neighborhood. This choice is
independent of the speed, the initial envelope and the pressure order.
It agrees with the original function at each continuity point.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {f g : E → ℝ} {x : E}

def SupportedLevels (f : E → ℝ) (x : E) : Prop :=
  ∀ q : ℚ, (q:ℝ) < f x → x ∈ (volume.restrict {y | (q:ℝ) < f y}).support

open Classical in
def precise (f : E → ℝ) (x : E) := if SupportedLevels f x then f x else 0

theorem precise_ae (f : E → ℝ) : precise f =ᵐ[volume] f := by
  have hs : ∀ᵐ x : E, SupportedLevels f x := by
    unfold SupportedLevels
    apply ae_all_iff.mpr
    intro q
    let ν := (volume : Measure E).restrict {y | (q:ℝ) < f y}
    have h : ∀ᵐ y ∂ν, y ∈ ν.support := Measure.support_mem_ae
    exact (ae_restrict_iff (Measure.isClosed_support (μ:=ν)).measurableSet).mp h
  filter_upwards [hs] with x hx
  exact ite_eq_left hx

theorem precise_at (h : ContinuousAt f x) : precise f x = f x := by
  apply ite_eq_left
  intro q hq
  apply (Measure.mem_support_iff_forall x).mpr
  intro V hV
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp hV
  apply lt_of_lt_of_le _ (measure_mono hε')
  rw [Measure.restrict_apply measurableSet_ball]
  exact volume.measure_pos_of_mem_nhds (inter_mem (ball_mem_nhds _ hε)
    (h.eventually (lt_mem_nhds hq)))

theorem precise_le (h : f ≤ᵐ[volume] g) (hg : Continuous g)
    (hn : ∀ y, 0 ≤ g y) (x : E) : precise f x ≤ g x := by
  by_cases hx : SupportedLevels f x
  · rw [precise,ite_eq_left hx]
    by_contra! hlt
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hlt
    have hm := (Measure.mem_support_iff_forall x).mp (hx q hq')
      {y | g y < (q:ℝ)} (hg.continuousAt.eventually (gt_mem_nhds hq))
    rw [Measure.restrict_apply (isOpen_lt hg continuous_const).measurableSet] at hm
    apply hm.ne'
    exact measure_mono_null (fun _ hy => not_le.mpr (hy.1.trans hy.2)) (ae_iff.mp h)
  rw [precise,ite_eq_right hx]
  exact hn _

#print axioms precise_ae
#print axioms precise_at
#print axioms precise_le

end NonLocalLib.Application.E7Fifth
