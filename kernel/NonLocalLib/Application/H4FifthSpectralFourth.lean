module

public import NonLocalLib.Application.H4FifthSpectralCaputo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The second spatial series and fourth-order boundary problem
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β a t : ℝ}
open Real
namespace Modes
variable {D : Type*} [TopologicalSpace D] {x : D → V} {μ : ℕ → ℝ}
    {f : ℕ → D → ℝ} {u : D → ℝ}

namespace Data

variable (h : Data μ f)

def twice (h : Data μ f) (P : Measure Ω) (U : Ω → ℝ → ℝ) (p : ℝ × D) :=
  h.rate P U (1/2) p - kernel (1/2) p.1 * total (h.field p.2)

theorem twice_cont (H : Stable P U (1/2)) {p : ℝ × D} (hp : 0 < p.1) :
    ContinuousAt (h.twice P U) p := by
  have hc : ContinuousAt (fun p : ℝ × D => kernel (1/2) p.1) p :=
    (half_cont hp).comp continuous_fst.continuousAt
  have hd : Continuous (fun q : ℝ × D => total (h.field q.2)) :=
    total.continuous.comp (h.field_cont.comp continuous_snd)
  exact (h.rate_cont H hp).sub (hc.mul hd.continuousAt)

theorem twice_sum (H : Stable P U (1/2)) (z : D) (ht : 0 < t) :
    let c := fun n => μ n ^ 2 * (relax P U (μ n) t * f n z)
    Summable (fun n => |c n|) ∧ HasSum c (h.twice P U (t,z)) := by
  obtain ⟨w,hw,hd⟩ := squared H h.nonneg (h.value z) (h.field z)
    ((generator h.nonneg _ _).mp (h.graph_at z)) ht
  have ht' := total.hasFDerivAt.comp_hasDerivAt t hd
  rw [map_add,map_smul,smul_eq_mul,← half_value ht] at ht'
  have eq := (h.rate_deriv H z ht).unique ht'
  have htw : h.twice P U (t,z) = total w := by
    rw [twice,eq,add_sub_cancel_left]
  exact ⟨(series w).summable.congr fun n => congrArg abs (hw n),
    htw.symm ▸ (total_series w).congr_fun (fun n => (hw n).symm)⟩

-- claim: H4-t4-4@1
/-- The full spectral step in (4.14). The second spatial series is
absolutely summable at each positive time. Its sum is jointly
continuous there. Both boundary traces include the initial time. -/
theorem fourth_regularity [CompactSpace D] (H : Stable P U (1/2)) :
    let u := h.solution P U
    let v := h.applied P U
    let w := h.twice P U
    Continuous u ∧ Continuous v ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ p, |u p| ≤ M ∧ |v p| ≤ M) ∧
      (∀ z, u (0,z) = ∑' n, f n z) ∧
      (∀ z, (∀ n, f n z = 0) → ∀ t, u (t,z) = 0 ∧ v (t,z) = 0) ∧
      ∀ t > 0, ∀ z, ContinuousAt w (t,z) ∧
        HasSum (fun n => μ n^2 * (relax P U (μ n) t * f n z)) (w (t,z)) ∧
        HasDerivAt (fun s => u (s,z)) ((1/√(π*t)) * v (0,z) + w (t,z)) t := by
  refine ⟨h.state_cont H,h.applied_cont H,h.bounded H,fun z => (h.initial H z).1,
    fun _ hz t => h.trace H hz t,fun t ht z =>
    ⟨h.twice_cont H ht,(h.twice_sum H z ht).2,?_⟩⟩
  have he : h.applied P U (0,z) = total (h.field z) := by rw [applied,avg_initial H]
  rw [he,twice,← half_value ht,add_sub_cancel]
  exact h.rate_deriv H z ht

#print axioms fourth_regularity

end Data
end Modes

end NonLocalLib.Application.H4.Fifth
