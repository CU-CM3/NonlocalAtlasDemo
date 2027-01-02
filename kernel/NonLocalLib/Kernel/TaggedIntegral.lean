module

public import NonLocalLib.Kernel.MetricTags
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Convergence of all sufficiently fine tagged sums

On a measurable subset of a compact metric space, a continuous
extension gives a bounded integrand with a well-defined tagged integral.
The comparison is quantitative and applies to vector-valued forces.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.TaggedIntegral

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X E : Type*} [MetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s K : Set X} {μ : Measure X} {f : X → E}

def Partition.sample (P : Partition s) (μ : Measure X) (f : X → E) :=
  ∑ i, μ.real (P.cell i) • f (P.tag i)

def HasValue (s : Set X) (μ : Measure X) (f : X → E) (v : E) :=
  (∀ r : ℝ, 0 < r → ∃ P : Partition s, P.fine r) ∧
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
    ∀ P : Partition s, P.fine r → ‖P.sample μ f - v‖ < ε

theorem estimate (P : Partition s) (hs : μ s < ⊤) (hi : IntegrableOn f s μ)
    {r η : ℝ} (hp : P.fine r)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist x y < r → dist (f x) (f y) ≤ η) :
    ‖P.sample μ f - ∫ x in s, f x ∂μ‖ ≤ η * μ.real s := by
  have hf (i) := (measure_mono (μ:=μ) (P.subset i)).trans_lt hs
  have he (i) := hi.mono_set (P.subset i)
  have hu : (∫ x in s, f x ∂μ) = ∑ i, ∫ x in P.cell i, f x ∂μ := by
    simpa only [Finset.mem_univ,iUnion_true,P.covers] using
      integral_biUnion_finset Finset.univ (s:=P.cell) (fun i _ => P.meas i)
        (fun _ _ _ _ h => P.disjoint h) (fun i _ => he i)
  have hv : μ.real s = ∑ i, μ.real (P.cell i) := by
    rw [← measureReal_iUnion_fintype P.disjoint P.meas (fun i => (hf i).ne),P.covers]
  rw [Partition.sample,hu,hv,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← setIntegral_const,← integral_sub (integrableOn_const (hf i).ne) (he i)]
  apply norm_setIntegral_le_of_norm_le_const (hf i)
  intro x hx
  rw [← dist_eq_norm]
  exact h _ (P.subset i (P.member i ⟨x,hx⟩)) _ (P.subset i hx) (hp i x hx)

theorem continuous_value [Nonempty X] [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]
    (hk : IsCompact K) (hs : MeasurableSet s) (he : s ⊆ K)
    (hf : ContinuousOn f K) :
    (∃ B : ℝ, ∀ x ∈ s, ‖f x‖ ≤ B) ∧ IntegrableOn f s μ ∧
      HasValue s μ f (∫ x in s, f x ∂μ) := by
  have hi : IntegrableOn f s μ := (hf.integrableOn_compact hk).mono_set he
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hf
  refine ⟨⟨B,fun x hx => hB x (he hx)⟩,hi,fun _ hr => exists_partition hk hs he hr,?_⟩
  intro ε hε
  let η := ε / (μ.real s + 1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨r,hr,hw⟩ := Metric.uniformContinuousOn_iff.mp (hk.uniformContinuousOn_of_continuous hf)
    η hη
  refine ⟨r,hr,fun P hp => ?_⟩
  refine (estimate P ((measure_mono he).trans_lt hk.measure_lt_top) hi hp
    (fun x hx y hy hxy => (hw x (he hx) y (he hy) hxy).le)).trans_lt ?_
  have heq : η * (μ.real s + 1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [heq,hη]

#print axioms estimate
#print axioms continuous_value

end NonLocalLib.Kernel.TaggedIntegral
