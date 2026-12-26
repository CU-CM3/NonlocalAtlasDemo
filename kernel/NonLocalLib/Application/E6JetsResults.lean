module

public import NonLocalLib.Application.E6JetsTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The weighted half-space formulation of Theorem 7.3
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Jets

open E5Harmonic E5Physical Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {F : E × ℝ → ℝ} {r R σ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}

variable (E) {m : ℝ}

-- claim: E6-t7-3@1
/-- Theorem 7.3, PDF p. 21, Definition 3.2 and (7.7). The trace
equation holds for all compact C¹ spacetime tests, with their actual
weighted spatial gradients. A single simultaneous choice of solutions
works for all comparisons and all times, including zero. -/
theorem original_73 (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) :
    ∃ (U : Clock.Data E → ℝ≥0 → Spectral.State E) (H : Clock.Data E → ℝ → Layer.Dir E hσ),
      (∀ f, Clock.Solution hσ m f.val (U f) (H f) ∧
        Equation hσ (U f) (H f) ∧
        (∀ t, (H f t).val ∈ (smoothSpan E σ).topologicalClosure) ∧
        (∀ᵐ t : ℝ, 0 < t → ∃ w : E → ℝ, Clock.HasTrace (H f t) w ∧
          ⇑(U f t.toNNReal) = pressure m⁻¹ ∘ w) ∧
        ∀ T > (0:ℝ), MemLp (H f) 2 (volume.restrict (Icc 0 T)) ∧
          IntegrableOn (fun t => Clock.mu σ * ‖H f t‖^2) (Icc 0 T) volume) ∧
      ∀ f g (t : ℝ≥0), ‖Lp.posPart (U f t - U g t)‖ ≤ ‖Lp.posPart (f.val - g.val)‖ := by
  obtain ⟨U,H,hU,comp⟩ := Clock.family E hσ hm
  refine ⟨U,H,?_,comp⟩
  intro f
  refine ⟨hU f,equation (fun a b ha hab => physical_tests ((hU f).equation a b ha hab)),?_,?_,?_⟩
  · intro t
    rw [← dir_eq_smooth]
    exact (H f t).property
  · filter_upwards [(hU f).pressure] with t ht hp
    exact ⟨_,ht hp,funext fun _ => (recover_eq hm _).symm⟩
  intro T _
  have hi : MemLp (H f) 2 (volume.restrict (Icc 0 T)) := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (hU f).energy.mono_measure
      (Measure.restrict_mono (show Ioc (0:ℝ) T ⊆ Ioi 0 from fun _ h => h.1) le_rfl)
  exact ⟨hi,((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi).const_mul _⟩

#print axioms original_73

end Jets

end NonLocalLib.Application.E6Continue
