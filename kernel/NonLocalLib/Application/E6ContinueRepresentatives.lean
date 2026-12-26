module

public import NonLocalLib.Application.E6ContinueIsometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Representatives of the homogeneous Fourier completion

The definition below uses smooth tests, convergence in the Fourier
norm and a choice of additive constants, as appropriate for a
homogeneous seminorm. Its equivalence with the difference field of a
measurable representative is a theorem.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

variable [Nontrivial E]

variable {hσ : σ ∈ Ioo (0:ℝ) 2} {W : Sobolev E hσ} {w : E → ℝ}

/-- The approximating sequence converges in the homogeneous Fourier
norm. Constants only fix its representative in physical space. -/
def Represents (w : E → ℝ) (W : Sobolev E hσ) :=
  Measurable w ∧ ∃ (f : ℕ → tests E) (d : ℕ → ℝ),
    Tendsto (fun n => intoClosure (fourierMap E hσ) (f n)) atTop (𝓝 W) ∧
    ∀ᵐ x : E, Tendsto (fun n => (f n).val x + d n) atTop (𝓝 (w x))

def inverse (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hσ : σ ∈ Ioo (0:ℝ) 2) : Sobolev E hσ →L[ℝ] Energy (bond E σ) :=
  (JumpSpace E σ).subtypeL.comp (bridge E hσ).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem inverse_test (hσ : σ ∈ Ioo (0:ℝ) 2) (f : tests E) :
    inverse E hσ (intoClosure (fourierMap E hσ) f) = difference hσ f := by
  rw [← on_test]
  change ((bridge E hσ).symm (bridge E hσ _)).val = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem Represents.lift (h : Represents w W) :
    Lift (bond E σ) w (inverse E hσ W) := by
  obtain ⟨hm,f,d,hl,hf⟩ := h
  have he : Tendsto (fun n => difference hσ (f n)) atTop (𝓝 (inverse E hσ W)) := by
    simpa only [Function.comp_def,inverse_test] using
      ((inverse E hσ).continuous.tendsto W).comp hl
  obtain ⟨s,hs,ht⟩ := (tendstoInMeasure_of_tendsto_Lp he).exists_seq_tendsto_ae
  have hκ : bond E σ ≪ volume.prod volume := withDensity_absolutelyContinuous _ _
  refine ⟨hm,?_⟩
  filter_upwards [ht,E6TraceGraph.pairwise hκ hf,
    ae_all_iff.mpr fun n => (difference_lift hσ (f n)).rep] with z hz h' hr
  apply tendsto_nhds_unique hz
  apply Tendsto.congr' _ ((h'.1.sub h'.2).comp hs.tendsto_atTop)
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply,add_sub_add_right_eq_sub,hr,inc]

theorem product_limit (hσ : σ ∈ Ioo (0:ℝ) 2) {f : ℕ → tests E}
    (h : ∀ᵐ z ∂bond E σ, Tendsto (fun n => inc (f n).val z) atTop (𝓝 (inc w z))) :
    ∀ᵐ z ∂(volume : Measure E).prod volume,
      Tendsto (fun n => inc (f n).val z) atTop (𝓝 (inc w z)) := by
  let D := fun z : E × E => ENNReal.ofReal (coefficient E σ * radial (exponent E σ) (z.1-z.2))
  have hd : Measurable D := by unfold D radial; fun_prop
  filter_upwards [(ae_withDensity_iff hd).mp h] with z hz
  by_cases h₀ : z.1 = z.2
  · simp [inc,h₀]
  apply hz
  exact (ENNReal.ofReal_pos.mpr (mul_pos (coefficient_pos hσ)
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h₀)) _))).ne'

theorem represents_of_lift (h : Lift (bond E σ) w (inverse E hσ W)) :
    Represents w W := by
  obtain ⟨q,hq,hq'⟩ := mem_closure_iff_seq_limit.mp
    (dense_image (fourierMap E hσ) W)
  choose f hf using hq
  have hl : Tendsto (fun n => intoClosure (fourierMap E hσ) (f n)) atTop (𝓝 W) :=
    hq'.congr' (Eventually.of_forall fun n => (hf n).symm)
  have he : Tendsto (fun n => difference hσ (f n)) atTop (𝓝 (inverse E hσ W)) := by
    simpa only [Function.comp_def,inverse_test] using
      ((inverse E hσ).continuous.tendsto W).comp hl
  obtain ⟨s,hs,ht⟩ := (tendstoInMeasure_of_tendsto_Lp he).exists_seq_tendsto_ae
  have hp : ∀ᵐ z ∂bond E σ,
      Tendsto (fun n => inc (f (s n)).val z) atTop (𝓝 (inc w z)) := by
    filter_upwards [ht,h.rep,ae_all_iff.mpr fun n => (difference_lift hσ (f n)).rep]
      with z hz h' hr
    rw [← h']
    exact hz.congr' (Eventually.of_forall fun n => hr _)
  obtain ⟨y,hy⟩ := (Measure.ae_ae_of_ae_prod (product_limit hσ hp)).exists
  refine ⟨h.meas,fun n => f (s n),fun n => w y - (f (s n)).val y,hl.comp hs.tendsto_atTop,?_⟩
  filter_upwards [hy] with x hx
  have hv := tendsto_const_nhds (x := w y) |>.sub hx
  simp only [inc,sub_sub_cancel] at hv
  apply hv.congr'
  refine Eventually.of_forall fun n => ?_
  ring

theorem represents_iff :
    Represents w W ↔ Lift (bond E σ) w (inverse E hσ W) :=
  ⟨Represents.lift,represents_of_lift⟩

#print axioms represents_iff

end Spectral

end NonLocalLib.Application.E6Continue
