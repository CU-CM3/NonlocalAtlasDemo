module

public import NonLocalLib.Application.E5FifthProperties
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Positive-time Hölder continuity of raw bounded traces

de Pablo, Quirós, Rodríguez and Vázquez, arXiv:1001.2383v1 (2010).
Recover bounded nonnegative initial data from the solution itself.
A separate strip is allowed for every positive waiting time.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Fifth
open MeasureTheory Filter Topology Real Set Module
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E5Harmonic E5Physical E5Raw E6Continue E6Continue.Spectral E6TimePairing
open E6Continue.Distribution
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b : ℝ} {f g : State E} {U V : ℝ≥0 → State E}
    {G : ℝ → Sobolev E oneOrder}

omit [Nontrivial E] in
theorem initial_bound (h : EnergyTrace m f U) {B : ℝ≥0∞} (hB : B < ⊤)
    (hu : ∀ᵐ t : ℝ, 0 < t → 0 ≤ U t.toNNReal ∧ eLpNorm (⇑(U t.toNNReal)) ⊤ volume ≤ B) :
    MemLp (⇑f) ⊤ volume ∧ 0 ≤ f := by
  have hn (n : ℕ) : ∃ t ∈ Ioo (0:ℝ) (1/((n:ℝ)+1)),
      0 ≤ U t.toNNReal ∧ eLpNorm (⇑(U t.toNNReal)) ⊤ volume ≤ B := by
    have hI : volume (Ioo (0:ℝ) (1/((n:ℝ)+1))) ≠ 0 := by
      rw [Real.volume_Ioo,sub_zero]
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    obtain ⟨t,ht,h'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hI (ae_restrict_of_ae hu)
    exact ⟨t,ht,h' ht.1⟩
  choose r hr hp using hn
  have hl : Tendsto r atTop (𝓝 0) := squeeze_zero (fun n => (hr n).1.le)
    (fun n => (hr n).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun n => U (r n).toNNReal) atTop (𝓝 f) := by
    simpa only [Function.comp_def,Real.toNNReal_zero,h.initial] using h.start.tendsto.comp hl
  constructor
  · exact (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).mpr
      ((E6Fifth.norm_closed ht (fun n => (hp n).2)).trans_lt hB)
  exact ge_of_tendsto ht (Eventually.of_forall fun n => (hp n).1)

-- claim: E5-t5-3@1
/-- Theorem 5.3 on p. 19, positive-time estimate. The same exponent
works for all positive waiting times and for every bounded nonnegative
raw trace. No uniform seminorm at the initial time is claimed. The
estimate actually holds for the entire range m > (N−1)/N. -/
theorem trace_holder (p : powers E) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∀ (f : State E) U, EnergyTrace p.val f U →
      ∀ B : ℝ≥0∞, B < ⊤ →
      (∀ᵐ t : ℝ, 0 < t → 0 ≤ U t.toNNReal ∧ eLpNorm (⇑(U t.toNNReal)) ⊤ volume ≤ B) →
      ∃ V, Realizes p.val f U V ∧ ∃ u : ℝ≥0 → E → ℝ,
        E5Parabolic.OnStrips α u ∧ ∀ t > (0:ℝ≥0), u t =ᵐ[volume] V t := by
  obtain ⟨α,hα,hr⟩ := trace_properties p
  refine ⟨α,hα,?_⟩
  intro f U h B hB hu
  obtain ⟨hf,h₀⟩ := initial_bound h hB hu
  obtain ⟨V,hV,_,_,u,hreg,hv⟩ := hr f hf h₀ U h
  exact ⟨V,hV,u,hreg,fun _ ht => (hv _ ht).1⟩

#print axioms trace_holder

end NonLocalLib.Application.E5Fifth
