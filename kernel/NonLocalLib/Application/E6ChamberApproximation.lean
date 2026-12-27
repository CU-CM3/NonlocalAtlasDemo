module

public import NonLocalLib.Application.E6ChamberCore
public import NonLocalLib.Application.E6ChamberTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixing the additive constants of the whole-space comparison fields
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E5Harmonic E6Continue E6Continue.Spectral E5Physical Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P Q : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω

open E6MildTests E6Mild E5Tests

structure Approximation (W : Sobolev E hσ) (w : E → ℝ) where
  a : ℕ → E6Cylinder.tests (univ : Set E)
  d : ℕ → ℝ
  Z : ℕ → Layer.Dir E hσ
  B : ℕ → Sobolev E hσ
  grad : ∀ n, Match (interior volume univ hσ (a n)) (Z n)
  trace : ∀ n, Layer.Boundary (Z n) (B n)
  rep : ∀ n, Represents (foot (a n).val) (B n)
  tend : Tendsto Z atTop (𝓝 (Layer.extension E hσ W))
  point : ∀ᵐ x : E, Tendsto (fun n => foot (a n).val x + d n) atTop (𝓝 (w x))

theorem approximate (hw : Represents w W) : Nonempty (Approximation W w) := by
  obtain ⟨a,Z,ht,hg⟩ := smooth_recovery (Layer.extension E hσ W)
  choose B hb hr using fun n => (hg n).2
  have hl := trace_converges ht hb
  have he : Tendsto (fun n => inverse E hσ (B n)) atTop (𝓝 (inverse E hσ W)) :=
    ((inverse E hσ).continuous.tendsto W).comp hl
  obtain ⟨s,hs,hp⟩ := (tendstoInMeasure_of_tendsto_Lp he).exists_seq_tendsto_ae
  have hk : ∀ᵐ z ∂bond E σ,
      Tendsto (fun n => inc (foot (a (s n)).val) z) atTop (𝓝 (inc w z)) := by
    filter_upwards [hp,hw.lift.rep,ae_all_iff.mpr fun n => (hr (s n)).lift.rep]
      with z hz h' hq
    rw [← h']
    exact hz.congr' (Eventually.of_forall fun n => hq _)
  obtain ⟨y,hy⟩ := (Measure.ae_ae_of_ae_prod (jumps_ae hσ hk)).exists
  refine ⟨⟨a ∘ s,fun n => w y - foot (a (s n)).val y,Z ∘ s,B ∘ s,
    fun n => (hg (s n)).1,fun n => hb (s n),fun n => hr (s n),ht.comp hs.tendsto_atTop,?_⟩⟩
  filter_upwards [hy] with x hx
  have hv := tendsto_const_nhds (x := w y) |>.sub hx
  simp only [inc,sub_sub_cancel] at hv
  apply hv.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply]
  ring

end NonLocalLib.Application.E6Cylinder.Trajectories
