module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bounded source approximation up to a random lifetime

The law of the surviving process at a positive time need only be
absolutely continuous for almost every time. Its occupation measure
then sees no exceptional set of the reference measure. A finite mean
lifetime allows dominated convergence for signed bounded sources.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.StoppedIntegral
open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

def alive (τ : Ω → ℝ) : Set (Ω × ℝ) := {p | p.2 ∈ Ioo 0 (τ p.1)}

def occupation (P : Measure Ω) (τ : Ω → ℝ) (Y : Ω × ℝ → E) : Measure E :=
  ((P.prod volume).restrict (alive τ)).map Y

def survivors (P : Measure Ω) (τ : Ω → ℝ) (Y : Ω × ℝ → E) (s : ℝ) : Measure E :=
  (P.restrict {ω | s < τ ω}).map (fun ω => Y (ω,s))

def source (P : Measure Ω) (τ : Ω → ℝ) (Y : Ω × ℝ → E) (g : E → ℝ) : ℝ :=
  ∫ ω, ∫ s in Ioo 0 (τ ω), g (Y (ω,s)) ∂volume ∂P

structure Model (P : Measure Ω) (τ : Ω → ℝ) (Y : Ω × ℝ → E) : Prop where
  clock : Measurable τ
  nonneg : ∀ ω, 0 ≤ τ ω
  finite : Integrable τ P
  state : Measurable Y

variable {P : Measure Ω} {τ : Ω → ℝ} {Y : Ω × ℝ → E}

theorem Model.measurable (a : Model P τ Y) : MeasurableSet (alive τ) :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (a.clock.comp measurable_fst))

theorem Model.mass (a : Model P τ Y) :
    occupation P τ Y univ = ENNReal.ofReal (∫ ω, τ ω ∂P) := by
  rw [occupation, Measure.map_apply a.state MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Measure.prod_apply a.measurable,
    ofReal_integral_eq_lintegral_ofReal a.finite (Eventually.of_forall a.nonneg)]
  apply lintegral_congr
  intro ω
  change volume (Ioo 0 (τ ω)) = _
  rw [Real.volume_Ioo, sub_zero]

theorem Model.finite_mass (a : Model P τ Y) : IsFiniteMeasure (occupation P τ Y) :=
  (isFiniteMeasure_iff _).mpr (a.mass.trans_lt ENNReal.ofReal_lt_top)

theorem Model.bounded_integrable (a : Model P τ Y) {g : E → ℝ} {C : ℝ}
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ C) : Integrable g (occupation P τ Y) := by
  have := a.finite_mass
  exact (integrable_const C).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)

variable [SFinite P]

theorem Model.ac (a : Model P τ Y) {μ : Measure E}
    (h : ∀ᵐ s ∂volume.restrict (Ioi 0), survivors P τ Y s ≪ μ) :
    occupation P τ Y ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hz => ?_
  rw [occupation, Measure.map_apply a.state hA, Measure.restrict_apply (a.state hA),
    Measure.prod_apply_symm ((a.state hA).inter a.measurable), ← lintegral_zero (μ := (volume : Measure ℝ))]
  apply lintegral_congr_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp h] with s hs
  by_cases hp : 0 < s
  · have he := hs hp hz
    have hy : Measurable (fun ω => Y (ω,s)) :=
      a.state.comp (measurable_id.prodMk measurable_const)
    rw [survivors, Measure.map_apply hy hA, Measure.restrict_apply (hy hA)] at he
    have he' : (fun ω => (ω,s)) ⁻¹' (Y ⁻¹' A ∩ alive τ) =
        (fun ω => Y (ω,s)) ⁻¹' A ∩ {ω | s < τ ω} := by
      ext ω
      simp [alive, hp]
    rw [he', he]
  · have he : (fun ω => (ω,s)) ⁻¹' (Y ⁻¹' A ∩ alive τ) = ∅ := by
      ext ω
      simp [alive, hp]
    rw [he, measure_empty]

theorem Model.integral (a : Model P τ Y) {g : E → ℝ}
    (hi : Integrable g (occupation P τ Y)) :
    source P τ Y g = ∫ x, g x ∂occupation P τ Y := by
  have hm := hi.aestronglyMeasurable
  have he : IntegrableOn (g ∘ Y) (alive τ) (P.prod volume) :=
    (integrable_map_measure hm a.state.aemeasurable).mp hi
  unfold source occupation
  rw [integral_map a.state.aemeasurable hm]
  change _ = ∫ p in alive τ, (g ∘ Y) p ∂P.prod volume
  rw [← integral_indicator a.measurable, integral_prod _
    ((integrable_indicator_iff a.measurable).mpr he)]
  apply integral_congr_ae
  filter_upwards with ω
  rw [← integral_indicator measurableSet_Ioo]
  rfl

theorem Model.bound (a : Model P τ Y) {g : E → ℝ} {C : ℝ}
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ C) :
    |source P τ Y g| ≤ C * ∫ ω, τ ω ∂P := by
  have := a.finite_mass
  have hn := norm_integral_le_of_norm_le_const (μ := occupation P τ Y) (f := g) (C := C)
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  rw [a.integral (a.bounded_integrable hg hb), ← Real.norm_eq_abs]
  rw [Measure.real_def, a.mass, ENNReal.toReal_ofReal (integral_nonneg a.nonneg)] at hn
  exact hn

theorem Model.add (a : Model P τ Y) {g h : E → ℝ}
    (hg : Integrable g (occupation P τ Y)) (hh : Integrable h (occupation P τ Y)) :
    source P τ Y (fun x => g x + h x) = source P τ Y g + source P τ Y h := by
  rw [a.integral (show Integrable (fun x => g x + h x) _ from hg.add hh),
    a.integral hg, a.integral hh, integral_add hg hh]

/-- Almost-everywhere convergence is required under the reference
measure, not at each path and stopping time. -/
theorem Model.convergence (a : Model P τ Y) {μ : Measure E}
    (h : ∀ᵐ s ∂volume.restrict (Ioi 0), survivors P τ Y s ≪ μ)
    {g : ℕ → E → ℝ} {f : E → ℝ} {C : ℝ}
    (hg : ∀ n, Measurable (g n)) (hb : ∀ n x, |g n x| ≤ C)
    (hf : Integrable f (occupation P τ Y))
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => source P τ Y (g n)) atTop (𝓝 (source P τ Y f)) := by
  have := a.finite_mass
  simp_rw [fun n => a.integral (a.bounded_integrable (hg n) (hb n)), a.integral hf]
  exact tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (hg n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb n x)
    ((a.ac h).ae_le ht)

end NonLocalLib.Kernel.StoppedIntegral
