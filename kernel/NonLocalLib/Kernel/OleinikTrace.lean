module

public import NonLocalLib.Kernel.Oleinik
public import NonLocalLib.Kernel.OrderGap
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Uniqueness of continuous time traces from a backward test

The distance in a time slice is an actual L¹ integral. First use the
strictly monotone test on the product measure, then lift the resulting
a.e. assertion to every time, including both endpoints.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace
namespace NonLocalLib.Kernel.Oleinik

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {u v : ℝ → X → ℝ} {T : ℝ}

abbrev period (T : ℝ) : Measure ℝ := volume.restrict (Icc 0 T)


def slices (u : ℝ → X → ℝ) (z : ℝ × X) := u z.1 z.2

structure ContinuousGap (μ : Measure X) (T : ℝ) (u v : ℝ → X → ℝ) : Prop where
  left : ∀ t ∈ Icc 0 T, Integrable (u t) μ
  right : ∀ t ∈ Icc 0 T, Integrable (v t) μ
  dist : ContinuousOn (fun t => OrderGap.distance μ (u t) (v t)) (Icc 0 T)

/-- Both endpoints are determined by the interior time slices. -/
theorem all_times (ht : 0 < T) (c : ContinuousGap μ T u v)
    (he : slices u =ᵐ[(period T).prod μ] slices v) :
    ∀ t ∈ Icc 0 T, u t =ᵐ[μ] v t := by
  have a : (fun t => OrderGap.distance μ (u t) (v t)) =ᵐ[period T] fun _ => 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod he] with t h
    change (∫ x, |u t x - v t x| ∂μ) = 0
    rw [← integral_zero X ℝ (μ := μ)]
    apply integral_congr_ae
    filter_upwards [h] with x hx
    change u t x = v t x at hx
    simp [hx]
  have full : Icc 0 T ⊆ closure (interior (Icc 0 T)) := by
    rw [interior_Icc,closure_Ioo ht.ne]
  have atTime := Measure.eqOn_of_ae_eq a c.dist continuousOn_const full
  intro t ht
  have h := (integral_eq_zero_iff_of_nonneg_ae
    (f := fun x => |u t x - v t x|) (Eventually.of_forall fun _ => abs_nonneg _)
    ((c.left t ht).sub (c.right t ht)).abs).mp (atTime ht)
  filter_upwards [h] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {g : ℝ → H} {P : ℝ → ℝ}

/-- A backward weak identity in the Hilbert space and the trace space. -/
structure Test (μ : Measure X) (T : ℝ) (P : ℝ → ℝ) (u v : ℝ → X → ℝ) (g : ℝ → H) : Prop where
  flux : Integrable g (period T)
  product : Integrable (pairing P (slices u) (slices v)) ((period T).prod μ)
  tested : (∫ t, ∫ x, (u t x - v t x) * (P (u t x) - P (v t x)) ∂μ ∂period T) +
    (∫ t, ⟪g t, ∫ s in Ioi t, g s ∂period T⟫ ∂period T) = 0

theorem Test.uniq (s : Test μ T P u v g) (hp : StrictMono P)
    (ht : 0 < T) (c : ContinuousGap μ T u v) :
    (∀ t ∈ Icc 0 T, u t =ᵐ[μ] v t) ∧ (∫ t, g t ∂period T) = 0 := by
  have h := unique hp s.flux s.product (by rw [integral_prod _ s.product]; exact s.tested)
  exact ⟨all_times ht c h.1,h.2⟩

end NonLocalLib.Kernel.Oleinik
