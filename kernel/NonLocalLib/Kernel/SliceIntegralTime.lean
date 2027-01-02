module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Integrable acceleration on a finite time cylinder

A single integrable initial velocity suffices for all later slices.
The exceptional set for the paths is independent of time.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.SliceIntegral

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T t : ℝ}

theorem primitive {v a : ℝ → X → E} (ht : t ∈ Icc 0 T)
    (h0 : Integrable (v 0) μ)
    (hi : Integrable (uncurry a) ((volume.restrict (Ioc 0 T)).prod μ))
    (hd : ∀ᵐ x ∂μ, ∀ s ∈ Icc 0 T, HasDerivAt (fun r => v r x) (a s x) s) :
    Integrable (v t) μ ∧
    (∫ x, v t x ∂μ) = (∫ x, v 0 x ∂μ) + ∫ s in (0:ℝ)..t, ∫ x, a s x ∂μ := by
  have hi' : Integrable (uncurry a) ((volume.restrict (Ioc 0 t)).prod μ) :=
    hi.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) le_rfl)
  have he : v t =ᵐ[μ] fun x => v 0 x + ∫ s in Ioc 0 t, a s x := by
    filter_upwards [hd,hi'.prod_left_ae] with x hx hi₁
    have hxi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      (show IntegrableOn (fun s => a s x) (Ioc 0 t) volume from hi₁)
    have hx' := fun s (hs : s ∈ Icc 0 t) => hx s (Icc_subset_Icc_right ht.2 hs)
    rw [← intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (fun s hs => (hx' s hs).continuousAt.continuousWithinAt)
        (fun s hs => hx' s (Ioo_subset_Icc_self hs)) hxi,add_sub_cancel]
  have hi₂ : Integrable (fun x => ∫ s in Ioc 0 t, a s x) μ := hi'.integral_prod_right
  refine ⟨(h0.add hi₂).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_add h0 hi₂,intervalIntegral.integral_of_le ht.1,
    integral_integral_swap hi']

end NonLocalLib.Kernel.SliceIntegral
