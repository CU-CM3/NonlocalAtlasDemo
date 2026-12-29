module
public import NonLocalLib.Kernel.AbsoluteProbes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time regularity from vector-valued integral identities
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Trajectory
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {T : ℝ} {x v a : ℝ → H}

/-- An integrable acceleration gives an absolutely continuous
representative of the velocity, with the prescribed derivative a.e. -/
theorem velocity_primitive (hT : 0 ≤ T) (ha : IntervalIntegrable a volume 0 T)
    (hv : ∀ t ∈ Icc 0 T, v t = v 0 + ∫ s in (0:ℝ)..t, a s) :
    AbsolutelyContinuousOnInterval v 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt v (a t) t := by
  have h₀ : (0:ℝ) ∈ uIcc 0 T := left_mem_uIcc
  have hi (t) (ht : t ∈ uIcc 0 T) := ha.mono_set (uIcc_subset_uIcc h₀ ht)
  constructor
  · have H := ha.norm.absolutelyContinuousOnInterval_intervalIntegral h₀
    rw [absolutelyContinuousOnInterval_iff] at H ⊢
    intro ε he
    obtain ⟨δ,hδ,h⟩ := H ε he
    refine ⟨δ,hδ,fun E hE hlen => lt_of_le_of_lt (Finset.sum_le_sum ?_) (h E hE hlen)⟩
    intro i hi'
    obtain ⟨hs,ht⟩ := hE.1 i hi'
    rw [dist_eq_norm,hv (E.2 i).1 (uIcc_of_le hT ▸ hs),hv (E.2 i).2 (uIcc_of_le hT ▸ ht),
      add_sub_add_left_eq_sub,intervalIntegral.integral_interval_sub_left
        (hi _ hs) (hi _ ht),Real.dist_eq,
      intervalIntegral.integral_interval_sub_left (hi _ hs).norm (hi _ ht).norm]
    exact intervalIntegral.norm_integral_le_abs_integral_norm
  have ho : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) T), t ∈ Ioo 0 T := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ho,ae_restrict_of_ae ha.ae_hasDerivAt_integral] with t ht hd
  have h : t ∈ uIcc 0 T := (uIcc_of_le hT).symm ▸ (Ioo_subset_Icc_self ht)
  exact ((hd h 0 h₀).const_add (v 0)).congr_of_eventuallyEq
    (eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2) hv)

/-- A continuous representative gives both one-sided endpoint derivatives. -/
theorem position_primitive (hT : 0 ≤ T) (hv : AbsolutelyContinuousOnInterval v 0 T)
    (hx : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0:ℝ)..t, v s) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt x (v t) (Icc 0 T) t := by
  have hc : ContinuousOn v (Icc 0 T) := by simpa only [uIcc_of_le hT] using hv.continuousOn
  intro t ht
  have hi : IntervalIntegrable v volume 0 t :=
    hv.continuousOn.intervalIntegrable.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (by rwa [uIcc_of_le hT]))
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have hd : HasDerivWithinAt (fun r => ∫ s in (0:ℝ)..r, v s) (v t) (Icc 0 T) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hi
      (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  exact (hd.const_add (x 0)).congr_mono hx (hx t ht) Subset.rfl

#print axioms velocity_primitive
#print axioms position_primitive

end NonLocalLib.Kernel.Trajectory
