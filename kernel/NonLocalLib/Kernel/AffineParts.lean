module
public import NonLocalLib.Kernel.ScreenAffine
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributional action of a local linear correction on an interior test
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {f g u v : E → ℝ} {s t a b K M : ℝ} {y z p : E}

theorem local_linear_parts (ho : IsOpen D) (hi : IntegrableOn f D)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ D)
    (x p : E) (L : E →L[ℝ] ℝ) :
    (∫ y, linearError (D.indicator f) D x L y * fderiv ℝ g y p) =
      (∫ y in D, f y * fderiv ℝ g y p) + ∫ y in D, L p * g y := by
  let A := fun y => L (y-x)
  let d := fun y => fderiv ℝ g y p
  have hL (y : E) : HasFDerivAt A L y := by
    simpa only [A,map_sub] using (L.hasFDerivAt (x := y)).sub_const (L x)
  have he (y : E) : fderiv ℝ A y = L := (hL y).fderiv
  have hA : Continuous A := L.continuous.comp (continuous_id.sub continuous_const)
  have hd : Continuous d := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hk : HasCompactSupport d := by
    refine HasCompactSupport.of_support_subset_isCompact (hc.fderiv ℝ).isCompact ?_
    intro y hy
    apply subset_tsupport
    intro h
    exact hy (by change fderiv ℝ g y p = 0; rw [show fderiv ℝ g y = 0 from h]; rfl)
  have hm : Integrable (fun y => A y * d y) volume := (hA.mul hd).integrable_of_hasCompactSupport (μ := volume) hk.mul_left
  have ht := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := A) (g := g) (v := p)
    (by simp only [he]; exact (hg.continuous.integrable_of_hasCompactSupport hc).const_mul _)
    hm ((hA.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun y _ => (hL y).differentiableAt) (fun y _ => hg.differentiable one_ne_zero y)
  simp only [he] at ht
  have hz (y) (hy : y ∉ D) : d y = 0 := by
    have : fderiv ℝ g y = 0 := by
      by_contra h
      exact hy (hs (tsupport_fderiv_subset ℝ (subset_tsupport _ h)))
    exact DFunLike.congr_fun this p
  have h1 : (fun y => linearError (D.indicator f) D x L y * fderiv ℝ g y p) =
      fun y => D.indicator (fun z => f z * d z) y - A y * d y := by
    funext y
    by_cases hy : y ∈ D
    · simp only [linearError,indicator_of_mem hy,sub_mul,d,A]
    change _ * d y = _
    rw [hz y hy,indicator_of_notMem hy,mul_zero,mul_zero,sub_self]
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuous hd
  have hu : IntegrableOn (fun y => f y * d y) D :=
    Integrable.mul_bdd hi hd.aestronglyMeasurable (Eventually.of_forall hM)
  rw [h1,integral_sub (hu.integrable_indicator ho.measurableSet) hm,
    integral_indicator ho.measurableSet]
  have hu' : (∫ y, A y * d y) = -(∫ y in D, L p * g y) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (f := fun y => L p * g y)
      (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (mt (@hs y) hy),mul_zero])]
    exact ht
  rw [hu',sub_neg_eq_add]

#print axioms local_linear_parts

end NonLocalLib.Kernel.Slicing
