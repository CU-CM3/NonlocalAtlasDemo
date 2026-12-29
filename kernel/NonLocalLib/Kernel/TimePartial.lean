module
public import NonLocalLib.Kernel.TimeDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The partial derivative in time preserves support
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.TimeProbes
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {d : ℕ} {U : Set (Body d)} {T : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F G : ℝ × Body d → E}
  {V W : ℝ → SliceField U E}

def temporal (F : ℝ × Body d → E) (y : ℝ × Body d) := fderiv ℝ F y (1,0)

theorem temporal_supp (F : ℝ × Body d → E) :
    tsupport (temporal F) ⊆ tsupport F := by
  let e := fun A : (ℝ × Body d) →L[ℝ] E => A (1,0)
  exact (tsupport_comp_subset (show e 0 = 0 from rfl) (fderiv ℝ F)).trans (tsupport_fderiv_subset ℝ)

theorem temporal_compact (hk : HasCompactSupport F) : HasCompactSupport (temporal F) :=
  hk.of_isClosed_subset (isClosed_tsupport _) (temporal_supp F)

theorem temporal_cont (hF : ContDiff ℝ 1 F) : Continuous (temporal F) :=
  (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem temporal_smooth (hF : ContDiff ℝ 2 F) : ContDiff ℝ 1 (temporal F) :=
  (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem temporal_deriv (hF : ContDiff ℝ 1 F) (x : Body d) (t : ℝ) :
    HasDerivAt (fun s => F (s,x)) (temporal F (t,x)) t := by
  have h : HasDerivAt (fun s => (s,x)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  exact (hF.differentiable one_ne_zero (t,x)).hasFDerivAt.comp_hasDerivAt t h

theorem curve_deriv [IsFiniteMeasure (volume.restrict U)]
    (hF : ContDiff ℝ 1 F) (hk : HasCompactSupport F) (t : ℝ) :
    HasDerivAt (curve U hF.continuous hk)
      (curve U (temporal_cont hF) (temporal_compact hk) t) t :=
  slice_deriv (curve_rep _ _ _) (curve_rep _ _ _)
    ((temporal_compact hk).uniformContinuous_of_continuous (temporal_cont hF))
    (temporal_deriv hF) t

#print axioms temporal_supp
#print axioms temporal_compact
#print axioms temporal_cont
#print axioms temporal_smooth
#print axioms temporal_deriv
#print axioms curve_deriv

end NonLocalLib.Kernel.TimeProbes
