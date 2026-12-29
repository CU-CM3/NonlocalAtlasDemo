module
public import NonLocalLib.Kernel.StressLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Construction of the bond law from one-sided material data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}

/-- Canonical measurable slope on the half-line. Only its values at
nonnegative stretches enter the energy and the stress. -/
def materialSlope (f : ℝ → ℝ) := extend (derivWithin f (Ici 0))

theorem materialSlope_apply (f : ℝ → ℝ) (ht : 0 ≤ t) :
    materialSlope f t = derivWithin f (Ici 0) t := by
  simp [materialSlope,NonLocalLib.Kernel.SliceLimit.extend,max_eq_right ht]

/-- Concavity, C¹ regularity on nonnegative arguments and two scalar limits
suffice. The initial derivative, monotonicity and positive plateau follow.
The extension on negative arguments is chosen to be constant. -/
theorem Law.of_halfLine (hc : ConcaveOn ℝ (Ici 0) f) (hf : ContDiffOn ℝ 1 f (Ici 0))
    (ha : 0 < a) (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a))
    (ht : Tendsto f atTop (𝓝 b)) :
    Law (extend f) (materialSlope f) a b := by
  have H := extended hc hf.continuousOn ha hr ht
  have he (x : ℝ) (h : x ∈ Ici (0:ℝ)) : extend f x = f x := by
    rw [NonLocalLib.Kernel.SliceLimit.extend,max_eq_right h]
  have hd (x : ℝ) (hx : 0 ≤ x) :
      HasDerivWithinAt (extend f) (materialSlope f x) (Ici 0) x := by
    rw [materialSlope_apply f hx]
    exact ((hf.differentiableOn one_ne_zero) x hx).hasDerivWithinAt.congr_mono he (he x hx) Subset.rfl
  have hp : Continuous (materialSlope f) :=
    (hf.continuousOn_derivWithin (uniqueDiffOn_Ici _) le_rfl).comp_continuous
      (continuous_const.max continuous_id) (fun _ => le_max_left _ _)
  refine ⟨H,hc.congr (fun x hx => (he x hx).symm),hd,hp.measurable,?_,hp.continuousOn⟩
  have h := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mp
    ((hd 0 le_rfl).mono Ioi_subset_Ici_self)
  apply tendsto_nhds_unique h
  refine hr.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  rw [slope_def_field,H.origin,sub_zero,sub_zero,he _ (le_of_lt ht')]

#print axioms materialSlope_apply
#print axioms Law.of_halfLine

end NonLocalLib.Kernel.BondPassage
