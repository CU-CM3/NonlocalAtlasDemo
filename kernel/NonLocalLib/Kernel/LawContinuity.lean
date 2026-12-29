module
public import NonLocalLib.Kernel.MultiplierPassage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing a continuous scalar response of at most linear growth
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
variable {F G : α → ℝ} {A R : ℕ → α → ℝ}

theorem continuous_pair (h : Continuous p) (hm : ∀ r, |p r| ≤ M)
    (v : Lp ℝ 2 ν) :
    Continuous (fun y : Lp ℝ 2 ν => ∫ z, p (y z) * (y z * v z) ∂ν) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hi : Integrable (fun z => x z * v z) ν := (Lp.memLp x).integrable_mul (Lp.memLp v)
  have ht := multiplier_limit x h hm _ hi
  have hs : Tendsto (fun y : Lp ℝ 2 ν => ∫ z, p (y z) * ((y z-x z) * v z) ∂ν)
      (𝓝 x) (𝓝 0) := by
    have hr : Tendsto (fun y : Lp ℝ 2 ν => M * ‖y-x‖ * ‖v‖) (𝓝 x) (𝓝 0) := by
      simpa using ((((tendsto_id (x := 𝓝 x)).sub
        (tendsto_const_nhds (x := x))).norm.const_mul M).mul_const ‖v‖)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero (fun y => abs_nonneg _) (small_product h.measurable hm x v) hr
  have hl := hs.add ht
  rw [zero_add] at hl
  refine hl.congr' (.of_forall fun y => ?_)
  have hj : Integrable (fun z => (y z-x z) * v z) ν :=
    ((Lp.memLp y).sub (Lp.memLp x)).integrable_mul (Lp.memLp v)
  have ha : AEStronglyMeasurable (fun z => p (y z)) ν :=
    (h.measurable.comp (Lp.stronglyMeasurable y).measurable).aestronglyMeasurable
  have hb : ∀ᵐ z ∂ν, ‖p (y z)‖ ≤ M := .of_forall fun z => by rw [Real.norm_eq_abs]; exact hm _
  dsimp only
  rw [← integral_add (hj.bdd_mul ha hb) (hi.bdd_mul ha hb)]
  exact integral_congr_ae (.of_forall fun _ => by ring)

theorem law_pair (H : Law f p a b) (v : Lp ℝ 2 ν) :
    Continuous (fun y : Lp ℝ 2 ν => ∫ z, (p ((y z)^2)*(2*y z)) * v z ∂ν) := by
  have hs : Continuous (fun r : ℝ => 2 * p (r^2)) :=
    continuous_const.mul (H.continuousSlope.comp_continuous (continuous_id.pow 2)
      (fun _ => sq_nonneg _))
  have hb (r : ℝ) : |2*p (r^2)| ≤ 2*a := by
    obtain ⟨h₁,h₂,_⟩ := H.slope_bound (sq_nonneg r)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*p (r^2))]
    exact mul_le_mul_of_nonneg_left h₂ (by norm_num)
  refine (continuous_pair hs hb v).congr ?_
  intro y
  exact integral_congr_ae (.of_forall fun _ => by ring)

#print axioms continuous_pair
#print axioms law_pair

end NonLocalLib.Kernel.BondPassage
