module

public import NonLocalLib.Application.A7FifthComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# The complete scaled Fourier estimate

No envelope assumption on the evolving symbols is needed. The only
input about the jump transform near zero is its expansion.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}
open Real Topology Module NonLocalLib.Kernel.Convolution
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
variable {a A b r t : ℝ} {x ξ : X}

variable [Nontrivial X]

theorem decay (h : Law J) (ha : 0 < a) (hA : 0 < A) (g : Expansion J a A)
    {F : X → ℂ} (hf : Integrable F) {M : ℝ} (hm : ∀ ξ, ‖F ξ‖ ≤ M) :
    Tendsto (fun t => t ^ ((finrank ℝ X : ℝ) / a) * gapIntegral J a A F t)
      atTop (𝓝 0) := by
  obtain ⟨r,hr,hc⟩ := g.small hA
  obtain ⟨b,hb,hh⟩ := tail h ha hA hr
  let p := (finrank ℝ X:ℝ) / a
  have hi := (inside_limit h ha hA g hr hc).const_mul M
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p b hb).const_mul
    (2 * (∫ ξ, ‖F ξ‖))
  have hz := hi.add he
  simp only [mul_zero,add_zero] at hz
  apply squeeze_zero' _ _ hz
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (gap_nonneg _ _ _ _ _)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [change_volume J a A r ht]
  refine (mul_le_mul_of_nonneg_left (gap_bound h hA hh ht.le hf hm)
    (Real.rpow_nonneg ht.le p)).trans_eq ?_
  dsimp [p]
  ring

#print axioms decay

end NonLocalLib.Application.A7.Fifth
