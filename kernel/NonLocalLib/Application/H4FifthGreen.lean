module

public import NonLocalLib.Application.H4FifthIntervalLaplace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Green's second identity on a closed interval
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real Modes
namespace Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b z : ℝ} {ρ u v p : ℝ → ℝ} {y : ℝ → E}

theorem ClassicalOn.system (hc : ClassicalOn a b ρ u v) (hρ : Continuous ρ)
    (hpos : ∀ z, 0 < ρ z) (hu : Continuous u) (hv : Continuous v)
    (hl : u a = 0) (hr : u b = 0) : ∃ p, System a b ρ u v p := by
  obtain ⟨g,hg,h₁,h₂⟩ := hc
  refine ⟨fun z => g z/ρ z,hu,hv,hg.div hρ (fun z => (hpos z).ne'),hl,hr,?_,h₂⟩
  intro z hz
  rw [mul_div_cancel₀ _ (hpos z).ne']
  exact (h₁ z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)

theorem System.green {w y q : ℝ → ℝ} (h : System a b ρ u v p)
    (g : System a b ρ w y q) (hab : a < b) :
    (∫ z in a..b, w z * v z) = ∫ z in a..b, u z * y z := by
  let F := fun z => w z*p z-u z*q z
  have hc : Continuous F := (g.state.mul h.flux).sub (h.state.mul g.flux)
  have hi : IntervalIntegrable (fun z => w z*v z) volume a b :=
    (g.state.mul h.source).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun z => u z*y z) volume a b :=
    (h.state.mul g.source).intervalIntegrable _ _
  have hd : ∀ z ∈ Ioo a b, HasDerivAt F (w z*v z-u z*y z) z := by
    intro z hz
    have he := ((g.first z hz).mul (h.second z hz)).sub
      ((h.first z hz).mul (g.second z hz))
    rw [show ρ z * q z * p z + w z * v z - (ρ z * p z * q z + u z * y z) =
      w z * v z-u z * y z by ring] at he
    exact he
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hc.continuousOn
    (f':=fun z => w z*v z-u z*y z) hd (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj] at he
  simp only [F,h.left,h.right,g.left,g.right,zero_mul,sub_self] at he
  exact sub_eq_zero.mp he

#print axioms System.green

end Interval

end NonLocalLib.Application.H4.Fifth
