module

public import NonLocalLib.Application.H4FifthProject
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Classical divergence-form realization including boundary derivatives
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

/-- C¹ up to the boundary, with the actual interior divergence equation.
ρ is the reciprocal of the positive diffusion coefficient. -/
def ClassicalOn (a b : ℝ) (ρ u v : ℝ → ℝ) :=
  ∃ g : ℝ → ℝ, Continuous g ∧
    (∀ z ∈ Icc a b, HasDerivWithinAt u (g z) (Icc a b) z) ∧
    (∀ z ∈ Ioo a b, HasDerivAt (fun r => g r / ρ r) (v z) z)

theorem potential_classical (hy : Continuous v) (hρ : Continuous ρ) (hp : ∀ z, 0 < ρ z)
    (he : ∀ z ∈ Icc a b, u z = potential a b ρ v z) : ClassicalOn a b ρ u v := by
  refine ⟨fun z => ρ z * flux a b ρ v z,hρ.mul (flux_cont hy _ _ _),?_,?_⟩
  · intro z hz
    exact (potential_deriv hy a b hρ z).hasDerivWithinAt.congr he (he _ hz)
  intro z _
  have hh : (fun r => ρ r * flux a b ρ v r / ρ r) = flux a b ρ v :=
    funext fun r => mul_div_cancel_left₀ _ (hp r).ne'
  rw [hh]
  exact flux_deriv hy _ _ _ _

theorem classical {x y : ℝ → V} (hab : a < b) (hρ : Continuous ρ) (hp : ∀ z, 0 < ρ z)
    (hy : Continuous y)
    (he : ∀ n, ∃ p, System a b ρ (fun z => x z n) (fun z => y z n) p) :
    ClassicalOn a b ρ (fun z => total (x z)) (fun z => total (y z)) :=
  potential_classical (total.continuous.comp hy) hρ hp
    (fun _ hz => project hab hρ hp hy he hz)

theorem ClassicalOn.operator (H : ClassicalOn a b ρ u v) (hz : z ∈ Ioo a b) :
    HasDerivAt (fun r => deriv u r / ρ r) (v z) z := by
  obtain ⟨g,_,hd,he⟩ := H
  refine (he z hz).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with r hr
  rw [(hd r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2) |>.deriv]

theorem ClassicalOn.laplacian (H : ClassicalOn a b (fun _ => 1) u v) (hz : z ∈ Ioo a b) :
    HasDerivAt (deriv u) (v z) z := by
  simpa only [div_one] using H.operator hz

#print axioms classical

end Interval

end NonLocalLib.Application.H4.Fifth
