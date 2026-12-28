module

public import NonLocalLib.Application.H4FifthIntervalTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Integrable sources in Green's identity without boundary regularity
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real Modes NonLocalLib.Application.H4.Fifth.Unique
namespace Interval
variable {a b z : ℝ} {ρ : ℝ → ℝ} {μ : ℕ → ℝ} {φ : ℕ → C(Icc a b,ℝ)}
    {ν : Measure (Icc a b)} [IsFiniteMeasure ν]

/-- The state and its continuous flux extend to the boundary. The
operator value is prescribed only on the open interval. -/
def InteriorProfile (a b : ℝ) (hab : a < b) (ρ : ℝ → ℝ)
    (x : C(Icc a b,ℝ)) (v : Icc a b → ℝ) :=
  let pr := projIcc a b hab.le
  x (pr a) = 0 ∧ x (pr b) = 0 ∧
  ClassicalOn a b ρ (fun r => x (pr r)) (fun r => v (pr r))

theorem green_integrable {x v w y q : ℝ → ℝ}
    (hab : a < b) (hρ : Continuous ρ) (hpos : ∀ z, 0 < ρ z)
    (hx : Continuous x) (hl : x a = 0) (hr : x b = 0)
    (hc : ClassicalOn a b ρ x v) (g : System a b ρ w y q)
    (hi : IntervalIntegrable (fun z => w z*v z) volume a b) :
    (∫ z in a..b, w z * v z) = ∫ z in a..b, x z * y z := by
  obtain ⟨l,hg,h₁,h₂⟩ := hc
  let p := fun z => l z/ρ z
  let F := fun z => w z*p z-x z*q z
  have hp : Continuous p := hg.div hρ (fun z => (hpos z).ne')
  have hf : Continuous F := (g.state.mul hp).sub (hx.mul g.flux)
  have hj : IntervalIntegrable (fun z => x z*y z) volume a b :=
    (hx.mul g.source).intervalIntegrable _ _
  have hd : ∀ z ∈ Ioo a b, HasDerivAt F (w z*v z-x z*y z) z := by
    intro z hz
    have hh : HasDerivAt x (ρ z * p z) z := by
      rw [show ρ z * p z = l z from mul_div_cancel₀ _ (hpos z).ne']
      exact (h₁ z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)
    have hp' : HasDerivAt p (v z) z := h₂ z hz
    have he := ((g.first z hz).mul hp').sub (hh.mul (g.second z hz))
    rw [show ρ z * q z * p z + w z * v z - (ρ z * p z * q z + x z * y z) =
      w z * v z-x z * y z by ring] at he
    exact he
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hf.continuousOn
    (f':=fun z => w z*v z-x z*y z) hd (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj] at he
  simp only [F,hl,hr,g.left,g.right,zero_mul,sub_self] at he
  exact sub_eq_zero.mp he

#print axioms green_integrable

end Interval

end NonLocalLib.Application.H4.Fifth
