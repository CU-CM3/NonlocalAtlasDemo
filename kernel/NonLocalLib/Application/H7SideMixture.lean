module

public import NonLocalLib.Application.H7SideAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional memory defect for a common positive spectral measure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {x ζ z w : ℂ} {C D K r t τ d s α : ℝ}
variable {j : ℝ}
variable {μ : Measure ℝ} {f : ℝ → ℂ}

/-- For the fractional derivative the dimensionless variable is x = τζ and
the positive measure has density τ^(-α) s^(α-2) / (Γ(α) Γ(1-α)).
This formulation separates the Stieltjes inversion from the error argument. -/
structure Mixture (μ : Measure ℝ) (x z w : ℂ) : Prop where
  support : ∀ᵐ s ∂μ, 0 < s
  cont : Integrable (memory x) μ
  disc : Integrable (sampled x) μ
  exact : ∫ s, memory x s ∂μ = z
  scheme : ∫ s, sampled x s ∂μ = w

def budget (D : ℝ) := (D+1)*12

theorem Mixture.compare (m : Mixture μ x z w) (h : Strip x d j)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hD : 1 ≤ D) (clk : ClockBound D) :
    Cone d j z ∧ Cone d j w ∧ ‖w-z‖ ≤ budget D*‖x‖*‖w‖ := by
  have f := m.support.mono (fun s hs => (h.angles hd hs).1)
  have g := m.support.mono (fun s hs => (h.angles hd hs).2)
  rw [← m.scheme,← m.exact]
  refine ⟨Cone.integrate m.cont f,Cone.integrate m.disc g,?_⟩
  rw [← integral_sub m.disc m.cont]
  have e := Cone.no_cancellation m.disc g h.sign hd hd'
  refine (norm_integral_le_integral_norm _).trans ?_
  have l : 0 ≤ (D+1)*3*‖x‖ := by
    have := zero_le_one.trans hD
    positivity
  refine (integral_mono_ae (m.disc.sub m.cont).norm (m.disc.norm.const_mul ((D+1)*3*‖x‖))
    (m.support.mono (fun s hs => h.point hd hd' hs hD clk))).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left e l).trans_eq (by unfold budget;ring)

def clock (ζ : ℂ) (τ : ℝ) := (τ:ℂ)*(tick ((τ:ℂ)*ζ))⁻¹

theorem Mixture.defect (m : Mixture μ ((τ:ℂ)*ζ) z w) (h : Strip ((τ:ℂ)*ζ) d j)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hD : 1 ≤ D) (clk : ClockBound D)
    (ht : 0 < τ) (hk : 1 ≤ K) (hn : (2*K+1)*d ≤ 1) :
    Wedge K z ∧ Wedge K w ∧ Defect ζ z w (clock ζ τ) (budget D) τ := by
  obtain ⟨a,b,c⟩ := m.compare h hd hd' hD clk
  rw [norm_mul,Complex.norm_of_nonneg ht.le,← mul_assoc] at c
  refine ⟨a.wedge h.sign hk hn,b.wedge h.sign hk hn,?_,?_,c⟩
  · have ht' : (τ:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [clock,show ζ⁻¹ = (τ:ℂ)*((τ:ℂ)*ζ)⁻¹ by rw [mul_inv,← mul_assoc,mul_inv_cancel₀ ht',one_mul],
      ← mul_sub,norm_mul,Complex.norm_of_nonneg ht.le,norm_sub_rev,mul_comm (budget D)]
    exact mul_le_mul_of_nonneg_left ((clk _ h.nonzero h.size).1.trans
      (by unfold budget;linarith)) ht.le
  · have u := (clk _ h.nonzero h.size).2
    rw [norm_mul,Complex.norm_of_nonneg ht.le] at u
    rw [clock,norm_mul,Complex.norm_of_nonneg ht.le]
    unfold budget
    linarith

end NonLocalLib.Application.H7.OneSided
