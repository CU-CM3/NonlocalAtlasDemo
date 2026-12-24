module

public import NonLocalLib.Application.N15Polar
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace NonLocalLib.Application.N15.Shell
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d K ε p q C R : ℝ}

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {δ : X → ℝ} {g : X → ℝ → ℝ} {F : Z → ℝ}

variable {δ₀ b α t m n : ℝ}

/-- Squared angular increments, with the radial Jacobian already
cancelled against the dimension term of the Gagliardo kernel. -/
def profile (δ : X → ℝ) (t α : ℝ) (g : X → ℝ → ℝ) (x : X) (r : ℝ) :=
  (δ x)^(2*α) * g x r * r^(-1-2*t)

lemma exponent_change {r z : ℝ} (hd : 0 < d) (hr : 0 < r)
    (h : z ≤ C*d^b*r^m) (eq : 2*α+b=n) (ep : m+(-1-2*t)=p) :
    d^(2*α)*z*r^(-1-2*t) ≤ C*d^n*r^p := by
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (Real.rpow_nonneg hd.le (2*α))) (Real.rpow_nonneg hr.le (-1-2*t))).trans_eq
  rw [← eq,← ep,Real.rpow_add hd,Real.rpow_add hr]
  ring

def Holder (g : X → ℝ → ℝ) (δ : X → ℝ) (C b m n k : ℝ) (μ : Measure X) : Prop :=
  ∀ᵐ x ∂μ,
    (∀ᵐ r ∂volume.restrict (Ioc 0 (δ x)), g x r ≤ C*(δ x)^b*r^m) ∧
    (∀ᵐ r ∂volume.restrict (Ioi (δ x)), g x r ≤ C*(δ x)^n*r^k)

theorem gain {k : ℝ} (h : Polar μ ν δ F (profile δ t α g) ε C R)
    {κ : ℝ} (he : 0 < ε) (hk : 0 < κ) (hp : κ ≤ p) (hq : κ ≤ q) (hG : Holder g δ C b m n k μ)
    (eb : 2*α+b = exponent ε-p) (em : m+(-1-2*t) = p-1)
    (en : 2*α+n = exponent ε+q) (ek : k+(-1-2*t) = -q-1) :
    Integrable F ν ∧ √(∫ z, F z ∂ν) ≤ 2*√(C*R)/√(κ*ε) := by
  apply regular h he hk hp hq
  filter_upwards [h.pos,hG] with x hx hx'
  constructor
  · filter_upwards [hx'.1,ae_restrict_mem measurableSet_Ioc] with r hd hr
    exact exponent_change hx hr.1 hd eb em
  · filter_upwards [hx'.2,ae_restrict_mem measurableSet_Ioi] with r hd hr
    exact exponent_change hx (hx.trans hr) hd en ek

end NonLocalLib.Application.N15.Shell
