module

public import NonLocalLib.Application.H3FifthEnvelope

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Contradiction along an operator scaling orbit for complex exponents
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Orbit
variable {z : ℂ} {g d : ℝ → ℝ} {a b h L R p : ℝ}

variable {E : Type*} [NormedAddCommGroup E] {ψ φ : E → ℂ} {κ : ℝ → E}


/-- The characteristic representation (4.9). -/
def Mixture (g : ℝ → ℝ) (β t : ℝ) (ψ φ : E → ℂ) :=
  ∀ k : E, φ k = ∫ x in Ioi (0:ℝ),
    Complex.exp (-(clock t β x : ℂ)*ψ k) * (g x : ℂ)

/-- The modulus bound implied by an operator stable exponent with the
lower growth in (4.8), allowing a nontrivial complex phase. -/
def Fast (φ : E → ℂ) :=
  ∃ b p R : ℝ, 0 < b ∧ 0 < p ∧ ∀ k, R ≤ ‖k‖ → ‖φ k‖ ≤ exp (-b*‖k‖^p)

/-- Upper half of the growth bound in (4.8), used for the original
spatial law only. -/
def Upper (ψ : E → ℂ) :=
  ∃ b p R : ℝ, 0 < b ∧ 0 < p ∧ ∀ k, R ≤ ‖k‖ → (ψ k).re ≤ b*‖k‖^p

omit [NormedAddCommGroup E] in
theorem Mixture.on_ray (h : Mixture g β t ψ φ)
    (he : ∀ r > 0, ψ (κ r) = (r:ℂ)*z) (hr : 0 < r) :
    φ (κ r) = characteristic g (clock t β) z r := by
  rw [h,characteristic]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  dsimp only
  rw [he r hr]
  congr 2
  ring

theorem escapes [ProperSpace E] (hc : Continuous ψ) (hz : 0 < z.re)
    (he : ∀ r > 0, ψ (κ r) = (r:ℂ)*z) (R : ℝ) :
    ∀ᶠ r : ℝ in atTop, R ≤ ‖κ r‖ := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn hc.continuousOn
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (C/z.re)] with r hr hR
  by_contra! h
  have hmem : κ r ∈ Metric.closedBall (0:E) R := by simpa using h.le
  have hh := (Complex.re_le_norm _).trans (hC _ hmem)
  rw [he _ hr,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
  exact ((div_lt_iff₀ hz).mp hR).not_ge hh

theorem power_lower (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hr : 0 < r)
    (hx : 0 ≤ x) (h : r*a ≤ c*x^b) (hc : 0 < c) :
    (a/c)^(p/b)*r^(p/b) ≤ x^p := by
  have h₁ : a/c*r ≤ x^b := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hc,mul_comm a,mul_comm _ c]
    exact h
  have h₂ := Real.rpow_le_rpow (by positivity) h₁ (div_pos hp hb).le
  rw [Real.mul_rpow (by positivity) hr.le,← Real.rpow_mul hx,mul_div_cancel₀ p hb.ne'] at h₂
  exact h₂

-- claim: H3-t4-3@1
/-- Journal pp. 633–634. For a mixture (4.9) with tail (4.10), the
upper growth in (4.8) and one scaling ray with complex homogeneous
exponent rule out the stretched exponential modulus of a full operator
stable law. This argument does not take the real part inside an
exponential. The stable-law representation and growth theorems are inputs. -/
theorem no_fast_mixture [ProperSpace E] (hg : Tail g β) (ht : 0 < t) (hβ : 0 < β)
    (h : Mixture g β t ψ φ) (hc : Continuous ψ) (hu : Upper ψ)
    (hz : 0 < z.re) (he : ∀ r > 0, ψ (κ r) = (r:ℂ)*z) : ¬ Fast φ := by
  rintro ⟨b,p,R,hb,hp,hf⟩
  obtain ⟨c,a,L,hc',ha,hg'⟩ := hu
  refine impossible_decay hg hz ht hβ (div_pos hp ha)
    (mul_pos hb (Real.rpow_pos_of_pos (div_pos hz hc') (p/a))) ?_
  filter_upwards [eventually_gt_atTop 0,escapes hc hz he L,escapes hc hz he R] with r hr hl hR
  rw [← h.on_ray he hr]
  apply (hf _ hR).trans
  have hu' := hg' _ hl
  rw [he r hr,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hu'
  rw [Real.exp_le_exp,neg_mul,neg_mul,mul_assoc,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (power_lower hz ha hp hr (norm_nonneg _) hu' hc') hb.le

#print axioms no_fast_mixture

end Orbit

end NonLocalLib.Application.H3Fifth
