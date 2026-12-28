module

public import NonLocalLib.Application.H7FifthClock

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The full Cauchy deformation patches satisfy the angular inequality
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}
variable {j k m n : ℕ}
open NonLocalLib.Application.H7.OneSided
open NonLocalLib.Application.H9Continue
variable {K d θ φ δ R : ℝ} {q : ℂ}

variable {u : ℝ}

def halfSide (d u : ℝ) := {z : ℂ | 0 ≤ z.re + d/2*(u*z.im)}

theorem half_convex (d u : ℝ) : Convex ℝ (halfSide d u) := by
  intro x hx y hy a b ha hb _
  change 0 ≤ x.re + d/2*(u*x.im) at hx
  change 0 ≤ y.re + d/2*(u*y.im) at hy
  simp only [halfSide,Set.mem_ofPred_eq,Complex.add_re,Complex.add_im,Complex.smul_re,
    Complex.smul_im,smul_eq_mul]
  linarith only [mul_nonneg ha hx,mul_nonneg hb hy]

theorem half_point (A : Narrow K d θ) (hr : 0 ≤ r) (hu : u = 1 ∨ u = -1)
    (hφ : 0 ≤ φ) (hφ' : φ ≤ θ) : point r (u*φ) ∈ halfSide d u := by
  have hb := A.direction_bound ((abs_of_nonneg hφ).trans_le hφ')
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ (hφ'.trans A.limit.le))] at hb
  have he := mul_nonneg hr hb
  rw [point_coordinates]
  rcases hu with rfl|rfl <;> simp only [halfSide,Set.mem_ofPred_eq,line,Complex.add_im,Complex.add_re,
      Complex.ofReal_im,Complex.ofReal_re,Complex.mul_I_re,Complex.mul_I_im,
      neg_zero,add_zero,zero_add,neg_one_mul,one_mul,Real.cos_neg,Real.sin_neg] <;> linarith

theorem half_patch (A : Narrow K d θ) (g : Sector τ δ R θ)
    (hu : u = 1 ∨ u = -1) : patch δ R (u*θ) ⊆ halfSide d u := by
  have hθ := pi_div_two_pos.trans A.angle
  have hR := g.radius.trans_le g.ray
  have hp := mul_pos hR (Real.sin_pos_of_pos_of_lt_pi hθ A.limit)
  have he : R * Real.sin (u*θ) = u * (R*Real.sin θ) := by
    rcases hu with rfl|rfl <;> simp
  apply convexHull_min _ (half_convex d u)
  rintro _ ((⟨φ,hφ,rfl⟩|⟨r,hr,rfl⟩)|(⟨y,hy,rfl⟩|⟨x,hx,rfl⟩))
  · have ht : 0 ≤ u*φ ∧ u*φ ≤ θ := by
      rcases hu with rfl|rfl
      · simpa only [one_mul,Set.uIcc_of_le hθ.le,Set.mem_Icc] using hφ
      · rw [neg_one_mul,Set.uIcc_of_ge (neg_nonpos.mpr hθ.le)] at hφ
        rw [neg_one_mul]
        exact ⟨neg_nonneg.mpr hφ.2,neg_le.mp hφ.1⟩
    have hf : φ = u*(u*φ) := by rcases hu with rfl|rfl <;> simp
    rw [hf]
    exact half_point A g.radius.le hu ht.1 ht.2
  · rw [Set.uIcc_of_le g.ray] at hr
    exact half_point A (g.radius.le.trans hr.1) hu hθ.le le_rfl
  · rw [he] at hy
    have hs : 0 ≤ u*y := by
      rcases hu with rfl|rfl
      · rw [one_mul,Set.uIcc_of_le hp.le] at hy
        rw [one_mul]
        exact hy.1
      · rw [neg_one_mul,Set.uIcc_of_ge (neg_nonpos.mpr hp.le)] at hy
        rw [neg_one_mul]
        exact neg_nonneg.mpr hy.2
    simpa [halfSide,line] using add_nonneg g.radius.le (mul_nonneg (half_pos A.slope).le hs)
  · have hc : Real.cos (u*θ) = Real.cos θ := by rcases hu with rfl|rfl <;> simp
    have hl := Real.cos_neg_of_pi_div_two_lt_of_lt A.angle
      (A.limit.trans (lt_add_of_pos_right _ pi_div_two_pos))
    rw [hc,Set.uIcc_of_ge ((mul_neg_of_pos_of_neg hR hl).le.trans g.radius.le)] at hx
    have hl' := mul_nonneg hR.le A.lower
    rw [he]
    rcases hu with rfl|rfl <;> simp only [halfSide,Set.mem_ofPred_eq,line,Complex.add_im,Complex.add_re,
      Complex.ofReal_im,Complex.ofReal_re,Complex.mul_I_re,Complex.mul_I_im,
      neg_zero,add_zero,zero_add,neg_one_mul,one_mul] <;> linarith [hx.1]

#print axioms half_patch

end NonLocalLib.Application.H7.Fifth
