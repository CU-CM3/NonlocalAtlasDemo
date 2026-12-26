module

public import NonLocalLib.Application.H9ContinueDirection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Angular control on the entire deformation, including endpoints

The two half-contours lie in opposite cones. The estimate is uniform
in the radius, step size and number of steps.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k : ℕ} {α β ρ τ δ R θ s : ℝ} {z u : ℂ} {cfl : Prop}

def tilt (θ : ℝ) := -Real.cos θ / Real.sin θ

theorem Sector.sine (g : Sector τ δ R θ) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi (lt_trans (by positivity) g.angle) g.limit

theorem Sector.tilt_nonneg (g : Sector τ δ R θ) : 0 ≤ tilt θ :=
  div_nonneg (neg_nonneg.mpr g.cos_nonpositive) g.sine.le

theorem Sector.cone_point (g : Sector τ δ R θ) (hs : s = 1 ∨ s = -1)
    {φ r : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ φ) (hq : φ ≤ θ) :
    -tilt θ * (s*(point r (s*φ)).im) ≤ (point r (s*φ)).re := by
  have he : s*(r*Real.sin (s*φ)) = r*Real.sin φ := by
    rcases hs with rfl|rfl <;> simp
  have hc : Real.cos (s*φ) = Real.cos φ := by rcases hs with rfl|rfl <;> simp
  rw [point_coordinates]
  simp only [line,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero,add_im,
    mul_I_im,zero_add,he,hc]
  have hp' := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hq)
    ((sub_le_self θ hp).trans g.limit.le)
  rw [Real.sin_sub] at hp'
  have hh : -tilt θ * Real.sin φ ≤ Real.cos φ := by
    rw [tilt,neg_div,neg_neg,div_mul_eq_mul_div,div_le_iff₀ g.sine]
    linarith only [hp']
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh hr

theorem Sector.cone_patch (g : Sector τ δ R θ) (hs : s = 1 ∨ s = -1)
    (hz : z ∈ patch δ R (s*θ)) : -tilt θ * (s*z.im) ≤ z.re := by
  let S : Set ℂ := {z | -tilt θ * (s*z.im) ≤ z.re}
  have hc : Convex ℝ S := by
    intro x hx y hy a b ha hb _
    simp only [S,mem_ofPred_eq,add_im,smul_im,smul_eq_mul,add_re,smul_re] at hx hy ⊢
    linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]
  have hθ : 0 < θ := lt_trans (by positivity) g.angle
  have hR := g.radius.trans_le g.ray
  have hroot := (mul_nonpos_of_nonneg_of_nonpos hR.le g.cos_nonpositive).trans g.radius.le
  have hsin : R * Real.sin (s*θ) = s*(R*Real.sin θ) := by
    rcases hs with rfl|rfl <;> simp
  have hcos : R * Real.cos (s*θ) = R*Real.cos θ := by
    rcases hs with rfl|rfl <;> simp
  refine (convexHull_min ?_ hc) hz
  rintro _ ((⟨φ,hφ,rfl⟩|⟨r,hr,rfl⟩)|(⟨y,hy,rfl⟩|⟨x,hx,rfl⟩))
  · have ht : 0 ≤ s*φ ∧ s*φ ≤ θ := by
      rcases hs with rfl|rfl
      · simpa only [one_mul,Set.uIcc_of_le hθ.le,Set.mem_Icc] using hφ
      · rw [neg_one_mul,Set.uIcc_of_ge (neg_nonpos.mpr hθ.le)] at hφ
        rw [neg_one_mul]
        exact ⟨neg_nonneg.mpr hφ.2,neg_le.mp hφ.1⟩
    have he : φ = s*(s*φ) := by rcases hs with rfl|rfl <;> simp
    rw [he]
    exact g.cone_point hs g.radius.le ht.1 ht.2
  · rw [Set.uIcc_of_le g.ray] at hr
    exact g.cone_point hs (g.radius.le.trans hr.1) hθ.le le_rfl
  · have hy' : 0 ≤ s*y := by
      rw [hsin] at hy
      rcases hs with rfl|rfl
      · rw [one_mul,Set.uIcc_of_le (mul_pos hR g.sine).le] at hy
        rw [one_mul]
        exact hy.1
      · rw [neg_one_mul,Set.uIcc_of_ge (neg_nonpos.mpr (mul_pos hR g.sine).le)] at hy
        rw [neg_one_mul]
        exact neg_nonneg.mpr hy.2
    simpa [S,line] using (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr g.tilt_nonneg)
      hy').trans g.radius.le
  · rw [hcos,Set.uIcc_of_ge hroot] at hx
    have hr := g.cone_point hs hR.le hθ.le le_rfl
    rw [point_coordinates] at hr
    simp only [S,mem_ofPred_eq,line,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero,
      add_im,mul_I_im,zero_add,hcos] at hr ⊢
    exact hr.trans hx.1

#print axioms Sector.cone_patch

end NonLocalLib.Application.H9Continue
