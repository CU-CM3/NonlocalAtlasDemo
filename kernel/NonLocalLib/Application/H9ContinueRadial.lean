module

public import NonLocalLib.Application.H9ContinueAngle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · The image of the deformation under ζ = exp(−τz)

With q = −cot θ, the excess in the radius is at most exp(πq)−1.
The unit direction of 1−ζ has real part at least −πq/2, uniformly
even as ζ approaches 1.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k : ℕ} {α β ρ τ δ R θ s : ℝ} {z u : ℂ} {cfl : Prop}

theorem cone_ratio {q x y : ℝ} (hq : 0 ≤ q) (hy : 0 ≤ y) (hy' : y ≤ Real.pi)
    (hx : -q*y ≤ x) :
    -(q*(Real.pi/2)) * (Real.exp (-x) * Real.sin y) ≤ 1-Real.exp (-x)*Real.cos y := by
  have he := Real.exp_pos (-x)
  rcases le_total y (Real.pi/2) with h|h
  · have ht : y ≤ Real.pi/2*Real.sin y := by
      have hm := Real.mul_le_sin hy h
      rw [div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos] at hm
      linarith only [hm]
    have hn : -(q*(Real.pi/2)) * Real.sin y ≤ Real.exp x - Real.cos y := by
      linarith only [hx,mul_le_mul_of_nonneg_left ht hq,Real.cos_le_one y,Real.add_one_le_exp x]
    have hp := mul_le_mul_of_nonneg_left hn he.le
    rw [mul_sub,← Real.exp_add,neg_add_cancel,Real.exp_zero] at hp
    rw [mul_left_comm]
    exact hp
  · have hc := Real.cos_nonpos_of_pi_div_two_le_of_le h
      (hy'.trans (le_add_of_nonneg_right Real.pi_div_two_pos.le))
    exact (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg hq Real.pi_div_two_pos.le))
      (mul_nonneg he.le (Real.sin_nonneg_of_nonneg_of_le_pi hy hy'))).trans
      (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos he.le hc).trans zero_le_one))

theorem Sector.coordinates (g : Sector τ δ R θ) (hs : s = 1 ∨ s = -1)
    (hz : z ∈ patch δ R (s*θ)) :
    0 ≤ τ*(s*z.im) ∧ τ*(s*z.im) ≤ Real.pi ∧ -tilt θ * (τ*(s*z.im)) ≤ τ*z.re := by
  obtain ⟨h₁,h₂,_⟩ := g.side_patch hs hz
  refine ⟨mul_nonneg g.step.le h₁,(mul_le_mul_of_nonneg_left h₂ g.step.le).trans_eq g.cutoff,?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (g.cone_patch hs hz) g.step.le

theorem Sector.patch_radialUnit (g : Sector τ δ R θ) (hs : s = 1 ∨ s = -1)
    (hz : z ∈ patch δ R (s*θ)) :
    -(tilt θ * (Real.pi/2)) ≤ (radialUnit (diskPoint τ z)).re := by
  obtain ⟨h₁,h₂,h₃⟩ := g.coordinates hs hz
  have hre : (diskPoint τ z).re =
      Real.exp (-(τ*z.re)) * Real.cos (τ*(s*z.im)) := by
    rw [diskPoint,exp_re]
    rcases hs with rfl|rfl <;> simp
  have him : Real.exp (-(τ*z.re))*Real.sin (τ*(s*z.im)) = s*(1-diskPoint τ z).im := by
    rw [sub_im,diskPoint,exp_im]
    rcases hs with rfl|rfl <;> simp
  have hn : Real.exp (-(τ*z.re))*Real.sin (τ*(s*z.im)) ≤ ‖1-diskPoint τ z‖ := by
    rw [him]
    refine le_trans ?_ (abs_im_le_norm _)
    rcases hs with rfl|rfl
    · rw [one_mul]
      exact le_abs_self _
    · rw [neg_one_mul]
      exact neg_le_abs _
  apply direction_lower (g.patch_ne_one hs hz)
  rw [sub_re,one_re,hre]
  exact (mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr
    (mul_nonneg g.tilt_nonneg Real.pi_div_two_pos.le))).trans
      (cone_ratio g.tilt_nonneg h₁ h₂ h₃)

theorem Sector.patch_norm (g : Sector τ δ R θ) (hs : s = 1 ∨ s = -1)
    (hz : z ∈ patch δ R (s*θ)) : ‖diskPoint τ z‖ ≤ Real.exp (tilt θ * Real.pi) := by
  obtain ⟨_,h₂,h₃⟩ := g.coordinates hs hz
  rw [diskPoint,norm_exp,neg_mul,neg_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
    Real.exp_le_exp]
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ g.tilt_nonneg]

theorem Sector.sheet_bounds (g : Sector τ δ R θ) (hz : z ∈ sheet τ δ R θ) :
    ‖z‖ ≤ Real.exp (tilt θ * Real.pi) ∧ -(tilt θ * (Real.pi/2)) ≤ (radialUnit z).re := by
  rcases hz with hz|⟨w,hw,rfl⟩
  · have h : ‖z‖ < 1 := by simpa [disc] using hz
    exact ⟨h.le.trans (Real.one_le_exp (mul_nonneg g.tilt_nonneg Real.pi_pos.le)),
      (neg_nonpos.mpr (mul_nonneg g.tilt_nonneg Real.pi_div_two_pos.le)).trans
        (direction_right h.le (fun he => by simp [he] at h))⟩
  rcases hw with hw|hw
  · have hh : w ∈ patch δ R (1*θ) := by simpa using hw
    exact ⟨g.patch_norm (.inl rfl) hh,g.patch_radialUnit (.inl rfl) hh⟩
  · have hh : w ∈ patch δ R (-1*θ) := by simpa using hw
    exact ⟨g.patch_norm (.inr rfl) hh,g.patch_radialUnit (.inr rfl) hh⟩

theorem Sector.exponent (g : Sector τ δ R θ) :
    -(2*τ*R*Real.cos θ) = 2*tilt θ*Real.pi := by
  rw [tilt,← g.cutoff]
  have hs := g.sine.ne'
  field_simp

#print axioms Sector.sheet_bounds

end NonLocalLib.Application.H9Continue
