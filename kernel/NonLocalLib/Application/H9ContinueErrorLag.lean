module

public import NonLocalLib.Application.H9ContinueErrorFirst
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · The true source lag in the convolution error

Use the single radius 1/T where T = t+τξ is the actual source lag.
Move exp(−τξz) into the numerical integrand on the finite contour.
This factor is uniformly bounded there. The infinite contour then
represents the unshifted continuous impulse at time T, with no
grid-dependent parameter.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {ξ T D : ℝ}

def delayed (τ ξ : ℝ) (F : ℂ → E) (z : ℂ) := exp (-(((τ*ξ:ℝ):ℂ)*z)) • F z

def advanced (τ ξ : ℝ) (F : ℂ → E) (z : ℂ) := exp (((τ*ξ:ℝ):ℂ)*z) • F z

theorem delayed_finite [NormedSpace ℝ E] (T τ ξ δ R θ : ℝ) (F : ℂ → E) :
    finiteContour T δ R θ (delayed τ ξ F) = finiteContour (T-τ*ξ) δ R θ F := by
  unfold finiteContour
  have he : (fun z => exp ((T:ℂ)*z) • delayed τ ξ F z) =
      fun z => exp (((T-τ*ξ:ℝ):ℂ)*z) • F z := by
    funext z
    rw [delayed,smul_smul,← exp_add,ofReal_sub,sub_mul,sub_eq_add_neg]
  rw [he]

theorem delay_error (h : Stable k α cfl β θ) (hp : (τ*r,φ) ∈ region θ)
    (hf : ‖F (point r φ)-advanced τ ξ G (point r φ)‖ ≤ C)
    (hξ : ξ ∈ Icc (0:ℝ) 1) :
    ‖delayed τ ξ F (point r φ)-G (point r φ)‖ ≤ Real.exp (cutoffRadius 1 θ) * C := by
  let s := ((τ*ξ:ℝ):ℂ)*point r φ
  have he : delayed τ ξ F (point r φ)-G (point r φ) =
      exp (-s) • (F (point r φ)-advanced τ ξ G (point r φ)) := by
    rw [delayed,advanced,smul_sub,smul_smul]
    change exp (-s) • F _ - _ = exp (-s) • F _ - (exp (-s) * exp s) • G _
    rw [← exp_add,neg_add_cancel,exp_zero,one_smul]
  have hb : ‖exp (-s)‖ ≤ Real.exp (cutoffRadius 1 θ) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_neg]
    unfold s
    rw [ofReal_mul,mul_comm (τ:ℂ),mul_assoc,point_scale,Complex.norm_mul,
      Complex.norm_of_nonneg hξ.1,point_norm (h.bounds hp).1]
    exact (mul_le_of_le_one_left (h.bounds hp).1 hξ.2).trans (h.bounds hp).2.1
  rw [he,norm_smul]
  exact mul_le_mul hb hf (norm_nonneg _) (Real.exp_pos _).le

def lagCost (θ q C D : ℝ) := integratedCost θ q (Real.exp (cutoffRadius 1 θ)*C) D

theorem lag_estimate [NormedSpace ℝ E] (h : Stable k α cfl β θ) (ht : 0 < τ) (hT : τ ≤ T)
    (hξ : ξ ∈ Icc (0:ℝ) 1) (hc : 0 < C)
    (hf : ContinuousOn F (truncatedPoints τ θ)) (hg : ContinuousOn G (sectorPoints θ))
    (hi : ∀ r φ : ℝ, 0 < r → (τ*r,φ) ∈ region θ →
      ‖F (point r φ)-advanced τ ξ G (point r φ)‖ ≤ C * τ^k * r^(q-1))
    (ho : ∀ r φ : ℝ, 0 < r → |φ| ≤ θ → ‖G (point r φ)‖ ≤ D * r^(q-1-k)) :
    ‖finiteContour (T-τ*ξ) T⁻¹ (cutoffRadius τ θ) θ F - fullContour T T⁻¹ θ G‖ ≤
      lagCost θ q C D * τ^k * T^(-q) := by
  have g := h.grid ht hT
  have hθ := Real.pi_div_two_pos.trans h.angle
  have hd : ContinuousOn (delayed τ ξ F) (truncatedPoints τ θ) :=
    (continuousOn_const.mul continuousOn_id).neg.cexp.smul hf
  rw [← delayed_finite]
  apply integrate_at g (mul_pos (Real.exp_pos _) hc) hd hg
  · intro r φ hr hp
    exact (delay_error h hp (hi _ _ hr hp) hξ).trans_eq (by ring)
  · intro r φ hr hφ
    exact ho _ _ ((g.radius.trans_le g.ray).trans hr)
      (by rcases hφ with rfl|rfl <;> simp [abs_of_pos hθ])

#print axioms lag_estimate

end NonLocalLib.Application.H9Continue
