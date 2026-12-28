module

public import NonLocalLib.Application.I6FifthStream
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrating a weighted boundary value by parts down a straight segment
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d : ℕ}
namespace Sheet
variable (U : Sheet d)

def decay (x : Plane d) := max (1-U.level x) 0

def mass (ψ : Plane d → ℝ) (x : Plane d) := 2 * U.decay x * ψ (U.foot x)

def flux (ψ : Plane d → ℝ) (x : Plane d) :=
  (-(U.decay x)^2 * ψ (U.foot x)) • U.v

def density (ψ : Plane d → ℝ) (f : Field d) (x : Plane d) :=
  U.mass ψ x * f.u x + ⟪U.flux ψ x,f.grad x⟫

theorem decay_cont : Continuous U.decay :=
  (continuous_const.sub U.cont).max continuous_const

theorem mass_cont {ψ : Plane d → ℝ} (hc : Continuous ψ) : Continuous (U.mass ψ) :=
  (continuous_const.mul U.decay_cont).mul (hc.comp U.foot_cont)

theorem flux_cont {ψ : Plane d → ℝ} (hc : Continuous ψ) : Continuous (U.flux ψ) :=
  (((U.decay_cont.pow 2).neg.mul (hc.comp U.foot_cont)).smul continuous_const)

theorem density_cont {ψ : Plane d → ℝ} (hc : Continuous ψ) (f : Field d) :
    Continuous (U.density ψ f) :=
  ((U.mass_cont hc).mul f.cont).add ((U.flux_cont hc).inner f.cgrad)

theorem fundamental {ψ : Plane d → ℝ} (hc : Continuous ψ) (f : Field d)
    {z : Plane d} (hz : z ∈ U.patch) :
    sample (U.density ψ f) (U.entry 1 z) = ψ z * f.u z := by
  let g (t : ℝ) := z + t • U.v
  let H (t : ℝ) := -((1-t)^2) * ψ z * f.u (g t)
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt H (U.density ψ f (g t)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hl : U.level (g t) = t := by simp [g,U.vertical,U.zero z hz]
    have he : U.foot (g t) = z := (U.foot_shift z t).trans (U.foot_id hz)
    have hm : U.decay (g t) = 1-t := by rw [decay,hl,max_eq_left (sub_nonneg.mpr ht.2)]
    have hg : HasDerivAt g U.v t := by
      simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const U.v).const_add z)
    have h₁ := ((((hasDerivAt_id' t).const_sub 1).pow 2).neg.mul_const (ψ z)).mul
      ((f.first _).comp_hasDerivAt t hg)
    refine h₁.congr_deriv ?_
    rw [density,mass,flux,hm,he,real_inner_smul_left,real_inner_comm (f.grad (g t))]
    simp only [innerSL_apply_apply,Function.comp_apply,Pi.neg_apply,Pi.pow_apply]
    ring
  have hi : Continuous g := by unfold g; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((U.density_cont hc f).comp hi).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] at h
  simpa [sample,walk,entry,H,g] using h

#print axioms fundamental

end Sheet

end NonLocalLib.Application.I6.Graded.Fifth
