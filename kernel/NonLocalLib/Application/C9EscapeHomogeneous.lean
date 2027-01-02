module

public import NonLocalLib.Application.C9ScaleIdentification
public import NonLocalLib.Application.C9EmbeddingRadial
public import NonLocalLib.Application.C10Blowup
public import NonLocalLib.Application.C9DirichletTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · Dilation of the fractional gradient on the original smooth tests
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.C9.Escape

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open NonLocalLib.Application.C10 (grad normalization)
open NonLocalLib.Application.C10.Compact (Khomogeneous)
open scoped ContDiff
open Scale

variable {n : ℕ} {s p q a b r : ℝ}
local notation "X" => Space n
variable {f : Space n → ℝ}

def test (s p r : ℝ) (f : X → ℝ) (x : X) := r^(s-(n:ℝ)/p)*f (r⁻¹ • x)

theorem scaled (s p : ℝ) (hr : 0 < r) (f : X → ℝ) (x : X) :
    grad s (test s p r f) (r • x) = r^(-(n:ℝ)/p) • grad s f x := by
  let K := kernel (normalization n s) s (E := X)
  let g := Translation.slope K (test s p r f) (r • x)
  have he (z : X) :
      g (r • z) = (r^(s-(n:ℝ)/p)*r^(-(n:ℝ)-s)) • Translation.slope K f x z := by
    simp only [g,Translation.slope,test,← smul_add,inv_smul_smul₀ hr.ne',← mul_sub,K,Khomogeneous s hr,
      smul_smul]
    congr 1
    ring
  have h := volume.integral_comp_smul_of_nonneg g r (hR := hr.le)
  simp only [he,integral_smul,show Module.finrank ℝ X = n by simp [Space]] at h
  have hh : r^(s-(n:ℝ)/p)*r^(-(n:ℝ)-s) = (r^n)⁻¹*r^(-(n:ℝ)/p) := by
    rw [← Real.rpow_natCast,← Real.rpow_neg hr.le,← Real.rpow_add hr,← Real.rpow_add hr]
    congr 1
    ring
  rw [hh,← smul_smul] at h
  have he' := congrArg (fun z : X => (r^n) • z) h.symm
  simp only [smul_inv_smul₀ (pow_ne_zero n hr.ne')] at he'
  exact he'

theorem power (s : ℝ) (hp : 1 < p) (hr : 0 < r) (f : X → ℝ) :
    (∫ x, ‖grad s (test s p r f) x‖^p) = ∫ x, ‖grad s f x‖^p := by
  have h := volume.integral_comp_smul_of_nonneg (fun x => ‖grad s (test s p r f) x‖^p) r
    (hR := hr.le)
  have hh : (r^(-(n:ℝ)/p))^p = (r^n)⁻¹ := by
    rw [← Real.rpow_mul hr.le,div_mul_cancel₀ _ (by linarith : p ≠ 0),Real.rpow_neg hr.le,
      Real.rpow_natCast]
  simp only [scaled s p hr,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hr.le _),
    Real.mul_rpow (Real.rpow_nonneg hr.le _) (norm_nonneg _),hh,integral_const_mul,smul_eq_mul,
    show Module.finrank ℝ X = n by simp [Space]] at h
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero n hr.ne')) h.symm

end NonLocalLib.Application.C9.Escape
