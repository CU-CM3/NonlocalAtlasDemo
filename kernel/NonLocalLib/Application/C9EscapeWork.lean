module

public import NonLocalLib.Application.C9ScaleIdentification
public import NonLocalLib.Application.C9EmbeddingRadial
public import NonLocalLib.Application.C10Blowup
public import NonLocalLib.Application.C9DirichletTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import NonLocalLib.Application.C9EscapeLoad
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · Exact growth of the work under energy-preserving dilation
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

def work (g f : X → ℝ) := ∫ x, g x*f x

theorem grows (s : ℝ) (hp : p.HolderConjugate q) (hr : 1 ≤ r)
    (hf : ∀ x, f x ≠ 0 → 1 < ‖x‖) :
    work (load s q) (test s p r f) = r^(s/2) * work (load s q) f := by
  have hr' := zero_lt_one.trans_le hr
  have h := volume.integral_comp_smul_of_nonneg (fun x => load s q x*test s p r f x) r
    (hR := hr'.le)
  simp only [load_pair s p q hr hf,integral_const_mul,smul_eq_mul,
    show Module.finrank ℝ X = n by simp [Space]] at h
  have he : r^(exponent n s q+(s-(n:ℝ)/p)) = (r^n)⁻¹ * r^(s/2) := by
    rw [← Real.rpow_natCast,← Real.rpow_neg hr'.le,← Real.rpow_add hr']
    congr 1
    unfold exponent
    simp only [div_eq_mul_inv]
    linarith only [congrArg (fun t : ℝ => (n:ℝ)*t) hp.inv_add_inv_eq_one]
  rw [he,mul_assoc] at h
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero n hr'.ne')) h.symm

theorem outside (s p : ℝ) (hr : 1 ≤ r) (hf : tsupport f ⊆ exterior n) :
    tsupport (test s p r f) ⊆ exterior n := by
  have hr' := zero_lt_one.trans_le hr
  let A : X → X := fun x => r⁻¹ • x
  have hA : Continuous A := by unfold A; fun_prop
  have he : tsupport (test s p r f) ⊆ A ⁻¹' tsupport f := by
    apply closure_minimal _ (isClosed_tsupport f |>.preimage hA)
    intro x hx
    exact subset_tsupport f (right_ne_zero_of_mul (show r^(s-(n:ℝ)/p)*f (A x) ≠ 0 from hx))
  intro x hx
  have ha : 1 < ‖r⁻¹ • x‖ := hf (he hx)
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr').le,lt_inv_mul_iff₀ hr',mul_one] at ha
  exact hr.trans_lt ha

end NonLocalLib.Application.C9.Escape
