module

public import NonLocalLib.Kernel.Profile
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
An independent Lake client. This file imports one kernel module and no
application. The density 1/x² is singular at zero but its weighted moment is 1.
-/

@[expose] public section
noncomputable section
namespace Client
open NonLocalLib.Kernel.Symbol Set MeasureTheory

def density (x : ℝ) := 1 / x ^ 2

theorem normalized : Normalized density := by
  have he : (fun x => density x * x ^ 2) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      (fun _ => (1 : ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    exact one_div_mul_cancel (pow_ne_zero _ hx.1.ne')
  constructor
  · exact fun x _ => div_nonneg zero_le_one (sq_nonneg x)
  · exact (integrableOn_const (by simp : volume (Ioc (0 : ℝ) 1) ≠ ⊤)).congr he.symm
  · rw [integral_congr_ae he]
    simp

theorem decreasing : AntitoneOn density (Ioc (0 : ℝ) 1) := by
  intro x hx y _ hxy
  exact one_div_le_one_div_of_le (sq_pos_of_pos hx.1) (pow_le_pow_left₀ hx.1.le hxy 2)

/-- The same bound at every nonzero real frequency, not a floating point test. -/
theorem quarterHorizon (n : ℝ) (hn : n ≠ 0) :
    |1 / eigen density (1 / 4) n - 1 / n ^ 2| ≤ 1 / 32 := by
  have h := normalized.inverse_gap decreasing (δ := 1 / 4) (by norm_num) hn
  norm_num at h ⊢
  exact h
#print axioms quarterHorizon

/-- A factor of two in the normalization cannot be ignored. -/
theorem wrongScale : ¬Normalized (fun x => 2 * density x) := by
  intro H
  have h := H.mass
  simp_rw [mul_assoc] at h
  rw [integral_const_mul, normalized.mass] at h
  norm_num at h
#print axioms wrongScale

end Client
