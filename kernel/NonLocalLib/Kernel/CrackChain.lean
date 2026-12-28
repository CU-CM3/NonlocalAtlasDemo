module

public import NonLocalLib.Kernel.CrackVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Linear instead of quadratic accumulation of the microscopic variation -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FractureScale
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U A : Set (Body d)} {w : Body d → ℝ}
variable {f J : ℝ → ℝ} {a b ε M c K R C : ℝ}


theorem multi (hw : Field U w M) (m : ℕ) (z : Body d) :
    variation w (m • z) ≤ (m:ℝ) * variation w z := by
  induction m with
  | zero => simp [variation,changeAt]
  | succ m ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact (hw.variation_add _ _).trans (add_le_add_left ih _)

theorem long (hw : Field U w M) (he : 0 < ε) (hC : 0 ≤ C)
    {r : ℝ} (hr : 0 < r)
    (h : ∀ v : Body d, ‖v‖ < r → variation w (ε • v) ≤ C*ε)
    (hR : 0 < R) (heR : r*ε ≤ R) {z : Body d} (hz : ‖z‖ ≤ R) :
    variation w z ≤ (3*C/r)*R := by
  let m := ⌈R/(r*ε)⌉₊ + 1
  have hx : 0 < (m:ℝ) := by unfold m; positivity
  have hl : R < (m:ℝ) * (r*ε) := by
    apply (div_lt_iff₀ (mul_pos hr he)).mp
    unfold m
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.le_ceil (R/(r*ε))]
  have hu : (m:ℝ) * (r*ε) ≤ 3 * R := by
    have ht := (lt_div_iff₀ (mul_pos hr he)).mp
      (show (m:ℝ)-2 < R/(r*ε) by
        unfold m
        rw [Nat.cast_add,Nat.cast_one]
        linarith [Nat.ceil_lt_add_one (show 0 ≤ R/(r*ε) by positivity)])
    linarith
  let v := ((m:ℝ)*ε)⁻¹ • z
  have hv : ‖v‖ < r := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_lt_iff₀ (by positivity)]
    linarith
  have hv' : m • (ε • v) = z := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    exact smul_inv_smul₀ (by positivity) z
  calc
    _ = variation w (m • (ε • v)) := congrArg _ hv'.symm
    _ ≤ _ := multi hw m _
    _ ≤ (m:ℝ)*(C*ε) := mul_le_mul_of_nonneg_left (h _ hv) hx.le
    _ = (C/r)*((m:ℝ)*(r*ε)) := by field_simp
    _ ≤ (C/r)*(3*R) := by gcongr
    _ = _ := by ring

#print axioms multi
#print axioms long
end NonLocalLib.Kernel.FractureScale
