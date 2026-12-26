module
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N14 · Quantitative barrier constant for the normalized operator

The contribution of jumps of length greater than two is counted with
the full exterior condition on both sides. This yields a strict margin
for all orders, without a numerical estimate of the Gamma function.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N14.Quadrature

open Real Set

/-- Formula (1.3) in dimension one. -/
def factor (a : ℝ) := a * (2:ℝ)^(a-1) * Gamma ((1+a)/2) /
  (√π * Gamma (1-a/2))

theorem factor_pos {a : ℝ} (ha : 0 < a) (hb : a < 2) : 0 < factor a := by
  have g₁ : 0 < Gamma ((1+a)/2) := Gamma_pos_of_pos (by linarith)
  have g₂ : 0 < Gamma (1-a/2) := Gamma_pos_of_pos (by linarith)
  unfold factor
  positivity

theorem middle_gamma {x : ℝ} (h : x ∈ Icc 1 2) : Gamma x ≤ 1 := by
  have hs : x ∈ segment ℝ (1:ℝ) 2 := by
    rw [segment_eq_Icc (by norm_num : (1:ℝ) ≤ 2)]
    exact h
  simpa only [Gamma_one, Gamma_two, max_self] using convexOn_Gamma.le_on_segment
    (show (1:ℝ) ∈ Ioi 0 from zero_lt_one)
    (show (2:ℝ) ∈ Ioi 0 from by norm_num [mem_Ioi]) hs

theorem exp_lower {a : ℝ} (ha : 1 ≤ a) : a + 1 ≤ (2:ℝ)^a := by
  have h := add_one_le_exp (log 2 * (a-1))
  rw [← rpow_def_of_pos (by norm_num), rpow_sub_one (by norm_num)] at h
  nlinarith [log_two_gt_d9]

theorem gamma_margin {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    √π * Gamma (2-a/2) < ((2:ℝ)^a + (2-a)) * Gamma ((1+a)/2) := by
  have hl : √π < 2 := by
    nlinarith [Real.sq_sqrt Real.pi_pos.le, pi_lt_d2, Real.sqrt_nonneg π]
  have hu : √π * Gamma (2-a/2) < 2 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (sqrt_nonneg _)
      (middle_gamma ⟨by linarith, by linarith⟩)) hl
  apply hu.trans_le
  have g : 0 < Gamma ((1+a)/2) := Gamma_pos_of_pos (by linarith)
  rcases le_total a 1 with h | h
  · have l : 1 ≤ Gamma ((1+a)/2) := by
      conv_lhs => rw [← Gamma_one]
      exact Gamma_strictAntiOn_Ioc.antitoneOn ⟨by linarith, by linarith⟩
        ⟨by norm_num, le_rfl⟩ (by linarith)
    have h₂ : 1 ≤ (2:ℝ)^a := Real.one_le_rpow (by norm_num) ha.le
    nlinarith
  · have l : 1 ≤ Gamma ((1+a)/2+1) := by
      conv_lhs => rw [← Gamma_two]
      exact Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.mpr le_rfl)
        (mem_Ici.mpr (by linarith)) (by linarith)
    rw [Gamma_add_one (by linarith)] at l
    have exp := exp_lower h
    have d : 2*((1+a)/2) ≤ (2:ℝ)^a + (2-a) := by linarith
    linarith [mul_le_mul_of_nonneg_right d g.le]

theorem explicit_margin {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    1 < factor a * (2/(2-a) + 2/a + 4*(2:ℝ)^(-a)/a) := by
  have g : 0 < Gamma (2-a/2) := Gamma_pos_of_pos (by linarith)
  have e : Gamma (2-a/2) = (1-a/2)*Gamma (1-a/2) := by
    rw [← Gamma_add_one (by linarith)]
    congr 1
    ring
  have h := (one_lt_div (show 0 < √π * Gamma (2-a/2) by positivity)).mpr (gamma_margin ha hb)
  apply h.trans_eq
  have hg : 0 < Gamma (1-a/2) := Gamma_pos_of_pos (by linarith)
  have hn : 0 < 2-a := by linarith
  have hm : 0 < 1-a/2 := by linarith
  unfold factor
  rw [e, rpow_neg (by norm_num), rpow_sub_one (by norm_num)]
  field_simp
  ring

end NonLocalLib.Application.N14.Quadrature
