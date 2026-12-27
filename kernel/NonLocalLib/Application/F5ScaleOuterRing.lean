module

public import NonLocalLib.Application.F5ScalePaired
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One outer annulus with the kernel power n+s
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol


theorem ring_lower [NeZero n] (hs : 0 < s) (hr : 0 < r) (he : MeasurableSet E)
    (hd : 0 < d) (hu : ‖e‖=1) (hp : Paired E q e (2*r) d) :
    truncated s (2*r) E q ≤ truncated s r E q +
      (2*r)^n * (packConstant n * (d/(2*r))) * r^power n s := by
  let D := zone (0:X) e (2*r) d
  let f := D.indicator (fun _ => r^power n s)
  have hm : MeasurableSet D := zone_meas _ _ _ _
  have hf : Integrable f vol :=
    (integrableOn_const (zone_finite _ _ _ _)).integrable_indicator hm
  have ht : r ≤ 2*r := by linarith
  have hw (z : X) : 2*((0:ℝ)-f z) ≤ symm E q z * shell s r (2*r) z := by
    by_cases h : z ∈ D
    · rw [show f z = r^power n s from indicator_of_mem h _]
      have hl := mul_le_mul_of_nonneg_right (symm_lb E q z) (shell_nn s ht z)
      unfold shell at *
      linarith only [hl,cut_le hs hr z,cut_nonneg s (2*r) z]
    rw [show f z = 0 from indicator_of_notMem h _,sub_zero,mul_zero]
    rcases lt_or_ge ‖z‖ (2*r) with hz|hz
    · apply mul_nonneg (hp z hz _) (shell_nn s ht z)
      exact lt_of_not_ge fun hi => h ⟨mem_ball_zero_iff.mpr hz,by simpa using hi⟩
    rw [shell_out s ht z hz,mul_zero]
  have H := compare (g:=fun _ => (0:ℝ)) hs hr (by positivity : 0 < 2*r) he (integrable_zero X ℝ vol) hf hw
  unfold f at H
  rw [integral_zero,integral_indicator hm,setIntegral_const,smul_eq_mul] at H
  have hi : (vol).real D * r^power n s ≤ (2*r)^n * (packConstant n * (d/(2*r))) * r^power n s :=
    mul_le_mul_of_nonneg_right (volume_zone (0:X) hu (by positivity : 0 < 2*r) hd) (by positivity)
  linarith only [H,hi]

def ringConstant (n : ℕ) := (2:ℝ)^n * (packConstant n / 2)

theorem ring_cost (hr : 0 < r) (s α a : ℝ) (n : ℕ) :
    (2*r)^n * (packConstant n * (a * r^(1+α)/(2*r))) * r^power n s =
      ringConstant n * a * r^(α-s) := by
  rw [mul_pow,← Real.rpow_natCast r n,Real.rpow_add hr,Real.rpow_one]
  have h : r^(n:ℝ) * r^α * r^power n s = r^(α-s) := by
    rw [← Real.rpow_add hr,← Real.rpow_add hr,power,show (n:ℝ)+α+(-(n:ℝ)-s)=α-s by ring]
  rw [← h]
  unfold ringConstant
  field_simp

end NonLocalLib.Application.F5.FlatScale
