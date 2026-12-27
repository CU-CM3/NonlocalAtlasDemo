module

public import NonLocalLib.Application.E6BayClip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of the smooth entropy tests including moving traces
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Dissipation
open scoped ContDiff RealInnerProductSpace
variable {δ d x : ℝ}

def ramp (n : ℕ) (δ x : ℝ) := capper (ε n) (x/δ)

theorem ramp_zero (n : ℕ) (δ : ℝ) : ramp n δ 0 = 0 := by
  rw [ramp,zero_div,capper_zero]

theorem ramp_smooth (n : ℕ) (δ : ℝ) : ContDiff ℝ ∞ (ramp n δ) :=
  (capper_smooth _).comp (contDiff_id.div_const δ)

theorem ramp_bound (n : ℕ) (δ x : ℝ) : |ramp n δ x| ≤ 4 := capper_le _ _

theorem ramp_rate (n : ℕ) (hδ : 0 < δ) (x : ℝ) :
    0 ≤ deriv (ramp n δ) x ∧ δ * deriv (ramp n δ) x ≤ 1 := by
  have hc := (capper_smooth (ε n)).differentiable (by simp) (x/δ)
  have h := hc.hasDerivAt.comp x ((hasDerivAt_id' x).div_const δ)
  change HasDerivAt (ramp n δ) (_ * (1/δ)) x at h
  obtain ⟨ha,hb⟩ := capper_deriv (ε_pos n) (x/δ)
  rw [h.deriv,mul_one_div,← mul_div_assoc,mul_div_cancel_left₀ _ hδ.ne']
  exact ⟨div_nonneg ha hδ.le,hb⟩

theorem ramp_limit {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 x)) (δ : ℝ) :
    Tendsto (fun n => ramp n δ (v n)) atTop (𝓝 (Entropy.sign δ x)) := by
  have h := hv.div_const δ
  have he := ((moving_debt (h.sub_const 1)).sub (moving_debt (h.add_const 1))).sub
    ((moving_debt (tendsto_const_nhds (x := (-1:ℝ)))).sub
      (moving_debt (tendsto_const_nhds (x := (1:ℝ)))))
  have hi : min (x/δ-1) 0 - min (x/δ+1) 0 - (min (-1) 0 - min 1 0) =
      Entropy.sign δ x := by
    rw [Entropy.sign_formula]
    norm_num
    rcases le_total (x/δ) (-1) with hx|hx
    · rw [max_eq_right hx,min_eq_left (show (-1:ℝ) ≤ 1 by norm_num),
        min_eq_left (by linarith : x/δ-1 ≤ 0),min_eq_left (by linarith : x/δ+1 ≤ 0)]
      ring
    rw [max_eq_left hx,min_eq_right (by linarith : 0 ≤ x/δ+1)]
    rcases le_total (x/δ) 1 with hy|hy
    · rw [min_eq_left hy,min_eq_left (by linarith : x/δ-1 ≤ 0)]
      ring
    rw [min_eq_right hy,min_eq_right (by linarith : 0 ≤ x/δ-1)]
    ring
  rw [hi] at he
  exact he

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
