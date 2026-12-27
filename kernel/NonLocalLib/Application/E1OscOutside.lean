module

public import NonLocalLib.Application.E1OscSide
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · The two signs of the exterior interaction
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

omit [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def credit (p a R V : ℝ) := (3*R)^(-a)*V^(p-1)

theorem adverse (hp : 1 < p) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hd : 1 ≤ d) (hR : 0 < R) (hr : r ≤ R) (hc : Ramp o r (R/d) φ)
    (hx : x ∈ ball o r) (hy : y ∉ ball o r) (hL : 0 ≤ L)
    (hK : shell a x y ≤ K₀ x y + K₀ y x ∧ K₀ x y + K₀ y x ≤ 2*L*shell a x y) (u : E → ℝ) :
    let w := multiplier p (above u t) φ;
    -crossing K₀ (gradient p u) w (x,y) ≤ loss a L d * (w x * side p a u o y) := by
  have hd' := zero_lt_one.trans_le hd
  have h₀ := PowerTest.exterior hp (u x-t) (u y-t) (hc.pos x)
  have hn := (rad_nn a (x-y)).trans hK.1
  have hh : 0 ≤ multiplier p (above u t) φ x :=
    mul_nonneg (nonneg _) (rpow_nonneg (hc.pos _) _)
  have hy' : clip (u y-t)^(p-1) ≤ clip (u y)^(p-1) :=
    rpow_le_rpow (nonneg _) (max_le_max (sub_le_self _ ht) le_rfl) (sub_nonneg.mpr hp.le)
  have he : gradient p u x y = flux p (u x-t) (u y-t) := by
    simp only [gradient,flux,sub_sub_sub_cancel_right]
  simp only [crossing,he]
  by_cases hz : φ x = 0
  · rw [mult_zero hp t u hz,mul_zero,neg_zero,zero_mul,mul_zero]
  have hb := separated hd hR hr ha hx hy (hc.innerGap _ hz)
  have h₁ := hK.2.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ hy' (rpow_nonneg (nonneg _) _) (hn.trans h₁)) hh
  have hz' := mul_le_mul_of_nonneg_left h₀ hn
  simp only [side,shell,loss,multiplier,above] at h₂ ⊢
  linarith only [h₂,hz']

theorem favorable (hp : 1 < p) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hr : r ≤ R) (hc : Ramp o r (R/d) φ)
    (hx : x ∈ ball o r) (hy : y ∉ ball o r)
    (hK : shell a x y ≤ K₀ x y + K₀ y x ∧ K₀ x y + K₀ y x ≤ 2*L*shell a x y)
    (hV : 0 < V) (hy' : y ∈ ball o (2*R)) (hu : u y ≤ -V) :
    let w := multiplier p (above u t) φ
    credit p a R V * w x ≤ crossing K₀ (gradient p u) w (x,y) := by
  have hh : 0 ≤ multiplier p (above u t) φ x :=
    mul_nonneg (nonneg _) (rpow_nonneg (hc.pos _) _)
  have hxy : x ≠ y := by rintro rfl; exact hy hx
  have hd : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have he : ‖x-y‖ ≤ 3*R := by
    rw [← dist_eq_norm]
    have h₁ := (mem_ball.mp hx).trans_le hr
    have h₂ := mem_ball.mp hy'
    linarith only [h₁,h₂,dist_triangle_right x y o]
  have h₀ : (3*R)^(-a) ≤ K₀ x y+K₀ y x :=
    (rpow_le_rpow_of_nonpos hd he (neg_nonpos.mpr ha)).trans hK.1
  simp only [credit,crossing]
  by_cases hx' : u x ≤ t
  · have hz : multiplier p (above u t) φ x = 0 := by
      rw [multiplier,above,clip,max_eq_right (sub_nonpos.mpr hx'),zero_mul]
    rw [hz,mul_zero,mul_zero]
  have hv : V ≤ u x-u y := by linarith
  have h₁ : V^(p-1) ≤ gradient p u x y := by
    rw [gradient,flux,clip,clip,max_eq_left (hV.le.trans hv),max_eq_right (by linarith),
      zero_rpow (sub_pos.mpr hp).ne',sub_zero]
    exact rpow_le_rpow hV.le hv (sub_nonneg.mpr hp.le)
  exact mul_le_mul_of_nonneg_right (mul_le_mul h₀ h₁ (by positivity)
    ((rad_nn _ _).trans hK.1)) hh

end NonLocalLib.Application.E1.Osc
