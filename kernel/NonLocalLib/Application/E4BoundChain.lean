module

public import NonLocalLib.Application.E4BoundStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Nested balls and levels tending to the final height
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Bound
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A B C D Y d m Z N q : ℝ}
variable {i j : ℕ}

variable {τ : ℝ}

def scale (D : ℝ) (i : ℕ) := D*2^i

def rad (τ R d : ℝ) := τ*R+4*(R/d)

def floorAt (H d : ℝ) := H-2*(H/d)

theorem scale_ge (hD : 0 < D) (i : ℕ) : D ≤ scale D i :=
  le_mul_of_one_le_right hD.le (one_le_pow₀ one_le_two)

theorem scale_tends (hD : 0 < D) : Tendsto (scale D) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop hD

theorem scale_next (D : ℝ) (i : ℕ) : scale D (i+1) = 2*scale D i := by
  rw [scale,scale,pow_succ];ring

theorem rad_next (τ R d : ℝ) : rad τ R (2*d) = rad τ R d-2*(R/d) := by
  unfold rad;ring

theorem floor_next (H d : ℝ) : floorAt H (2*d)-floorAt H d = H/d := by
  unfold floorAt;ring

theorem rad_le (hτ : τ < 1) (hR : 0 < R) (hd : 0 < d) (he : 4/(1-τ) ≤ d) :
    rad τ R d ≤ R := by
  have h := (div_le_iff₀ (sub_pos.mpr hτ)).mp he
  unfold rad
  field_simp
  linarith only [h]

theorem rad_inner (hR : 0 < R) (hd : 0 < d) (τ : ℝ) : τ*R ≤ rad τ R d :=
  le_add_of_nonneg_right (by positivity)

theorem floor_nn (hH : 0 < H) (hd : 2 ≤ d) : 0 ≤ floorAt H d := by
  have hd' : 0 < d := by linarith
  apply sub_nonneg.mpr
  field_simp
  exact hd

theorem floor_le (hH : 0 < H) (hd : 0 < d) : floorAt H d ≤ H :=
  sub_le_self _ (by positivity)

end NonLocalLib.Application.E4.Bound
