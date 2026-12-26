module

public import NonLocalLib.Application.F4FurtherRichness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, localization of contacts and separation of the tilts

The same abundance estimate gives a small radial component of the
contact point and a bound on the oscillation of the tilt parameter
for any neighboring contact.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {p L c c' r : ℝ} {x x' y y' z v : Space n} {u : Space n → ℝ}

theorem norm_ball_ring (hr : 0 < r) {w : X}
    (h₁ : 5*r/64 ≤ ‖w‖) (h₂ : ‖w‖ ≤ r/2) :
    ball w (r/64) ⊆ ringAt n r := by
  intro z hz
  have h := mem_ball.mp hz
  refine ⟨mem_ball.mpr ?_,fun h' => ?_⟩
  · linarith [dist_triangle z w 0,dist_zero_right w]
  · linarith [dist_triangle w z 0,dist_comm w z,dist_zero_right w,mem_ball.mp h']

theorem Rich.direction (h : Rich p L u x y c r) (hr : 0 < r) (hv : v ≠ 0) :
    ∃ z ∈ near p L u x y c r, 3*r/8 * ‖v‖ ≤ ⟪v,z⟫ := by
  let w := (r/2/‖v‖) • v
  have hv' := norm_pos_iff.mpr hv
  have hw : ‖w‖ = r/2 := by
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hv'.ne']
  have hm := h w (norm_ball_ring hr (by linarith) hw.le)
  have hh := (mul_pos (mass_pos n) (pow_pos hr n)).trans_le hm
  obtain ⟨z,hz,hz'⟩ := nonempty_of_measure_ne_zero (fun h0 => by
    rw [measureReal_def,h0,ENNReal.toReal_zero] at hh; exact hh.false)
  refine ⟨z,hz',?_⟩
  have he : ⟪v,w⟫ = r/2 * ‖v‖ := by
    unfold w
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have ht := (le_abs_self _).trans (abs_real_inner_le_norm v (w-z))
  rw [inner_sub_right,he,← dist_eq_norm,dist_comm] at ht
  nlinarith [mul_lt_mul_of_pos_left (mem_ball.mp hz) hv']

theorem Rich.localize (h : Rich p L u x y c r) (hc : Contact p u y c x)
    (hr : 0 < r) (hp : 0 < p) (hp' : 32*L < p) : ‖x‖ < 1/2 := by
  by_contra! hx
  obtain ⟨z,hz,hz'⟩ := h.direction hr (show x ≠ 0 by intro hx'; simp [hx'] at hx; norm_num at hx)
  have hlow : r/8 ≤ ⟪x,z⟫ := by nlinarith
  have he : errorCost p x z + (u (x+z) - slide p y c (x+z)) ≤ L*G p x*p*r^2 := hz
  have hg := G_pos p x
  have hl := hc.below (x+z)
  unfold errorCost at he
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ r/8 by positivity) hlow 2) (show 0 ≤ 2*p^2*G p x by positivity)
  have h₂ := mul_lt_mul_of_pos_right hp' (show 0 < G p x * p * r^2 by positivity)
  linarith

theorem slides_difference (p c c' : ℝ) (y y' x x' : X) :
    slide p y' c' x - slide p y c x - (slide p y' c' x' - slide p y c x') =
      2*⟪y'-y,x-x'⟫ := by
  unfold slide
  simp only [norm_sub_sq_real,inner_sub_left,inner_sub_right]
  rw [real_inner_comm x y',real_inner_comm x y,real_inner_comm x' y',real_inner_comm x' y]
  ring

theorem Contact.tilt (h : Contact p u y c x) (h' : Contact p u y' c' x') (z : X) :
    2*⟪y'-y,z⟫ ≤ 2*⟪y'-y,x'-x⟫ + (u (x+z)-slide p y c (x+z)) := by
  have hh := slides_difference p c c' y y' (x+z) x'
  rw [h'.touch,inner_sub_right,inner_add_right] at hh
  rw [inner_sub_right]
  linarith [h.below x',h'.below (x+z)]

theorem near_le (hz : z ∈ near p L u x y c r) (hp : 0 < p) (hl : 0 < L) :
    u (x+z) - slide p y c (x+z) ≤ L*height p*p*r^2 := by
  have hg := G_pos p x
  have he : 0 ≤ errorCost p x z := by unfold errorCost; positivity
  have hh : errorCost p x z + (u (x+z) - slide p y c (x+z)) ≤ L*G p x*p*r^2 := hz
  linarith [mul_le_mul_of_nonneg_left (G_le hp.le x)
    (show 0 ≤ L*p*r^2 by positivity)]

def slope (p L : ℝ) := 32*L*height p*p + 1

theorem slope_pos (hp : 0 < p) (hl : 0 < L) : 0 < slope p L := by
  have h := height_pos p
  unfold slope
  positivity

theorem Rich.separation (h : Rich p L u x y c r)
    (hc : Contact p u y c x) (hc' : Contact p u y' c' x')
    (hp : 0 < p) (hl : 0 < L) (hr : 0 < r) (hd : dist x' x < 2*(r/8)) :
    dist y' y < slope p L * (r/8) := by
  by_cases hy : y' = y
  · rw [hy,dist_self]
    exact mul_pos (slope_pos hp hl) (by positivity)
  have hp' := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  obtain ⟨z,hz,hz'⟩ := h.direction hr (sub_ne_zero.mpr hy)
  have ha := hc.tilt hc' z
  have hb := (le_abs_self _).trans (abs_real_inner_le_norm (y'-y) (x'-x))
  rw [dist_eq_norm] at hd ⊢
  have h1 := mul_lt_mul_of_pos_left hd hp'
  have h2 := near_le hz hp hl
  unfold slope
  apply (mul_lt_mul_iff_right₀ hr).mp
  linarith [sq_pos_of_pos hr]

#print axioms Rich.localize
#print axioms Rich.separation

end NonLocalLib.Application.F4.Weak
