module

public import NonLocalLib.Application.F5ContinueAreaBound
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, Theorem 6.4, the classical single-graph case

The larger average of one nonnegative height controls an overlapping
smaller average of the same height. Add the mean value inequality for
the opposite height and use the area bound. Two steps reach every point
of the horizontal half-disk from the origin.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Graph
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

variable {n : ℕ} {v : Space n → ℝ} {g : Space n → Space n}
  {x y : Space n} {R ε σ : ℝ}
local notation "X" => Space n

def minor (n : ℕ) := (1/48:ℝ)^(n+4) * base n
def major (n : ℕ) := (1/3:ℝ)^(n+4) * base n

theorem minor_pos (n : ℕ) : 0 < minor n := mul_pos (by positivity) (base_pos n)

theorem minor_lt_major (n : ℕ) : minor n < major n :=
  mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega : n+4 ≠ 0))
    (base_pos n)

theorem overlap (he : ε ≤ 1/48) (hslab : ∀ z, ‖z‖ < 1 → |v z| ≤ ε)
    (hx : ‖x‖ ≤ 1/2) (hy : ‖y‖ ≤ 1/2) (hxy : ‖y-x‖ ≤ 1/4) (z : X) :
    weight v y (1/48) z ≤ weight v x (1/3) z := by
  refine pow_le_pow_left₀ (cap_nn _ _) ?_ 2
  by_cases hz : ‖z-y‖ < 1/48
  · have hz' : ‖z‖ < 1 := inDisk (by linarith : ‖y‖ + 1/48 ≤ 1) hz
    have h₁ := abs_le.mp (hslab z hz')
    have h₂ := abs_le.mp (hslab x (by linarith))
    have ha : ‖z-x‖ ≤ 1/48 + 1/4 :=
      (norm_sub_le_norm_sub_add_norm_sub z y x).trans (add_le_add hz.le hxy)
    have hb : |v z - v x| ≤ 2/48 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hc : gap v x z ≤ (1/48+1/4)^2 + (2/48)^2 := by
      unfold gap
      rw [← sq_abs (v z-v x)]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha 2)
        (pow_le_pow_left₀ (abs_nonneg _) hb 2)
    exact max_le_max (by linarith [gap_nn v y z]) le_rfl
  rw [cap_cut v y z (by norm_num : (0:ℝ) ≤ 1/48) (le_of_not_gt hz)]
  exact cap_nn _ _

theorem height_nonneg (hσ : |σ| ≤ 1) (hslab : ∀ z, ‖z‖ < 1 → |v z| ≤ ε) :
    ∀ z, ‖z‖ < 1 → 0 ≤ affine v ε σ z := by
  intro z hz
  have h : |σ * v z| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans (hslab z hz)
  unfold affine
  linarith [(abs_le.mp h).1]

theorem compare_averages (hs : Stationary v g) (he : ε ≤ 1/48)
    (hslab : ∀ z, ‖z‖ < 1 → |v z| ≤ ε)
    (hx : ‖x‖ ≤ 1/2) (hy : ‖y‖ ≤ 1/2) (hxy : ‖y-x‖ ≤ 1/4) (hσ : |σ| ≤ 1) :
    average v (heightDensity v g ε σ) y (1/48) ≤ average v (heightDensity v g ε σ) x (1/3) := by
  have hu := hs.height_cts ε σ
  refine integral_mono (average_int hs.cts hu y (by norm_num : (0:ℝ) ≤ 1/48))
    (average_int hs.cts hu x (by norm_num : (0:ℝ) ≤ 1/3)) ?_
  intro z
  by_cases hz : ‖z‖ < 1
  · exact mul_le_mul_of_nonneg_right (overlap he hslab hx hy hxy z)
      (mul_nonneg (height_nonneg hσ hslab _ hz) (jac_pos _).le)
  have hm := le_of_not_gt hz
  have hy' := beyond (by linarith : ‖y‖ + 1/48 ≤ 1) hm
  have hx' := beyond (by linarith : ‖x‖ + 1/3 ≤ 1) hm
  simp only [weight,cap_cut v y z (by norm_num) hy',cap_cut v x z (by norm_num) hx']
  simp

theorem sum_heights (hs : Stationary v g) (x : X) (hr : 0 ≤ R) (ε σ : ℝ) :
    average v (heightDensity v g ε σ) x R + average v (heightDensity v g ε (-σ)) x R =
      2 * ε * average v (fun z => jac (g z)) x R := by
  unfold average
  rw [← integral_add (average_int hs.cts (hs.height_cts ε σ) x hr)
    (average_int hs.cts (hs.height_cts ε (-σ)) x hr),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold heightDensity affine
  ring

theorem transfer (hs : Stationary v g) (he : 0 ≤ ε) (he' : ε ≤ 1/48)
    (hslab : ∀ z, ‖z‖ < 1 → |v z| ≤ ε)
    (hx : ‖x‖ ≤ 1/2) (hy : ‖y‖ ≤ 1/2) (hxy : ‖y-x‖ ≤ 1/4) (hσ : |σ| ≤ 1) :
    minor n * (ε + σ * v y) ≤ major n * (ε + σ * v x) + 8*ε^2*volUnit n := by
  have small : minor n * affine v ε σ y ≤ average v (heightDensity v g ε σ) x (1/3) :=
    (mean_value hs (height_nonneg hσ hslab) (by norm_num : (0:ℝ) < 1/48)
      (by linarith : ‖y‖ + 1/48 < 1)).trans (compare_averages hs he' hslab hx hy hxy hσ)
  have large : major n * affine v ε (-σ) x ≤ average v (heightDensity v g ε (-σ)) x (1/3) :=
    mean_value hs (height_nonneg (by simpa using hσ : |-σ| ≤ 1) hslab)
      (by norm_num : (0:ℝ) < 1/3) (by linarith)
  have hA : average v (fun z => jac (g z)) x (1/3) ≤ major n + 4*ε * volUnit n :=
    area_upper hs he hslab (by norm_num) (by linarith)
  have h := add_le_add small large
  rw [sum_heights hs x (by norm_num)] at h
  unfold affine at h
  linarith only [h.trans (mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 2*ε))]

def threshold (n : ℕ) := min (1/48:ℝ) (minor n ^ 2 / (16 * (minor n+major n) * (1+volUnit n)))
def gain (n : ℕ) := minor n ^ 2 / (2 * major n ^ 2)

theorem threshold_pos (n : ℕ) : 0 < threshold n := by
  have ha := minor_pos n
  have hb := ha.trans (minor_lt_major n)
  have hv := volUnit_nn n
  unfold threshold; positivity

theorem gain_unit (n : ℕ) : gain n ∈ Ioo (0:ℝ) 1 := by
  have ha := minor_pos n
  have hb := ha.trans (minor_lt_major n)
  unfold gain
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
  nlinarith [pow_lt_pow_left₀ (minor_lt_major n) ha.le (by decide : 2 ≠ 0)]

private theorem two_steps {C c V e t u : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hv : 0 ≤ V) (he : 0 ≤ e)
    (he' : e ≤ c^2 / (16 * (c+C) * (1+V)))
    (h₁ : c * e ≤ C * t + 8*e^2*V) (h₂ : c * t ≤ C * u + 8*e^2*V) :
    c^2 / (2*C^2) * e ≤ u := by
  have hi := (le_div_iff₀ (by positivity)).mp he'
  have hi' := mul_le_mul_of_nonneg_right hi he
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hi',mul_le_mul_of_nonneg_left h₁ hc.le,mul_le_mul_of_nonneg_left h₂ hC.le,
    show 0 ≤ e^2 * c by positivity,show 0 ≤ e^2 * C by positivity]

theorem height_control (hs : Stationary v g) (h0 : v 0 = 0)
    (he : 0 ≤ ε) (he' : ε ≤ threshold n) (hslab : ∀ z, ‖z‖ < 1 → |v z| ≤ ε)
    (hx : ‖x‖ ≤ 1/2) (hσ : |σ| ≤ 1) :
    gain n * ε ≤ ε + σ * v x := by
  let y := (1/2:ℝ) • x
  have hy : ‖y‖ ≤ 1/4 := by
    rw [show y = _ from rfl,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith
  have hz : ‖y-x‖ ≤ 1/4 := by
    rw [show y-x = -y from by unfold y; module,norm_neg]
    exact hy
  have hw := le_min_iff.mp he'
  have h₁ := transfer hs he hw.1 hslab (by linarith : ‖y‖ ≤ 1/2)
    (by norm_num : ‖(0:X)‖ ≤ 1/2) (by simpa using hy) hσ
  have h₂ := transfer hs he hw.1 hslab hx (by linarith : ‖y‖ ≤ 1/2) hz hσ
  rw [h0,mul_zero,add_zero] at h₁
  exact two_steps (minor_pos n) ((minor_pos n).trans (minor_lt_major n)) (volUnit_nn n)
    he hw.2 h₁ h₂

-- claim: F5-t6-4@2
/-- Theorem 6.4, PDF p. 14, for a stationary classical graph over the
unit horizontal disk. From a slab and contact at the origin, obtain
a strictly narrower slab over the half-disk. Neither an a priori inner
improvement nor a small gradient bound is used. The graph with continuous
gradient and its first variations are inputs. The theorem does not infer
this representation from minimality of an arbitrary set in the unit ball
or constrain any exterior sheets of the boundary. -/
theorem graph_slab (n : ℕ) :
    ∃ ε₀ > 0, ∃ ν ∈ Ioo (0:ℝ) 1, ∀ v : Space n → ℝ, ∀ g : Space n → Space n, ∀ ε : ℝ,
      Stationary v g → v 0 = 0 → ε ≤ ε₀ → (∀ z, ‖z‖ < 1 → |v z| ≤ ε) →
      ∀ z, ‖z‖ ≤ 1/2 → |v z| ≤ (1-ν)*ε := by
  refine ⟨threshold n,threshold_pos n,gain n,gain_unit n,?_⟩
  intro v g ε hs h0 he' hslab x hx
  have he := (abs_nonneg _).trans (hslab 0 (by norm_num))
  have hpos := height_control hs h0 he he' hslab hx (by norm_num : |(1:ℝ)| ≤ 1)
  have hneg := height_control hs h0 he he' hslab hx (by norm_num : |(-1:ℝ)| ≤ 1)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms graph_slab

end NonLocalLib.Application.F5.Graph
