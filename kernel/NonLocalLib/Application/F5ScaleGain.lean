module

public import NonLocalLib.Application.F5ScaleCenter
public import NonLocalLib.Application.F5ScaleLoss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separating the nonnegative central mass from the curved-strip error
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


variable {u : Space n} {D : Set (Space n)}

theorem point_gain (hs : 0 < s) (hr : 0 < r) (hd : 0 < d)
    (hp' : ρ ≤ 1/32) (ht : t ≤ d/2) (ht' : t ≤ r/4) (h : Touch E q u r d)
    (hit : ∀ z, q+z ∈ D → d/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 4*ρ*r ∧ q + -z ∈ E) (z : X) :
    2*((recenter q (D ∩ E)).indicator (fun _ => (4*ρ*r)^power n s) z -
        defect s t (r/4) (2*bend r d) u z) ≤ symm E q z * shell s t (r/4) z := by
  have h₀ := shell_nn s ht' z
  have hb : 0 ≤ defect s t (r/4) (2*bend r d) u z := by
    unfold defect
    exact indicator_nonneg (fun _ _ => shell_nn s ht' _) _
  by_cases hx : z ∈ recenter q (D ∩ E)
  · change q+z ∈ D ∩ E at hx
    rw [indicator_of_mem (show z ∈ recenter q (D ∩ E) from hx)]
    obtain ⟨h₁,h₂,h₃⟩ := hit z hx.1
    have hz : ‖z‖ < r/4 := by
      linarith only [h₂,hr,mul_le_mul_of_nonneg_right hp' hr.le]
    have hy : symm E q z = 2 := by
      simp only [symm,signAt,Curvature.phase,ite_eq_left hx.2,ite_eq_left h₃]
      norm_num
    have hw : (4*ρ*r)^power n s ≤ shell s t (r/4) z := by
      rw [shell,cut,cut,ite_eq_left (ht.trans h₁),ite_eq_right hz.not_ge,sub_zero]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) h₂ (by unfold power; linarith)
    rw [hy]
    linarith only [hb,hw]
  rw [indicator_of_notMem hx]
  rcases lt_or_ge ‖z‖ (r/4) with hz|hz
  · by_cases h₁ : z ∈ (fun y => (2*bend r d) • y) ⁻¹' bent u
    · rw [defect,indicator_of_mem h₁]
      linarith only [mul_le_mul_of_nonneg_right (symm_lb E q z) h₀]
    have ha := bend_pos hr hd
    have h₂ := h.outside hz (lt_of_not_ge (mt (defect_set (by positivity :
      0 < 2*bend r d) u z).mpr h₁))
    linarith only [hb,mul_nonneg h₂ h₀]
  rw [shell_out s ht' z hz,mul_zero]
  linarith only [hb]

theorem mass_gain [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hm : MeasurableSet D) (hf : vol D ≠ ∞)
    (hr : 0 < r) (hd : 0 < d) (hp' : ρ ≤ 1/32)
    (ha : bend r d * r ≤ 1/8) (ht : 0 < t) (ht' : t ≤ d/2) (ht'' : t ≤ r/4)
    (h : Touch E q u r d)
    (hit : ∀ z, q+z ∈ D → d/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 4*ρ*r ∧ q + -z ∈ E) :
    (vol).real (D ∩ E) * (4*ρ*r)^power n s -
      error n s * (2*bend r d) * (r/4)^(1-s) ≤
      truncated s t E q - truncated s (r/4) E q := by
  have ha' := bend_pos hr hd
  have hd' : (vol) (recenter q (D ∩ E)) = vol (D ∩ E) := measure_preimage_add _ _ _
  have hfin : vol (recenter q (D ∩ E)) ≠ ∞ := by
    rw [hd']
    exact ne_top_of_le_ne_top hf (measure_mono inter_subset_left)
  have H := compare (q:=q) (g:=(recenter q (D ∩ E)).indicator (fun _ => (4*ρ*r)^power n s)) hs ht (by positivity : 0 < r/4) he
    ((integrableOn_const hfin).integrable_indicator (recenter_meas _ (hm.inter he)))
    (defect_int hs ht (by positivity) (2*bend r d) u)
    (point_gain hs hr hd hp' ht' ht'' h hit)
  rw [integral_indicator (recenter_meas _ (hm.inter he)),setIntegral_const,smul_eq_mul,
    Measure.real,hd'] at H
  exact le_trans (sub_le_sub_left (total_defect hs hs' ht (by positivity : 0 < r/4)
    (by positivity : 0 < 2*bend r d) (by linarith) h.unit) _) H

end NonLocalLib.Application.F5.FlatScale
