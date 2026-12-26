module

public import NonLocalLib.Application.F5ContinueCalibration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, varying an interior tangent ball

Shrink the given ball towards the touching point, then enlarge the
smaller ball about its new center. The added cap is localized in any
prescribed neighborhood and has positive volume. The variational
inequality rules out a positive lower bound on the calibrated integral.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Curvature
open MeasureTheory Set Filter Topology Metric
open NonLocalLib.Application.F5Density
open scoped RealInnerProductSpace ENNReal Pointwise Classical

variable {n : ℕ} {s r t δ : ℝ} {E A B Ω : Set (Space n)} {e x p : Space n}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))

/-- Formula (2.1) in Definition 2.3, written without subtraction of infinities. -/
def Supersolution (s : ℝ) (Ω E : Set X) :=
  ∀ A : Set X, MeasurableSet A → A ⊆ Eᶜ ∩ Ω →
    interaction s A E ≤ interaction s A (E ∪ A)ᶜ

theorem super_iff : Supersolution s Ω E ↔ Subsolution s Ω Eᶜ := by
  unfold Supersolution Subsolution
  simp only [compl_compl,compl_union,sdiff_eq]

def center (e : X) := (-1/2:ℝ) • e

theorem center_norm (hu : ‖e‖=1) : ‖center e‖=1/2 := by
  rw [center,norm_smul,hu,Real.norm_eq_abs]
  norm_num

theorem center_identity (hu : ‖e‖=1) (x : X) :
    ‖x+e‖^2 + ‖x‖^2 = 2*‖x-center e‖^2 + 1/2 := by
  rw [norm_add_sq_real,norm_sub_sq_real,center_norm hu,hu,center,real_inner_smul_right]
  ring

theorem at_least_half (hu : ‖e‖=1) (ht : ball (-e) 1 ⊆ E) (hx : x ∉ E) :
    1/2 ≤ ‖x-center e‖ := by
  have h : 1 ≤ ‖x+e‖ := le_of_not_gt fun hh =>
    hx (ht (by simpa [mem_ball,dist_eq_norm] using hh))
  have hh : ‖x+e‖ ≤ ‖x-center e‖+1/2 := by
    calc
      _ = ‖(x-center e) + (-center e)‖ := by congr 1; unfold center; module
      _ ≤ _ := by simpa [center_norm hu] using norm_add_le (x-center e) (-center e)
  linarith

theorem small_cap (hu : ‖e‖=1) (ht : ball (-e) 1 ⊆ E)
    {U : Set X} (hU : U ∈ 𝓝 (0:X)) :
    ∃ t > (1/2:ℝ), ball (center e) t \ E ⊆ U := by
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp hU
  have hc : Continuous (fun t : ℝ => 2*t^2 - 1/2) := by fun_prop
  have hh : (2:ℝ)*(1/2)^2 - 1/2 < R^2 := by nlinarith
  have hpos : ∀ᶠ t in 𝓝[>] (1/2:ℝ), 1/2<t := self_mem_nhdsWithin
  obtain ⟨t,ht',ht''⟩ := (hpos.and
    (eventually_nhdsWithin_of_eventually_nhds ((hc.tendsto (1/2)).eventually
      (gt_mem_nhds hh)))).exists
  refine ⟨t,ht',?_⟩
  rintro x ⟨hx,hx'⟩
  have h : 1 ≤ ‖x+e‖ := le_of_not_gt fun h₁ =>
    hx' (ht (by simpa [mem_ball,dist_eq_norm] using h₁))
  rw [mem_ball,dist_eq_norm] at hx
  apply hsub
  rw [mem_ball_zero_iff]
  change 2*t^2 - 1/2 < R^2 at ht''
  nlinarith [center_identity hu x,norm_nonneg (x-center e),norm_nonneg x]

theorem cap_pos (hu : ‖e‖=1) (ht : 1/2 < t) (h₀ : Boundary (0:X) E) :
    0 < vol (ball (center e) t \ E) := by
  have hh := (h₀ _ (sub_pos.mpr ht)).2
  refine hh.trans_le (measure_mono ?_)
  rintro x ⟨hx,hx'⟩
  refine ⟨?_,hx⟩
  rw [mem_ball_zero_iff] at hx'
  rw [mem_ball,dist_eq_norm]
  linarith [norm_sub_le x (center e),center_norm hu]

variable [NeZero n]

theorem tangent_upper (hs : 0 < s) (hs' : s < 1) (he : MeasurableSet E)
    (hΩ : Ω ∈ 𝓝 (0:X)) (hsup : Supersolution s Ω E) (h₀ : Boundary (0:X) E)
    (hu : ‖e‖=1) (ht : ball (-e) 1 ⊆ E) (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    truncated s δ E 0 ≤ error n s * δ^(1-s) := by
  by_contra! h
  let b := (truncated s δ E 0 - error n s * δ^(1-s))/2
  have hb : 0 < b := half_pos (sub_pos.mpr h)
  have h' : b + error n s * δ^(1-s) < truncated s δ E 0 := by unfold b; linarith
  let U := {x : X | b + error n s * δ^(1-s) < truncated s δ E x}
  have hU : U ∈ 𝓝 (0:X) := (far_continuous hs hd he).eventually (lt_mem_nhds h')
  obtain ⟨t,ht',hsub⟩ := small_cap hu ht (inter_mem hΩ hU)
  let A := ball (center e) t \ E
  have hA : MeasurableSet A := measurableSet_ball.diff he
  have ha : A ⊆ Eᶜ := fun _ hx => hx.2
  have haf : vol A ≠ ∞ := ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)
  have hap : 0 < vol A := cap_pos hu ht' h₀
  have hb' : Eᶜ \ A ⊆ (ball (center e) t)ᶜ := fun _ hx hi => hx.2 ⟨hi,hx.1⟩
  have hf : interaction s A (Eᶜ \ A) ≠ ∞ := ne_top_of_le_ne_top
    (ball_finite hs hs' (by linarith) (center e)) (smaller s sdiff_subset hb')
  have hc : interaction s A E ≤ interaction s A (Eᶜ \ A) := by
    have hh := super_iff.mp hsup A hA (fun _ hx => ⟨ha hx,(hsub hx).1⟩)
    rwa [compl_compl] at hh
  apply average_obstruction (p:=center e) hs he hA ha haf hap hf hc hb
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hd)] with r hr hr'
  intro x hx
  have h₁ : b + error n s * δ^(1-s) < truncated s δ E x := (hsub hx).2
  refine (le_sub_iff_add_le.mpr h₁.le).trans ?_
  exact compare_weight hs hs' hr hr'.le hd hd' (at_least_half hu ht hx.2) he
    (cal_meas he hA (center e) x) (cal_abs _ _ _ _)
    (above_order hx.1 E) (above_phase ha _ _)

#print axioms tangent_upper

end NonLocalLib.Application.F5.Curvature
