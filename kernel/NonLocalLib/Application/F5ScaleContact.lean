module

public import NonLocalLib.Application.F5ScaleDilation
public import NonLocalLib.Application.F5ScaleAddition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curvature at any interior tangent ball of positive radius
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol


def UpperAt (s : ℝ) (E : Set X) (q : X) :=
  ∀ ε > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), truncated s t E q < ε

theorem tangent_contact [NeZero n] (hs : 0 < s) (hs' : s < 1) (ho : MeasurableSet Ω)
    (he : MeasurableSet E) (hm : Minimal s Ω E) (hΩ : Ω ∈ 𝓝 q)
    (hq : q ∈ edge E) (hu : ‖e‖=1) (hr : 0 < r)
    (ball_in : ball (q-r • e) r ⊆ E) : UpperAt s E q := by
  let D := r⁻¹ • recenter q Ω
  let A := r⁻¹ • recenter q E
  have h₀ := inv_pos.mpr hr
  have hd : MeasurableSet D := measurable_dilate h₀ (recenter_meas _ ho)
  have ha : MeasurableSet A := measurable_dilate h₀ (recenter_meas _ he)
  have hm' : Minimal s D A :=
    dilate_min h₀ (recenter_meas _ ho) (recenter_meas _ he) (minimal_at q hm)
  have hb : (0:X) ∈ edge A := by
    unfold A
    rw [edge_dilate h₀,mem_smul_set_iff_inv_smul_mem₀ h₀.ne',smul_zero]
    exact edge_at hq
  have ht : ball (-e) 1 ⊆ A := by
    intro z hz
    unfold A
    rw [mem_smul_set_iff_inv_smul_mem₀ h₀.ne',inv_inv]
    apply ball_in
    rw [mem_ball,dist_eq_norm,show q + r • z - (q-r • e) = r • (z - -e) by
      rw [sub_neg_eq_add,smul_add]; abel,norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr (by rwa [← dist_eq_norm])
  have hU : D ∈ 𝓝 (0:X) := by
    obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hΩ
    refine Metric.mem_nhds_iff.mpr ⟨r⁻¹ * δ, by positivity,?_⟩
    rw [← show r⁻¹ • ball (0:X) δ = ball 0 (r⁻¹*δ) by rw [dilate_ball h₀,smul_zero]]
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,h (by simpa [dist_eq_norm] using hz),rfl⟩
  obtain ⟨L,hL,hlim⟩ := tangent_ball hs hs' ha hU (super hd ha hm') hb hu ht
  have hval : Tendsto (fun t => truncated s t A 0) (𝓝[>] (0:ℝ)) (𝓝 L) := by
    simpa only [← truncation_eq,integrand] using hlim
  have hscale : Tendsto (fun t => r⁻¹*t) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hc : Continuous (fun t : ℝ => r⁻¹ * t) := by fun_prop
    refine ⟨by simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))),?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact mul_pos h₀ ht'
  intro ε hε
  have hp : 0 < (r⁻¹)^(-s) := by positivity
  filter_upwards [(hval.comp hscale).eventually (gt_mem_nhds
    (hL.trans_lt (mul_pos hp hε)))] with t ht'
  change truncated s (r⁻¹*t) (r⁻¹ • recenter q E) 0 < _ at ht'
  rwa [value_scale h₀,value_at,mul_lt_mul_iff_right₀ hp] at ht'

end NonLocalLib.Application.F5.FlatScale
