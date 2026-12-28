module

public import NonLocalLib.Kernel.SliceEnergy
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Consequences of the cohesive assumptions at zero and infinity -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}

theorem cap_mono (hc : ConcaveOn ℝ (Ici 0) f) (ht : Tendsto f atTop (𝓝 b)) :
    MonotoneOn f (Ici 0) := by
  intro x hx y hy h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  have hz : Tendsto (fun z => (f z-f y)/(z-y)) atTop (𝓝 0) :=
    (ht.sub_const _).div_atTop (tendsto_atTop.2 fun r =>
      (eventually_ge_atTop (r+y)).mono fun z hz => by linarith)
  have h₀ : 0 ≤ (f y-f x)/(y-x) := by
    apply le_of_tendsto hz
    filter_upwards [eventually_gt_atTop y] with z hz'
    exact hc.slope_anti_adjacent hx ((show 0 ≤ y from hy).trans hz'.le) h hz'
  have hl := (le_div_iff₀ (sub_pos.mpr h)).mp h₀
  linarith

/-- For a concave measurable profile the origin and the positivity
of the limiting plateau follow from continuity and the two limits. -/
theorem cohesive (hc : ConcaveOn ℝ (Ici 0) f) (hm : Measurable f)
    (hf : ContinuousWithinAt f (Ici 0) 0)
    (ha : 0 < a) (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a))
    (ht : Tendsto f atTop (𝓝 b)) : Potential f a b := by
  have hu : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h₀ : f 0 = 0 := by
    have hz := hr.mul hu
    rw [mul_zero] at hz
    apply tendsto_nhds_unique (hf.mono Ioi_subset_Ici_self).tendsto
    exact hz.congr' (show ∀ᶠ t in 𝓝[>] (0:ℝ), f t / t * t = f t from
      (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).mono fun _ h => div_mul_cancel₀ _ (show (0:ℝ) < _ from h).ne')
  have hp : 0 < b := by
    obtain ⟨t,ht',h₁⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
      (hr.eventually (lt_mem_nhds ha))).exists
    have h₂ : 0 < f t := by simpa only [zero_mul] using (lt_div_iff₀ ht').mp h₁
    exact h₂.trans_le (ge_of_tendsto ht ((eventually_ge_atTop t).mono fun _ h =>
      cap_mono hc ht ht'.le (ht'.le.trans h) h))
  exact ⟨hm,h₀,ha,hp,cap_mono hc ht,hr,ht⟩

#print axioms cap_mono
#print axioms cohesive
end NonLocalLib.Kernel.SliceLimit
