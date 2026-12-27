module

public import NonLocalLib.Application.P19HorizonFields
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extract the monotonicity, zero value and uniform bound from (1.6)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Horizon
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open NonLocalLib.Kernel

variable {n : ℕ} {R δ A B K t : ℝ}
local notation "X" => Space n

variable {D : Set (Space n)} {u : Space n → Space n} {v : Space n → ℝ}
variable {ξ h : Space n} {J f : ℝ → ℝ}


/-- Properties of the cohesive law used in (6.14), cf. (1.5)-(1.6).
No monotonicity or separate bound on the derivative is postulated. -/
structure Cohesive (f : ℝ → ℝ) : Prop where
  concave : ConcaveOn ℝ (Ici 0) f
  positive : ∀ x : ℝ, 0 < x → 0 < f x
  continuous : ContinuousWithinAt f (Ici 0) 0
  initial : ∃ l : ℝ, Tendsto (fun r => f r / r) (𝓝[>] 0) (𝓝 l)
  limit : ∃ L : ℝ, Tendsto f atTop (𝓝 L)

theorem Cohesive.zero (hf : Cohesive f) : f 0 = 0 := by
  obtain ⟨l,hl⟩ := hf.initial
  have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hz : Tendsto f (𝓝[>] 0) (𝓝 (l*0)) := by
    apply (hl.mul h).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_mul_cancel₀ _ (ne_of_gt (show 0 < x from hx))
  rw [mul_zero] at hz
  exact tendsto_nhds_unique (hf.continuous.mono Ioi_subset_Ici_self) hz

theorem Cohesive.mono (hf : Cohesive f) : MonotoneOn f (Ici 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  by_contra! h
  have hy' : 0 < y := lt_of_le_of_lt hx hlt
  have hp := hf.positive y hy'
  let m := (f x - f y) / (y - x)
  have hm : 0 < m := div_pos (sub_pos.mpr h) (sub_pos.mpr hlt)
  let z := y + f y / m
  have hyz : y < z := lt_add_of_pos_right _ (div_pos hp hm)
  have hl := hf.concave.slope_anti_adjacent hx (hy'.trans hyz).le hlt hyz
  have hneg : (f y - f x) / (y - x) = -m := by rw [← neg_sub (f x),neg_div]
  rw [hneg,div_le_iff₀ (sub_pos.mpr hyz),show z-y = f y / m by simp [z],
    neg_mul,mul_div_cancel₀ _ hm.ne'] at hl
  linarith [hf.positive z (hy'.trans hyz)]

def Cohesive.law (hf : Cohesive f) : Steps.Law :=
  ⟨f,hf.concave,hf.mono,hf.zero,hf.positive _ one_pos⟩

theorem Cohesive.bound (hf : Cohesive f) : ∃ L : ℝ, ∀ x : ℝ, 0 ≤ x → f x ≤ L := by
  obtain ⟨L,hL⟩ := hf.limit
  refine ⟨L,fun x hx => ge_of_tendsto hL ?_⟩
  filter_upwards [eventually_ge_atTop x] with y hy
  exact hf.mono hx (hx.trans hy) hy

end NonLocalLib.Application.P19.Horizon
