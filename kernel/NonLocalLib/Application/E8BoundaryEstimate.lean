module

public import NonLocalLib.Application.E8BoundaryTaper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The support-volume factor and the exact power of the cutoff width
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8.Boundary
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ContDiff
open C10 (Space)
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t δ ε K L : ℝ} {k m : ℕ}
local notation "X" => Space n

variable {u f g : Space n → ℝ} {x y v c h : Space n} {Ω S : Set (Space n)}

theorem cost_integral [NeZero n] (hs : 0 < s) (hl : s < 1) (hd : 0 < δ)
    (hm : MeasurableSet S) (hi : volume S ≠ ⊤) :
    Integrable (cost s δ S + (cost s δ S ∘ shifted)) (pairs n) ∧
    (∫ z, (cost s δ S + (cost s δ S ∘ shifted)) z ∂pairs n) =
      2 * (volume.real S * (δ^(-(2*s)) * budget n s)) := by
  have h₁ : Integrable (cost s δ S) (pairs n) :=
    (mark_int hm hi).1.mul_prod (taper_int hs hl hd)
  have hp : MeasurePreserving shifted (pairs n) (pairs n) := measurePreserving_add_prod _ _
  have h₂ := hp.integrable_comp_of_integrable h₁
  refine ⟨h₁.add h₂,?_⟩
  have he : (∫ z, cost s δ S (shifted z) ∂pairs n) = ∫ z, cost s δ S z ∂pairs n := by
    have hj : Integrable (cost s δ S) (Measure.map shifted (pairs n)) := by rwa [hp.map_eq]
    exact (integral_map hp.measurable.aemeasurable hj.1).symm.trans (by rw [hp.map_eq])
  rw [integral_add' h₁ h₂,show (∫ z, (cost s δ S ∘ shifted) z ∂pairs n) = _ from he,← two_mul]
  unfold cost pairs
  rw [integral_prod_mul,(mark_int hm hi).2,taper_value n s hd]

theorem Taper.mem (hf : Taper δ S f) (hm : MeasurableSet S) (hi : volume S ≠ ⊤) :
    MemLp f 2 volume := by
  refine (memLp_two_iff_integrable_sq hf.meas.aestronglyMeasurable).mpr ?_
  apply (mark_int hm hi).1.mono' (hf.meas.pow_const _).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hx : x ∈ S
  · rw [mark,indicator_of_mem hx]
    exact pow_le_one₀ (hf.values x).1 (hf.values x).2
  simp [hf.supp x hx,mark,hx]

theorem Taper.global [NeZero n] (hf : Taper δ S f) (hs : 0 < s) (hl : s < 1)
    (hd : 0 < δ) (hm : MeasurableSet S) (hi : volume S ≠ ⊤) :
    Whole s f ∧ sq (pairs n) (jump s f) ≤ 2 * (volume.real S * (δ^(-(2*s)) * budget n s)) := by
  obtain ⟨hj,he⟩ := cost_integral hs hl hd hm hi
  have hk := (jump_meas hf.meas s).aestronglyMeasurable (μ:=pairs n)
  have hi' : Integrable (fun z => jump s f z ^ 2) (pairs n) := by
    refine hj.mono' ((jump_meas hf.meas s).pow_const _).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hf.bound s z
  exact ⟨⟨hf.meas,hf.mem hm hi,(memLp_two_iff_integrable_sq hk).mpr hi'⟩,
    (integral_mono hi' hj (hf.bound s)).trans_eq he⟩

end NonLocalLib.Application.E8.Boundary
