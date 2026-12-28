module

public import NonLocalLib.Application.G8VoidsTrialSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A comparison function with separated constant neighborhoods of the labels
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    [Fintype ι] {z : ℕ → E} {L : ι → E} {g : ι → ℝ} {η : ℝ → ℝ}
    {μ : Measure E} {T : E → E} {u : E → ℝ}
    {d n : ℕ} {r : ℝ} {w : E → ℝ≥0∞} {M ζ : ℝ≥0∞} {x : E}

variable {D : Set E} {ρ : E → ℝ≥0∞} {ν : Measure E}
    {e : ℕ → ℝ} {cap : ℕ → ℝ≥0∞} {W : ℕ → E → ℝ≥0∞}
    {U : ℕ → E → ℝ} {C : ℝ≥0∞}

variable {v : E → ℝ} {γ : E → ℝ} {a b K : ℝ}

structure Buffer (D : Set E) (L : ι → E) (a : ℝ) : Prop where
  pos : 0 < a
  free : ∀ i, closedBall (L i) (3*a) ⊆ D
  apart : ∀ i j, i ≠ j → 4*a < dist (L i) (L j)

omit [MeasurableSpace E] [BorelSpace E] in
theorem buffer (ho : IsOpen D) (hl : ∀ i, L i ∈ D) (hi : Function.Injective L) :
    ∃ a, Buffer D L a := by
  have hf : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i, closedBall (L i) (3*a) ⊆ D := by
    apply eventually_all.mpr
    intro i
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho _ (hl i)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < r/3 by positivity))] with a ha
    apply Subset.trans _ hs
    intro x hx
    rw [mem_ball]
    linarith only [mem_closedBall.mp hx,show a < r/3 from ha]
  have hs : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → 4*a < dist (L i) (L j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ h => (h he).elim
    have hp := dist_pos.mpr (hi.ne he)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < dist (L i) (L j)/4 by positivity))] with a ha
    intro _
    linarith only [show a < dist (L i) (L j)/4 from ha]
  have hp : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,hf',hs'⟩ := (hp.and (hf.and hs)).exists
  exact ⟨a,ha,hf',hs'⟩

def tent (a : ℝ) (z x : E) := min (max (2*a - dist x z) 0) a

omit [MeasurableSpace E] [BorelSpace E] in
theorem tent_lip (a : ℝ) (z x y : E) : |tent a z y - tent a z x| ≤ dist y x := by
  unfold tent
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  refine max_le ((abs_max_sub_max_le_abs _ _ _).trans ?_) (by simp)
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact abs_dist_sub_le _ _ _

omit [MeasurableSpace E] [BorelSpace E] in
theorem tent_off (ha : 0 < a) {z x : E} (h : 2*a ≤ dist x z) : tent a z x = 0 := by
  rw [tent,max_eq_right (sub_nonpos.mpr h),min_eq_left ha.le]

omit [MeasurableSpace E] [BorelSpace E] in
theorem tent_on (ha : 0 < a) {z x : E} (h : dist x z ≤ a) : tent a z x = a := by
  rw [tent,max_eq_left (by linarith),min_eq_right (by linarith)]

end NonLocalLib.Application.G8.Voids
