module

public import NonLocalLib.Application.F5PlaneGain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform bound on the square-root modulus at an interior maximum
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}
local notation "vol" => (volume : Measure H)

variable {L : ℝ}
variable [Nontrivial H]

def budget (s α : ℝ) (z : H) :=
  128*localCost s (1/2) z + 40*(gauge α z * weight s (1/2) z)

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] [Nontrivial H] in
theorem High.pointwise (hs : 0 < s) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hb : ∀ z, |f z| ≤ gauge α z) (h : High f L x y)
    (hL : 0 < L) (ht : t < ‖x-y‖/2) (z : H) :
    (second f x z - second f y z)*weight s t z + reward s L (x-y) z ≤ budget s α z := by
  unfold budget
  rcases lt_or_ge ‖z‖ (1/2) with hz|hz
  · apply (h.gain_near hs hL ht hz).trans
    have := gauge_pos α z
    have := weight_nonneg s (1/2) z
    exact le_add_of_nonneg_right (by positivity)
  have := localCost_nonneg s (1/2) z
  exact (h.gain_far ha ha' hb ht hz).trans (le_add_of_nonneg_left (by positivity))

theorem int_budget (hs : 0 < s) (hs' : s < 1) (ha' : α < s) :
    Integrable (budget (H:=H) s α) vol :=
  ((local_int hs' (by norm_num : (0:ℝ)<1/2)).const_mul (128:ℝ)).add
    ((integrable_gauge hs ha' (by norm_num : (0:ℝ)<1/2)).const_mul (40:ℝ))

theorem High.bound (h : High f L x y) (hs : 0 < s) (hs' : s < 1)
    (ha : 0 ≤ α) (ha' : α < s) (hf : Harmonic s α f)
    (hb : ∀ z, |f z| ≤ gauge α z) (hL : 0 < L) :
    L*gain H s ≤ (∫ z : H, budget s α z) + 1 := by
  obtain ⟨t,ht,hr,hl⟩ := h.lower_bound hL hf.plus hf.minus
  have p := int_second hs hs' ha ha' hf.con hf.growth ht x
  have q := int_second hs hs' ha ha' hf.con hf.growth ht y
  have k := int_reward s L (x-y)
  have m := integral_mono ((p.sub q).add k) (int_budget hs hs' ha') (by
    intro z
    simpa only [Pi.add_apply,Pi.sub_apply,sub_mul] using
      h.pointwise hs ha (ha'.trans hs').le hb hL hr z)
  rw [integral_add' (p.sub q) k,integral_sub' p q] at m
  unfold tail at hl
  linarith [reward_integral hs hL h.apart (by linarith [h.close])]

end NonLocalLib.Application.F5.Planar
