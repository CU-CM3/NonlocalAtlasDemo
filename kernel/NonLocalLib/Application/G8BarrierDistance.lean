module

public import NonLocalLib.Application.G8BarrierExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unsaturated weights away from the labels, using the distance minus two bandwidths
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Voids
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : ℕ → E} {η : ℝ → ℝ} {γ f : E → ℝ} {d n : ℕ} {x y : E}
    {r b A M : ℝ}

variable {p q : E → ℝ}

variable {Γ : Set E} {α a : ℝ}

/-- The choice from Remark 1.2. The value on the label set is
irrelevant here, since those entries are outside the interaction ball. -/
def singular (Γ : Set E) (a α : ℝ) (y : E) := 1 + (a / infDist y Γ)^α

def envelope (Γ : Set E) (a α r : ℝ) (x : E) :=
  1 + (a / (infDist x Γ - 2*r))^α

omit [NormedSpace ℝ E] in
theorem weight_range (ha : 0 < a) (hα : 0 ≤ α)
    (hx : 2*r < infDist x Γ) (hd : dist y x ≤ 2*r) :
    singular Γ a α y ∈ Icc 0 (envelope Γ a α r x) := by
  have hm := sub_pos.mpr hx
  have he : infDist x Γ - 2*r ≤ infDist y Γ := by
    linarith only [infDist_le_infDist_add_dist (x := x) (y := y) (s := Γ),
      hd,dist_comm x y]
  have hp := hm.trans_le he
  exact ⟨by unfold singular; positivity,add_le_add le_rfl
    (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left ha.le hm he) hα)⟩

omit [NormedSpace ℝ E] in
theorem profile_range (hη : Profile η) {t : ℝ} (ht : 0 ≤ t) : η t ∈ Icc 0 (η 0) := by
  have he := hη.mono (mem_Ici.mpr ht)
      (mem_Ici.mpr (show 0 ≤ t + 3 by linarith)) (by linarith)
  rw [hη.vanishes _ (by linarith)] at he
  exact ⟨he,hη.mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht⟩

omit [NormedSpace ℝ E] in
theorem edge_range (hη : Profile η) (hr : 0 < r)
    (h : γ x ∈ Icc 0 M) (h' : γ y ∈ Icc 0 M) :
    |coeffAt n d η r γ x y| ≤ M*η 0/(n*r^(d+2)) := by
  have hs := profile_range hη (show 0 ≤ dist y x/r by positivity)
  have he := mul_le_mul (add_le_add h.2 h'.2) hs.2 hs.1
    (add_nonneg (h.1.trans h.2) (h.1.trans h.2))
  have hp := mul_nonneg (add_nonneg h.1 h'.1) hs.1
  rw [coeffAt,abs_of_nonneg (div_nonneg hp (by positivity)),mul_assoc (2:ℝ)]
  apply le_trans (div_le_div_of_nonneg_right he (by positivity))
  rw [← two_mul, mul_assoc, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

end NonLocalLib.Application.G8.Barrier
