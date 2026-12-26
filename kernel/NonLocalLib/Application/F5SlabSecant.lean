module

public import NonLocalLib.Application.F5SlabSlice
public import NonLocalLib.Application.F5SlabCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, bounded difference quotients of the positive part
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def secant (y t h : ℝ) := (max (y-t) 0 - max (y-(t+h)) 0)/h

theorem secant_bounds (ha : 0 < a) (t y : ℝ) : secant y t a ∈ Icc (0:ℝ) 1 := by
  unfold secant
  constructor
  · exact div_nonneg (sub_nonneg.mpr (max_le_max (by linarith) le_rfl)) ha.le
  rw [div_le_one ha,sub_le_iff_le_add]
  exact max_le (by linarith [le_max_left (y-(t+a)) 0])
    (by linarith [le_max_right (y-(t+a)) 0])

theorem indicator_limit (ha : 0 < a) (t y : ℝ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), slowStep a ((y-t)/d) = (if y ≤ t then 0 else 1) ∧
      secant y t ((1+2*a)*d) = (if y ≤ t then 0 else 1) := by
  have h : 0 < 1+2*a := by positivity
  by_cases hy : y ≤ t
  · filter_upwards [self_mem_nhdsWithin] with d hd
    have hp : 0 < d := hd
    rw [ite_eq_left hy,slow_start ha (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hp.le)]
    simp [secant,max_eq_right (sub_nonpos.mpr hy),
      max_eq_right (show y-(t+(1+2*a)*d) ≤ 0 by linarith [mul_pos h hp])]
  have hh := sub_pos.mpr (lt_of_not_ge hy)
  filter_upwards [Ioo_mem_nhdsGT (div_pos hh h)] with d hd
  have hs := (lt_div_iff₀' h).mp hd.2
  rw [ite_eq_right hy,slow_end ha ((le_div_iff₀ hd.1).mpr hs.le)]
  refine ⟨rfl,?_⟩
  rw [secant,max_eq_left hh.le,max_eq_left (by linarith : 0 ≤ y-(t+(1+2*a)*d)),
    div_eq_iff (mul_pos h hd.1).ne']
  ring


end NonLocalLib.Application.F5.ClassicalArea
