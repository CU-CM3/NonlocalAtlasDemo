module

public import NonLocalLib.Application.E8FifthSeparated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E8 · A normal contraction of the Dirichlet form

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
Move negative values toward zero by at most ε. The increment
divided by ε tends to the strict negative-set indicator. The
normal contraction property gives the sign of the dual pairing.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {G : X → X → ℝ} {u : ℝ → X → ℝ} {f g S T : X → ℝ}
    {m a b c h t τ K M B A δ ε p q r x y z : ℝ}

def soften (ε r : ℝ) := max r 0 + min (r+ε) 0
def increment (ε r : ℝ) := (soften ε r-r)/ε

theorem soften_zero (hε : 0 < ε) : soften ε 0 = 0 := by
  simp [soften,min_eq_right hε.le]

theorem soften_nonnegative (hε : 0 < ε) (hx : 0 ≤ x) : soften ε x = x := by
  rw [soften,max_eq_left hx,min_eq_right (add_nonneg hx hε.le),add_zero]

theorem soften_monotone (ε : ℝ) : Monotone (soften ε) := by
  intro x y h
  exact add_le_add (max_le_max h le_rfl) (min_le_min (add_le_add_left h _) le_rfl)

theorem soften_upper (hε : 0 < ε) (h : x ≤ y) : soften ε y - soften ε x ≤ y-x := by
  rcases le_total 0 x with hx|hx
  · rw [soften_nonnegative hε hx,soften_nonnegative hε (hx.trans h)]
  rw [show soften ε x = min (x+ε) 0 by rw [soften,max_eq_right hx,zero_add]]
  rcases le_total 0 y with hy|hy
  · rw [soften_nonnegative hε hy]
    exact sub_le_sub_left (le_min (le_add_of_nonneg_right hε.le) hx) _
  rw [soften,max_eq_right hy,zero_add]
  rcases le_total 0 (x+ε) with h₀|h₀
  · rw [min_eq_right h₀,min_eq_right (h₀.trans (add_le_add_left h _))]
    linarith only [h]
  rw [min_eq_left h₀]
  linarith only [min_le_left (y+ε) 0]

theorem soften_lipschitz (hε : 0 < ε) : LipschitzWith 1 (soften ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq]
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (soften_monotone ε h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact soften_upper hε h
  rw [abs_sub_comm,abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr (soften_monotone ε h)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact soften_upper hε h

theorem increment_unit (hε : 0 < ε) (x : ℝ) : increment ε x ∈ Icc (0:ℝ) 1 := by
  unfold increment
  rcases le_total 0 x with hx|hx
  · rw [soften_nonnegative hε hx,sub_self,zero_div]
    exact ⟨le_rfl,zero_le_one⟩
  rw [soften,max_eq_right hx,zero_add]
  exact ⟨div_nonneg (sub_nonneg.mpr (le_min (le_add_of_nonneg_right hε.le) hx)) hε.le,
    (div_le_one hε).mpr (by linarith only [min_le_left (x+ε) 0])⟩

theorem increment_limit (x : ℝ) :
    Tendsto (fun ε => increment ε x) (𝓝[>] (0:ℝ)) (𝓝 (if x < 0 then (1:ℝ) else 0)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases hx : x < 0
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (neg_pos.mpr hx))] with ε hε hε'
    have h := show ε < -x from hε'
    rw [ite_eq_left hx,increment,soften,max_eq_right hx.le,
      min_eq_left (by linarith only [h] : x+ε ≤ 0),zero_add,add_sub_cancel_left,
      div_self (show 0 < ε from hε).ne']
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [ite_eq_right hx,increment,soften_nonnegative (show 0 < ε from hε)
    (not_lt.mp hx),sub_self,zero_div]

#print axioms soften_lipschitz
#print axioms increment_limit

end NonLocalLib.Application.E8Fifth
