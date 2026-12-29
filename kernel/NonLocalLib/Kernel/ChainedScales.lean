module
public import NonLocalLib.Kernel.FrameDistance
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer multiples approaching any positive observation scale
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Observation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [FiniteDimensional ℝ F]
variable {U : Set E} {u : ℕ → E → F} {w G : E → F} {t : ℕ → ℝ} {r M : ℝ}
variable {μ : Measure E} [IsFiniteMeasure μ] {A : E → F} {x : E}

omit [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [IsFiniteMeasure μ] in
theorem SmallShifts.of_chain {δ : ℕ → ℝ} (hd : ∀ n, 0 < δ n)
    (hl : Tendsto δ atTop (𝓝 0)) (hM : 0 < M)
    (h : ∀ (n m : ℕ), 0 < m → m * δ n ≤ 1 →
      fieldError μ U A (m * δ n) (u n) ≤ M * (m * δ n)) :
    SmallShifts μ U A u := by
  intro a ha
  let r := min (1/2:ℝ) (a/M/2)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hm : M*r < a := by
    rw [mul_comm,← lt_div_iff₀ hM]
    exact (min_le_right _ _).trans_lt (half_lt_self (by positivity))
  let m := fun n => ⌊r/δ n⌋₊+1
  let s := fun n => (m n:ℝ) * δ n
  have hp (n) : 0 < m n := Nat.succ_pos _
  have hs (n) : 0 < s n := mul_pos (Nat.cast_pos.mpr (hp _)) (hd n)
  have he (n) : r ≤ s n ∧ s n ≤ r + δ n := by
    unfold s m
    rw [Nat.cast_add,Nat.cast_one]
    refine ⟨((div_lt_iff₀ (hd n)).mp (Nat.lt_floor_add_one _)).le,?_⟩
    rw [add_mul,one_mul]
    exact add_le_add ((le_div_iff₀ (hd n)).mp (Nat.floor_le (div_nonneg hr.le (hd n).le)))
      le_rfl
  have ht : Tendsto s atTop (𝓝 r) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => (he n).1) (fun n => (he n).2)
    simpa only [add_zero] using hl.const_add r
  refine ⟨r,hr,s,hs,ht,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hr'),
    (ht.const_mul M).eventually (gt_mem_nhds hm)] with n hn hn'
  exact (h n _ (hp n) hn.le).trans hn'.le

#print axioms SmallShifts.of_chain

end NonLocalLib.Kernel.Observation
