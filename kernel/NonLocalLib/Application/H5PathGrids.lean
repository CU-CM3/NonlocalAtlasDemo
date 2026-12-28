module

public import NonLocalLib.Application.H5PathClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.Positivity
/-!
# H5 · Approaching an arbitrary operational instant from either side

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1702–1704.
DOI 10.1214/13-AOP905.
Evaluate the canonical coordinates on a countable dense set and
use the value at operational time zero as the initial left limit.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {X : Type*} {u w : ℝ≥0} {t s c : ℝ}

open TopologicalSpace

def delta (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0)+1)

theorem delta_pos (n : ℕ) : 0 < delta n := by unfold delta; positivity

def near (b : Bool) (n : ℕ) (u v : ℝ≥0) : Prop :=
  if b then u = 0 ∨ (u - delta n < v ∧ v < u)
  else u < v ∧ v < u + delta n

theorem near_ex (b : Bool) (n : ℕ) (u : ℝ≥0) :
    ∃ k, near b n u (denseSeq ℝ≥0 k) := by
  have hd : Dense (range (denseSeq ℝ≥0)) := denseRange_denseSeq _
  cases b
  · obtain ⟨_,⟨k,rfl⟩,h⟩ := hd.exists_between (lt_add_of_pos_right u (delta_pos n))
    exact ⟨k,h⟩
  rcases eq_zero_or_pos u with h|h
  · exact ⟨0,Or.inl h⟩
  obtain ⟨_,⟨k,rfl⟩,h'⟩ := hd.exists_between (tsub_lt_self h (delta_pos n))
  exact ⟨k,Or.inr h'⟩

open Classical in
def timeAt (b : Bool) (n : ℕ) (u : ℝ≥0) : ℝ≥0 :=
  if b ∧ u = 0 then 0 else denseSeq ℝ≥0 (Nat.find (near_ex b n u))

theorem time_zero (n : ℕ) : timeAt true n 0 = 0 := by simp [timeAt]

theorem time_bounds (b : Bool) (n : ℕ) (u : ℝ≥0) :
    near b n u (timeAt b n u) := by
  classical
  rw [timeAt]
  split
  · next h => simp [near,h.1,h.2]
  exact Nat.find_spec (near_ex b n u)

theorem from_right (u : ℝ≥0) :
    Tendsto (fun n => timeAt false n u) atTop (𝓝[>] u) := by
  have hb (n : ℕ) : u < timeAt false n u ∧ timeAt false n u < u + delta n :=
    time_bounds false n u
  have hd : Tendsto delta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (hb n).1⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hd.const_add u : Tendsto (fun n => u+delta n) atTop (𝓝 u))
    (fun n => (hb n).1.le) (fun n => (hb n).2.le)

theorem from_left (h : 0 < u) :
    Tendsto (fun n => timeAt true n u) atTop (𝓝[<] u) := by
  have hb (n : ℕ) : u - delta n < timeAt true n u ∧ timeAt true n u < u :=
    Or.resolve_left (time_bounds true n u) h.ne'
  have hd : Tendsto delta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (hb n).2⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using hd.const_sub u : Tendsto (fun n => u - delta n) atTop (𝓝 u))
    tendsto_const_nhds (fun n => (hb n).1.le) (fun n => (hb n).2.le)

theorem time_sample_meas [MeasurableSpace X] (b : Bool) (n : ℕ) :
    Measurable (fun z : ℝ≥0 × Coordinates X => z.2 (timeAt b n z.1)) := by
  classical
  simp only [timeAt,apply_ite]
  apply Measurable.ite
  · exact (MeasurableSet.const _).inter (measurable_fst (measurableSet_singleton _))
  · exact (measurable_pi_apply _).comp measurable_snd
  refine Measurable.find (α:=ℝ≥0 × Coordinates X) (p:=fun k z => near b n z.1 (denseSeq ℝ≥0 k))
    (f:=fun k z => z.2 (denseSeq ℝ≥0 k))
    (fun k => (measurable_pi_apply _).comp measurable_snd) ?_ (fun z => near_ex b n z.1)
  intro k
  cases b <;> simp only [near,Bool.false_eq_true,ite_false,ite_true] <;> measurability

end NonLocalLib.Application.H5Path
