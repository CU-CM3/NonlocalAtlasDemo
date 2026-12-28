module

public import NonLocalLib.Application.H4FifthSineInput
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Rounding a bounded stopping time upwards on a finite grid
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real
namespace Stop
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {τ : Ω → ℝ} {X : Ω × ℝ → ℝ} {t h a : ℝ}

/-- The grid is updated only when the previous time precedes the exit. -/
def clip (a h : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => if (n:ℝ)*h < a then ((n:ℝ)+1)*h else clip a h n

theorem clip_exact (hh : 0 < h) (n : ℕ) (ha : (n:ℝ)*h ≤ a) :
    clip a h n = (n:ℝ)*h := by
  cases n with
  | zero => simp [clip]
  | succ n =>
    rw [Nat.cast_succ] at ha ⊢
    rw [clip,ite_eq_left (show (n:ℝ)*h < a by linarith)]

theorem clip_bounds (ha : 0 ≤ a) (hh : 0 < h) (n : ℕ) :
    min a ((n:ℝ)*h) ≤ clip a h n ∧ clip a h n ≤ min a ((n:ℝ)*h) + h ∧
    clip a h n ≤ (n:ℝ)*h := by
  induction n with
  | zero => simp [clip,min_eq_right ha,hh.le]
  | succ n ih =>
    rw [Nat.cast_succ,clip]
    split_ifs with h'
    · rcases le_total a (((n:ℝ)+1)*h) with h₁|h₁
      · rw [min_eq_left h₁]
        exact ⟨h₁,by linarith,le_rfl⟩
      rw [min_eq_right h₁]
      exact ⟨le_rfl,by linarith,le_rfl⟩
    have h₀ : a ≤ (n:ℝ)*h := le_of_not_gt h'
    rw [min_eq_left h₀] at ih
    rw [min_eq_left (show a ≤ ((n:ℝ)+1)*h by linarith)]
    exact ⟨ih.1,ih.2.1,by linarith [ih.2.2]⟩

theorem measurable_clip (hm : Measurable τ) (h : ℝ) (n : ℕ) :
    Measurable (fun ω => clip (τ ω) h n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [clip]
    exact Measurable.ite (measurableSet_lt measurable_const hm) measurable_const ih

def mesh (t : ℝ) (n : ℕ) := t / ((n:ℝ)+1)

theorem mesh_pos (ht : 0 < t) (n : ℕ) : 0 < mesh t n := by unfold mesh; positivity

theorem endpoint (t : ℝ) (n : ℕ) : (↑(n+1) : ℝ) * mesh t n = t := by
  rw [mesh,Nat.cast_succ,mul_div_cancel₀ _ (by positivity)]

theorem clip_tendsto (ha : 0 ≤ a) (ht : 0 < t) :
    Tendsto (fun n => clip a (mesh t n) (n+1)) atTop (𝓝 (min a t)) := by
  have hc : Tendsto (mesh t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hb (n : ℕ) := clip_bounds ha (mesh_pos ht n) (n+1)
  simp only [endpoint] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using (tendsto_const_nhds (x:=min a t)).add hc)
    (fun n => (hb n).1) (fun n => (hb n).2.1)

#print axioms clip_tendsto
#print axioms measurable_clip

end Stop

end NonLocalLib.Application.H4.Fifth
