module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import NonLocalLib.Kernel.SliceBalance
public import NonLocalLib.Kernel.TrajectoryWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Sharp simultaneous lower semicontinuity of bulk and fracture energy -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ} {L : ℝ}

variable {e : ℕ → ℝ}

theorem weak_cost {m : ℕ} {v : ℕ → ScalarField} {w : ScalarField}
    (he : Tendsto e atTop (𝓝 0)) (ha : ∀ n, e n ≤ a)
    (hw : Tendsto (fun n => ⟪v n,w⟫) atTop (𝓝 ⟪w,w⟫))
    (hb : ∀ n, (a-e n)*‖v n‖^2 + (b-e n)*m ≤ L + e n) :
    a*‖w‖^2 + b*m ≤ L := by
  have h (n : ℕ) : (a-e n)*(2*⟪v n,w⟫-‖w‖^2) + (b-e n)*m ≤ L+e n := by
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (ha n))) le_rfl) (hb n)
    have h₁ := sq_nonneg ‖v n-w‖
    rw [norm_sub_sq_real] at h₁
    linarith only [h₁]
  have ht := ((he.const_sub a).mul ((hw.const_mul 2).sub_const (‖w‖^2))).add
    ((he.const_sub b).mul_const (m : ℝ))
  rw [sub_zero,sub_zero,real_inner_self_eq_norm_sq,two_mul,add_sub_cancel_right] at ht
  exact le_of_tendsto_of_tendsto' ht (by simpa only [add_zero] using he.const_add L) h

theorem weak_extract (V : ∀ n, Packet D f u M A B L a b (e n))
    {C : ℝ} (hc : ∀ n, ‖(V n).W.P.vector (V n).g‖^2 ≤ C) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (he : Tendsto e atTop (𝓝 0)) (ha : ∀ n, e n ≤ a)
    {m : ℕ} (hm : ∀ n, (V (φ n)).J.card = m) :
    ∃ (w : ScalarField) (ψ : ℕ → ℕ), StrictMono ψ ∧ a*‖w‖^2 + b*m ≤ L ∧
      ∀ y, Tendsto (fun n => ⟪(V (φ (ψ n))).W.P.vector (V (φ (ψ n))).g,y⟫) atTop (𝓝 ⟪w,y⟫) := by
  let v := fun n => (V (φ n)).W.P.vector (V (φ n)).g
  have h (n : ℕ) : ‖v n‖ ≤ Real.sqrt C := Real.le_sqrt_of_sq_le (hc _)
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨w,ψ,hψ,_,hw⟩ := Trajectory.weak_subsequence v h
  refine ⟨w,ψ,hψ,?_,hw⟩
  refine weak_cost (he.comp (hφ.comp hψ).tendsto_atTop) (fun n => ha _) (hw w) (fun n => ?_)
  have hh := (V (φ (ψ n))).budget
  rw [hm] at hh
  exact hh

#print axioms weak_cost
#print axioms weak_extract
end NonLocalLib.Kernel.SliceLimit
