module

public import NonLocalLib.Kernel.SliceBudget
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Summation by parts against compactly supported tests on any open slice -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ} {L : ℝ}

/-- A C¹ test on the line with compact support inside D. -/
structure Test (D : Set ℝ) where
  φ : ℝ → ℝ
  d : ℝ → ℝ
  deriv : ∀ x, HasDerivAt φ (d x) x
  continuous : Continuous d
  compact : HasCompactSupport φ
  inside : tsupport φ ⊆ D

variable (q : Test D)

theorem Test.cont : Continuous q.φ := continuous_iff_continuousAt.mpr fun x => (q.deriv x).continuousAt

theorem Test.support {x : ℝ} (hx : q.φ x ≠ 0) : x ∈ tsupport q.φ :=
  subset_closure (show x ∈ Function.support q.φ from hx)

theorem Test.zero {x : ℝ} (hx : x ∉ D) : q.φ x = 0 :=
  by_contra fun h => hx (q.inside (q.support h))

theorem Test.margin (hD : IsOpen D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, q.φ x ≠ 0 → ∀ h : ℝ, h ≤ δ → Icc (x-h) (x+h) ⊆ D := by
  obtain ⟨δ,hδ,hs⟩ := q.compact.exists_cthickening_subset_open hD q.inside
  refine ⟨δ,hδ,fun x hx h hh y hy => hs (Metric.mem_cthickening_of_dist_le y x _ _ (q.support hx) ?_)⟩
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [hy.1,hy.2]

theorem Grid.parts (P : Grid A B) (w : ℕ → ℝ) (hd : D ⊆ Ioo A B) :
    -(∫ x in A..P.stop, P.piece w x * q.d x) =
      ∑ i ∈ Finset.range P.N, (w (i+1)-w i) * q.φ (P.t (i+1)) := by
  have hi : IntervalIntegrable (fun x => P.piece w x*q.d x) MeasureTheory.volume A P.stop :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (P.lt.le.trans P.right)).mpr
      (piece_integrable P w)).mul_continuousOn q.continuous.continuousOn
  have h₁ : q.φ (P.t 0) = 0 :=
    q.zero fun hx => by simpa only [P.zero,lt_self_iff_false] using (hd hx).1
  have h₂ : q.φ (P.t P.N) = 0 := q.zero fun hx => P.right.not_gt (hd hx).2
  have h₃ := Finset.sum_range_sub (fun i => w i * q.φ (P.t i)) P.N
  simp only [h₁,h₂,mul_zero,sub_zero] at h₃
  rw [P.split hi,neg_eq_iff_add_eq_zero]
  refine Eq.trans ?_ h₃
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hs => ?_
  have he : (∫ x in P.t i..P.t (i+1), P.piece w x*q.d x) =
      ∫ x in P.t i..P.t (i+1), w i*q.d x := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le (P.strict.monotone (Nat.le_succ i))]
    exact Eventually.of_forall fun _ hx => congrArg (· * _) (P.on_cell w (mem_range.mp hs) hx)
  rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => q.deriv x) (q.continuous.intervalIntegrable _ _)]
  ring

theorem Chain.parts (W : Chain D f u M A B L ε) (hd : D ⊆ Ioo A B)
    (hh : ∀ x, q.φ x ≠ 0 → Icc (x-W.P.h) (x+W.P.h) ⊆ D) :
    -(∫ x in A..W.P.stop, W.P.piece W.w x * q.d x) =
      ∑ i ∈ Finset.range W.P.N, W.d i * q.φ (W.P.t (i+1)) := by
  rw [W.P.parts q W.w hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : q.φ (W.P.t (i+1)) = 0
  · simp [hx]
  rw [W.consistent i (hh _ hx)]

#print axioms Test.margin
#print axioms Grid.parts
#print axioms Chain.parts
end NonLocalLib.Kernel.SliceLimit
