module

public import NonLocalLib.Kernel.ClosedPathMeasurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Short increments of a continuous clock

The endpoint and the largest adjacent increment are continuous
functions of a sample. Their closed upper-level events are suitable
for the Portmanteau bound, including paths with flat portions.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Skorokhod

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [MetricSpace E] {x y : ℝ → E} {s t : ℕ → ℝ}
    {n : ℕ} {a b c d h T ε δ : ℝ}

def excess (M δ : ℝ) (n : ℕ) : Set (Fin (n+1) → ℝ) :=
  {z | M ≤ z (Fin.last n)} ∪
  ⋃ i : Fin n, {z | δ ≤ z i.succ - z i.castSucc}

theorem closed_excess (M δ : ℝ) (n : ℕ) : IsClosed (excess M δ n) :=
  (isClosed_le continuous_const (continuous_apply _)).union
    (isClosed_iUnion_of_finite fun _ =>
      isClosed_le continuous_const ((continuous_apply _).sub (continuous_apply _)))

variable {M : ℝ}

theorem regular_clock {u : ℝ → ℝ} (hu : Continuous u)
    (ht : 0 < T) (hm : u T < M) (hd : 0 < δ) :
    ∀ᶠ n in atTop, sample (mesh T n) (n+1) u ∉ excess M δ (n+1) := by
  obtain ⟨d,hp,hl⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hu.continuousOn : ContinuousOn u (Icc 0 T))) δ hd
  filter_upwards [(finite_mesh T).1.eventually (gt_mem_nhds hp)] with n hn
  let h := mesh T n
  have hh : 0 < h := by unfold h mesh; positivity
  have he : tick h (n+1) = T := (finite_mesh T).2 n
  rintro (ha|ha)
  · apply hm.not_ge
    rw [← he]
    exact ha
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  have hm' (j : ℕ) (hj : j ≤ n+1) : tick h j ∈ Icc (0:ℝ) T :=
    ⟨tick_nn hh _,((tick_mono hh).monotone hj).trans_eq he⟩
  have hl' := hl _ (hm' (i.val+1) i.isLt) _ (hm' i.val i.isLt.le) (by
    rw [Real.dist_eq,tick_succ,add_sub_cancel_left,abs_of_pos hh]
    exact hn)
  rw [Real.dist_eq] at hl'
  exact (abs_lt.mp hl').2.not_ge hi

theorem safe_endpoint {z : Fin (n+1) → ℝ} (hz : z ∉ excess M δ n) : z (Fin.last n) < M :=
  lt_of_not_ge fun hm => hz (Or.inl hm)

theorem safe_increment {z : Fin (n+1) → ℝ} (hz : z ∉ excess M δ n) (i : Fin n) :
    z i.succ - z i.castSucc < δ :=
  lt_of_not_ge fun hm => hz (Or.inr (mem_iUnion.mpr ⟨i,hm⟩))

#print axioms regular_clock

end NonLocalLib.Kernel.Skorokhod
