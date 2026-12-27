module

public import NonLocalLib.Application.C13CompactLevel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform control of the discarded part
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C13.Compact
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open NonLocalLib.Kernel
open C9 C9.Scale C9.Dirichlet C9.Rotation C9.Embedding
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ} {s t r p q a b c C ε δ : ℝ}
local notation "X" => Space n
variable {u v f k : Space n → ℝ} {Ω : Set (Space n)}

variable [Fact (1 ≤ ENNReal.ofReal p)]

open C10.Average
variable {D S : Set (Space n)} {ν : Measure (Space n)} {B : ℝ}
  {w : ℕ → LpR n p}

omit [Fact (1 ≤ ENNReal.ofReal p)] in
theorem restrict_bound (hf : InP p f) (hS : MeasurableSet S) :
    size p (S.indicator f) ≤ size p f :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_indicator_le _ hS.nullMeasurableSet)

theorem tail_cost (hs : 0 < s) (hp : 1 < p) (hw : WeakLimit w 0) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ i, size p (part (lawG n s) (zone s m)ᶜ (w i)) < ε := by
  have := probG n hs
  have h := one_pos.trans hp
  obtain ⟨M,hM,hb⟩ := hw.bound
  have ht := (small (lawG n s) s).mul_const (M^p)
  rw [zero_mul] at ht
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hε p))).exists
  refine ⟨m,fun i => ?_⟩
  obtain ⟨e,c⟩ := part_mem (ν:=lawG n s) (zone_meas n s m).compl hp (Lp.memLp (w i))
  rw [size_moment h e,← Real.rpow_rpow_inv hε.le h.ne']
  apply Real.rpow_lt_rpow (moment_nn _ _) _ (inv_pos.mpr h)
  rw [moment_size h (Lp.memLp (w i))] at c
  refine c.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg) hm)
  apply Real.rpow_le_rpow (size_nn _ _) _ h.le
  rw [size,← Lp.norm_def]
  exact hb i

end NonLocalLib.Application.C13.Compact
