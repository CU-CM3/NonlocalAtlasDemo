module

public import NonLocalLib.Application.F5SlabDrop
public import NonLocalLib.Application.F5SlabStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, continuous and monotone parts of a level-set objective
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

def remnant (f g : X → ℝ) (E : Set X) (t : ℝ) :=
  ∫ z in E, max (f z-t) 0 * g z

def belowMass (f q : X → ℝ) (E : Set X) (t : ℝ) :=
  ∫ z in E, {y | f y ≤ t}.indicator q z

theorem below_mono (hf : Continuous f) (hq : Integrable q) (hn : ∀ z, 0 ≤ q z)
    (E : Set X) : Monotone (belowMass f q E) := by
  intro t s h
  apply integral_mono ((hq.indicator (isClosed_le hf continuous_const).measurableSet).integrableOn)
    ((hq.indicator (isClosed_le hf continuous_const).measurableSet).integrableOn)
  intro z
  by_cases ht : f z ≤ t
  · simp [ht,ht.trans h]
  by_cases hs : f z ≤ s <;> simp [ht,hs,hn z]

theorem remnant_bound (h : f x ∈ Icc (0:ℝ) 1) (t : ℝ) :
    |max (f x-t) 0| ≤ 1 + |t| := by
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [h.2,neg_le_abs t]) (by positivity)

theorem remnant_int (hf : Continuous f) (hh : ∀ z, f z ∈ Icc (0:ℝ) 1) (hg : Integrable g)
    (E : Set X) (t : ℝ) : IntegrableOn (fun z => max (f z-t) 0 * g z) E := by
  exact hg.integrableOn.bdd_mul
    ((hf.sub continuous_const).max continuous_const).measurable.aestronglyMeasurable
    (c := 1+|t|) (ae_of_all _ (fun z => remnant_bound (hh z) t))

theorem remnant_cont (hf : Continuous f) (hh : ∀ z, f z ∈ Icc (0:ℝ) 1) (hg : Integrable g)
    (E : Set X) : Continuous (remnant f g E) := by
  rw [continuous_iff_continuousAt]
  intro t
  refine tendsto_integral_filter_of_dominated_convergence (fun z => (2+|t|)*‖g z‖)
    (Eventually.of_forall fun u => (remnant_int hf hh hg E u).aestronglyMeasurable)
    ?_ (hg.norm.integrableOn.const_mul _) ?_
  · filter_upwards [ball_mem_nhds t one_pos] with u hu
    refine ae_of_all _ fun z => ?_
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((remnant_bound (hh z) u).trans
      (by linarith [abs_sub_abs_le_abs_sub u t,show |u-t| < 1 by simpa [Real.dist_eq] using hu]))
        (norm_nonneg _)
  exact ae_of_all _ fun z =>
    (((continuous_const.sub continuous_id).max continuous_const).mul continuous_const).continuousAt

end NonLocalLib.Application.F5.ClassicalArea
