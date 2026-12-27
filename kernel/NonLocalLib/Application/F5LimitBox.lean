module

public import NonLocalLib.Application.F5LimitSlice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing to a limit using two successive bounded integrations
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Passage
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →ₗᵢ[ℝ] Space n} {u : Space n → ℝ}
variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
local notation "μH" => (volume : Measure H)
local notation "prodV" => (Measure.prod (volume : Measure H) (volume : Measure ℝ))

theorem box_limit {F : ℕ → H → ℝ → ℝ} {G : H → ℝ → ℝ}
    (hm : ∀ᶠ j in atTop, Measurable (Function.uncurry (F j)))
    (hb : ∀ᶠ j in atTop, ∀ y l, ‖F j y l‖ ≤ C ∧
      (R ≤ ‖y‖ → F j y l = 0) ∧ (B < |l| → F j y l = 0))
    (hl : ∀ y, ∀ᵐ l : ℝ, Tendsto (fun j => F j y l) atTop (𝓝 (G y l))) :
    Tendsto (fun j => ∫ y, ∫ l, F j y l) atTop (𝓝 (∫ y, ∫ l, G y l)) := by
  let b := (Icc (-B) B).indicator (fun _ => C)
  have bi : Integrable b volume :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have bb : ∀ᶠ j in atTop, ∀ y, ∀ᵐ l, ‖F j y l‖ ≤ b l := by
    filter_upwards [hb] with j hj
    intro y
    filter_upwards with l
    rcases le_or_gt |l| B with h|h
    · rw [show b l = C from indicator_of_mem (abs_le.mp h : l ∈ Icc (-B) B) _]
      exact (hj y l).1
    have hu : l ∉ Icc (-B) B := fun e => h.not_ge (abs_le.mpr e)
    rw [(hj y l).2.2 h,show b l = 0 from indicator_of_notMem hu _,norm_zero]
  have lim (y : H) : Tendsto (fun j => ∫ l, F j y l) atTop (𝓝 (∫ l, G y l)) := by
    apply tendsto_integral_filter_of_dominated_convergence b _ _ bi (hl y)
    · filter_upwards [hm] with j hj
      exact (hj.comp (measurable_prodMk_left (x:=y))).aestronglyMeasurable
    exact bb.mono fun j hj => hj y
  let g := (ball (0:H) R).indicator (fun _ => ∫ l, b l)
  have gi : Integrable g μH :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  apply tendsto_integral_filter_of_dominated_convergence g _ _ gi (Eventually.of_forall lim)
  · filter_upwards [hm] with j hj
    exact hj.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  filter_upwards [bb,hb] with j hj hk
  filter_upwards with y
  by_cases h : ‖y‖ < R
  · rw [show g y = ∫ l, b l from indicator_of_mem (mem_ball_zero_iff.mpr h) _]
    exact norm_integral_le_of_norm_le bi (hj y)
  have hu : y ∉ ball (0:H) R := fun e => h (mem_ball_zero_iff.mp e)
  have hv : F j y = fun _ => 0 := funext fun l => (hk y l).2.1 (le_of_not_gt h)
  rw [hv,integral_zero,norm_zero,show g y = 0 from indicator_of_notMem hu _]

end NonLocalLib.Application.F5.Passage
