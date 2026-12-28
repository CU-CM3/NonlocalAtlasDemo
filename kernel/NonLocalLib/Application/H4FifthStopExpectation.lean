module

public import NonLocalLib.Application.H4FifthStopGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# A stopped expectation theorem for locally bounded continuous martingales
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

def alive (τ : Ω → ℝ) (X : Ω × ℝ → ℝ) (s r : ℝ) (ω : Ω) :=
  if s < τ ω then X (ω,r) else 0

/-- Only the martingale test against the survival event is needed. -/
structure Process (P : Measure Ω) (τ : Ω → ℝ) (X : Ω × ℝ → ℝ) : Prop where
  measurable : Measurable X
  clock : Measurable τ
  positive : ∀ ω, 0 ≤ τ ω
  paths : ∀ᵐ ω ∂P, Continuous (fun r => X (ω,r))
  bound : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ ω s, s ≤ T → |X (ω,s)| ≤ C
  test : ∀ s t, 0 ≤ s → s ≤ t →
    (∫ ω, alive τ X s t ω ∂P) = ∫ ω, alive τ X s s ω ∂P

namespace Process

variable (q : Process P τ X)
include q

theorem integrable (s t : ℝ) : Integrable (alive τ X s t) P := by
  obtain ⟨C,hC,hb⟩ := q.bound t
  refine (integrable_const C).mono' ?_ ?_
  · exact (Measurable.ite (measurableSet_lt measurable_const q.clock)
      (q.measurable.comp (measurable_id.prodMk measurable_const)) measurable_const).aestronglyMeasurable
  filter_upwards with ω
  rw [alive,Real.norm_eq_abs]
  split
  · exact hb _ _ le_rfl
  simpa using hC

theorem grid (hh : 0 < h) (n : ℕ) :
    (∫ ω, X (ω,clip (τ ω) h n) ∂P) = ∫ ω, X (ω,0) ∂P := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let s := (n:ℝ)*h
    let r := ((n:ℝ)+1)*h
    have hs : 0 ≤ s := by unfold s; positivity
    have hr : s ≤ r := by unfold s r; linarith
    have hi : Integrable (fun ω => X (ω,clip (τ ω) h n)) P := by
      obtain ⟨C,_,hb⟩ := q.bound s
      refine (integrable_const C).mono' (q.measurable.comp
        (measurable_id.prodMk (measurable_clip q.clock h n))).aestronglyMeasurable ?_
      filter_upwards with ω
      exact hb ω _ (clip_bounds (q.positive ω) hh n).2.2
    have he (ω : Ω) : X (ω,clip (τ ω) h (n+1)) =
        X (ω,clip (τ ω) h n) + (alive τ X s r ω - alive τ X s s ω) := by
      by_cases hw : s < τ ω
      · rw [clip,ite_eq_left hw,alive,alive,ite_eq_left hw,ite_eq_left hw,clip_exact hh _ hw.le]
        dsimp only [s,r]
        ring
      rw [clip,ite_eq_right hw,alive,alive,ite_eq_right hw,ite_eq_right hw,sub_self,add_zero]
    simp_rw [he]
    have hj : Integrable (fun ω => alive τ X s r ω - alive τ X s s ω) P :=
      (q.integrable s r).sub (q.integrable s s)
    rw [integral_add hi hj,
      integral_sub (q.integrable s r) (q.integrable s s),q.test _ _ hs hr,sub_self,add_zero,ih]

theorem stopped (ht : 0 < t) :
    (∫ ω, X (ω,min (τ ω) t) ∂P) = ∫ ω, X (ω,0) ∂P := by
  obtain ⟨C,_,hb⟩ := q.bound t
  have he : Tendsto (fun n => ∫ ω, X (ω,clip (τ ω) (mesh t n) (n+1)) ∂P)
      atTop (𝓝 (∫ ω, X (ω,min (τ ω) t) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n =>
      (q.measurable.comp (measurable_id.prodMk
        (measurable_clip q.clock _ _))).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with ω
      exact hb ω _ ((clip_bounds (q.positive ω) (mesh_pos ht n) (n+1)).2.2.trans_eq (endpoint t n))
    filter_upwards [q.paths] with ω hω
    exact hω.continuousAt.tendsto.comp (clip_tendsto (q.positive ω) ht)
  refine tendsto_nhds_unique he (tendsto_const_nhds.congr' ?_)
  exact Eventually.of_forall fun n => (q.grid (mesh_pos ht n) (n+1)).symm

#print axioms stopped

end Process
end Stop

end NonLocalLib.Application.H4.Fifth
