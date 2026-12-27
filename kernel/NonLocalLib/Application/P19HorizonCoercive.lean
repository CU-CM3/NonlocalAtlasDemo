module

public import NonLocalLib.Application.P19HorizonBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 6.1 for every bounded body and fixed positive horizon

Only the lower covariance estimate uses absolute continuity. No lower bound on J is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Horizon
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open NonLocalLib.Kernel

variable {n : ℕ} {R δ A B K t : ℝ}
local notation "X" => Space n

variable {D : Set (Space n)} {u : Space n → Space n} {v : Space n → ℝ}
variable {ξ h : Space n} {J f : ℝ → ℝ}


variable {μ : Measure (Space n)} [IsFiniteMeasure μ]

/-- The projected increment controls the entire increment on D. The
constant is chosen before the field. The null bond law is included. -/
theorem coercive [NeZero n] (h : UnitMass μ) (ha : μ ≪ volume)
    (he : MeasurePreserving Neg.neg μ μ) (hB : 0 < B) (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Set X}, MeasurableSet D →
      ∀ {u : X → X}, MemLp u 2 volume → Measurable u → Confined B u → ZeroOff D u →
      (∫ ξ, bodyInt D (fullSq δ u) ξ ∂μ) ≤
      C * ∫ ξ, bodyInt D (axialSq δ u) ξ ∂μ := by
  by_cases hz : μ = 0
  · exact ⟨1,one_pos,by simp [hz]⟩
  obtain ⟨c,hc,hk⟩ := cov_min h ha hz
  have hm : 0 < μ.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hz).ne' (measure_ne_top μ _)
  have hf : 0 < costFactor B δ := by unfold costFactor;positivity
  refine ⟨8 * μ.real univ * costFactor B δ / c, by positivity,?_⟩
  intro D hD u hu hmu hconf hoff
  have hl := (averaged h hu hmu hB hconf hd hk).trans
    (mul_le_mul_of_nonneg_left (returned he hD hu hmu hoff δ) hf.le)
  refine (body_full (μ:=μ) hu hmu δ D).2.trans ?_
  have hh := (le_div_iff₀ hc).mpr ((mul_comm (mass u) c).trans_le hl)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 4))
    hm.le).trans_eq ?_
  ring

end NonLocalLib.Application.P19.Horizon
