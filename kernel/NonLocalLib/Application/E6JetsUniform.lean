module

public import NonLocalLib.Application.E6JetsSections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Approximate identities in the norm of first jets
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Jets

open E5Harmonic E5Physical Module
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    {F G : X → ℝ} {r R : ℝ}

variable {μ : Measure X} [μ.IsAddHaarMeasure]

theorem uniform [ProperSpace X] {R : ℝ} (hd : ContDiff ℝ 1 F) (hk : HasCompactSupport F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ G : X → ℝ, ∀ hg : ContDiff ℝ 1 G,
      HasCompactSupport G → (∀ x, 0 ≤ G x) → (∫ z, G z ∂μ) = 1 →
      Function.support G ⊆ Metric.ball 0 δ →
      dist (∫ z, sectionAt R F hg z ∂μ) (visible R hd) ≤ ε := by
  have hu := (isCompact_closedBall (0:X) (R+1)).uniformContinuousOn_of_continuous
    (regular hd).continuousOn
  obtain ⟨d,hd',h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min d 1,lt_min hd' zero_lt_one,min_le_right _ _,?_⟩
  intro G hg hG hn hi hs
  rw [ContinuousMap.dist_le hε.le]
  intro x
  rw [section_eval R hd hk hg hG]
  apply dist_convolution_le hε.le hs hn hi (regular hd).aestronglyMeasurable
  intro z hz
  have hz' : dist z x.val < min d 1 := hz
  have hx : dist x.val 0 ≤ R := x.property
  have hx' : x.val ∈ Metric.closedBall (0:X) (R+1) := hx.trans (lt_add_one _).le
  have hh : z ∈ Metric.closedBall (0:X) (R+1) := by
    rw [Metric.mem_closedBall]
    linarith only [hx,(lt_min_iff.mp hz').2,dist_triangle z x.val 0]
  exact (h z hh x.val hx' (lt_min_iff.mp hz').1).le

#print axioms uniform

end Jets

end NonLocalLib.Application.E6Continue
