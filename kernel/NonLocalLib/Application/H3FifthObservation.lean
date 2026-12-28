module

public import NonLocalLib.Application.H3FifthEquicontinuity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Convergence of independent random-time observations
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Function
namespace Payoff
variable {D : Type*} [NormedAddCommGroup D] [MeasurableSpace D] [BorelSpace D]
    [SecondCountableTopology D] [ProperSpace D]
    {F : ℕ → D → ℝ} {f : D → ℝ} {C : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    {R : Measure G} {L : Measure H} [IsProbabilityMeasure R] [IsProbabilityMeasure L]
    {X : ℕ → Ω → D → E} {A : W → D → E} {Y : ℕ → G → D} {Z : H → D} {φ : E → ℝ}

theorem observe_test [SecondCountableTopology E] (h : UniformInProbability P X)
    (hm : ∀ n, Measurable (uncurry (X n))) (ha : Measurable (uncurry A))
    (hy : ∀ n, Measurable (Y n)) (hz : Measurable Z)
    (spatial : ∀ d : D, TendstoInDistribution (fun n ω => X n ω d) atTop (fun w => A w d)
      (fun _ => P) Q)
    (clock : TendstoInDistribution Y atTop Z (fun _ => R) L)
    (hc : 0 < C) (hb : ∀ x, ‖φ x‖ ≤ C) (hf : UniformContinuous φ) :
    Tendsto (fun n => ∫ p, φ (sample (X n) (Y n) p) ∂P.prod R) atTop
      (𝓝 (∫ p, φ (sample A Z p) ∂Q.prod L)) := by
  have hm' := hf.continuous.measurable
  have hp : PointLimit (fun n => conditional P (X n) φ) (conditional Q A φ) :=
    fun d => fixed (spatial d) hf.continuous hb
  have he := (h.even hm hc hb hf).expectation hp clock hy
    (fun n => measurable_conditional (hm n) hm') hc
    (fun n => conditional_bound _ hb) (conditional_bound _ hb)
  rw [sample_integral ha hz hm' hb]
  exact he.congr (fun n => (sample_integral (hm n) (hy n) hm' hb).symm)

-- claim: H3-t4-2@1
/-- Journal pp. 631–632. The distribution of independent random-time
observations converges when the clocks converge, each deterministic
observation has a limiting law and the spatial short-increment
probabilities vanish uniformly. The observation argument applies to an
entire finite vector. It is not a Skorokhod path-space theorem. -/
theorem observe [SecondCountableTopology E] (h : UniformInProbability P X)
    (hm : ∀ n, Measurable (uncurry (X n))) (ha : Measurable (uncurry A))
    (hy : ∀ n, Measurable (Y n)) (hz : Measurable Z)
    (spatial : ∀ d : D, TendstoInDistribution (fun n ω => X n ω d) atTop (fun w => A w d)
      (fun _ => P) Q)
    (clock : TendstoInDistribution Y atTop Z (fun _ => R) L) :
    TendstoInDistribution (fun n => sample (X n) (Y n)) atTop (sample A Z)
      (fun _ => P.prod R) (Q.prod L) := by
  have hm' (n : ℕ) := measurable_sample (hm n) (hy n)
  have ha' := measurable_sample ha hz
  refine ⟨fun n => (hm' n).aemeasurable,ha'.aemeasurable,?_⟩
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro φ ⟨M,hM⟩ ⟨K,hK⟩
  let C := 1+|M|+‖φ 0‖
  have hc : 0 < C := by unfold C; positivity
  have hb (x : E) : ‖φ x‖ ≤ C := by
    have hh := dist_triangle (φ x) (φ 0) 0
    rw [dist_zero_right,dist_zero_right] at hh
    unfold C
    linarith [hM x 0,le_abs_self M]
  change Tendsto (fun n => ∫ x, φ x ∂(P.prod R).map (sample (X n) (Y n))) atTop
    (𝓝 (∫ x, φ x ∂(Q.prod L).map (sample A Z)))
  rw [integral_map ha'.aemeasurable hK.continuous.aestronglyMeasurable]
  exact (observe_test h hm ha hy hz spatial clock hc hb hK.uniformContinuous).congr
    (fun n => (integral_map (hm' n).aemeasurable hK.continuous.aestronglyMeasurable).symm)

#print axioms observe

end Payoff

end NonLocalLib.Application.H3Fifth
