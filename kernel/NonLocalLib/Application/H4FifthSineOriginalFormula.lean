module

public import NonLocalLib.Application.H4FifthSineOriginal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The stable-density representations on an interval
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real Modes NonLocalLib.Application.H4.Fifth.Unique
namespace Interval
namespace Sine
variable {M : ℝ} {ν : Measure (Icc 0 M)} [IsFiniteMeasure ν]
open Stop
variable {Ξ : Type*} [MeasurableSpace Ξ] {R : Measure Ξ} [IsProbabilityMeasure R]
    {τ : Ξ → ℝ} {X : Ξ × ℝ → ℝ} {z : Icc 0 M} {t : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {β : ℝ} {hM : 0 < M}
    {g y : C(Icc 0 M,ℝ)} {v : Icc 0 M → ℝ}
    {B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)} {u d : ℝ × Icc 0 M → ℝ}

namespace Datum
variable (a : Datum hM ν g v)
include a

-- claim: H4-t3-1@1
/-- Both density integrals of Theorem 3.1 for the same interval
solution, assuming the ordinary one-time stable density as in
the paper. The time-changed survival event is also identified. -/
theorem classical_integrals (H : Stable P U β)
    {ρ : ℝ → ℝ≥0} (hm : Measurable ρ)
    (hlaw : P.map (fun ω => U ω 1) = (volume.restrict (Ioi 0)).withDensity
      (fun r => (ρ r : ℝ≥0∞))) :
    ∃ u d : ℝ × Icc 0 M → ℝ, Wave β u d ∧ FractionalProblem hM ν β g u d ∧
      (∀ u' d', FractionalProblem hM ν β g u' d' →
        ∀ r > 0, ∀ w, u' (r,w) = u (r,w)) ∧
      ∀ z : Icc 0 M, ∀ X : Ξ × ℝ → ℝ, Motion R X z.val → ∀ t > 0,
        u (t,z) =
          (∫ p : Ξ × Ω, killed X (time M X) (datum hM g) (p.1,inverse (U p.2) t) ∂R.prod P) ∧
        u (t,z) = (∫ p : Ξ × Ω, Set.indicator
          {p : Ξ × Ω | NonLocalLib.Application.H4.Fifth.alive (Ioo 0 M)
            (fun r => X (p.1,inverse (U p.2) r)) t}
          (fun p => datum hM g (X (p.1,inverse (U p.2) t))) p ∂R.prod P) ∧
        u (t,z) = (t/β)*(∫ s in Ioi 0, heat R X (time M X) (datum hM g) s *
          (ρ (t*s^(-1/β)) : ℝ) * s^(-1/β-1)) ∧
        u (t,z) = (∫ s in Ioi 0, heat R X (time M X) (datum hM g) ((t/s)^β) * (ρ s : ℝ)) := by
  obtain ⟨u,d,hq,hp,_,hu,he⟩ := a.classical_fractional (R:=R) H
  refine ⟨u,d,hq,hp,hu,?_⟩
  intro z X b t ht
  have hi := he z X b t ht
  have hf : Measurable (datum hM g) := g.continuous.measurable.comp continuous_projIcc.measurable
  obtain ⟨hl,hp',hr⟩ := representations H hm hlaw b.measurable
    (time_meas b.measurable b.paths M) hf (fun x => g.norm_coe_le_norm _)
    (actual_exit hM b) ht
  exact ⟨hi,hi.trans hl,hi.trans hp',hi.trans hr⟩

#print axioms classical_integrals

end Datum
end Sine
end Interval

end NonLocalLib.Application.H4.Fifth
