module

public import NonLocalLib.Application.H4FifthSineOriginal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The fourth-order interval problem with its four clock representations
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

open ProbabilityTheory

namespace Datum
variable (a : Datum hM ν g v) {W : Type*} [MeasurableSpace W]
    {Q : Measure W} [IsProbabilityMeasure Q]
include a

-- claim: H4-t4-1@1
/-- The interval case of (4.1) and (4.2) with both Brownian
motions, the pathwise exit, and the explicit Gaussian time integral.
The identification of the interior fourth derivative uses ordinary
derivatives twice on the continuous Laplacian. -/
theorem classical_fourth (H : Stable P U (1/2)) :
    ∃ y : C(Icc 0 M,ℝ), ∃ u d : ℝ × Icc 0 M → ℝ,
      (∀ x : Icc 0 M, x.val ∈ Ioo 0 M → y x = v x) ∧
      (y (projIcc 0 M hM.le 0) = 0 ∧ y (projIcc 0 M hM.le M) = 0) ∧
      Wave (1/2) u d ∧ FourthProblem hM ν g y u d ∧
      (∀ u' d', FourthProblem hM ν g y u' d' →
        ∀ r > 0, ∀ w, u' (r,w) = u (r,w)) ∧
      ∀ z : Icc 0 M, ∀ X : Ξ × ℝ → ℝ, Motion R X z.val →
      ∀ Y : W × ℝ → ℝ, Motion Q Y 0 → ∀ t > 0,
        u (t,z) =
          (∫ p : Ξ × Ω, killed X (time M X) (datum hM g) (p.1,inverse (U p.2) t) ∂R.prod P) ∧
        u (t,z) =
          (∫ p : Ξ × W, killed X (time M X) (datum hM g) (p.1,|Y (p.2,t)|) ∂R.prod Q) ∧
        u (t,z) = (∫ p : Ξ × Ω, Set.indicator
          {p : Ξ × Ω | NonLocalLib.Application.H4.Fifth.alive (Ioo 0 M)
            (fun r => X (p.1,inverse (U p.2) r)) t}
          (fun p => datum hM g (X (p.1,inverse (U p.2) t))) p ∂R.prod P) ∧
        u (t,z) = 2 * (∫ s in Ioi 0, heat R X (time M X) (datum hM g) s *
          (exp (-(s^2)/(4*t)) / (2*√(π*t)))) := by
  obtain ⟨y,u,d,hy,hb,hq,hp,hu,he⟩ := a.fourth (R:=R) (Q:=Q) H
  refine ⟨y,u,d,hy,hb,hq,hp,hu,?_⟩
  intro z X b Y q t ht
  have hi : u (t,z) =
      (∫ p : Ξ × Ω, killed X (time M X) (datum hM g) (p.1,inverse (U p.2) t) ∂R.prod P) :=
    (he z X _ (exit_interval hM b) t ht).1
  have hm : Measurable (fun ω => Y (ω,t)) :=
    q.measurable.comp (measurable_id.prodMk measurable_const)
  have hf : Measurable (datum hM g) := g.continuous.measurable.comp continuous_projIcc.measurable
  obtain ⟨hl,hp',hr⟩ := brownian_representations H b.measurable
    (time_meas b.measurable b.paths M) hf (fun x => g.norm_coe_le_norm _)
    (actual_exit hM b) ht hm (marginal_zero q ht)
  exact ⟨hi,hi.trans hl,hi.trans hp',hi.trans hr⟩

#print axioms classical_fourth

end Datum
end Sine
end Interval

end NonLocalLib.Application.H4.Fifth
