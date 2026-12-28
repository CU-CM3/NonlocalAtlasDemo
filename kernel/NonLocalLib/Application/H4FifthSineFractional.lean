module

public import NonLocalLib.Application.H4FifthHeatInterior
public import NonLocalLib.Application.H4FifthSineBrownian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Complete interval case of the fractional initial-boundary problem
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

/-- No expansion is required of a competing solution. The two
endpoint traces and the interior differential equation enter
through the first derivative and its derivative. -/
def FractionalProblem (hM : 0 < M) (ν : Measure (Icc 0 M)) (β : ℝ)
    (g : C(Icc 0 M,ℝ)) (u d : ℝ × Icc 0 M → ℝ) :=
  Interior ν β u d ∧ (∀ z, u (0,z) = g z) ∧
  ∀ r, 0 < r → ∃ x : C(Icc 0 M,ℝ), (∀ z, x z = u (r,z)) ∧
    InteriorProfile 0 M hM (fun _ => 1) x
      (fun z => conv (kernel β) (fun w => d (w,z)) r)

theorem payoff (reg : Spectrum.Regular (spectrum hM) B g y) (H : Stable P U β)
    (e : Exit R τ X z) (ht : 0 < t) :
    reg.input.data.solution P U (t,z) =
      ∫ p : Ξ × Ω, killed (path hM X) τ g (p.1,inverse (U p.2) t) ∂R.prod P := by
  let : ν.IsOpenPosMeasure := reg.measure.symm ▸ domain_support hM
  have he := reg.input.heat_of_modes (z:=z) (e.path_meas hM) e.motion.clock
    (fun _ hs n => e.eigen hM hs n)
  exact reg.input.data.stopped H he (e.path_meas hM) e.motion.clock
    g.continuous.measurable (fun w => g.norm_coe_le_norm w) ht

theorem fractional_exists (reg : Spectrum.Regular (spectrum hM) B g y)
    (H : Stable P U β) :
    FractionalProblem hM ν β g (reg.input.data.solution P U) (reg.input.data.rate P U β) := by
  let : ν.IsOpenPosMeasure := reg.measure.symm ▸ domain_support hM
  refine ⟨reg.input.interior H,fun z => DFunLike.congr_fun (reg.input.initial H) z,?_⟩
  intro r hr
  let E := (spectrum hM).expansion reg.input
  obtain ⟨_,hb,hc,_⟩ := E.fractional H
  refine ⟨(reg.input.wave H).state r,fun _ => rfl,(hb r).1,(hb r).2,?_⟩
  have he : (fun x => conv (kernel β)
      (fun w => reg.input.data.rate P U β (w,projIcc 0 M hM.le x)) r) = E.applied P U r :=
    funext fun x => (reg.input.data.caputo H _ hr).2
  dsimp only
  rw [he]
  exact hc r

namespace Datum

variable (a : Datum hM ν g v)
include a

-- claim: H4-t3-1@1
/-- On (0,M), existence and uniqueness in the interior growth class
and the killed Brownian representation. Both the complete spectrum
and the deterministic killed heat expansion are proved here. -/
theorem fractional (H : Stable P U β) :
    ∃ u d : ℝ × Icc 0 M → ℝ, Wave β u d ∧ FractionalProblem hM ν β g u d ∧
      (∀ r > 0, ∀ w, IntervalIntegrable (fun q => kernel β q • d (r-q,w)) volume 0 r) ∧
      (∀ u' d', FractionalProblem hM ν β g u' d' →
        ∀ r > 0, ∀ w, u' (r,w) = u (r,w)) ∧
      ∀ z : Icc 0 M, ∀ X : Ξ × ℝ → ℝ, ∀ τ : Ξ → ℝ, Exit R τ X z →
        ∀ t > 0, u (t,z) =
          ∫ p : Ξ × Ω, killed (path hM X) τ g (p.1,inverse (U p.2) t) ∂R.prod P := by
  obtain ⟨B,y,reg,_⟩ := a.prepare
  exact ⟨_,_,reg.input.wave H,fractional_exists reg H,
    fun _ hr w => (reg.input.data.caputo H w hr).1,
    fun _ _ h _ hr w => Spectrum.fractional_identification reg H h.1 h.2.1 h.2.2 hr w,
    fun _ _ _ e _ ht => payoff reg H e ht⟩

#print axioms fractional

end Datum
end Sine
end Interval

end NonLocalLib.Application.H4.Fifth
