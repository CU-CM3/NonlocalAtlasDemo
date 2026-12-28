module

public import NonLocalLib.Application.H4FifthSineFractional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The classical fourth-order interval problem and its two stopped formulas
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

/-- Here y is the continuous representative of the initial second
derivative. Only u and its first Laplacian carry boundary conditions. -/
def FourthProblem (hM : 0 < M) (ν : Measure (Icc 0 M)) (g y : C(Icc 0 M,ℝ))
    (u d : ℝ × Icc 0 M → ℝ) :=
  Interior ν (1/2) u d ∧ (∀ z, u (0,z) = g z) ∧
  ∀ r, 0 < r → ∃ x w : C(Icc 0 M,ℝ), (∀ z, x z = u (r,z)) ∧
    Profile 0 M hM (fun _ => 1) x w ∧
    InteriorProfile 0 M hM (fun _ => 1) w (fun z => d (r,z)-(1/√(π*r))*y z)

theorem fourth_exists (reg : Spectrum.Regular (spectrum hM) B g y)
    (H : Stable P U (1/2)) :
    FourthProblem hM ν g y (reg.input.data.solution P U) (reg.input.data.rate P U (1/2)) := by
  let : ν.IsOpenPosMeasure := reg.measure.symm ▸ domain_support hM
  refine ⟨reg.input.interior H,fun z => DFunLike.congr_fun (reg.input.initial H) z,?_⟩
  intro r hr
  let E := (spectrum hM).expansion reg.input
  obtain ⟨_,hb,hc,_⟩ := E.fourth H
  refine ⟨(reg.input.wave H).state r,reg.input.first H r,fun _ => rfl,
    ⟨(hb r).1.1,(hb r).2.1,(hc r hr).1⟩,(hb r).1.2,(hb r).2.2,?_⟩
  let pr := projIcc 0 M hM.le
  have he : (fun x => reg.input.data.rate P U (1/2) (r,pr x)-(1/√(π*r))*y (pr x)) =
      E.twice P U r := by
    funext x
    have ht := DFunLike.congr_fun (reg.input.velocity_eq H hr) (pr x)
    rw [(reg.input.wave H).velocity_at hr] at ht
    change _ = (1/√(π*r))*y (pr x)+reg.input.second H r (pr x) at ht
    rw [ht,add_sub_cancel_left]
    exact reg.input.second_at H r (pr x)
  exact he.symm ▸ (hc r hr).2

namespace Datum

variable (a : Datum hM ν g v)
    {W : Type*} [MeasurableSpace W] {Q : Measure W} [IsProbabilityMeasure Q]
    {Y : W → ℝ}
include a

-- claim: H4-t4-1@1
/-- The interval problem with both traces, an interior fourth
derivative and uniqueness. Neither the Laplacian basis nor the
ordinary stopped transition are assumed. The same solution has
both independent-clock payoff representations. -/
theorem fourth (H : Stable P U (1/2)) :
    ∃ y : C(Icc 0 M,ℝ), ∃ u d : ℝ × Icc 0 M → ℝ,
      (∀ x : Icc 0 M, x.val ∈ Ioo 0 M → y x = v x) ∧
      (y (projIcc 0 M hM.le 0) = 0 ∧ y (projIcc 0 M hM.le M) = 0) ∧
      Wave (1/2) u d ∧ FourthProblem hM ν g y u d ∧
      (∀ u' d', FourthProblem hM ν g y u' d' →
        ∀ r > 0, ∀ w, u' (r,w) = u (r,w)) ∧
      ∀ z : Icc 0 M, ∀ X : Ξ × ℝ → ℝ, ∀ τ : Ξ → ℝ, Exit R τ X z →
        ∀ t > 0, u (t,z) =
          (∫ p : Ξ × Ω, killed (path hM X) τ g (p.1,inverse (U p.2) t) ∂R.prod P) ∧
          ∀ Y : W → ℝ, Measurable Y → Q.map Y = gaussianReal 0 (2*t).toNNReal →
            u (t,z) = ∫ p : Ξ × W, killed (path hM X) τ g (p.1,|Y p.2|) ∂R.prod Q := by
  obtain ⟨B,y,reg,hy,hb⟩ := a.prepare
  refine ⟨y,_,_,hy,hb,reg.input.wave H,fourth_exists reg H,
    fun _ _ h _ hr w => Spectrum.fourth_identification reg H h.1 h.2.1 h.2.2 hr w,?_⟩
  intro z X τ e t ht
  have he := payoff (hM:=hM) reg H e ht
  exact ⟨he,fun Y hm hg => he.trans (H.stopped_clocks (e.path_meas hM) e.motion.clock
    g.continuous.measurable (fun w => g.norm_coe_le_norm w) ht hm hg)⟩

#print axioms fourth

end Datum
end Sine
end Interval

end NonLocalLib.Application.H4.Fifth
