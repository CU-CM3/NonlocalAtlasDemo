module

public import NonLocalLib.Application.A7BallEdge
public import NonLocalLib.Application.A7BallProjected
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Linear growth after rescaling at the first variational exponent
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

open ProfileFlow RayleighFlow

variable {a c : ℝ} {J : Space → ℝ}

def slopeValue (ha : Tuned a) (c : ℝ) := c*V*amplitude ha*offset a

theorem Realizes.slope_pos (hJ : Realizes a c J) : 0 < slopeValue hJ.tuned c :=
  mul_pos (mul_pos (mul_pos hJ.pos vol_pos) hJ.tuned.amplitude_pos) hJ.tuned.offset_pos

theorem Realizes.slope_eq (hJ : Realizes a c J) {u : State}
    (hp : Projection J Ω (excess J Ω) (datum-center datum) u) :
    edge μ (excess J Ω) (fun x => excess J Ω x*u x) = slopeValue hJ.tuned c := by
  apply hJ.edge_value (mul_pos (mul_pos hJ.pos vol_pos) hJ.tuned.amplitude_pos)
  have hu := hJ.projection hp
  rw [hu]
  filter_upwards [Threshold.inside,hJ.tuned.balance,
    Lp.coeFn_smul (amplitude hJ.tuned) (singular hJ.tuned),hJ.tuned.vector.coeFn_toLp]
    with x hx hy hz he
  rw [hJ.excess_eq hx,hz,Pi.smul_apply,smul_eq_mul,← hy,singular,he]
  ring

def rescale (J : Space → ℝ) (v : ℝ → State) :=
  normalized (gap J Ω) (fun t => v t - center datum)

def Slope (J : Space → ℝ) (v : ℝ → State) (s : ℝ) :=
  (∀ t, 0 ≤ t → ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, |rescale J v t x| ≤ C) ∧
    Tendsto (fun t => height μ (⇑(rescale J v t)) / t) atTop (𝓝 s)

theorem Realizes.slope (hJ : Realizes a c J) {v : ℝ → State}
    (hv : CenteredLaw J Ω datum v) : Slope J v (slopeValue hJ.tuned c) := by
  obtain ⟨h₀,_,u,hp,_,ha⟩ := hv
  have hi : ∀ᵐ x ∂μ, |rescale J v 0 x| ≤ 1 := by
    simpa only [rescale,normalized,mul_zero,exp_zero,one_smul,h₀] using datum_bound
  obtain ⟨⟨C,hC,hb⟩,_,ht,_⟩ := ha 1 zero_le_one hi
  rw [← hJ.slope_eq hp]
  exact ⟨fun t h => ⟨1+C*t,by positivity,hb t h⟩,ht⟩

theorem Slope.failure {v : ℝ → State} {s : ℝ} (h : Slope J v s) (hs : 0 < s)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ t in atTop, ¬ (∀ᵐ x ∂μ, |(v t - center datum : State) x| ≤ C * exp (-gap J Ω*t)) := by
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (C/(s/2)),
    h.2.eventually (lt_mem_nhds (half_lt_self hs))] with t ht he hh
  intro ha
  have hf : height μ (⇑(rescale J v t)) ≤ C := by
    apply height_le
    refine ⟨hC,?_⟩
    filter_upwards [ha,Lp.coeFn_smul (exp (gap J Ω*t)) (v t - center datum)] with x hx hy
    rw [rescale,normalized,hy,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left hx (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm,← exp_add,neg_mul,add_neg_cancel,exp_zero,mul_one]
  exact (not_lt_of_ge hf) (((div_lt_iff₀ (half_pos hs)).mp he).trans
    ((mul_comm _ _).trans_lt ((lt_div_iff₀ ht).mp hh)))

end NonLocalLib.Application.A7.Threshold
