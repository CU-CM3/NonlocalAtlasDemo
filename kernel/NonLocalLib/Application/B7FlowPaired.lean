module

public import NonLocalLib.Application.B7FlowSplit
public import NonLocalLib.Application.B7FlowComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Identifying (5.3) by pairing the two orientations of each edge

Integrate the average of the two orientations, which always belongs to L¹.
When the single orientation is itself integrable, the two formulas coincide.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))

open C7Graph C7Comparison C7Forms
variable {d : Data E ℝ} {C D : ℝ}

open B7Cancellation
open scoped ContDiff

variable {Ω : Set E} {k a q : E × E → ℝ} {φ : E → ℝ}

variable {s r p : E × E → ℝ≥0∞}

def term (b : Coefficient E) (p : E × E → ℝ≥0∞) (t : ℝ)
    (u v : E → ℝ) (z : E × E) :=
  (u z.1-u z.2) * v z.1 * b.w t z * (p z).toReal

def paired (b : Coefficient E) (Ω : Set E) (p r : E × E → ℝ≥0∞)
    (t : ℝ) (u v : (data Ω p r).space) (z : E × E) :=
  let d := data Ω p r
  let F := term b p t (d.state u) (d.state v)
  (1/2 : ℝ) * (F z + F z.swap)

def avg (F : E × E → ℝ) (z : E × E) := 1/2 * (F z + F z.swap)

theorem avg_integral {F : E × E → ℝ} (hi : Integrable F ν) :
    Integrable (avg F) ν ∧ (∫ z, avg F z ∂ν) = ∫ z, F z ∂ν := by
  have hj : Integrable (fun z : E × E => F z.swap) ν := hi.swap
  refine ⟨(hi.add hj).const_mul _,?_⟩
  unfold avg
  rw [integral_const_mul,integral_add hi hj,integral_prod_swap]
  ring

namespace Inputs
variable (H : Inputs p r C D) (b : Coefficient E)
include H

theorem pairing (t : ℝ) (u v : (data Ω p r).space) :
    paired b Ω p r t u v =ᵐ[ν] avg (split b (data Ω p r) t u v) := by
  filter_upwards [H.real_sym] with z hz
  let d := data Ω p r
  let U := d.state u
  let V := d.state v
  let F (w : E × E) :=
    1/2*(b.w t w * (realPart (sym p) w * (U w.1 - U w.2) * (V w.1 - V w.2))) +
      b.w t w * (anti p w * (U w.1 - U w.2) * V w.1)
  have h₀ : split b d t u v = F := by
    funext w
    change 1/2*(b.w t w * (realPart (sym p) w * d.inc U w * d.inc V w)) +
      b.w t w * (anti p w * d.inc U w * ⟪V w.1,(1:ℝ)⟫) = _
    rw [Real.inner_apply,mul_one]
    simp only [d,data,increment,F]
  change 1/2*(term b p t U V z + term b p t U V z.swap) = avg (split b d t u v) z
  rw [h₀,avg]
  have hs : realPart (sym p) z.swap = realPart (sym p) z :=
    congrArg ENNReal.toReal (sym_swap p z)
  simp only [F,term,b.symm,Prod.fst_swap,Prod.snd_swap,hs]
  by_cases hd : z.1 = z.2
  · simp [hd]
  simp only [hz hd,anti,Prod.swap_swap]
  ring

theorem integral (t : ℝ) (u v : (data Ω p r).space) :
    Integrable (paired b Ω p r t u v) ν ∧
      (∫ z, paired b Ω p r t u v z ∂ν) = energy b (data Ω p r) t u v := by
  obtain ⟨hi,he⟩ := split_integral b (H.comparison Ω) (fun _ => ENNReal.toReal_nonneg) t u v
  obtain ⟨hi',he'⟩ := avg_integral hi
  exact ⟨hi'.congr (H.pairing b t u v).symm,
    (integral_congr_ae (H.pairing b t u v)).trans (he'.trans he)⟩

theorem literal (t : ℝ) (u v : (data Ω p r).space)
    (hi : Integrable (term b p t ((data Ω p r).state u) ((data Ω p r).state v)) ν) :
    (∫ z, term b p t ((data Ω p r).state u) ((data Ω p r).state v) z ∂ν) =
      energy b (data Ω p r) t u v := by
  rw [← (H.integral b t u v).2]
  exact (avg_integral hi).2.symm

end Inputs

end NonLocalLib.Application.B7.Flow
