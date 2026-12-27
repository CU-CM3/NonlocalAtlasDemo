module

public import NonLocalLib.Application.E6LocalOrderOutside
public import NonLocalLib.Application.E6LocalOrderFloor
public import NonLocalLib.Application.E6LocalOrderUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common integrable majorant as the order tends to two
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v u g f : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable [Nontrivial E]

theorem op_dom (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ∃ g : E → ℝ, Integrable g ∧ ∀ σ ∈ Ico (1:ℝ) 2, ∀ᵐ x, |op σ φ x| ≤ g x := by
  obtain ⟨K,hK,hb⟩ := op_bdd hd hk
  obtain ⟨C,hC,hc⟩ := coefficient_bound E
  obtain ⟨r,hr⟩ := tail_control hk
  let D := closedBall (0:E) r
  let G := D.indicator (fun _ => K)
  have hi : Integrable G :=
    (integrableOn_const (isCompact_closedBall (0:E) r).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have hq := probe_int (by constructor <;> norm_num : (1:ℝ) ∈ Ioo 0 2) hd hk
  refine ⟨fun x => G x + C * ∫ z, |probe 1 φ (z,x)|,
    hi.add (hq.abs.integral_prod_right.const_mul C), ?_⟩
  intro σ hs
  have hp : σ ∈ Ioo (0:ℝ) 2 := ⟨zero_lt_one.trans_le hs.1,hs.2⟩
  filter_upwards [hq.prod_left_ae] with x hx
  have hn : 0 ≤ ∫ z, |probe 1 φ (z,x)| := integral_nonneg fun _ => abs_nonneg _
  by_cases h : x ∈ D
  · rw [show G x = K from indicator_of_mem h _]
    exact (hb σ hp x).trans (le_add_of_nonneg_right (mul_nonneg hC hn))
  rw [show G x = 0 from indicator_of_notMem h _,zero_add,op,abs_mul,
    abs_of_pos (coefficient_pos hp)]
  have h' : r < ‖x‖ := by simpa [D,mem_closedBall] using h
  refine mul_le_mul (hc σ hs) ?_ (abs_nonneg _) hC
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hx.abs
  exact Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hr x h' σ hs.1 z

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
