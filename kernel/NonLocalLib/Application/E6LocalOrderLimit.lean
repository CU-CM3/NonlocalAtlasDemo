module

public import NonLocalLib.Application.E6LocalOrderDominated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint pairing for varying uniformly bounded measurable pressures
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

def localTest (w φ : E → ℝ) := ∫ x, localOp φ x * w x

theorem order_limit (hs : ∀ n, S n ∈ Ioo (0:ℝ) 2) (ht : Tendsto S atTop (𝓝 2))
    (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hv : ∀ n, Measurable (V n)) (hb : ∀ n, ∀ᵐ x, |V n x| ≤ B)
    (hc : ∀ᵐ x, Tendsto (fun n => V n x) atTop (𝓝 (w x))) :
    Tendsto (fun n => response (S n) (V n) φ) atTop (𝓝 (localTest w φ)) := by
  obtain ⟨g,hi,hg⟩ := op_dom hd hk
  have heq (n : ℕ) := test_eq (hs n) hd hk (hv n) (hb n)
  simp_rw [heq,localTest]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => g x * B) _ _ (hi.mul_const _)
  · exact hc.mono fun x hx => (op_limit hs ht hd hk x).mul hx
  · exact Eventually.of_forall fun n => ((op_int (hs n) hd hk).aestronglyMeasurable.mul
      (hv n).aestronglyMeasurable)
  · filter_upwards [ht.eventually (lt_mem_nhds (by norm_num : (1:ℝ) < 2))] with n hn
    filter_upwards [hg (S n) ⟨hn.le,(hs n).2⟩,hb n] with x h₁ h₂
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)

def orders (n : ℕ) : ℝ := 2 - (1:ℝ) / ((n:ℝ)+1)

theorem orders_co (n : ℕ) : orders n ∈ Ico (1:ℝ) 2 :=
  ⟨by
    unfold orders
    linarith [one_div_le_one_div_of_le zero_lt_one (show 1 ≤ (n:ℝ) + 1 by simp)],
    sub_lt_self _ (by positivity)⟩

theorem orders_in (n : ℕ) : orders n ∈ Ioo (0:ℝ) 2 :=
  ⟨zero_lt_one.trans_le (orders_co n).1,(orders_co n).2⟩

theorem orders_two : Tendsto orders atTop (𝓝 2) := by
  unfold orders
  simpa using (tendsto_const_nhds (x := (2:ℝ))).sub
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem local_int (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Integrable (localOp φ) := by
  obtain ⟨g,hi,hg⟩ := op_dom hd hk
  have hc := Eventually.of_forall (f := ae (volume : Measure E)) (op_limit orders_in orders_two hd hk)
  apply hi.mono' (aestronglyMeasurable_of_tendsto_ae (f := fun n => op (orders n) φ) _ (fun n =>
    (op_int (orders_in n) hd hk).aestronglyMeasurable) hc)
  filter_upwards [ae_all_iff.mpr (fun n => hg _ (orders_co n))] with x hx
  exact le_of_tendsto (op_limit orders_in orders_two hd hk x).norm (Eventually.of_forall hx)

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
