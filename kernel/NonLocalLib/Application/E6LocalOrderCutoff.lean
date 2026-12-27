module

public import NonLocalLib.Application.E6LocalOrderEquation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaling the local test operator and controlling the flux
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

open NonLocalLib.Kernel.Cutoff

theorem local_scale (hr : 0 < r) (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (x : E) :
    localOp (scale r φ) x = r^(-(2:ℝ)) * localOp φ (r⁻¹ • x) := by
  have hs : ContDiff ℝ ∞ (scale r φ) :=
    hd.comp (contDiff_const.smul contDiff_id)
  have ht := hk.comp_smul (inv_ne_zero hr.ne')
  apply tendsto_nhds_unique (op_limit orders_in orders_two hs ht x)
  have h₁ := tendsto_const_nhds.rpow orders_two.neg (Or.inl hr.ne')
  apply (h₁.mul (op_limit orders_in orders_two hd hk (r⁻¹ • x))).congr'
  exact Eventually.of_forall fun n => (image_scale volume hr (orders n)
    (coefficient E (orders n)) φ x).symm

theorem local_bound (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ∃ K : ℝ, ∀ x, |localOp φ x| ≤ K := by
  obtain ⟨K,_,hK⟩ := op_bdd hd hk
  exact ⟨K,fun x => le_of_tendsto (op_limit orders_in orders_two hd hk x).abs
    (Eventually.of_forall fun n => hK _ (orders_in n) x)⟩

omit [Nontrivial E] in
theorem LocalStep.pressure_bound (t : LocalStep m h w f) (hm : 0 < m) :
    ∃ K, ∀ᵐ x, |pressure m (w x)| ≤ K := by
  obtain ⟨M,_,hM⟩ := t.cap
  refine ⟨M^m,?_⟩
  filter_upwards [hM] with x hx
  rw [E6Dissipation.size hm]
  exact Real.rpow_le_rpow (abs_nonneg _) hx hm.le

theorem LocalStep.flux_int (t : LocalStep m h w f) (hm : 0 < m)
    (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Integrable (fun x => localOp φ x * (pressure m ∘ w) x) := by
  obtain ⟨K,hK⟩ := t.pressure_bound hm
  exact (local_int hd hk).mul_bdd ((pcontinuous hm).measurable.comp t.meas).aestronglyMeasurable
    (c := K) hK

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
