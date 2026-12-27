module

public import NonLocalLib.Application.E6LocalOrderPositive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniqueness in the signed bounded integrable class, including a zero step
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

variable {η : E → ℝ} {β : ContDiffBump (0:E)}

variable [Nontrivial E]

theorem LocalStep.le (t : LocalStep m h w f) (s : LocalStep m h u f)
    (hm : 0 < m) (hh : 0 ≤ h) : ∀ᵐ x, w x ≤ u x := by
  have e (n : ℕ) := difference_zero hm hh t s (by positivity : 0 < (1:ℝ) / (n+1))
  filter_upwards [ae_all_iff.mpr e] with x hx
  by_contra! h
  have hp : 0 < pd m w u x := sub_pos.mpr (pressure_strict hm h)
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hp)).exists
  have h₁ : 0 < level (1/((n:ℝ)+1)) (pd m w u x) :=
    (sub_pos.mpr hn).trans_le (le_max_left _ _)
  exact (mul_pos (sub_pos.mpr h) h₁).ne' (hx n)

theorem LocalStep.unique (t : LocalStep m h w f) (s : LocalStep m h u f)
    (hm : 0 < m) (hh : 0 ≤ h) : w =ᵐ[volume] u := by
  filter_upwards [t.le s hm hh,s.le t hm hh] with x ha hb
  exact le_antisymm ha hb

#print axioms LocalStep.unique

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
