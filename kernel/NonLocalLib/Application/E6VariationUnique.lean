module

public import NonLocalLib.Application.E6VariationResponse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Uniqueness for the smooth-test formulation of an elliptic step

Extend compact smooth tests to Lipschitz approximations of the positive
sign of a difference of pressures. This avoids any L² assumption on
the pressure itself.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

variable [Nontrivial E]

open E6TimePairing
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {m a b : ℝ} {W : Sobolev E hσ}
    {P Q : Energy (bond E σ)} {w : E → ℝ}
    {f : Lp ℝ 1 (volume : Measure E)} {U : ℝ≥0 → Lp ℝ 1 (volume : Measure E)}

variable {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}
    {g : State E} {V : ℝ≥0 → State E}

open E6Dissipation E6Coercivity E6EulerSpatial
variable {h p q K B : ℝ}

namespace Variation
open Metric
variable {s d r₀ : ℝ} {S M H : ℕ → ℝ} {v : ℕ → E → ℝ}

variable {R : ℕ → Resolver (volume : Measure E)} {u y : bounded (volume : Measure E)}

theorem smooth_order (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) (hh : 0 < h)
    {d : E → ℝ} (hd : Integrable d) (ha : Integrable φ) (hb : Integrable ψ)
    (hp : Power (bond E σ) m φ P) (hq : Power (bond E σ) m ψ Q)
    (h₁ : Density.SmoothIdentity volume (bond E σ) (d - φ) (h • P))
    (h₂ : Density.SmoothIdentity volume (bond E σ) (d - ψ) (h • Q)) :
    ∀ᵐ x, φ x ≤ ψ x := by
  apply (OrderGap.ordered ha hb).mp
  apply le_antisymm _ (OrderGap.nonnegative _ _ _)
  apply gap_test hm (hp.sub hq) ha hb
  intro n Z hZ hz
  let F := fun z : ℝ × ℝ => positive n (pressure m z.1 - pressure m z.2)
  have hF : Continuous F := by
    have ht : Continuous (positive n) :=
      ((continuous_const.mul continuous_id).max continuous_const).min continuous_const
    exact ht.comp (((pcontinuous hm).comp continuous_fst).sub
      ((pcontinuous hm).comp continuous_snd))
  have h₀ : F (0,0) = 0 := by simp [F,positive]
  have hB : ∀ x, |(positive n ∘ ImplicitFlow.trace m φ ψ) x| ≤ 1 := fun x => by
    rw [Function.comp_apply,abs_of_nonneg (positive_range _ _).1]
    exact (positive_range _ _).2
  have H := Density.extended hσ (coefficient_pos hσ) h₁ (hd.sub ha)
    hZ.toLift hB hF.continuousAt h₀ ha hb (Eventually.of_forall fun _ => rfl)
  have H' := Density.extended hσ (coefficient_pos hσ) h₂ (hd.sub hb)
    hZ.toLift hB hF.continuousAt h₀ ha hb (Eventually.of_forall fun _ => rfl)
  rw [← hZ.subtract hd ha,real_inner_smul_left] at H
  rw [← hZ.subtract hd hb,real_inner_smul_left] at H'
  rw [inner_sub_left] at hz
  linarith only [H,H',mul_nonneg hh.le hz]

theorem System.identify (t : System m σ h J) (hw : Integrable w)
    (hp : Power (bond E σ) m w P)
    (he : Density.SmoothIdentity volume (bond E σ)
      ((u.val : E → ℝ)-w) (h • P)) :
    w =ᵐ[volume] ((J h u).val : E → ℝ) := by
  obtain ⟨Q,hQ⟩ := t.stationary h t.length u
  have hq := Entropy.stationary t.power hQ
  have hi := L1.integrable_coeFn u.val
  have h₁ := smooth_order t.order t.power t.length hi hw hQ.finite hp hQ.power he hq
  have h₂ := smooth_order t.order t.power t.length hi hQ.finite hw hQ.power hp hq he
  filter_upwards [h₁,h₂] with x hx hx'
  exact le_antisymm hx hx'

end Variation

end Spectral

end NonLocalLib.Application.E6Continue
