module

public import NonLocalLib.Application.E6LocalOrderProbe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The integral of the test operator against a bounded pressure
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

theorem op_int (hs : σ ∈ Ioo (0:ℝ) 2) (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Integrable (op σ φ) := by
  exact (probe_int hs hd hk).integral_prod_right.const_mul _

theorem test_eq (hs : σ ∈ Ioo (0:ℝ) 2) (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hm : Measurable w) (hb : ∀ᵐ x, |w x| ≤ B) :
    response σ w φ = ∫ x, op σ φ x * w x := by
  have hf : Integrable (fun z : E × E => probe σ φ z * w z.2) (volume.prod volume) := by
    apply (probe_int hs hd hk).mul_bdd (hm.comp measurable_snd).aestronglyMeasurable (c := B)
    exact Measure.quasiMeasurePreserving_snd.ae hb
  rw [response,integral_prod_symm _ hf,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    dsimp only
    rw [integral_mul_const,op,mul_assoc])

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
