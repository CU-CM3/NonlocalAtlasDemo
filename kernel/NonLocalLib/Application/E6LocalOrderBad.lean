module

public import NonLocalLib.Application.E6LocalOrderModulus
public import NonLocalLib.Application.E6LocalOrderOsc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost everywhere control at a sequence of radii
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

variable {R : ℕ → ℝ}
theorem rarely {G : ℕ → E → ℝ} (hi : ∀ i, Integrable (G i))
    (hn : ∀ i x, 0 ≤ G i x) (h : ∀ i, ∫ x, G i x ≤ ((1/2:ℝ)^i)^2) :
    ∀ᵐ x : E, ∀ᶠ i in atTop, G i x ≤ (1/2:ℝ)^i := by
  let D := fun i => {x | (1/2:ℝ)^i ≤ G i x}
  have b (i) : volume (D i) ≤ ENNReal.ofReal ((1/2:ℝ)^i) := by
    have hp : 0 < (1/2:ℝ)^i := by positivity
    have hf : volume (D i) ≠ ⊤ := ((hi i).measure_ge_lt_top hp).ne
    rw [← ENNReal.ofReal_toReal hf]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_mul_le_mul_left _ hp
    rw [← sq]
    exact (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (hn i)) (hi i) _).trans (h i)
  have hs : (∑' i, volume (D i)) ≠ ⊤ := by
    refine ne_of_lt ((tsum_le_tsum b).trans_lt ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem hs] with x hx
  filter_upwards [hx] with i hi
  exact le_of_not_ge hi

theorem radii (hm : ∀ i, Measurable (V i)) (hi : ∀ i, Integrable (V i)) (h : Modulus V) :
    ∃ R : ℕ → ℝ, (∀ k, 0 < R k) ∧ ∀ j : ℕ → ℕ, ∀ᵐ x : E, ∀ᶠ k in atTop,
      oscill (V (j k)) (R k) x ≤ (1/2:ℝ)^k := by
  let C : ℝ := 2 ^ finrank ℝ E
  have hp : 0 < C := by unfold C;positivity
  choose δ hd hd' using fun i : ℕ => h (((1/2:ℝ)^i)^2/C) (by positivity)
  refine ⟨fun i => δ i/4,fun i => by have := hd i; positivity,fun j => ?_⟩
  have b (i : ℕ) := oscill_sum (hm (j i)) (hi (j i))
    (by have := hd i;positivity : 0 < δ i/4)
    (ε:=((1/2:ℝ)^i)^2/C) (fun z hz => hd' i z (by linarith [hd i]) (j i))
  exact rarely (fun i => (b i).1) (fun _ _ => oscill_pos _ _ _) fun i =>
    (b i).2.trans_eq (div_mul_cancel₀ _ hp.ne')

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
