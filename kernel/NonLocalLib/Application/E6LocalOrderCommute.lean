module

public import NonLocalLib.Application.E6LocalOrderRecover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Commutation of convolution with the symmetric second difference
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

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem reflect_probe (σ : ℝ) (η : E → ℝ) (x y z : E) :
    probe σ (reflectTest η x) (z,y) = probe σ η (z,x-y) := by
  have h₁ : x-(y+z) = x-y-z := by abel
  have h₂ : x-(y-z) = x-y+z := by abel
  simp only [probe,second,reflectTest,h₁,h₂]
  ring

theorem reflect_op (σ : ℝ) (η : E → ℝ) (x y : E) :
    op σ (reflectTest η x) y = op σ η (x-y) := by
  simp only [op,reflect_probe]

omit [Nontrivial E] in
theorem blend_probe (hi : Integrable η) (hm : Measurable u) (hb : ∀ᵐ y, |u y| ≤ B)
    (σ : ℝ) (x z : E) :
    probe σ (blend η u) (z,x) = ∫ y, probe σ (reflectTest η x) (z,y) * u y := by
  have hf := blend_int hi hm hb
  simp only [probe,second,blend]
  erw [← integral_const_mul,← integral_sub ((hf x).const_mul 2) (hf (x+z)),
    ← integral_sub (((hf x).const_mul 2).sub (hf (x+z))) (hf (x-z)),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have h₁ : x+z-y = x-(y-z) := by abel
  have h₂ : x-z-y = x-(y+z) := by abel
  simp only [Pi.sub_apply,reflectTest,h₁,h₂]
  ring

theorem response_blend (hs : σ ∈ Ioo (0:ℝ) 2) (hd : ContDiff ℝ ∞ η)
    (hk : HasCompactSupport η) (hm : Measurable u) (hb : ∀ᵐ y, |u y| ≤ B) (x : E) :
    response σ u (reflectTest η x) = op σ (blend η u) x := by
  have hf : Integrable (fun z : E × E => probe σ (reflectTest η x) z * u z.2)
      (volume.prod volume) := by
    apply (probe_int hs (reflectTest_smooth hd x) (reflectTest_compact hk x)).mul_bdd
      (hm.comp measurable_snd).aestronglyMeasurable (c := B)
    exact Measure.quasiMeasurePreserving_snd.ae hb
  rw [response,integral_prod _ hf,op]
  simp only [blend_probe (hd.continuous.integrable_of_hasCompactSupport hk) hm hb]

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
