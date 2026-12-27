module

public import NonLocalLib.Application.E6LocalOrderCommute
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute integrability of the mollified second differences, uniformly in their centre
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

theorem slice_bound (hs : σ ∈ Ioo (0:ℝ) 2) (hd : ContDiff ℝ ∞ η)
    (hk : HasCompactSupport η) (hm : Measurable u) (hb : ∀ᵐ y, |u y| ≤ B) (x : E) :
    Integrable (fun z => probe σ (blend η u) (z,x)) ∧
    (∫ z, ‖probe σ (blend η u) (z,x)‖) ≤ (∫ z, ‖probe σ η z‖ ∂volume.prod volume) * B := by
  let f := probe σ (reflectTest η x)
  let F := fun z : E × E => f z * u z.2
  have hf : Integrable f (volume.prod volume) :=
    probe_int hs (reflectTest_smooth hd x) (reflectTest_compact hk x)
  have hF : Integrable F (volume.prod volume) :=
    hf.mul_bdd (hm.comp measurable_snd).aestronglyMeasurable (c := B)
      (Measure.quasiMeasurePreserving_snd.ae hb)
  have he (z : E) : probe σ (blend η u) (z,x) = ∫ y, F (z,y) :=
    blend_probe (hd.continuous.integrable_of_hasCompactSupport hk) hm hb _ x z
  simp only [he]
  refine ⟨hF.integral_prod_left,?_⟩
  apply (integral_mono hF.integral_prod_left.norm hF.norm.integral_prod_left
    (fun z => norm_integral_le_integral_norm _)).trans
  rw [← integral_prod _ hF.norm]
  have eq : (∫ z, ‖f z‖ ∂volume.prod volume) = ∫ z, ‖probe σ η z‖ ∂volume.prod volume := by
    rw [integral_prod _ hf.norm,integral_prod _ (probe_int hs hd hk).norm]
    apply integral_congr_ae
    filter_upwards with z
    simp only [f,reflect_probe]
    exact integral_sub_left_eq_self (fun y => ‖probe σ η (z,y)‖) volume x
  rw [← eq, ← integral_mul_const]
  apply integral_mono_ae hF.norm (hf.norm.mul_const _)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hb] with z hz
  simp only [F,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
