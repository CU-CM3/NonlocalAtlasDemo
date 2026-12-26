module

public import NonLocalLib.Application.E6VariationFatou
public import NonLocalLib.Application.E6EulerWeakStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Second differences of smooth tests against moving orders

After moving both differences to a smooth test, the origin costs two
powers of the jump length. The two endpoint orders provide a common
integrable majorant both at the singularity and at infinity.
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

def probe (σ : ℝ) (φ : E → ℝ) (z : E × E) :=
  radial (exponent E σ) z.1 * second φ z.2 z.1

def response (σ : ℝ) (w φ : E → ℝ) :=
  coefficient E σ * ∫ z, probe σ φ z * w z.2 ∂volume.prod volume

theorem probe_int (hs : σ ∈ Ioo (0:ℝ) 2) (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Integrable (probe σ φ) (volume.prod volume) :=
  E6EulerWeakStep.finite (hd.of_le (by norm_num)) hk
    (gain_int _ (lt_add_of_pos_right _ hs.1) (add_lt_add_right hs.2 _))

theorem response_eq (hs : σ ∈ Ioo (0:ℝ) 2) (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hp : Lift (bond E σ) w P) (hb : ∀ᵐ x, |w x| ≤ B) (hq : Lift (bond E σ) φ Q) :
    ⟪P,Q⟫ = response σ w φ := by
  have hf : Integrable (fun z : E × E => probe σ φ z * w z.2) (volume.prod volume) := by
    apply (probe_int hs hd hk).mul_bdd (hp.meas.comp measurable_snd).aestronglyMeasurable (c := B)
    exact Measure.quasiMeasurePreserving_snd.ae hb
  rw [translate (coefficient_pos hs) hp hq,response,integral_prod _ hf,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only
    rw [both (hd.continuous.integrable_of_hasCompactSupport hk) hp.meas hb,← integral_const_mul,
      ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by unfold probe; dsimp only; ring

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
theorem probe_dom (ha : 0 < a) (hs : s ∈ Icc a b) (φ : E → ℝ) (z : E × E) :
    |probe s φ z| ≤ |probe a φ z| + |probe b φ z| := by
  simp only [probe,abs_mul,abs_of_nonneg (rad_nn _ _),← add_mul]
  exact mul_le_mul_of_nonneg_right (radial_le ha hs z.1) (abs_nonneg _)

theorem response_limit (hs : σ ∈ Ioo (0:ℝ) 2) (hp : ∀ n, S n ∈ Ioo (0:ℝ) 2)
    (ht : Tendsto S atTop (𝓝 σ)) (hd : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hv : ∀ n, Measurable (v n)) (hb : ∀ n, ∀ᵐ x, |v n x| ≤ B)
    (hc : ∀ᵐ x, Tendsto (fun n => v n x) atTop (𝓝 (w x))) :
    Tendsto (fun n => response (S n) (v n) φ) atTop (𝓝 (response σ w φ)) := by
  obtain ⟨a,b,ha,hb',hi⟩ := interval hp hs ht
  apply (coefficient_limit hp hs ht).mul
  apply tendsto_integral_of_dominated_convergence
    (fun z => (|probe a φ z| + |probe b φ z|) * B)
    (fun n => (probe_int (hp n) hd hk).aestronglyMeasurable.mul
      ((hv n).comp measurable_snd).aestronglyMeasurable)
    (((probe_int ha hd hk).abs.add (probe_int hb' hd hk).abs).mul_const _)
  · intro n
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hb n)] with z hz
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
    exact mul_le_mul (probe_dom ha.1 (hi n) φ z) hz (abs_nonneg _)
      (add_nonneg (abs_nonneg _) (abs_nonneg _))
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hc] with z hz
  exact ((radial_limit hs.1 (fun n => (hp n).1) ht z.1).mul_const (second φ z.2 z.1)).mul hz

end Variation

end Spectral

end NonLocalLib.Application.E6Continue
