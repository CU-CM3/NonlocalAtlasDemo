module

public import NonLocalLib.Application.E5HarmonicProject
public import NonLocalLib.Application.E5HarmonicSampleLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Zero-trace testing determines the boundary form

A residual annihilating all zero-trace profiles is orthogonal to every
test profile. The profiles approaching each individual Fourier mode come
from a single countable family. No regularity of the unknown mode beyond
square integrability is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Harmonic
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}

theorem symmetric_vanish (H : Modes E) (p : Height)
    (he : ∀ (q : Height), q.val 0 = 1 → ∀ f : tests E, ⟪H,mode p f⟫ = ⟪H,mode q f⟫)
    (f : tests E) : ∀ᵐ ξ, evenPart (projection H p f) ξ = 0 := by
  have h₁ : ∀ᵐ ξ, ∀ q : ℚ, ∀ n, evenPart (projection H p f) ξ =
      evenPart (projection H (Height.sample q n) f) ξ :=
    ae_all_iff.mpr fun q => ae_all_iff.mpr fun n => equal_at_frequency H p _ f
      (he _ (Height.sample_zero q n))
  have hi : Integrable (fun z => ‖H z‖^2) (cylinder E) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable H)).mp (Lp.memLp H)
  have h₂ := hi.prod_right_ae
  have h₃ : ∀ᵐ ξ : E, ξ ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [h₁,h₂,(quasiMeasurePreserving_neg volume).ae h₂,h₃]
    with ξ hξ hξ' hξ'' hz
  have hs : 0 < rate ξ := by unfold rate; positivity
  obtain ⟨a,ha⟩ := Height.choose (rate ξ)
  have ht (z : E) (hz : rate z = rate ξ)
      (hi : Integrable (fun y => ‖H (z,y)‖^2) vertical) :
      Tendsto (fun n => projection H (Height.sample (a n) n) f z) atTop (𝓝 0) := by
    simp only [projection,probe,hz]
    exact Height.residual_limit hs ha (g := fun y => H (z,y)) hi (spectrum f z)
  have ht₁ := ht ξ rfl hξ'
  have ht₂ := ht (-ξ) (by simp [rate]) hξ''
  have ht₃ := ht₁.add (continuous_star.continuousAt.tendsto.comp ht₂)
  simp only [star_zero,add_zero] at ht₃
  have hconst : Tendsto (fun _ : ℕ => evenPart (projection H p f) ξ) atTop
      (𝓝 (evenPart (projection H p f) ξ)) := tendsto_const_nhds
  apply tendsto_nhds_unique hconst
  exact ht₃.congr' (Eventually.of_forall fun n => (hξ (a n) n).symm)

omit [Nontrivial E] in
theorem even_integral {G : E → ℂ} (he : ∀ᵐ ξ, evenPart G ξ = 0) :
    (∫ ξ, G ξ).re = 0 := by
  have hs : G =ᵐ[volume] fun ξ => -conj (G (-ξ)) :=
    he.mono fun _ h => eq_neg_of_add_eq_zero_left h
  have h := integral_congr_ae hs
  rw [integral_neg,integral_conj,integral_neg_eq_self] at h
  have h' := congrArg Complex.re h
  rw [Complex.neg_re,Complex.conj_re] at h'
  linarith only [h']

theorem annihilate (H : Modes E) (p : Height)
    (he : ∀ (q : Height), q.val 0 = 1 → ∀ f : tests E, ⟪H,mode p f⟫ = ⟪H,mode q f⟫)
    (f : tests E) : ⟪H,mode p f⟫ = 0 := by
  rw [projection_eq]
  exact even_integral (symmetric_vanish H p he f)

end NonLocalLib.Application.E5Harmonic
