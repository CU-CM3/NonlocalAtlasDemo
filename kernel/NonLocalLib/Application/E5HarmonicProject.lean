module

public import NonLocalLib.Application.E5HarmonicInjective
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Translates detect the residual pairing at each frequency

Testing against every translate of a given real horizontal function
makes the conjugation-symmetric vertical pairing independent of which
compact height profile with the same trace was chosen.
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
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}

def shift (f : tests E) (z : E) : tests E :=
  ⟨fun x => f.val (x + -z),f.property.1.comp (contDiff_id.add contDiff_const),
    f.property.2.comp_homeomorph (Homeomorph.addRight (-z))⟩

def projection (H : Modes E) (p : Height) (f : tests E) (ξ : E) :=
  ∫ y, probe p f (ξ,y) * conj (H (ξ,y)) ∂vertical

theorem paired (H : Modes E) (p : Height) (f : tests E) :
    Integrable (fun z => probe p f z * conj (H z)) (cylinder E) := by
  apply (L2.integrable_inner (𝕜 := ℂ) H (mode p f)).congr
  filter_upwards [mode_rep p f] with z hz
  rw [RCLike.inner_apply,hz]

theorem projection_int (H : Modes E) (p : Height) (f : tests E) :
    Integrable (projection H p f) := (paired H p f).integral_prod_left

theorem projection_eq (H : Modes E) (p : Height) (f : tests E) :
    ⟪H,mode p f⟫ = (∫ ξ, projection H p f ξ).re := by
  rw [L2.inner_def]
  trans ∫ z, (probe p f z * conj (H z)).re ∂cylinder E
  · apply integral_congr_ae
    filter_upwards [mode_rep p f] with z hz
    rw [hz]
    exact real_inner_eq_re_inner ℂ _ _
  change (∫ z, RCLike.re (probe p f z * conj (H z)) ∂cylinder E) = _
  rw [integral_re (paired H p f),integral_prod _ (paired H p f)]
  rfl

theorem projection_shift (H : Modes E) (p : Height) (f : tests E) (z : E) :
    ⟪H,mode p (shift f z)⟫ = (𝓕 (projection H p f) z).re := by
  rw [projection_eq,Real.fourier_eq]
  apply congrArg Complex.re
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  have hh : spectrum (shift f z) ξ = (fourierChar (-⟪ξ,z⟫) : ℂ) * spectrum f ξ := by
    rw [real_inner_comm,← inner_neg_left]
    exact wave_shift (complexify f.val) (-z) ξ
  simp only [projection,Circle.smul_def,smul_eq_mul,← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    simp only [probe,hh,Complex.real_smul]
    ring

def evenPart (G : E → ℂ) (ξ : E) := G ξ + conj (G (-ξ))

theorem equal_at_frequency (H : Modes E) (p q : Height) (f : tests E)
    (he : ∀ g : tests E, ⟪H,mode p g⟫ = ⟪H,mode q g⟫) :
    ∀ᵐ ξ, evenPart (projection H p f) ξ = evenPart (projection H q f) ξ := by
  have hz (z : E) : (𝓕 (projection H p f - projection H q f) z).re = 0 := by
    rw [wave_sub (projection_int _ _ _) (projection_int _ _ _),Complex.sub_re,
      ← projection_shift,← projection_shift,he,sub_self]
  filter_upwards [symmetric_zero ((projection_int H p f).sub (projection_int H q f)) hz]
    with ξ hx
  simp only [Pi.sub_apply,map_sub] at hx
  unfold evenPart
  exact sub_eq_zero.mp (by rw [← hx]; ring)

end NonLocalLib.Application.E5Harmonic
