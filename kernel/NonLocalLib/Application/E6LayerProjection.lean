module

public import NonLocalLib.Application.E6LayerMode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Frequency localization by horizontal translations
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Layer

open E5Harmonic Column Spectral Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {σ a b : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2} {p q : Height} {ξ : E}

def amplify (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :
    Fiber →L[ℂ] Waves E →L[ℂ] Space E :=
  (show ℂ →L[ℂ] Fiber →L[ℂ] Fiber from ContinuousLinearMap.lsmul ℂ ℂ).flip.compLpL₂ 2 volume

omit [Nontrivial E] in
theorem amplify_rep (P : Fiber) (W : Waves E) :
    ⇑(amplify E P W) =ᵐ[volume] fun ξ => W ξ • P :=
  ((show ℂ →L[ℂ] Fiber →L[ℂ] Fiber from ContinuousLinearMap.lsmul ℂ ℂ).flip P).coeFn_compLp W

omit [Nontrivial E] in
theorem inner_int (H V : Space E) {g : E → Fiber} (hg : ⇑V =ᵐ[volume] g) :
    Integrable (fun ξ => inner ℂ (H ξ) (g ξ)) ∧
      ⟪H,V⟫ = (∫ ξ, inner ℂ (H ξ) (g ξ)).re := by
  have he : (fun ξ => inner ℂ (H ξ) (V ξ)) =ᵐ[volume] fun ξ => inner ℂ (H ξ) (g ξ) :=
    hg.mono fun ξ h => congrArg (inner ℂ (H ξ)) h
  have hi := L2.integrable_inner (𝕜 := ℂ) H V
  refine ⟨hi.congr he,?_⟩
  rw [L2.inner_def,← integral_congr_ae he]
  change _ = RCLike.re (∫ ξ, inner ℂ (H ξ) (V ξ))
  rw [← integral_re hi]
  exact integral_congr_ae (Eventually.of_forall fun _ => Column.re_inner _ _)

def projection (hσ : σ ∈ Ioo (0:ℝ) 2) (H : Space E) (p : Height) (f : tests E) (ξ : E) :=
  inner ℂ (H ξ) (probe hσ p f ξ)

theorem localization (hσ : σ ∈ Ioo (0:ℝ) 2) (H : Space E) (p : Height) (f : tests E)
    (he : ∀ g : tests E, ⟪H,mode hσ p g⟫ = 0) :
    ∀ᵐ ξ, evenPart (projection hσ H p f) ξ = 0 := by
  apply symmetric_zero (inner_int H _ (rep hσ p f)).1
  intro z
  rw [← he (E5Harmonic.shift f z),Real.fourier_eq,
    (inner_int H _ (rep hσ p (E5Harmonic.shift f z))).2]
  apply congrArg Complex.re
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  have hh : spectrum (E5Harmonic.shift f z) ξ =
      (fourierChar (-⟪ξ,z⟫) : ℂ) * spectrum f ξ := by
    rw [real_inner_comm,← inner_neg_left]
    exact wave_shift (complexify f.val) (-z) ξ
  simp only [probe,hh,Circle.smul_def,smul_eq_mul,inner_smul_right,mul_assoc]

#print axioms localization

end Layer

end NonLocalLib.Application.E6Continue
