module

public import NonLocalLib.Application.C9ScaleIdentification
public import NonLocalLib.Application.C9RieszKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real reconstruction and the actual Riesz transforms of the test gradient
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Embedding
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Scale Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


theorem inv_of_wave {g : X → ℂ} (hg : Integrable g)
    (he : (trans n U : X → ℂ) =ᵐ[volume] g) :
    ∀ᵐ x, 𝓕⁻ g x = (U x : ℂ) := by
  have h := integral_wave hg (U:=wave n (embed n U)) he
  rw [twice] at h
  have h' := h.symm.trans (flip_ae (embed n U))
  filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h',
    embed_ae U] with x hx ha
  rw [Real.fourierInv_eq_fourier_neg,hx,neg_neg,ha]

variable [NeZero n]

theorem component_inv (hs : 0 < s) (hl : s < 1) (hd : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (i : Fin n) (hU : (U : X → ℝ) =ᵐ[volume] partialRiesz s f i) :
    ∀ᵐ x, 𝓕⁻ (transformed s f i) x = (R i U x : ℂ) := by
  apply inv_of_wave (transformed_int hs hl hd hc i)
  have h := integral_trans (partial_integrable hs hl hd hc i).1 U hU
  filter_upwards [(r_symbol i).apply U,h] with ξ h1 h2
  rw [R,h1,h2]
  rfl

def source (s : ℝ) (f : X → ℝ) (x : X) := (contractedRiesz s f x).re

theorem source_cont (hs : 0 < s) (hl : s < 1) (hd : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : Continuous (source s f) :=
  (contraction_int hs hl hd hc).2.1.re

theorem source_eq (hs : 0 < s) (hl : s < 1) (hd : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (U : Fin n → Field n)
    (he : ∀ i, (U i : X → ℝ) =ᵐ[volume] partialRiesz s f i) :
    source s f =ᵐ[volume] fun x => ∑ i, R i (U i) x := by
  filter_upwards [ae_all_iff.mpr (fun i => component_inv hs hl hd hc i (he i))] with x hx
  simp only [source,contractedRiesz,hx,Complex.re_sum,Complex.ofReal_re]

theorem real_reconstruction (hs : 0 < s) (hl : s < 1) (hd : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : X) :
    Integrable (fun z => kernelI s z * source s f (x-z)) ∧
    (∫ z, kernelI s z * source s f (x-z)) = f x := by
  obtain ⟨hi,he⟩ := (reconstruction hs hl hd hc).2.2 x
  have h := congrArg Complex.re he
  have hh := (integral_re hi).trans h
  exact ⟨by simpa [source,RCLike.re_eq_complex_re] using hi.re,
    by simpa [source,RCLike.re_eq_complex_re] using hh⟩

end NonLocalLib.Application.C9.Embedding
