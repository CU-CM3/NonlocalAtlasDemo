module

public import NonLocalLib.Application.C9
public import NonLocalLib.Application.C9RoundTwo
public import NonLocalLib.Application.C9SchwartzSymbol
public import NonLocalLib.Application.E6ContinuePackets
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real fields and their complex L² transforms
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n


abbrev Field (n : ℕ) := Lp ℝ 2 (volume : Measure (Space n))
abbrev Spectrum (n : ℕ) := Lp ℂ 2 (volume : Measure (Space n))
abbrev VectorField (n : ℕ) := Lp (Space n) 2 (volume : Measure (Space n))

def embed (n : ℕ) : Field n →L[ℝ] Spectrum n := Complex.ofRealCLM.compLpL 2 volume

def part (n : ℕ) : Spectrum n →L[ℝ] Field n := Complex.reCLM.compLpL 2 volume

def cj (n : ℕ) : Spectrum n →L[ℝ] Spectrum n :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume

def flip (n : ℕ) : Spectrum n →L[ℝ] Spectrum n :=
  (Lp.compMeasurePreservingₗᵢ ℝ Neg.neg (Measure.measurePreserving_neg volume)).toContinuousLinearMap

def wave (n : ℕ) : Spectrum n →L[ℝ] Spectrum n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

def back (n : ℕ) : Spectrum n →L[ℝ] Spectrum n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

def trans (n : ℕ) : Field n →L[ℝ] Spectrum n := wave n ∘L embed n

theorem embed_ae (u : Field n) : ∀ᵐ x ∂volume, embed n u x = (u x:ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL u

theorem part_ae (u : Spectrum n) : ∀ᵐ x ∂volume, part n u x = (u x).re :=
  Complex.reCLM.coeFn_compLpL u

theorem cj_ae (u : Spectrum n) : ∀ᵐ x ∂volume, cj n u x = conj (u x) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL u

theorem flip_ae (u : Spectrum n) : ∀ᵐ x ∂volume, flip n u x = u (-x) :=
  Lp.coeFn_compMeasurePreserving u (Measure.measurePreserving_neg _)

theorem forward (u : Spectrum n) : wave n (back n u) = u :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).apply_symm_apply u

theorem reverse (u : Spectrum n) : back n (wave n u) = u :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).symm_apply_apply u

theorem trans_inj : Function.Injective (trans n) := by
  intro u v h
  have he := congrArg (back n) h
  simp only [trans,ContinuousLinearMap.comp_apply,reverse] at he
  apply Lp.ext
  filter_upwards [embed_ae u,embed_ae v] with x hu hv
  rw [he,hv] at hu
  exact Complex.ofReal_injective hu.symm

end NonLocalLib.Application.C9.Dirichlet
