module

public import NonLocalLib.Kernel.TorusFields
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The only periodic fields of zero gradient are the constants

The constant is fixed by the zero Fourier mode. For the absolute-value
graph this identifies the entire ambiguity of the potential.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.TorusFields

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel.ConservedPhase
open UnitAddTorus

variable {d : ℕ}

def mean (u : Field d) := ∫ x, u x ∂prob d

theorem coef_mean (u : Field d) : coef u 0 = mean u := by
  rw [coef,mFourierBasis_repr,mFourierCoeff,mean,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [complexify_ae u] with x h
  simp [h,mFourier_zero]

theorem mean_const (c : ℝ) : mean (Const (prob d) c) = c := by
  apply Complex.ofReal_injective
  rw [← coef_mean,coef_const,ite_eq_left rfl]

theorem rigidity {u : Field d} (h : (grad d).test u 0) : u = Const (prob d) (mean u) := by
  apply coef_injective
  intro n
  rw [coef_const]
  split_ifs with hn
  · rw [hn,coef_mean]
  obtain ⟨i,hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra! he
    exact hn (funext he)
  have hz : coef (0 : Field d) n = symbol i n * coef u n := h i n
  rw [coef_zero] at hz
  apply (mul_eq_zero.mp hz.symm).resolve_left
  simp [symbol,Real.pi_ne_zero,hi]

theorem same_grad {u v : Field d} {p : Vector d}
    (hu : (grad d).test u p) (hv : (grad d).test v p) :
    u - v = Const (prob d) (mean (u-v)) := by
  have h := (grad d).sub hu hv
  rw [sub_self] at h
  exact rigidity h

end NonLocalLib.Kernel.TorusFields
