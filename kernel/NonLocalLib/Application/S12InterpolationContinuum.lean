module

public import NonLocalLib.Application.S12InterpolationSymmetry
public import NonLocalLib.Application.S12RadialMoments
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Angular moments and symmetry of the continuum operator

The density is radial and nonnegative, supported on the
physical Euclidean ball, with the second moment of (4).
The covariance and the full fourth-order tensor are
consequences of this normalization.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

open scoped NNReal

variable {δ : ℝ} {ρ : ℝ → ℝ≥0}

omit [DecidableEq ι] in
theorem length_neg (s : ι → ℝ) : lengthSq (-s) = lengthSq s := by
  simp [lengthSq]

omit [DecidableEq ι] in
theorem length_sqrt (s : ι → ℝ) : ‖s‖ ≤ Real.sqrt (lengthSq s) := by
  simpa using Real.sqrt_le_sqrt (length_dom s)

theorem horizon_measurable (ι : Type*) [Fintype ι] (δ : ℝ) :
    MeasurableSet (horizon ι δ) := by
  unfold horizon lengthSq
  exact measurableSet_lt (by fun_prop) measurable_const

omit [DecidableEq ι] in
theorem continuum_near (ρ : ℝ → ℝ≥0) (δ : ℝ) :
    ∀ᵐ s ∂continuum ι δ ρ, ‖s‖ ≤ δ := by
  unfold continuum
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem (horizon_measurable ι δ)] with s hs
  exact (length_sqrt s).trans (le_of_lt hs)

omit [DecidableEq ι] in
theorem continuum_flip (hρ : Measurable ρ) (f : ScalarMap ι) (δ : ℝ) :
    (∫ s, f (-s) ∂continuum ι δ ρ) = ∫ s, f s ∂continuum ι δ ρ := by
  have h := horizon_measurable ι δ
  let g := (horizon ι δ).indicator (fun s => (ρ (Real.sqrt (lengthSq s)) : ℝ)*f s)
  rw [radial_formula hρ,radial_formula hρ,← integral_indicator h,← integral_indicator h]
  change _ = ∫ s, g s
  rw [← integral_neg_eq_self g (volume : Measure (ι → ℝ))]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : Real.sqrt (lengthSq s) < δ <;> simp [g,indicator,horizon,length_neg,hs]

theorem radial_bonds [Nonempty ι] (hd : 0 < δ) (hρ : Measurable ρ)
    (eq : (∫ s in horizon ι δ, (ρ (Real.sqrt (lengthSq s)) : ℝ)*lengthSq s) = dim ι) :
    SymmetricBonds (continuum ι δ ρ) δ :=
  ⟨continuum_moment hρ eq,continuum_near _ _,fun f => continuum_flip hρ f δ,
    continuum_second hd hρ eq⟩

theorem radial_angular [Nonempty ι] (hd : 0 < δ) (hρ : Measurable ρ)
    (eq : (∫ s in horizon ι δ, (ρ (Real.sqrt (lengthSq s)) : ℝ)*lengthSq s) = dim ι) :
    Angular (continuum ι δ ρ) :=
  continuum_fourth hd hρ eq

#print axioms radial_bonds
#print axioms radial_angular

end NonLocalLib.Application.S12.Interpolation
