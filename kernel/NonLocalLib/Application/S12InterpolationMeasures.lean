module

public import NonLocalLib.Application.S12InterpolationPointwise
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Physical and discrete second moments

The Euclidean horizon and the supplied radial density
give the measure in §2.1. Finite weighted sums in §2.2
are represented by atomic measures. In either case the
positive normalization d implies integrability of the
second moment. The density may have infinite total mass.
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

open scoped ENNReal NNReal

variable {δ : ℝ} {ρ : ℝ → ℝ≥0}

def horizon (ι : Type*) [Fintype ι] (δ : ℝ) :=
  {s : ι → ℝ | Real.sqrt (lengthSq s) < δ}

def continuum (ι : Type*) [Fintype ι] (δ : ℝ) (ρ : ℝ → ℝ≥0) : Measure (ι → ℝ) :=
  (volume.restrict (horizon ι δ)).withDensity
    (fun s => (ρ (Real.sqrt (lengthSq s)) : ℝ≥0∞))

omit [DecidableEq ι] in
theorem positive_moment [Nonempty ι] (eq : (∫ s, lengthSq s ∂ν) = dim ι) : Moment ν := by
  refine ⟨?_,eq⟩
  by_contra b
  have p : 0 < dim ι := by unfold dim; positivity
  rw [integral_undef b] at eq
  exact p.ne eq

omit [DecidableEq ι] in
theorem radial_formula (hρ : Measurable ρ) (f : ScalarMap ι) (δ : ℝ) :
    (∫ s, f s ∂continuum ι δ ρ) =
      ∫ s in horizon ι δ, (ρ (Real.sqrt (lengthSq s)) : ℝ) * f s := by
  have b : Measurable (fun s : ι → ℝ => ρ (Real.sqrt (lengthSq s))) := by
    apply hρ.comp
    unfold lengthSq
    fun_prop
  unfold continuum
  rw [integral_withDensity_eq_integral_smul b]
  rfl

omit [DecidableEq ι] in
theorem continuum_moment [Nonempty ι] (hρ : Measurable ρ)
    (eq : (∫ s in horizon ι δ, (ρ (Real.sqrt (lengthSq s)) : ℝ)*lengthSq s) = dim ι) :
    Moment (continuum ι δ ρ) :=
  positive_moment ((radial_formula hρ lengthSq δ).trans eq)

variable {κ : Type*} [Fintype κ]

def atomic (z : κ → ι → ℝ) (w : κ → ℝ≥0) : Measure (ι → ℝ) :=
  ∑ k, (w k : ℝ≥0∞) • Measure.dirac (z k)

omit [DecidableEq ι] in
theorem atomic_formula (z : κ → ι → ℝ) (w : κ → ℝ≥0) (f : ScalarMap ι) :
    (∫ s, f s ∂atomic z w) = ∑ k, (w k : ℝ)*f (z k) := by
  have b (k : κ) (_ : k ∈ Finset.univ) :
      Integrable f ((w k : ℝ≥0∞) • Measure.dirac (z k)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top
  unfold atomic
  rw [integral_finsetSum_measure b]
  simp only [integral_smul_measure,integral_dirac,ENNReal.coe_toReal,smul_eq_mul]

omit [DecidableEq ι] in
theorem atomic_moment [Nonempty ι] {z : κ → ι → ℝ} {w : κ → ℝ≥0}
    (eq : (∑ k, (w k : ℝ)*lengthSq (z k)) = dim ι) : Moment (atomic z w) :=
  positive_moment ((atomic_formula z w lengthSq).trans eq)

#print axioms continuum_moment
#print axioms atomic_moment

end NonLocalLib.Application.S12.Interpolation
