module

public import NonLocalLib.Application.N9ProjectionDerivative
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N9 · Lifting smooth test derivatives to the periodic cell

Du and Tian, arXiv:1805.08261v2 (2019), Corollary 8 on pp. 11–12.
https://arxiv.org/pdf/1805.08261v2

Every smooth scalar test defined by periodic lifting admits continuous
physical coordinate derivatives. Coordinate derivatives descend through
the torus quotient by uniqueness of differentiation.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.N9.LocalLimit
open MeasureTheory Set Real Filter Topology UnitAddTorus
open scoped ComplexConjugate

local instance testHaar : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

def wrap (x : Fin d → ℝ) : Torus d := fun i => (x i : UnitAddCircle)

lemma wrap_quotient : IsQuotientMap (wrap (d := d)) := by
  let f (_ : Fin d) (x : ℝ) := (x : UnitAddCircle)
  have h (i : Fin d) : IsQuotientMap (f i) :=
    QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))
  have ho (i : Fin d) : IsOpenMap (f i) := QuotientAddGroup.isOpenMap_coe
  change IsQuotientMap (Pi.map f)
  apply (IsOpenMap.piMap ho (Filter.Eventually.of_forall fun i => (h i).surjective)).isQuotientMap
  · exact continuous_pi fun i => (h i).continuous.comp (continuous_apply i)
  · intro y
    choose x hx using fun i => (h i).surjective (y i)
    exact ⟨x,funext hx⟩

def baseDirection (j : Fin d) : Fin d → ℝ := fun i => if i = j then 1/(2*π) else 0

lemma wrap_line (x : Fin d → ℝ) (j : Fin d) (s : ℝ) :
    wrap (x + s • baseDirection j) = wrap x + axis j s := by
  funext i
  simp only [wrap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, axis, baseDirection]
  split
  · simp only [← QuotientAddGroup.mk_add, mul_one_div]
  · simp

def coordinateDerivative (φ : Test d) (j : Fin d) (x : Torus d) : ℂ :=
  deriv (fun s => φ (x + axis j s)) 0

lemma line_derivative {φ : Test d} (h : Smooth φ) (j : Fin d) (x : Fin d → ℝ) (s : ℝ) :
    HasDerivAt (fun t => φ (wrap x + axis j t))
      (fderiv ℝ (φ ∘ wrap) (x + s • baseDirection j) (baseDirection j)) s := by
  unfold Smooth at h
  have hh : Differentiable ℝ (φ ∘ wrap) := h.differentiable (by simp)
  have hline : HasDerivAt (fun t : ℝ => x + t • baseDirection j) (baseDirection j) s := by
    simpa using ((hasDerivAt_id' s).smul_const (baseDirection j)).const_add x
  have hd := (hh (x + s • baseDirection j)).hasFDerivAt.comp_hasDerivAt s hline
  have e : (φ ∘ wrap) ∘ (fun t : ℝ => x + t • baseDirection j) =
      fun t => φ (wrap x + axis j t) := by funext; simp [wrap_line]
  rw [e] at hd
  exact hd

lemma coordinate_lift {φ : Test d} (h : Smooth φ) (j : Fin d) (x : Fin d → ℝ) :
    coordinateDerivative φ j (wrap x) = fderiv ℝ (φ ∘ wrap) x (baseDirection j) := by
  simpa only [coordinateDerivative,zero_smul,add_zero] using (line_derivative h j x 0).deriv

lemma Smooth.has_derivative {φ : Test d} (h : Smooth φ) :
    ∃ G : TestField d, Derivative φ G := by
  have hc (j : Fin d) : Continuous (coordinateDerivative φ j) := by
    rw [wrap_quotient.continuous_iff]
    have e : coordinateDerivative φ j ∘ wrap =
        fun x => fderiv ℝ (φ ∘ wrap) x (baseDirection j) := funext (coordinate_lift h j)
    rw [e]
    unfold Smooth at h
    have h1 : Continuous (fderiv ℝ (φ ∘ wrap)) := h.continuous_fderiv (by simp)
    exact h1.clm_apply continuous_const
  refine ⟨fun j => ⟨_,hc j⟩,?_⟩
  intro j y s
  obtain ⟨x,rfl⟩ := wrap_quotient.surjective y
  change HasDerivAt _ (coordinateDerivative φ j (wrap x + axis j s)) _
  rw [← wrap_line,coordinate_lift h]
  exact line_derivative h j x s

#print axioms Smooth.has_derivative

end NonLocalLib.Application.N9.LocalLimit
