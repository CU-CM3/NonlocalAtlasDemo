module

public import NonLocalLib.Application.H3FifthPairing
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Integrability of the spatial convolution defining the forward semigroup
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Kinetic
variable {g : ℝ → ℝ} {κ a y : ℝ} {z : ℂ}

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {p : ℝ → X → ℝ} {φ : X → ℂ}
variable [AddCommGroup X] [MeasurableAdd₂ X] [MeasurableNeg X] [μ.IsAddRightInvariant]
    {k : X →+ ℝ} {f : X → ℝ}

/-- Positive-time action of the spatial semigroup in Theorem 5.1. -/
def forward (μ : Measure X) (p : ℝ → X → ℝ) (f : X → ℝ) (r : ℝ) (x : X) :=
  ∫ y, f (x-y)*p r y ∂μ

def lifted (v f : X → ℝ) (x y : X) := f (x-y)*v y

theorem lifted_integrable {v : X → ℝ} (hv : Measurable v) (hi : Integrable v μ)
    (hf : Measurable f) (hj : Integrable f μ) :
    Integrable (Function.uncurry (lifted v f)) (μ.prod μ) := by
  have hm : Measurable (Function.uncurry (lifted v f)) := by
    unfold Function.uncurry lifted
    fun_prop
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun y => (hj.comp_sub_right y).mul_const (v y),?_⟩
  apply (hi.norm.const_mul (∫ x, ‖f x‖ ∂μ)).congr
  filter_upwards with y
  simp only [Function.uncurry_apply_pair,lifted,norm_mul,integral_mul_const]
  rw [integral_sub_right_eq_self (fun x => ‖f x‖)]

omit [SFinite μ] [MeasurableAdd₂ X] [MeasurableNeg X] [μ.IsAddRightInvariant] [AddCommGroup X] in
theorem Densities.density_measurable (d : Densities μ p) (h : Stable g β κ) (t : ℝ) :
    Measurable (density g β p t) := by
  have hg := h.measurable
  have hm : Measurable (fun a : ℝ × X => mixing g β a.1 t) := by
    unfold mixing rootTime
    fun_prop
  have hm' : Measurable (Function.uncurry (joint g β p t)) := hm.mul d.measurable
  exact (hm'.stronglyMeasurable.integral_prod_left (μ := ray)).measurable

#print axioms lifted_integrable

end Kinetic

end NonLocalLib.Application.H3Fifth
