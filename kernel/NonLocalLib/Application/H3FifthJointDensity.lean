module

public import NonLocalLib.Application.H3FifthWeight

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Probability mass of the spatial mixture in (4.7)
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

/-- A jointly measurable family of spatial densities, indexed by operational time. -/
structure Densities (μ : Measure X) (p : ℝ → X → ℝ) : Prop where
  measurable : Measurable (Function.uncurry p)
  positive : ∀ y > 0, ∀ x, 0 ≤ p y x
  integrable : ∀ y > 0, Integrable (p y) μ
  mass : ∀ y > 0, (∫ x, p y x ∂μ) = 1

def joint (g : ℝ → ℝ) (β : ℝ) (p : ℝ → X → ℝ) (t y : ℝ) (x : X) :=
  mixing g β y t * p y x

def density (g : ℝ → ℝ) (β : ℝ) (p : ℝ → X → ℝ) (t : ℝ) (x : X) :=
  ∫ y in Ioi (0:ℝ), joint g β p t y x

omit [SFinite μ] in
theorem Densities.slice (d : Densities μ p) (hy : 0 < y) (g : ℝ → ℝ) (β t : ℝ) :
    (∫ x, joint g β p t y x ∂μ) = mixing g β y t := by
  rw [show joint g β p t y = fun x => mixing g β y t * p y x from rfl,
    integral_const_mul,d.mass y hy,mul_one]

theorem Stable.joint_integrable (h : Stable g β κ) (ht : 0 < t) (d : Densities μ p) :
    Integrable (Function.uncurry (joint g β p t)) (ray.prod μ) := by
  have hg := h.measurable
  have hm : Measurable (fun a : ℝ × X => mixing g β a.1 t) := by
    unfold mixing rootTime
    fun_prop
  have hm' : Measurable (Function.uncurry (joint g β p t)) := hm.mul d.measurable
  apply (integrable_prod_iff hm'.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (d.integrable y hy).const_mul (mixing g β y t)
  apply (h.mixing_mass ht).1.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  refine (d.slice hy g β t).symm.trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun x =>
    (Real.norm_of_nonneg (mul_nonneg (h.mixing_nonneg hy ht) (d.positive y hy x))).symm

-- claim: H3-t5-1@1
/-- Journal pp. 633 and 637. Formula (4.7) defines a nonnegative
spatial density of total mass one for each positive physical time.
The spatial measure can in particular be Lebesgue measure on Euclidean space. -/
theorem Stable.density_mass (h : Stable g β κ) (ht : 0 < t) (d : Densities μ p) :
    (∀ x, 0 ≤ density g β p t x) ∧ Integrable (density g β p t) μ ∧
    (∫ x, density g β p t x ∂μ) = 1 := by
  have hi := h.joint_integrable ht d
  refine ⟨fun x => ?_,hi.integral_prod_right,?_⟩
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (h.mixing_nonneg hy ht) (d.positive y hy x)
  refine (integral_integral_swap hi).symm.trans (Eq.trans ?_ (h.mixing_mass ht).2)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact d.slice hy g β t

namespace Stable
#print axioms density_mass
end Stable

end Kinetic

end NonLocalLib.Application.H3Fifth
