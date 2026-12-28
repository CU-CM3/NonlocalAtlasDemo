module

public import NonLocalLib.Application.P18SectionsSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time measurability of the spatial integral of squared approximate gradients
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.Sections
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
variable {D : Set Plane} {T t r : ℝ} {x : Plane}

variable {u : ℝ → State} {f : State} {d v z w : Plane} {a b : ℝ}

def gradientEnergy (D : Set Plane) (V : Plane → Plane) :=
  ∫⁻ x in D, ENNReal.ofReal (‖V x‖^2)

def tested (u : ℝ → State) (n : ℕ) (z : ℝ × Plane) :=
  ENNReal.ofReal ((delta (u z.1) z.2 (axes 0) (radius n) / (4*radius n))^2 +
    (delta (u z.1) z.2 (axes 1) (radius n) / (4*radius n))^2)

theorem readings (hu : Continuous u) (n : ℕ) : Measurable (tested u n) :=
  ((((delta_cont hu (axes 0) (radius n)).div_const _).pow 2).add
    (((delta_cont hu (axes 1) (radius n)).div_const _).pow 2)).measurable.ennreal_ofReal

theorem recovered {V : Plane → Plane} (hf : ∀ᵐ x ∂volume.restrict D,
    firstOrder (u t) x (V x)) :
    gradientEnergy D V = ∫⁻ x in D, liminf (fun n => tested u n (t,x)) atTop := by
  apply lintegral_congr_ae
  filter_upwards [hf] with x hx
  exact (ENNReal.tendsto_ofReal hx.energy).liminf_eq.symm

theorem measurable_bulk (hu : ContinuousOn u (Icc 0 T)) (ht : 0 ≤ T)
    {V : ℝ → Plane → Plane} (hv : ∀ t ∈ Icc 0 T,
      ∀ᵐ x ∂volume.restrict D, firstOrder (u t) x (V t x)) :
    Measurable ((Icc 0 T).indicator fun t => gradientEnergy D (V t)) := by
  let U := freeze u T
  let L : ℝ → Plane → ℝ≥0∞ := fun t x => liminf (fun n => tested U n (t,x)) atTop
  have hL : Measurable (Function.uncurry L) :=
    Measurable.liminf (f := tested U) (readings (frozen hu ht))
  have he : (Icc 0 T).indicator (fun t => gradientEnergy D (V t)) =
      (Icc 0 T).indicator (fun t => ∫⁻ x in D, L t x) := by
    apply indicator_congr
    intro t hx
    apply recovered (u := U) (t := t)
    unfold U
    rw [freeze_eq u hx]
    exact hv t hx
  rw [he]
  exact (hL.lintegral_prod_right (ν := volume.restrict D)).indicator measurableSet_Icc

#print axioms measurable_bulk

end NonLocalLib.Application.P18.Sections
