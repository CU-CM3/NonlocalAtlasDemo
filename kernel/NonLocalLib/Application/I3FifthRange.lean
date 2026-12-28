module

public import NonLocalLib.Application.I3FifthObservation
public import NonLocalLib.Kernel.SobolevPoisson
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Interior density for a fixed exterior patch

Use the adjoint of the bounded solution operator. Injectivity of the
exterior observation forces its value on an annihilator to vanish.
Test the resulting physical L² functional inside the open set.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Application.I3.Exterior
open NonLocalLib.Kernel RadialDerivative FractionalObservation Moment

variable {n : ℕ} {s : ℝ}
local notation "X" => Space n
variable {U W : Set (Space n)}

theorem annihilator [NeZero n] {Q : Data (Space n) →L[ℂ] Data (Space n)}
    (b : Function.Bijective (dirichlet s U Q)) (hs : 0 < s) (hs' : s < 1)
    (hU : IsOpen U) (hW : IsOpen W) (hne : W.Nonempty) (hd : Disjoint U W)
    (y : Data X) (hy : ∀ f : space s W, inner ℂ (restrictField s U (extension W b f)) y = 0) :
    ∀ᵐ x, x ∈ U → y x = 0 := by
  let w := ContinuousLinearMap.adjoint (response b) y
  have hz (f : space s W) : inner ℂ f (fromTrial s U W w) = 0 := by
    rw [← exterior_pair hs.le hU.measurableSet hW.measurableSet hd Q]
    have he := hy f
    rw [restrict_extension b hs.le hU.measurableSet hW.measurableSet hd,
      inner_neg_left,neg_eq_zero] at he
    exact (ContinuousLinearMap.adjoint_inner_right _ _ _).trans he
  have hw : w = 0 := by
    apply injective hs hs' hW hne hd
    rw [map_zero]
    exact inner_self_eq_zero.mp (hz _)
  apply interior_test hs.le hU
  intro v
  rw [← response_of_trial b,← ContinuousLinearMap.adjoint_inner_right]
  exact (congrArg (fun z => inner ℂ (interior s U Q v) z) hw).trans (inner_zero_right _)

theorem density [NeZero n] {Q : Data (Space n) →L[ℂ] Data (Space n)}
    (b : Function.Bijective (dirichlet s U Q)) (hs : 0 < s) (hs' : s < 1)
    (hU : IsOpen U) (hW : IsOpen W) (hne : W.Nonempty) (hd : Disjoint U W)
    (x : Data X) (hx : ∀ᵐ z, z ∉ U → x z = 0) :
    x ∈ closure (range fun f : space s W => restrictField s U (extension W b f)) := by
  let L := (restrictField s U).comp (extension W b)
  change x ∈ closure (LinearMap.range L.toLinearMap : Set (Data X))
  rw [← Submodule.topologicalClosure_coe,← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  have h := annihilator b hs hs' hU hW hne hd y fun f =>
    (Submodule.mem_orthogonal _ _).mp hy _ ⟨f,rfl⟩
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [h,hx] with z h₁ h₂
  change inner ℂ (y z) (x z) = 0
  by_cases hz : z ∈ U
  · rw [h₁ hz,inner_zero_left]
  rw [h₂ hz,inner_zero_right]

#print axioms annihilator
#print axioms density

end NonLocalLib.Application.I3.Exterior
