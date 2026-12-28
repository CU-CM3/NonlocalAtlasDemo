module

public import NonLocalLib.Application.A7FifthWhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Rayleigh quotient of the zero extension

For the Dirichlet flow the lost mass is one. Use (4) with both
endpoints in the whole space, including the exterior interaction.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup
namespace NonLocalLib.Application.A7.Fifth

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {U : Set X} {J : X → ℝ}
open Jump.Square
open scoped RealInnerProductSpace

open Interaction Interaction.Scalar

def firstValue (J : X → ℝ) (U : Set X) :=
  sInf {s | ∃ u : SquareData U, u ≠ 0 ∧ s =
    dirichlet volume (fun x y => J (x-y)) (U.indicator (⇑u)) (U.indicator (⇑u)) / ‖u‖ ^ 2}

theorem exterior_rate (hU : IsOpen U) (hb : Bornology.IsBounded U) (h : Law J)
    (a : Jump.Rate X) (ha : ∀ x ∈ U, ∀ y ∈ U, a.k x y = J (x-y))
    (u : SquareData U) {x : X} (hx : x ∈ U) :
    net volume (bond (fun x y => J (x-y)) (U.indicator (⇑u))) x =
      u x - ∫ y in U, a.k x y * u y := by
  let _ := finite_volume hb
  have he : (fun y => J (x-y) * U.indicator (⇑u) y) =
      U.indicator (fun y => a.k x y * u y) := by
    funext y
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy,indicator_of_mem hy,ha x hx y hy]
    simp [hy]
  have hk : Measurable (a.k x) := a.measurable.comp (measurable_const.prodMk measurable_id)
  have hg : Integrable (fun y => J (x-y) * U.indicator (⇑u) y) := by
    rw [he,integrable_indicator_iff hU.measurableSet]
    exact (memLp_one_iff_integrable.mp (in_one u)).bdd_mul hk.aestronglyMeasurable
      (Eventually.of_forall (a.bound x))
  simp only [net,bond,indicator_of_mem hx,mul_sub]
  rw [integral_sub ((h.integrable.comp_sub_left x).mul_const _) hg,integral_mul_const,
    integral_sub_left_eq_self,h.unit,one_mul,he,integral_indicator hU.measurableSet]

theorem first_value_eq (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hJ : Continuous J) (h : Law J)
    (a : Jump.Rate X) (ha : ∀ x ∈ U, ∀ y ∈ U, a.k x y = J (x-y))
    (B : SquareData U →L[ℝ] SquareData U)
    (hB : ∀ u, ∀ᵐ x ∂volume.restrict U, B u x = (∫ y in U, a.k x y * u y) - u x) :
    RayleighFlow.bottom B (fun _ => True) = firstValue J U := by
  have he : ∀ u : SquareData U, -⟪u,B u⟫ =
      dirichlet volume (fun x y => J (x-y)) (U.indicator (⇑u)) (U.indicator (⇑u)) := by
    intro u
    rw [whole_pairing hU hJ h,L2.inner_def,← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.measurableSet,hB u] with x hx hv
    rw [Real.inner_apply,hv,exterior_rate hU hb h a ha u hx]
    ring
  unfold RayleighFlow.bottom RayleighFlow.ratios firstValue
  simp only [he,true_and]

#print axioms first_value_eq

end NonLocalLib.Application.A7.Fifth
