module

public import NonLocalLib.Application.A7FifthNeumann
public import NonLocalLib.Application.A7FifthPart
public import NonLocalLib.Application.A7FifthSymbol
public import NonLocalLib.Kernel.BoundedJumps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Integrability of the killed energy on the entire space

Extend the L² datum by zero to both endpoints. Unit row integrals
control the two end squares, hence also the crossed term.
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

theorem extension_weight (hJ : Continuous J) (h : Law J)
    {f : X → ℝ} (hf : MemLp f 2 volume) :
    Integrable (Function.uncurry (weighted (fun x y => J (x-y)) f f))
      (volume.prod volume) := by
  have hm : StronglyMeasurable (Function.uncurry (fun x y => J (x-y))) :=
    (hJ.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable
  have hr : ∀ x, net volume (fun x y => J (x-y)) x ≤ 1 := by
    intro x
    unfold net
    rw [integral_sub_left_eq_self,h.unit]
  have hx := JumpSpace.weighted_endpoint hm (fun x y => h.nonneg _)
    (fun x => h.integrable.comp_sub_left x) hr hf.integrable_sq
  have hf₁ := hf.aestronglyMeasurable.comp_fst (ν:=(volume : Measure X))
  have hf₂ := hf.aestronglyMeasurable.comp_snd (μ:=(volume : Measure X))
  refine ((hx.add hx.swap).const_mul 2).mono' ?_ ?_
  · exact hf₁.mul (hm.aestronglyMeasurable.mul (hf₁.sub hf₂))
  filter_upwards with z
  obtain ⟨x,y⟩ := z
  change ‖f x * (J (x-y) * (f x-f y))‖ ≤ 2 * (J (x-y) * f x ^ 2 + J (y-x) * f y ^ 2)
  rw [← neg_sub x y,h.even,Real.norm_eq_abs,abs_le]
  have hp := h.nonneg (x-y)
  constructor
  · nlinarith only [mul_nonneg hp (sq_nonneg (f x)),mul_nonneg hp (sq_nonneg (f y)),
      mul_nonneg hp (sq_nonneg (f x-f y))]
  · nlinarith only [mul_nonneg hp (sq_nonneg (f x)),mul_nonneg hp (sq_nonneg (f y)),
      mul_nonneg hp (sq_nonneg (f x+f y))]

theorem whole_pairing (hU : IsOpen U) (hJ : Continuous J) (h : Law J)
    (u : SquareData U) :
    dirichlet volume (fun x y => J (x-y)) (U.indicator (⇑u)) (U.indicator (⇑u)) =
      ∫ x in U, u x * net volume (bond (fun x y => J (x-y)) (U.indicator (⇑u))) x := by
  have hi := (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr (Lp.memLp u)
  rw [← pairing (fun x y => by rw [← neg_sub x y,h.even]) (extension_weight hJ h hi),
    ← integral_indicator hU.measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ U <;> simp only [hx,indicator_of_mem,indicator_of_notMem,zero_mul,not_false_eq_true]

#print axioms whole_pairing

end NonLocalLib.Application.A7.Fifth
