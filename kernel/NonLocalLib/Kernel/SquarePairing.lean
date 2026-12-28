module

public import NonLocalLib.Kernel.SquareRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Pair form of a bounded conservative generator

All pairings below are integrable on the finite product. In particular
the L² differential equation gives the exact half-energy, with no
assumption of a strictly positive gap.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Function
open scoped Topology ENNReal RealInnerProductSpace
namespace NonLocalLib.Kernel.Jump.Square
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

open Interaction Interaction.Scalar

theorem weight (a : Rate X) (u : Lp ℝ 2 μ) :
    Integrable (uncurry (weighted a.k (⇑u) (⇑u))) (μ.prod μ) := by
  have hi := memLp_one_iff_integrable.mp (in_one u)
  have hs := (Lp.memLp u).integrable_mul (Lp.memLp u)
  have hw := ((hs.comp_fst μ).sub (hi.mul_prod hi)).bdd_mul
    a.measurable.aestronglyMeasurable (Eventually.of_forall fun z => a.bound z.1 z.2)
  apply hw.congr
  filter_upwards with z
  obtain ⟨x,y⟩ := z
  simp only [uncurry_apply_pair,weighted,bond,Pi.sub_apply,Pi.mul_apply]
  ring

theorem negative_form (a : Rate X) (hs : ∀ x y, a.k x y = a.k y x) (u v : Lp ℝ 2 μ)
    (hv : ∀ᵐ x ∂μ, v x = ∫ y, transfer a a (⇑u) x y ∂μ) :
    -⟪u,v⟫ = dirichlet μ a.k (⇑u) (⇑u) := by
  rw [← pairing (fun x y => hs y x) (weight a u),L2.inner_def,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [Real.inner_apply,hx,← mul_neg,← integral_neg,net]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [transfer,bond]
  ring

#print axioms negative_form

end NonLocalLib.Kernel.Jump.Square
