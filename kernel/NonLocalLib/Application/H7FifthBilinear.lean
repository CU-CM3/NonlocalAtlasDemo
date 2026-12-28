module

public import NonLocalLib.Application.H7FifthSchur

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Identifying the symmetric kernel with a one-sided energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H9Continue
open NonLocalLib.Kernel.SectorIntegral
open Direction Power UnitGrid
open NonLocalLib.Application.H7Continue (b)
variable {X H Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
  {B s c F : ℝ} {m : X →ₗ[ℝ] X}
variable {Z : Coordinates H E} {P : Response a i V}
open Slide
variable [CompleteSpace H] {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e k : H}
  {m' : X →ₗ[ℝ] X} {M : Direction i m'}
variable {N : ℕ} {h : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p q a₀ b₀ r₀ : ℝ}


namespace Energy

def mixed (p : ℝ) (u : Pivot) (z : ℝ × ℝ) := lag p z.1 z.2 * u z.1 * u z.2

theorem mixed_int (hp : 0 < p) (u : Pivot) : Integrable (mixed p u) squareMeasure := by
  have hu := (Lp.stronglyMeasurable u).measurable
  have hm : Measurable (mixed p u) := by
    refine Measurable.mul (Measurable.mul ?_ (hu.comp measurable_fst)) (hu.comp measurable_snd)
    unfold lag
    apply Measurable.ite (measurableSet_lt measurable_snd measurable_fst) _ measurable_const
    fun_prop
  have hi := pair_square hp u
  apply Integrable.mono' (hi.add hi.swap) hm.aestronglyMeasurable
  filter_upwards with z
  change ‖lag p z.1 z.2 * u z.1 * u z.2‖ ≤
    pairLag p z * u z.1 ^ 2 + pairLag p z.swap * u z.2 ^ 2
  rw [pair_sym,← mul_add,norm_mul,norm_mul,Real.norm_of_nonneg (lag_nonneg _ _ _),mul_assoc]
  apply mul_le_mul (le_add_of_nonneg_right (lag_nonneg _ _ _)) _ (by positivity) (pair_nn p z)
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  nlinarith [sq_nonneg (|u z.1|-|u z.2|),sq_nonneg (u z.1),sq_nonneg (u z.2),
    sq_abs (u z.1),sq_abs (u z.2)]

theorem read (A : Reading L M e) (hp : 0 < p) (u : H) :
    ∀ᵐ x ∂Slide.segment,
      A.J (L.S.potential p u) x = ∫ y, lag p x y * A.J u y ∂Slide.segment := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,A.read_potential hp u] with x hx he
  rw [lag_apply p _ hx,he,Reading.section_formula _ _ hx]

theorem mixed_value (A : Reading L M e) (hp : 0 < p) (u : H) :
    (∫ z, mixed p (A.J u) z ∂squareMeasure) = ⟪L.S.potential p u,u⟫ := by
  rw [integral_prod _ (mixed_int hp (A.J u)),← A.J.inner_map_map,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [read A hp u] with x hx
  rw [Real.inner_apply,hx,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  simp only [mixed]
  ring

def symmetric (p : ℝ) (u : Pivot) (z : ℝ × ℝ) := pairLag p z * (u z.1 * u z.2)

theorem sym_mixed (p : ℝ) (u : Pivot) :
    symmetric p u = fun z => mixed p u z + mixed p u z.swap := by
  funext z
  simp only [symmetric,pairLag,mixed,Prod.fst_swap,Prod.snd_swap]
  ring

theorem sym_int (hp : 0 < p) (u : Pivot) : Integrable (symmetric p u) squareMeasure := by
  rw [sym_mixed]
  exact (mixed_int hp u).add (mixed_int hp u).swap

theorem sym_value (A : Reading L M e) (hp : 0 < p) (u : H) :
    (∫ z, symmetric p (A.J u) z ∂squareMeasure) = 2*⟪L.S.potential p u,u⟫ := by
  have hi := mixed_int hp (A.J u)
  have hj : Integrable (fun z => mixed p (A.J u) z.swap) squareMeasure := hi.swap
  rw [sym_mixed,integral_add hi hj,integral_prod_swap,mixed_value A hp,two_mul]

#print axioms sym_value

end Energy

end NonLocalLib.Application.H7.Fifth
