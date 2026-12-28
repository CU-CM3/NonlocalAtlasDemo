module

public import NonLocalLib.Application.H7FifthBilinear

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The three-variable Fubini justification including the diagonal singularity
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

def triple (q : ℝ) (u : Pivot) (z : ℝ × ℝ) (x : ℝ) :=
  (lag q x z.1 * u z.1) * (lag q x z.2 * u z.2)

theorem triple_meas (q : ℝ) (u : Pivot) : Measurable (Function.uncurry (triple q u)) := by
  have hu := (Lp.stronglyMeasurable u).measurable
  have hl : Measurable (Function.uncurry (lag q)) := by
    change Measurable (fun z : ℝ × ℝ => if z.2 < z.1 then (z.1-z.2)^(q-1) else 0)
    apply Measurable.ite (measurableSet_lt measurable_snd measurable_fst) _ measurable_const
    fun_prop
  have h₁ : Measurable (fun z : (ℝ × ℝ) × ℝ => z.1.1) := measurable_fst.comp measurable_fst
  have h₂ : Measurable (fun z : (ℝ × ℝ) × ℝ => z.1.2) := measurable_snd.comp measurable_fst
  exact ((hl.comp (measurable_snd.prodMk h₁)).mul (hu.comp h₁)).mul
    ((hl.comp (measurable_snd.prodMk h₂)).mul (hu.comp h₂))

theorem off_diagonal : ∀ᵐ z ∂squareMeasure, z.1 ≠ z.2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  filter_upwards with x
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp

theorem triple_const (q : ℝ) (u : Pivot) (z : ℝ × ℝ) :
    triple q u z = fun x => (lag q x z.1 * lag q x z.2) * (u z.1 * u z.2) := by
  funext x
  rw [triple]
  ring

theorem triple_value (q : ℝ) (u : Pivot) {z : ℝ × ℝ} (h : z.1 ≠ z.2) :
    (∫ x, triple q u z x) = cost q * symmetric (2*q) u z := by
  rw [triple_const,integral_mul_const,overlap q h,symmetric,pairLag,mul_assoc]

theorem triple_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (u : Pivot) :
    Integrable (Function.uncurry (triple q u)) (squareMeasure.prod volume) := by
  apply (integrable_prod_iff (triple_meas q u).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [off_diagonal] with z hz
    change Integrable (triple q u z)
    rw [triple_const]
    exact (overlap_int hq hz).mul_const _
  refine ((sym_int (mul_pos two_pos hq.1) u).const_mul (cost q)).norm.congr ?_
  filter_upwards [off_diagonal] with z hz
  change ‖cost q * symmetric (2*q) u z‖ = ∫ x, ‖triple q u z x‖
  rw [← triple_value q u hz,triple_const,integral_mul_const,norm_mul]
  have hn : ∀ x, 0 ≤ lag q x z.1 * lag q x z.2 := fun x =>
    mul_nonneg (lag_nonneg _ _ _) (lag_nonneg _ _ _)
  rw [Real.norm_of_nonneg (integral_nonneg hn)]
  simp only [norm_mul,Real.norm_of_nonneg (lag_nonneg _ _ _),integral_mul_const]

#print axioms triple_int

end Energy

end NonLocalLib.Application.H7.Fifth
