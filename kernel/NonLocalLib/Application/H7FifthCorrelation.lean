module

public import NonLocalLib.Application.H7FifthTonelli

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The one-sided potential square is controlled by the symmetric energy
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

def fieldNorm (q : ℝ) (u : Pivot) (x : ℝ) := (∫ y, lag q x y * u y ∂Slide.segment)^2

theorem field_square (q : ℝ) (u : Pivot) (x : ℝ) :
    (∫ z, triple q u z x ∂squareMeasure) = fieldNorm q u x := by
  rw [fieldNorm,sq]
  exact integral_prod_mul (μ := Slide.segment) (ν := Slide.segment)
    (fun y => lag q x y * u y) (fun y => lag q x y * u y)

theorem field_int (hq : q ∈ Ioo (0:ℝ) (1/2)) (u : Pivot) :
    Integrable (fieldNorm q u) :=
  (triple_int hq u).integral_prod_right.congr (Eventually.of_forall (field_square q u))

theorem field_value (A : Reading L M e) (hq : q ∈ Ioo (0:ℝ) (1/2)) (u : H) :
    (∫ x, fieldNorm q (A.J u) x) = cost q * (2 * ⟪L.S.potential (2*q) u,u⟫) := by
  have he := integral_integral_swap (triple_int hq (A.J u))
  have hr : (∫ z, ∫ x, triple q (A.J u) z x ∂volume ∂squareMeasure) =
      cost q * (2 * ⟪L.S.potential (2*q) u,u⟫) := by
    rw [← sym_value A (mul_pos two_pos hq.1),← integral_const_mul]
    exact integral_congr_ae (off_diagonal.mono fun _ h => triple_value _ _ h)
  rw [hr] at he
  exact (integral_congr_ae (Eventually.of_forall fun x => (field_square q (A.J u) x).symm)).trans he.symm

-- claim: H7-t4-1@1
/-- The full-line square gives an explicit lower bound on the one-sided
energy. The integrals and the off-diagonal correlation are proved here. -/
theorem potential_energy (A : Reading L M e) (hq : q ∈ Ioo (0:ℝ) (1/2)) (u : H) :
    ‖L.S.potential q u‖^2 ≤ cost q * (2 * ⟪L.S.potential (2*q) u,u⟫) := by
  rw [← field_value A hq,← A.J.norm_map,square]
  have hv : (∫ x, A.J (L.S.potential q u) x ^ 2 ∂Slide.segment) =
      ∫ x, fieldNorm q (A.J u) x ∂Slide.segment := by
    apply integral_congr_ae
    filter_upwards [read A hq.1 u] with x hx
    rw [hx,fieldNorm]
  rw [hv]
  exact setIntegral_le_integral (field_int hq (A.J u)) (Eventually.of_forall fun _ => sq_nonneg _)

#print axioms field_value
#print axioms potential_energy

end Energy

end NonLocalLib.Application.H7.Fifth
