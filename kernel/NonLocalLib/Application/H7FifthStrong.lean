module

public import NonLocalLib.Application.H7FifthKernelFormula

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The explicit graph of the Dirichlet Riemann–Liouville operator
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
variable {Z : Coordinates H E}
open Slide
variable [CompleteSpace H] {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e k : H}
  {m' : X →ₗ[ℝ] X} {M : Direction i m'}
variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p q a₀ b₀ r₀ : ℝ}
namespace Interval
namespace Physical


/-- The operator is the negative left derivative. Its inverse therefore
uses the negative of the unrestricted source in the domain formula. -/
def EllipticGraph (β : ℝ) (v f : Pivot) :=
  ∀ᵐ x ∂Slide.segment, v x =
    x^(β-1) * leftIntegral β f 1 - leftIntegral β f x

theorem graph_unique {v w f : Pivot}
    (hv : EllipticGraph p v f) (hw : EllipticGraph p w f) : v = w :=
  Lp.ext ((hv.and hw).mono fun _ hx => hx.1.trans hx.2.symm)

theorem explicit_graph (hp : 0 < p) (f k : Pivot)
    (hk : forward.potential 1 k = forward.potential p unit) :
    EllipticGraph (p+1)
      (forward.potential 1 ((Real.Gamma p)⁻¹ • Power.adjusted forward p unit k f)) f := by
  have he : forward.potential 1 ((Real.Gamma p)⁻¹ • Power.adjusted forward p unit k f) =
      (Real.Gamma p)⁻¹ • (rawIntegral (p+1) f 1 • forward.potential p unit -
        (1/p) • forward.potential (p+1) f) := by
    change forward.op one_pos _ = _
    rw [map_smul,Power.adjusted,map_sub,map_smul,op_eq,op_eq,hk,forward.compose one_pos hp,
      coefficient_formula hp,beta_one hp,add_comm 1 p]
  rw [he]
  let u := forward.potential p unit
  let w := forward.potential (p+1) f
  let c := rawIntegral (p+1) f 1
  unfold EllipticGraph
  filter_upwards [Lp.coeFn_smul (Real.Gamma p)⁻¹ (c • u - (1/p) • w),
    Lp.coeFn_sub (c • u) ((1/p) • w),Lp.coeFn_smul c u,Lp.coeFn_smul (1/p) w,
    left_one hp,left_value (add_pos hp one_pos) f] with x h₀ h₁ h₂ h₃ h₄ h₅
  change ((Real.Gamma p)⁻¹ • (c • u - (1/p) • w)) x = _
  change u x = _ at h₄
  change w x = _ at h₅
  rw [h₀,Pi.smul_apply,h₁,Pi.sub_apply,h₂,h₃,Pi.smul_apply,Pi.smul_apply,h₄,h₅,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,add_sub_cancel_right,leftIntegral,leftIntegral,
    Real.Gamma_add_one hp.ne']
  unfold c
  have h := Real.Gamma_pos_of_pos hp
  field_simp

#print axioms explicit_graph

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
