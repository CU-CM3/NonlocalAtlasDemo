module

public import NonLocalLib.Application.H7FifthDirections

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The weak Riemann–Liouville form with its Gamma normalization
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
namespace Axis
variable (G : Axis H) (hs : s ∈ Ioo (0:ℝ) 1)


def coefficient (s : ℝ) := (Real.Gamma (1-s))⁻¹ ^ 2

theorem coefficient_pos (hs : s < 1) : 0 < coefficient s :=
  pow_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hs))) _

def form : G.domain hs →ₗ[ℝ] G.domain hs →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v =>
    -coefficient s * ⟪(G.left hs).frac hs.2 u,(G.right hs).frac hs.2 v⟫)
    (by intros; rw [map_add,inner_add_left,mul_add])
    (by intros; rw [map_smul,real_inner_smul_left,smul_eq_mul,mul_left_comm])
    (by intros; rw [map_add,inner_add_right,mul_add])
    (by intros; rw [map_smul,real_inner_smul_right,smul_eq_mul,mul_left_comm])

theorem form_eq (u v : G.domain hs) :
    G.form hs u v = -⟪(Real.Gamma (1-s))⁻¹ • G.S.potential (1-s) (G.slope hs u),
      (Real.Gamma (1-s))⁻¹ • G.R.potential (1-s) (-G.slope hs v)⟫ := by
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,← neg_mul]
  rfl

theorem from_reading (hr : 3/4 < s)
    (A : Reading (G.left hs) (G.right hs) G.e) (A' : Reading (G.right hs) (G.left hs) G.e) :
    Estimates (G.form hs) A s :=
  estimates_of_pairing ⟨hr,hs.2⟩ (coefficient_pos hs.2) A A' G.paired
    (G.sign hs) (G.slope_onto hs) (fun _ _ => rfl) (G.norm_eq hs) G.horizontal

#print axioms form_eq
#print axioms from_reading

end Axis

end Interval

end NonLocalLib.Application.H7.Fifth
