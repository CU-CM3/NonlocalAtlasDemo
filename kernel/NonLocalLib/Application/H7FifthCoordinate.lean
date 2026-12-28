module

public import NonLocalLib.Application.H7FifthSegment

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Physical coordinate multiplication and the constant unit field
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


def unit : Pivot := (memLp_const (μ := Slide.segment) (p := 2) (1:ℝ)).toLp _

theorem unit_value : ∀ᵐ x ∂Slide.segment, unit x = 1 := MemLp.coeFn_toLp _

theorem prod_le (u : Pivot) : ∀ᵐ x ∂Slide.segment, ‖x * u x‖ ≤ ‖u x‖ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [norm_mul,Real.norm_of_nonneg hx.1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) hx.2

def prodField (u : Pivot) : Pivot :=
  ((Lp.memLp u).of_le (measurable_id.mul (Lp.stronglyMeasurable u).measurable).aestronglyMeasurable
    (prod_le u)).toLp _

theorem prod_value (u : Pivot) : ∀ᵐ x ∂Slide.segment, prodField u x = x * u x :=
  MemLp.coeFn_toLp _

theorem prod_short (u : Pivot) : ‖prodField u‖ ≤ ‖u‖ := by
  rw [← one_mul ‖u‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [prod_value u,prod_le u] with x hx he
  change ‖prodField u x‖ ≤ (1:ℝ)*‖u x‖
  rw [hx,one_mul]
  exact he

def coordLinear : Pivot →ₗ[ℝ] Pivot where
  toFun := prodField
  map_add' u v := by
    apply Lp.ext
    filter_upwards [prod_value (u+v),prod_value u,prod_value v,Lp.coeFn_add u v,
      Lp.coeFn_add (prodField u) (prodField v)] with x hx hu hv he hf
    rw [hx,he,hf,Pi.add_apply,Pi.add_apply,hu,hv,mul_add]
  map_smul' r u := by
    apply Lp.ext
    filter_upwards [prod_value (r • u),prod_value u,Lp.coeFn_smul r u,
      Lp.coeFn_smul r (prodField u)] with x hx hu he hf
    rw [hx,he,RingHom.id_apply,hf,Pi.smul_apply,Pi.smul_apply,hu,smul_eq_mul,smul_eq_mul,mul_left_comm]

def coord : Pivot →L[ℝ] Pivot :=
  coordLinear.mkContinuous 1 (fun u => (prod_short u).trans_eq (one_mul _).symm)

def complement : Pivot →L[ℝ] Pivot := ContinuousLinearMap.id ℝ Pivot - coord

theorem coord_value (u : Pivot) : ∀ᵐ x ∂Slide.segment, coord u x = x * u x := prod_value u

theorem complement_value (u : Pivot) :
    ∀ᵐ x ∂Slide.segment, complement u x = (1-x) * u x := by
  filter_upwards [coord_value u,Lp.coeFn_sub u (coord u)] with x hx he
  change (u-coord u) x = _
  rw [he,Pi.sub_apply,hx,sub_mul,one_mul]

theorem complement_short (u : Pivot) : ‖complement u‖ ≤ ‖u‖ := by
  rw [← one_mul ‖u‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ae_restrict_mem measurableSet_Ioc,complement_value u] with x hx he
  change ‖complement u x‖ ≤ (1:ℝ)*‖u x‖
  rw [he,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr hx.2)]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ hx.1.le) (norm_nonneg _)

theorem horizontal (u v : Pivot) : ⟪coord u,v⟫ + ⟪u,complement v⟫ = ⟪u,v⟫ := by
  change ⟪coord u,v⟫ + ⟪u,v-coord v⟫ = _
  have h : ⟪coord u,v⟫ = ⟪u,coord v⟫ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coord_value u,coord_value v] with x hu hv
    rw [Real.inner_apply,Real.inner_apply,hu,hv]
    ring
  rw [inner_sub_right,h,add_sub_cancel]

#print axioms horizontal
#print axioms complement_short

end Physical

end Interval

end NonLocalLib.Application.H7.Fifth
