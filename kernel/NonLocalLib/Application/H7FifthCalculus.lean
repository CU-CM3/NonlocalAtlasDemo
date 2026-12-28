module

public import NonLocalLib.Application.H7FifthDomain

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Differentiating and multiplying primitives without assuming smooth data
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


theorem translate_primitive (S : Slide H) (v : H) (ht : 0 < t) :
    HasDerivAt (fun r => S.move r (S.potential 1 v)) (-(S.move t v)) t := by
  have hc := S.cont v
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  apply (hd.const_sub (S.potential 1 v)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with r hr
  exact eq_sub_of_add_eq' (S.first_split (le_of_lt hr) v).symm

theorem double_primitive (S : Slide H) (v : H) :
    S.potential 1 (S.potential 1 v) = ∫ r in (0:ℝ)..1, r • S.move r v := by
  rw [S.compose one_pos one_pos]
  have hb : betaValue 1 1 = 1 := by simp [betaValue,Slide.kernel]
  rw [hb,one_smul]
  simp only [potential,field,Slide.kernel,add_sub_cancel_right,Real.rpow_one]

theorem multiply_primitive (S : Slide H) (x : H →L[ℝ] H)
    (he : ∀ t, 0 ≤ t → ∀ v, S.move t (x v) = x (S.move t v) - t • S.move t v) (v : H) :
    S.potential 1 (S.potential 1 v + x v) = x (S.potential 1 v) := by
  have hh : Continuous (fun t : ℝ => t • S.move t v) := continuous_id.smul (S.cont v)
  have hc := S.field_int one_pos v 0 1
  change S.op one_pos (S.potential 1 v + x v) = _
  rw [map_add,op_eq,double_primitive,op_eq,add_comm,← eq_sub_iff_add_eq]
  rw [potential,potential,← x.intervalIntegral_comp_comm hc,
    ← intervalIntegral.integral_sub
      ⟨x.integrable_comp hc.1,x.integrable_comp hc.2⟩ (hh.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le zero_le_one]
  apply Eventually.of_forall
  intro t ht
  simp only [field,Slide.kernel,sub_self,Real.rpow_zero,one_smul,he t ht.1.le]

#print axioms translate_primitive
#print axioms multiply_primitive

end Interval

end NonLocalLib.Application.H7.Fifth
