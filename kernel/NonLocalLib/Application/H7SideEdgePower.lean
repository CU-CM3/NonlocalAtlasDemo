module

public import NonLocalLib.Application.H7SidePrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Realize the endpoint power on the unit interval
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}
variable [CompleteSpace H] {t p q : ℝ}
variable {L : Direction i m} {Rgt : Direction i (LinearMap.id-m)} {c F : ℝ}
variable {n : X →ₗ[ℝ] X} {T : Direction i n} {P : Response a i V} {e k : H}
open Slide
open Direction Power
variable {r z : ℝ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a₀ b₀ x y : ℝ}
namespace UnitGrid

namespace Reading
variable (A : Reading L T e)

theorem edge_mem (hp : 1/2 < p) : MemLp (kernel p) 2 Slide.segment := by
  have hm : Measurable (kernel p) := by unfold kernel; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  apply Integrable.congr (kernel_int (show 0 < 2*p-1 by linarith) 0 1).1
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs,sq_abs,sq]
  unfold kernel
  rw [← Real.rpow_add hx.1]
  congr 1
  ring

omit [CompleteSpace H] in
theorem correlation (hk : ⇑(A.J k) =ᵐ[Slide.segment] kernel p) (ht : t ∈ Icc (0:ℝ) 1) :
    ⟪L.S.move t k,k⟫ = ∫ r in t..1, kernel p (r-t) * kernel p r := by
  let f := fun r => kernel p (r-t) * kernel p r
  have he : (∫ r in t..1, f r) = ∫ r, (Ioc t 1).indicator f r ∂Slide.segment := by
    have hm : Ioc t 1 ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc ht.1 le_rfl
    rw [intervalIntegral.integral_of_le ht.2,integral_indicator measurableSet_Ioc,
      Slide.segment,Measure.restrict_restrict_of_subset hm]
  rw [← A.J.inner_map_map,L2.inner_def,he]
  apply integral_congr_ae
  have hs := (measurePreserving_sub_right (volume : Measure ℝ) t).quasiMeasurePreserving.ae
    (ae_imp_of_ae_restrict hk)
  filter_upwards [A.forward _ ht k,hk,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae hs] with x h h' hx hr
  rw [Real.inner_apply,h,h',Set.indicator_apply]
  by_cases hb : t < x
  · have ha : x-t ∈ Ioc (0:ℝ) 1 :=
      ⟨sub_pos.mpr hb,(sub_le_self _ ht.1).trans hx.2⟩
    rw [ite_eq_left hb,ite_eq_left (show x ∈ Ioc t 1 from ⟨hb,hx.2⟩),hr ha]
  simp [hb]

end Reading

end UnitGrid

end NonLocalLib.Application.H7.OneSided
