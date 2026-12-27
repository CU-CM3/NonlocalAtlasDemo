module

public import NonLocalLib.Application.H7SideEdgePower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All four identities for the one-sided power from its scalar representative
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

include A in
theorem edge (hp : p ∈ Ioo (1/2:ℝ) 1) : ∃ k : H, Power L e k p := by
  let k := A.J.symm ((edge_mem hp.1).toLp _)
  have hk : ⇑(A.J k) =ᵐ[Slide.segment] kernel p := by
    rw [show A.J k = _ from A.J.apply_symm_apply ((edge_mem hp.1).toLp _)]
    exact (edge_mem hp.1).coeFn_toLp
  have hp₀ : 0 < p := by linarith [hp.1]
  refine ⟨k,hp,?_,?_,?_,fun _ ht => A.correlation hk ht⟩
  · have he := kernel_mass hp₀ 1
    rw [Real.one_rpow,intervalIntegral.integral_of_le zero_le_one] at he
    rw [← A.J.inner_map_map,L2.inner_def,← he]
    apply integral_congr_ae
    filter_upwards [A.one,hk] with x hx hy
    rw [Real.inner_apply,hx,hy,mul_one]
  · apply A.J.injective
    apply Lp.ext
    filter_upwards [A.read_constant hp₀,A.read_first k,ae_restrict_mem measurableSet_Ioc]
      with x he hh hx
    rw [he,hh,← kernel_mass hp₀,intervalIntegral.integral_of_le hx.1.le,
      intervalIntegral.integral_of_le hx.1.le]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc le_rfl hx.2) hk.symm)
  apply A.J.injective
  rw [map_smul]
  apply Lp.ext
  filter_upwards [A.coord k,hk,A.read_constant hp₀,Lp.coeFn_smul p (A.J (L.S.potential p e)),
    ae_restrict_mem measurableSet_Ioc] with x he hv hh hs hx
  rw [he,hv,hs,Pi.smul_apply,hh,smul_eq_mul,kernel,mul_comm x,
    ← Real.rpow_add_one hx.1.ne',sub_add_cancel,mul_div_cancel₀ _ hp₀.ne']

#print axioms edge

end Reading

end UnitGrid

end NonLocalLib.Application.H7.OneSided
