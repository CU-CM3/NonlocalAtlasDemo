module

public import NonLocalLib.Application.H4FifthInteriorBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Interchanging spatial testing and the singular Caputo integral
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real
namespace Unique
variable {D : Type*} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    [CompactSpace D] {ν : Measure D} [IsFiniteMeasure ν]
    {u d : ℝ × D → ℝ} {β t a : ℝ} {ψ : C(D,ℝ)}

namespace Interior
variable (h : Interior ν β u d)
include h

theorem integrable (hβ : β ∈ Ioo (0:ℝ) 1) (ψ : C(D,ℝ)) (ht : 0 < t) :
    Integrable (fun p : D × ℝ => ψ p.1 * (kernel β p.2 • d (t-p.2,p.1)))
      (ν.prod (volume.restrict (Ioo 0 t))) := by
  obtain ⟨M,hM,hb⟩ := h.growth
  have h₀ := hβ.1
  have hi := caputo_finite (curve_const (1:ℝ)) hβ ht
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le,
    integrableOn_Ioc_iff_integrableOn_Ioo] at hi
  have kh : Measurable (kernel β) := by
    unfold kernel
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      ((measurable_id.pow_const _).div_const _) measurable_const
  have hd : Measurable (fun p : D × ℝ => d (t-p.2,p.1)) :=
    h.measurable.comp ((measurable_const.sub measurable_snd).prodMk measurable_fst)
  have hj := (test_int ν ψ).norm.mul_prod (hi.norm.const_mul (M/β))
  apply hj.mono' (((ψ.continuous.measurable.comp measurable_fst).mul
    ((kh.comp measurable_snd).smul hd)).aestronglyMeasurable)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)] with p hz hr
  have hs := sub_pos.mpr hr.2
  change ‖ψ p.1 * (kernel β p.2 • d (t-p.2,p.1))‖ ≤
    ‖ψ p.1‖ * (M/β * ‖kernel β p.2 • profile β (fun _ => (1:ℝ)) (t-p.2)‖)
  rw [norm_mul,norm_smul,profile,norm_smul,norm_smul,norm_one,mul_one,
    Real.norm_of_nonneg (by positivity : 0 ≤ β*(t-p.2)^(β-1))]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left (hz _ hs) (norm_nonneg _)).trans_eq (by field_simp)

theorem testing (hβ : β ∈ Ioo (0:ℝ) 1) (ψ : C(D,ℝ)) (ht : 0 < t) :
    conv (kernel β) (testValue ν ψ d) t =
      ∫ z, ψ z * conv (kernel β) (fun s => d (s,z)) t ∂ν := by
  have he := integral_integral_swap
    (f:=fun z r => ψ z * (kernel β r • d (t-r,z))) (h.integrable hβ ψ ht)
  simp only [conv,intervalIntegral.integral_of_le ht.le,integral_Ioc_eq_integral_Ioo,
    testValue,smul_eq_mul]
  simp only [smul_eq_mul] at he
  simp_rw [integral_const_mul (ψ _)] at he
  rw [he]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro r _
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => mul_left_comm _ _ _)

#print axioms testing

end Interior
end Unique

end NonLocalLib.Application.H4.Fifth
