module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Topology
public import NonLocalLib.Kernel.PowerMinimumIntegral
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Everywhere defined multiplication by a weight gives a bounded load
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {p x y ε C : ℝ}

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [Fact (1 ≤ ENNReal.ofReal p)]


theorem load {ν : Measure Y} (hν : ν ≤ μ) (T : Values μ p →L[ℝ] Values μ p)
    (g : Y → ℝ) (hg : ∀ u, Integrable (fun x => g x * T u x) ν) :
    ∃ L : Values μ p →L[ℝ] ℝ, ∀ u, L u = ∫ x, g x * T u x ∂ν := by
  let M : Values μ p →ₗ[ℝ] Lp ℝ 1 ν :=
    { toFun := fun u => (hg u).toL1 _
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [(hg (u+v)).coeFn_toL1,Lp.coeFn_add ((hg u).toL1 _) ((hg v).toL1 _),
          (hg u).coeFn_toL1,(hg v).coeFn_toL1,(Lp.coeFn_add (T u) (T v)).filter_mono
            (ae_mono hν)] with x ha hb hc hd he
        rw [ha,hb,Pi.add_apply,hc,hd,map_add,he,Pi.add_apply,mul_add]
      map_smul' := by
        intro c u
        rw [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [(hg (c • u)).coeFn_toL1,Lp.coeFn_smul c ((hg u).toL1 _),
          (hg u).coeFn_toL1,(Lp.coeFn_smul c (T u)).filter_mono (ae_mono hν)]
          with x ha hb hc hd
        rw [ha,hb,Pi.smul_apply,hc,map_smul,hd,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
          mul_left_comm] }
  have he (u) : (M u : Y → ℝ) =ᵐ[ν] fun x => g x * T u x := (hg u).coeFn_toL1
  have hc : Continuous M := by
    apply M.continuous_of_seq_closed_graph
    intro u a b hu hb
    obtain ⟨j,hj,ht⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((T.continuous.tendsto _).comp hu)).exists_seq_tendsto_ae
    obtain ⟨k,hk,hw⟩ := (tendstoInMeasure_of_tendsto_Lp
      (hb.comp hj.tendsto_atTop)).exists_seq_tendsto_ae
    apply Lp.ext
    filter_upwards [ht.filter_mono (ae_mono hν),hw,he a,
      ae_all_iff.mpr (fun i => he (u i))] with x h₁ h₂ h₃ h₄
    rw [h₃]
    exact tendsto_nhds_unique h₂ (((h₁.comp hk.tendsto_atTop).const_mul
      (g x)).congr' (.of_forall fun i => (h₄ (j (k i))).symm))
  refine ⟨L1.integralCLM.comp (⟨M,hc⟩ : Values μ p →L[ℝ] Lp ℝ 1 ν),fun u => ?_⟩
  refine (L1.integral_eq (M u)).symm.trans ?_
  exact (L1.integral_eq_integral (M u)).trans (integral_congr_ae (he u))

end NonLocalLib.Kernel.PowerMinimum
