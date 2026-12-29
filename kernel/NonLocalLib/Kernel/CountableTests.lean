module
public import NonLocalLib.Kernel.LineParts
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A countable set of probes suffices on a bounded interval
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {μ ν : Measure ℝ} {w f g : ℝ → ℝ} {a b t : ℝ}

def testSlope (q : Test (Icc a b)) : C(↥(Icc a b),ℝ) :=
  ⟨fun x => q.d x.val, q.continuous.comp continuous_subtypeVal⟩

theorem test_approximation (a b : ℝ) :
    ∃ S : Set (Test (Icc a b)), S.Countable ∧
      ∀ q : Test (Icc a b), ∃ p : ℕ → Test (Icc a b), (∀ i, p i ∈ S) ∧
        Tendsto (fun i => testSlope (p i)) atTop (𝓝 (testSlope q)) := by
  obtain ⟨T,ht,hsub,hc⟩ := TopologicalSpace.exists_countable_dense_subset
    (range (testSlope (a:=a) (b:=b)))
  choose F hF using (fun x : T => hsub x.property)
  let : Countable T := ht.to_subtype
  refine ⟨range F,countable_range F,fun q => ?_⟩
  obtain ⟨x,hx,hl⟩ := mem_closure_iff_seq_limit.mp (hc (mem_range_self q))
  refine ⟨fun i => F ⟨x i,hx i⟩,fun i => mem_range_self _,?_⟩
  exact hl.congr' (Eventually.of_forall fun i => (hF ⟨x i,hx i⟩).symm)

theorem test_density (hw : IntegrableOn w (Ioo a b)) (q : Test (Icc a b))
    (p : ℕ → Test (Icc a b))
    (hp : Tendsto (fun i => testSlope (p i)) atTop (𝓝 (testSlope q)))
    (hz : ∀ i, (∫ t in Ioo a b, w t * (p i).d t) = 0) :
    (∫ t in Ioo a b, w t * q.d t) = 0 := by
  obtain ⟨M,hM⟩ := hp.norm.bddAbove_range
  have hl : Tendsto (fun i => ∫ t in Ioo a b, w t * (p i).d t) atTop
      (𝓝 (∫ t in Ioo a b, w t * q.d t)) := by
    apply tendsto_integral_of_dominated_convergence (fun t => ‖w t‖ * M)
      (fun i => hw.1.mul (p i).continuous.aestronglyMeasurable) (hw.norm.mul_const M)
    · intro i
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Pi.mul_apply,norm_mul]
      exact mul_le_mul_of_nonneg_left
        (((testSlope (p i)).norm_coe_le_norm ⟨t,Ioo_subset_Icc_self ht⟩).trans
          (hM (mem_range_self i))) (norm_nonneg _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact tendsto_const_nhds.mul ((ContinuousMap.tendsto_iff_tendstoUniformly.mp hp).tendsto_at
      ⟨t,Ioo_subset_Icc_self ht⟩)
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hz i).symm))

#print axioms test_approximation
#print axioms test_density

end NonLocalLib.Kernel.Slicing
