module
public import NonLocalLib.Kernel.SliceIncidence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computing a unit slab in normal and oblique coordinates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {n : E} {a : ℝ} {J : Set E}

def slab (e n : E) (a : ℝ) (J : Set E) : Set E :=
  {x | ⟪n,x⟫ ∈ Icc (0:ℝ) 1 ∧ hit e n a x ∈ J}

def crossing (e n : E) (a : ℝ) (z : Screen e) := hit e n a z.val

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cont_crossing (e n : E) (a : ℝ) :
    Continuous (crossing e n a) :=
  (cont_hit e n a).comp continuous_subtypeVal

omit [FiniteDimensional ℝ E] in
theorem slab_measurable (e n : E) (a : ℝ) (hJ : MeasurableSet J) :
    MeasurableSet (slab e n a J) :=
  (measurableSet_Icc.preimage (continuous_const.inner continuous_id).measurable).inter
    (hJ.preimage (cont_hit e n a).measurable)

theorem normal_slab (hn : ‖n‖ = 1) (h : ⟪n,e⟫ ≠ 0) (a : ℝ) (hJ : MeasurableSet J) :
    volume (slab e n a J) = volume (lift n a ⁻¹' J) := by
  have hm := slab_measurable e n a hJ
  rw [← (frame_volume hn).measure_preimage hm.nullMeasurableSet,
    Measure.prod_apply (hm.preimage (frame hn).measurable)]
  have hx (t : ℝ) :
      volume (Prod.mk t ⁻¹' (frame hn ⁻¹' slab e n a J)) =
      (Icc (0:ℝ) 1).indicator (fun _ => volume (lift n a ⁻¹' J)) t := by
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem ht,← measure_preimage_add_right volume (displacement hn h a t) (lift n a ⁻¹' J)]
      congr 1
      ext w
      simp only [mem_preimage,frame_apply,slab,mem_ofPred_eq,height hn,ht,true_and,hit_normal hn h]
    rw [indicator_of_notMem ht,← measure_empty (μ:=(volume : Measure (Screen n)))]
    congr 1
    ext w
    simp only [mem_preimage,frame_apply,slab,mem_ofPred_eq,height hn,ht,false_and,notMem_empty]
  simp_rw [hx]
  rw [lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc]
  simp

theorem oblique_slab (he : ‖e‖ = 1) (h : ⟪n,e⟫ ≠ 0) (a : ℝ) (hJ : MeasurableSet J) :
    volume (slab e n a J) =
      ENNReal.ofReal |⟪n,e⟫⁻¹| * volume (crossing e n a ⁻¹' J) := by
  have hm := slab_measurable e n a hJ
  rw [← (frame_volume he).measure_preimage hm.nullMeasurableSet,
    Measure.prod_apply_symm (hm.preimage (frame he).measurable)]
  have hx (z : Screen e) :
      volume ((fun t : ℝ => (t,z)) ⁻¹' (frame he ⁻¹' slab e n a J)) =
      (crossing e n a ⁻¹' J).indicator (fun _ => ENNReal.ofReal |⟪n,e⟫⁻¹|) z := by
    by_cases hz : hit e n a z.val ∈ J
    · rw [indicator_of_mem (show z ∈ crossing e n a ⁻¹' J from hz)]
      have heq : (fun t : ℝ => (t,z)) ⁻¹' (frame he ⁻¹' slab e n a J) =
          (fun t => t*⟪n,e⟫) ⁻¹' ((fun t => t+⟪n,z.val⟫) ⁻¹' Icc (0:ℝ) 1) := by
        ext t
        simp only [mem_preimage,frame_apply,slab,mem_ofPred_eq,inner_point,hit_line h,hz,and_true,
          add_comm ⟪n,z.val⟫]
      rw [heq,Real.volume_preimage_mul_right h,measure_preimage_add_right,Real.volume_Icc]
      simp
    rw [indicator_of_notMem (show z ∉ crossing e n a ⁻¹' J from hz),← measure_empty (μ:=(volume : Measure ℝ))]
    congr 1
    ext t
    simp [frame_apply,slab,hit_line h,hz]
  simp_rw [hx]
  rw [lintegral_indicator (hJ.preimage (cont_crossing e n a).measurable),setLIntegral_const]

#print axioms cont_crossing
#print axioms slab_measurable
#print axioms normal_slab
#print axioms oblique_slab

end NonLocalLib.Kernel.Slicing
