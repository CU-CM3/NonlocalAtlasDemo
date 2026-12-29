module
public import NonLocalLib.Kernel.PlaneProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tangential lines meeting an affine plane form a null family
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {n : E} {a : ℝ} {J : Set E}

theorem null_level (hn : ‖n‖ = 1) (a : ℝ) :
    volume {x : E | ⟪n,x⟫ = a} = 0 := by
  let X : Set E := {x : E | ⟪n,x⟫ = a}
  have hm : MeasurableSet X :=
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
  change volume X = 0
  rw [← (frame_volume hn).measure_preimage hm.nullMeasurableSet,
    Measure.prod_apply_symm (hm.preimage (frame hn).measurable)]
  have he (w : Screen n) : (fun t => (t,w)) ⁻¹' (frame hn ⁻¹' X) = {a} := by
    ext t
    simp only [mem_preimage,frame_apply,X,mem_ofPred_eq,height hn,mem_singleton_iff]
  simp_rw [he,measure_singleton]
  exact lintegral_zero

theorem null_parallel (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (h : ⟪n,e⟫ = 0) (a : ℝ) :
    ∀ᵐ z : Screen e ∂volume, ∀ t, ⟪n,point e z t⟫ ≠ a := by
  have hm : ∀ᵐ x : E ∂volume, ⟪n,x⟫ ≠ a := by
    rw [ae_iff]
    simpa only [not_not] using null_level hn a
  obtain ⟨t,ht⟩ := (Measure.ae_ae_of_ae_prod
    ((frame_volume he).quasiMeasurePreserving.ae hm)).exists
  filter_upwards [ht] with z hz
  simp only [frame_apply,inner_point,h,mul_zero,add_zero] at hz ⊢
  exact fun _ => hz

def intersects (J : Set E) (e : E) := {z : Screen e | ∃ t : ℝ, point e z t ∈ J}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A line is counted once even if a parallel line meets the plane in
a continuum. That exception is confined to a null set of lines. -/
theorem hits_iff (h : ⟪n,e⟫ ≠ 0) (hJ : ∀ x ∈ J, ⟪n,x⟫ = a) :
    intersects J e = crossing e n a ⁻¹' J := by
  ext z
  constructor
  · rintro ⟨t,ht⟩
    change hit e n a z.val ∈ J
    rwa [unique_hit h z (hJ _ ht)]
  exact fun hz => ⟨(a-⟪n,z.val⟫)/⟪n,e⟫,hz⟩

theorem flat_coarea (hn : ‖n‖ = 1) (he : ‖e‖ = 1)
    (hJ : ∀ x ∈ J, ⟪n,x⟫ = a) (hm : MeasurableSet J) :
    volume (intersects J e) = ENNReal.ofReal |⟪n,e⟫| * area n a J := by
  by_cases h : ⟪n,e⟫ = 0
  · rw [h,abs_zero,ENNReal.ofReal_zero,zero_mul]
    exact measure_mono_null (fun _ hz => by
      obtain ⟨t,ht⟩ := hz
      exact fun hh => hh t (hJ _ ht)) (ae_iff.mp (null_parallel hn he h a))
  rw [hits_iff h hJ,projected_area hn he h a hm]

#print axioms null_level
#print axioms null_parallel
#print axioms hits_iff
#print axioms flat_coarea

end NonLocalLib.Kernel.Slicing
