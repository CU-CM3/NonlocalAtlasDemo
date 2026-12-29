module
public import NonLocalLib.Kernel.AreaCalibration
public import NonLocalLib.Kernel.SliceShadow
public import NonLocalLib.Kernel.PlaneParallel
public import NonLocalLib.Kernel.PlaneEdges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection onto a screen via a tilted comparison plane
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J : Set E}

theorem level_surface (hd : finrank ℝ E = k+1) (hn : ‖n‖ = 1) (a : ℝ) :
    area n a = (surface k E).restrict {x | ⟪n,x⟫ = a} := by
  have hr : range (lift n a) = {x | ⟪n,x⟫ = a} := by
    ext x
    exact ⟨by rintro ⟨z,rfl⟩; exact height hn z a,fun h => realize_plane hn h⟩
  have hi : Isometry (lift n a) := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [lift,lift,point,point,dist_add_right]; rfl
  have hx := dim_screen hn
  rw [area,← surface_eq (show finrank ℝ (Screen n) = k by omega),surface,surface,
    Measure.map_smul _ hi.continuous.measurable.aemeasurable,
    hi.map_hausdorffMeasure (Or.inl (by positivity)),hr,Measure.restrict_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem project_crossing (e n : E) (a : ℝ) (z : Screen e) :
    screenMap e (crossing e n a z) = z :=
  screen_point e z ((a-⟪n,z.val⟫)/⟪n,e⟫)

theorem change_screen (he : ‖e‖ = 1) (h : ⟪n,e⟫ ≠ 0) (a : ℝ) (x : E) :
    crossing e n a (screenMap e x) = hit e n a x := by
  obtain ⟨⟨t,z⟩,rfl⟩ := (frame he).surjective x
  rw [frame_apply,screen_point,hit_line h]
  rfl

/-- Outer volumes, even for a projected subset that need not be Borel. -/
theorem shadow_mass (hd : finrank ℝ E = k+1) (hn : ‖n‖ = 1) (he : ‖e‖ = 1)
    (h : ⟪n,e⟫ ≠ 0) (a : ℝ) (J : Set E) :
    volume (screenMap e '' J) = ENNReal.ofReal |⟪n,e⟫| * surface k E (hit e n a '' J) := by
  have hinj : Function.Injective (crossing e n a) :=
    Function.LeftInverse.injective (project_crossing e n a)
  have hm := (cont_crossing e n a).measurableEmbedding hinj
  have him : crossing e n a '' (screenMap e '' J) = hit e n a '' J := by
    rw [image_image]
    simp_rw [change_screen he h]
  have hb : hit e n a '' J ⊆ {x | ⟪n,x⟫ = a} := by
    rintro _ ⟨x,_,rfl⟩
    exact hit_level h _ _
  have hg := hm.map_apply volume (crossing e n a '' (screenMap e '' J))
  rw [preimage_image_eq _ hinj,him,projected_measure hn he h,smul_apply,
    smul_eq_mul,level_surface hd hn,Measure.restrict_eq_self _ hb] at hg
  exact hg.symm

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem surface_image {F : Type*} [MetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {f : E → F} {L : ℝ≥0} (hf : LipschitzOnWith L f J) (k : ℕ) :
    surface k F (f '' J) ≤ (L:ℝ≥0∞)^k * surface k E J := by
  have h := hf.hausdorffMeasure_image_le (by positivity : (0:ℝ) ≤ k)
  rw [ENNReal.rpow_natCast] at h
  rw [surface,surface,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm ((L:ℝ≥0∞)^k)]
  exact mul_le_mul_right h _

#print axioms level_surface
#print axioms project_crossing
#print axioms change_screen
#print axioms shadow_mass
#print axioms surface_image

end NonLocalLib.Kernel.Slicing
