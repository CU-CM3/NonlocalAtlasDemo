module
public import NonLocalLib.Kernel.DirectionMeasure
public import NonLocalLib.Kernel.LevelChart
public import NonLocalLib.Kernel.Crofton
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exceptional directions for a single nonzero vector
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
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

theorem equator_level (hd : finrank ℝ E = k+1) (hk : 0 < k) (hn : ‖n‖ = 1) :
    surface k E (sphere (0:E) 1 ∩ {x | ⟪n,x⟫ = 0}) = 0 := by
  have h := dim_screen hn
  let : Nontrivial (Screen n) := finrank_pos_iff.mp (by omega : 0 < finrank ℝ (Screen n))
  have hh : lift n 0 ⁻¹' sphere (0:E) 1 = sphere (0:Screen n) 1 := by
    ext x
    simp only [mem_preimage,mem_sphere_zero_iff_norm,lift,point,zero_smul,add_zero]
    rfl
  rw [← Measure.restrict_apply isClosed_sphere.measurableSet,← level_surface hd hn,
    area,Measure.map_apply (cont_lift n 0).measurable isClosed_sphere.measurableSet,
    hh,Measure.addHaar_sphere]

theorem detected_direction (hd : finrank ℝ E = k+1) (hk : 0 < k) (hn : n ≠ 0) :
    ∀ᵐ e : Directions E ∂directionMeasure k E, ⟪n,e.val⟫ ≠ 0 := by
  let v : E := ‖n‖⁻¹ • n
  have hv : ‖v‖ = 1 := normalized_norm hn
  have hm : MeasurableSet {x : E | ⟪v,x⟫ = 0} :=
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
  have hh := congrArg (fun μ : Measure E => μ {x | ⟪v,x⟫ = 0}) (direction_map (E:=E) k)
  rw [Measure.map_apply measurable_subtypeVal hm,Measure.restrict_apply hm,inter_comm,
    equator_level hd hk hv] at hh
  rw [ae_iff]
  apply measure_mono_null _ hh
  intro e he
  change ¬⟪n,e.val⟫ ≠ 0 at he
  change ⟪v,e.val⟫ = 0
  simp only [v,real_inner_smul_left,not_not.mp he,mul_zero]

/-- The two natural angular measures give the same average intersection count. -/
theorem Covered.polar_count (h : Covered k J) (hd : finrank ℝ E = k+1) (hk : 0 < k) :
    (∫⁻ e, counts J e ∂angular E) = ∫⁻ e, counts J e ∂directionMeasure k E := by
  let : Nontrivial E := finrank_pos_iff.mp (by omega : 0 < finrank ℝ E)
  let := direction_sfinite hd
  have hp : CosineLaw k (angular E) := fun _ hn => angular_factor hd hk hn
  rw [(h.crofton hd hp).2,(h.crofton hd (direction_cosine hd hk)).2]

#print axioms equator_level
#print axioms detected_direction
#print axioms Covered.polar_count

end NonLocalLib.Kernel.Slicing
