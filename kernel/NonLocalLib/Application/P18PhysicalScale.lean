module
public import NonLocalLib.Application.P18SquareLaw
public import NonLocalLib.Kernel.OffsetScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · From physical offsets to unit-disk coordinates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondPassage
open NonLocalLib.Kernel.FractureScale NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P18P19.BondFlow
variable {U S : Set (Body 2)} {φ : Body 2 → ℝ} {G : Body 2 → Body 2} {q : Body 2}
variable {f p J : ℝ → ℝ} {a b K C M B ε T ρ t : ℝ} {δ : ℕ → ℝ}
variable {u v g : SliceField U ℝ} {z : ℕ → SliceField U ℝ}

theorem physical_scale (k : Radial) (S : Set (Body 2)) (F : Pair 2 → ℝ) :
    (∫ y, F y ∂(Antiplane.bonds k).measure S) =
      ∫ y, F (k.ε • y.1,y.2) / (k.ε * radius y.1)
        ∂(bondMeasure 2 1 k.J).prod (volume.restrict S) := by
  let μ : Measure (Body 2) := volume.restrict (ball 0 1)
  have he := k.radius
  have h₀ : ∀ᵐ ξ ∂μ, ξ ≠ 0 := by
    refine ae_restrict_of_ae ?_
    simp [ae_iff]
  change (∫ y, F y ∂((Antiplane.radial k).measure (Body 2)).prod (volume.restrict S)) = _
  rw [Radial.measure,density_first ((Antiplane.radial k).measurable (Body 2))
    (fun _ => ENNReal.ofReal_lt_top),scale_offset (Antiplane.radial k).radius,
    bondMeasure,density_first (weight_meas _ k.meas) (fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  have h₁ : ∀ᵐ ξ ∂μ, ‖ξ‖ < 1 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
    simpa using hξ
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₀,
    Measure.quasiMeasurePreserving_fst.ae h₁] with y hy hy'
  have hn : ‖y.1‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hj := (k.magnitude ‖y.1‖ ⟨norm_nonneg _,hy'.le⟩).1
  simp only [Antiplane.radial,Radial.density,weight,norm_smul,Real.norm_of_nonneg he.le,
    mul_div_cancel_left₀ _ he.ne',radius,ite_eq_right hy,one_mul]
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
  field_simp

#print axioms physical_scale

end NonLocalLib.Application.P18.ScalarSections
