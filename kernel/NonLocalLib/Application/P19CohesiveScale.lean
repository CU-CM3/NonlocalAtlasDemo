module
public import NonLocalLib.Application.P19DirectionalWork
public import NonLocalLib.Kernel.OffsetScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Physical offsets with the normalization by horizon ball volume
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {d k : ℕ} {D U O : Set (Body d)} {w u : Body d → Body d}
variable {q e : Body d} {W f : ℝ → ℝ} {K a β M ε : ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Application.P19.BoundedDeformation NonLocalLib.Application.P19
open NonLocalLib.Application.P18P19.BondFlow NonLocalLib.Kernel.Trajectory
variable {x u₀ v₀ : SliceField U (Body d)} {ρ T B C : ℝ} {load dload y : ℝ → SliceField U (Body d)}
variable {l : Radial} {p : Profile} {g : ℕ → Radial} {X V : ℕ → ℝ → SliceField U (Body d)}
open NonLocalLib.Kernel.BondPassage
variable {ξ : Body d} {L : Body d → ℝ} {μ : Measure (Body d)}
    {φ : Body d → Body d} {df : ℝ → ℝ}
variable {z : ℕ → SliceField U (Body d)} {t : ℝ}

theorem cohesive_scale (dim : 2 ≤ d) (k : Radial) (S : Set (Body d)) (F : Pair d → ℝ) :
    (∫ y, F y ∂(Cohesive.bonds dim k).measure S) =
      ∫ y, F (k.ε • y.1,y.2) / (k.ε * radius y.1)
        ∂(bondMeasure d (normalization d) k.J).prod (volume.restrict S) := by
  let μ : Measure (Body d) := volume.restrict (ball 0 1)
  have he := k.radius
  have h₀ : ∀ᵐ ξ ∂μ, ξ ≠ 0 := by
    refine ae_restrict_of_ae ?_
    let : NeZero d := ⟨by omega⟩
    simp [ae_iff]
  change (∫ y, F y ∂((Cohesive.radial d k).measure (Body d)).prod (volume.restrict S)) = _
  rw [Radial.measure,density_first ((Cohesive.radial d k).measurable (Body d))
    (fun _ => ENNReal.ofReal_lt_top),scale_offset (Cohesive.radial d k).radius,
    bondMeasure,density_first (weight_meas _ k.meas) (fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  have h₁ : ∀ᵐ ξ ∂μ, ‖ξ‖ < 1 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
    simpa using hξ
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₀,
    Measure.quasiMeasurePreserving_fst.ae h₁] with y hy hy'
  have hn : ‖y.1‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hj := (k.magnitude ‖y.1‖ ⟨norm_nonneg _,hy'.le⟩).1
  have hv : 0 < volume.real (ball (0:Body d) 1) := Horizon.omega_pos d
  have hvol : Cohesive.volumeFactor d k = k.ε * (k.ε^d * volume.real (ball (0:Body d) 1)) :=
    reference_volume dim k
  simp only [Cohesive.radial,hvol,normalization,Radial.density,weight,norm_smul,Real.norm_of_nonneg he.le,
    mul_div_cancel_left₀ _ he.ne',radius,ite_eq_right hy]
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
  field_simp

#print axioms cohesive_scale

end NonLocalLib.Application.P19.IntegralGeometry
