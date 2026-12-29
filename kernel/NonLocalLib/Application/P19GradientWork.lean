module
public import NonLocalLib.Application.P19SignedScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Pulling the full cohesive derivative back to the reference bonds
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

theorem gradient_reference (dim : 2 ≤ d) (H : Law f df a β)
    (hp : ∀ r, p.value r = f (r^2)) (l : Radial) (hU : IsOpen U) (hq : ‖q‖ = 1)
    (u v : SliceField U (Body d)) :
    ⟪Cohesive.gradient dim l hU.measurableSet p u,v⟫ =
      ∫ y, forceAt (longitudinal hq) df l.ε (zeroOutside u) y *
        NonLocalLib.Kernel.BondPassage.chord (longitudinal hq) l.ε (zeroOutside v) y
        ∂(bondMeasure d (normalization d) l.J).prod volume := by
  have : NeZero d := ⟨by omega⟩
  rw [Cohesive.gradient,(Cohesive.bonds dim l).force hU.measurableSet univ p,
    cohesive_scale,Measure.restrict_univ]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (nonzero_bonds (d := d) (normalization d) l.J)] with y hy
  exact offset_product dim H hp l hq y hy u v

theorem gradient_probe (dim : 2 ≤ d) (H : Law f df a β)
    (hp : ∀ r, p.value r = f (r^2)) (l : Radial) (hU : IsOpen U) (hq : ‖q‖ = 1)
    (u v : SliceField U (Body d)) (hs : tsupport φ ⊆ U) (hv : ⇑v =ᵐ[volume.restrict U] φ) :
    ⟪Cohesive.gradient dim l hU.measurableSet p u,v⟫ =
      testedRegion univ l.J df l.ε hq u φ radius := by
  have : NeZero d := ⟨by omega⟩
  have hb := (l.magnitude 0 ⟨le_rfl,zero_le_one⟩).1.trans (l.magnitude 0 ⟨le_rfl,zero_le_one⟩).2
  let := weight_finite d (normalization_nonneg d) hb
    (fun r hr => (l.magnitude r ⟨hr.1,hr.2.le⟩).2)
  rw [gradient_reference dim H hp l hU hq,testedRegion,Measure.restrict_univ]
  have hch := chord_congr (longitudinal hq) (μ := bondMeasure d (normalization d) l.J)
    (test_zero v hU hs hv) univ l.ε
  rw [Measure.restrict_univ] at hch
  apply integral_congr_ae
  filter_upwards [hch,Measure.quasiMeasurePreserving_fst.ae
    (nonzero_bonds (d := d) (normalization d) l.J)] with y hy hn
  rw [hy,long_chord hq l.ε φ hn]

#print axioms gradient_reference
#print axioms gradient_probe

end NonLocalLib.Application.P19.IntegralGeometry
