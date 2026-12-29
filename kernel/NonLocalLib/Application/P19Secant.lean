module
public import NonLocalLib.Application.P19SbdSample
public import NonLocalLib.Kernel.LongRate
public import NonLocalLib.Application.P19LimitBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Passage to finite differences of the zero extension in the interior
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

theorem nonzero_bonds [NeZero d] (C : ℝ) (W : ℝ → ℝ) :
    ∀ᵐ ξ ∂bondMeasure d C W, ξ ≠ 0 := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp

theorem Deformation.secant [NeZero d] (s : Deformation k U (⇑x)) (hd : d = k+1)
    (hb : Bornology.IsBounded U) (hq : ‖q‖ = 1)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0))
    (C : ℝ) (W : ℝ → ℝ) [IsFiniteMeasure (bondMeasure d C W)]
    (hg : MemLp (longRate q s.strain) 2 ((bondMeasure d C W).prod (volume.restrict U))) :
    Small ((bondMeasure d C W).prod (volume.restrict U)) (fun n y =>
      NonLocalLib.Kernel.BondPassage.chord (longitudinal hq) (δ n) (zeroOutside x) y -
        longRate q s.strain y) := by
  let : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  refine small_on_pair (fun n => chord_meas _ (zero_meas s.domain x) (δ n))
    hg.aestronglyMeasurable.aemeasurable ?_
  filter_upwards [nonzero_bonds C W] with ξ hξ
  have hx : Measurable (⇑x) := (Lp.stronglyMeasurable x).measurable
  filter_upwards [s.bond_sample hd hx hq hξ hδ ht,
    ae_restrict_mem s.domain.measurableSet] with z hz hzu
  have hl : Tendsto (fun n => z + δ n • ξ) atTop (𝓝 z) := by
    simpa using (ht.smul_const ξ).const_add z
  refine hz.congr' ?_
  filter_upwards [hl.eventually (s.domain.mem_nhds hzu)] with n hn
  simp only [NonLocalLib.Kernel.BondPassage.chord,zeroOutside,indicator_of_mem hn,
    indicator_of_mem hzu]

#print axioms nonzero_bonds
#print axioms Deformation.secant

end NonLocalLib.Application.P19.IntegralGeometry
