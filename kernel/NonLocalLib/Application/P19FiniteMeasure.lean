module
public import NonLocalLib.Application.AmbientSigned
public import NonLocalLib.Application.P19WorkCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite symmetric deformation measures of nonlocal limits
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}

/-- Bounded deformation in the sense of all components of the
symmetric distributional derivative. Each measure is finite and
extended by zero. This does not prescribe its singular part. -/
def BD (U : Set (Body d)) (w : Body d → Body d) : Prop :=
  IntegrableOn w U ∧ ∀ p r, ∃ σ : SignedMeasure (Body d),
    Represents U (component U w p r) σ ∧
    σ.totalVariation univ < ∞ ∧ σ.totalVariation Uᶜ = 0

theorem measure_of_mixed (ho : IsOpen U) (hi : IntegrableOn w U)
    (h : ∀ p r, Mixed U w p r) : BD U w := by
  refine ⟨hi,fun p r => ?_⟩
  obtain ⟨C,hh⟩ := h p r
  obtain ⟨σ,he,hc,hu⟩ := (component_test hi _ hh).signed ho.measurableSet
  exact ⟨σ,he,hc.trans_lt ENNReal.ofReal_lt_top,hu⟩

open NonLocalLib.Application.P19Slicing
variable {q : Body d} {K a β M : ℝ} {W f : ℝ → ℝ} {δ : ℕ → ℝ}
  {z : ℕ → Body d → Body d}

-- claim: P19-t6-4@2
/-- The nonlocal hypotheses and a positive radial moment yield actual
finite Radon components of the symmetric derivative, not only estimates
on test functions. No structure of the singular part is assumed here.
Establishing that it consists of geometric jumps is a further step. -/
theorem nonlocal_bd [NeZero d] (hq : ‖q‖ = 1)
    (hK : 0 ≤ K) (hj : Measurable W) (hJ : ∀ t ∈ Ico (0:ℝ) 1, W t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 β))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hz : ∀ n, Measurable (z n))
    (hu : MemLp w 2 (volume.restrict U))
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0))
    (hM : 0 ≤ M) (hzM : ∀ n, ∀ᵐ x ∂volume.restrict U, ‖z n x‖ ≤ M)
    (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ W t)
    (hrm : 0 < radialMass d W)
    (hL : liminf (fun n => (longitudinal hq).potential U (normalization d) W f (δ n) (z n)) atTop < ∞) :
    (∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ M) ∧ BD U w := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨hi,hm⟩ := bounded_deformation hq hK hj hJ hc hf ha hr ht hU hb hd hdl hw hz hu hv hM hzM hp hrm hL
  exact ⟨hi,measure_of_mixed hU (hu.integrable (by norm_num)) hm⟩

#print axioms measure_of_mixed
#print axioms nonlocal_bd

end NonLocalLib.Application.P19.BoundedDeformation
