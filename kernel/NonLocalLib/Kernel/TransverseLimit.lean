module
public import NonLocalLib.Kernel.IsotropicTangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributional convergence of scalar cohesive stresses in Euclidean space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U : Set (Body d)} {δ : ℕ → ℝ}
  {q x ξ : Body d} {G : Body d → Body d} {w : Body d → ℝ}
  {μ : Measure (Body d)}
variable {φ : Body d → ℝ} {L : Body d → ℝ}
variable [IsFiniteMeasure (volume.restrict U)] {z : ℕ → Body d → ℝ}

/-- Bounded energy and strong displacement convergence identify the stress against
smooth interior tests, even if small sets of microscopic strains diverge. -/
theorem transverse_limit [NeZero d] (H : Law f p a b) (hj : Measurable J) (hK : 0 ≤ K)
    (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ∈ Icc 0 K)
    (hd : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hz : ∀ n, Measurable (z n))
    (he : Bound (transverse d) (bondMeasure d 1 J) f δ z B)
    (hu : ∀ n, Integrable (fun x => ‖z n x - w x‖))
    (hl : Tendsto (fun n => ∫ x, ‖z n x-w x‖) atTop (𝓝 0))
    (hw : Measurable w) (hi : Integrable w)
    (hg : MemLp G 2 (volume.restrict U)) (hq : ‖q‖ = 1)
    (hmean : ∀ᵐ x ∂volume.restrict U, Tendsto
      (fun r : ℝ => ⨍ y in ball x r, |w y-w x-⟪y-x,G x⟫| / r) (𝓝[>] 0) (𝓝 0))
    (hU : IsOpen U) (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U)
    (hl' : Measurable L) (hL : ∀ ξ, radius ξ ≤ 1 → L ξ ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun n => tested U J p (δ n) (z n) (probe q L (δ n) φ)) atTop
      (𝓝 (2*(volume.real (ball (0:Body d) 1)*a*radialMass d J) *
        ∫ x in U, ⟪G x,gradient φ x⟫)) := by
  let ν := bondMeasure d 1 J
  let : IsFiniteMeasure ν := weight_finite d zero_le_one hK fun r hr => (hJ r hr).2
  have hr := radius_ball d 1 J
  obtain ⟨M,hT⟩ := smooth_family hq hU hφ hk hs hr hl' hL hd ht
  have ht' := stress_limit (transverse d) H hd hz he hr (inverse_radius d hj zero_le_one hK hJ)
    hw ht hu hl (along_mem hg hq)
    (fun _ h₁ h₂ => tangent_small hj zero_le_one hK hJ hw hi hg hq hmean h₁ h₂)
    hU.measurableSet hT
  rw [isotropic_tangent hj hK hJ hq hg (grad_mem hφ hk U)] at ht'
  convert ht'.congr' (f₂ := fun n => tested U J p (δ n) (z n) (probe q L (δ n) φ)) ?_ using 2
  · ring
  refine .of_forall fun n => (density_pair hj hK hJ ?_).symm
  have hle : ν.prod (volume.restrict U) ≤ ν.prod volume := Measure.prod_mono le_rfl Measure.restrict_le_self
  refine (((quadratic_force (transverse d) H hd hz he n).mem.mono_measure hle).integrable
    (by norm_num)).mul_bdd (c := M) (hT.meas n).aestronglyMeasurable ?_
  simpa only [Real.norm_eq_abs] using hT.bound n

#print axioms transverse_limit

end NonLocalLib.Kernel.BondPassage
