module
public import NonLocalLib.Kernel.TransverseLimit
public import NonLocalLib.Kernel.DisplacementError
public import NonLocalLib.Kernel.CrackStored
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stress tested on a bounded body with fixed exterior displacement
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
open NonLocalLib.Kernel.FractureScale
variable {v : SliceField U ℝ} {z : ℕ → SliceField U ℝ}

theorem ambient_bound (H : Potential f a b) (hj : Measurable J) (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hd : ∀ n, 0 < δ n)
    (he : ∀ n, stored U J f (δ n) (z n) ≤ B) :
    Bound (transverse d) (bondMeasure d 1 J) f δ (fun n => zeroOutside (z n)) (2*B) := by
  refine bound_from_body (transverse d) H (transverse_even d) hU.measurableSet hj hd
    (fun n => zero_meas hU _) (fun n x hx => indicator_of_notMem hx _) ?_ ?_
  · exact ENNReal.toReal_nonneg.trans (he 0)
  intro n
  rw [← stored_exact hb H hJ (hd n)]
  exact ENNReal.ofReal_le_ofReal (he n)

theorem zero_mean (hU : IsOpen U)
    (hmean : ∀ᵐ x ∂volume.restrict U, Tendsto
      (fun r : ℝ => ⨍ y in ball x r, |v y-v x-⟪y-x,G x⟫| / r) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ x ∂volume.restrict U, Tendsto
      (fun r : ℝ => ⨍ y in ball x r, |zeroOutside v y-zeroOutside v x-⟪y-x,G x⟫| / r)
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [hmean,ae_restrict_mem hU.measurableSet] with x hx h
  obtain ⟨s,hs,hu⟩ := Metric.isOpen_iff.mp hU x h
  refine hx.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with t ht
  simp only [setAverage_eq]
  congr 1
  refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
  have hy' := hu (ball_subset_ball (le_of_lt ht) hy)
  simp only [zeroOutside,indicator_of_mem h,indicator_of_mem hy']

theorem scalar_limit [NeZero d] (H : Law f p a b) (hK : 0 ≤ K)
    (hj : Measurable J) (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hd : ∀ n, 0 < δ n)
    (he : ∀ n, stored U J f (δ n) (z n) ≤ B)
    (ht : Tendsto δ atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 v))
    (hg : MemLp G 2 (volume.restrict U)) (hq : ‖q‖ = 1)
    (hmean : ∀ᵐ x ∂volume.restrict U, Tendsto
      (fun r : ℝ => ⨍ y in ball x r, |v y-v x-⟪y-x,G x⟫| / r) (𝓝[>] 0) (𝓝 0))
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U)
    (hl : Measurable L) (hL : ∀ ξ, radius ξ ≤ 1 → L ξ ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun n => tested U J p (δ n) (zeroOutside (z n)) (probe q L (δ n) φ)) atTop
      (𝓝 (2*(volume.real (ball (0:Body d) 1)*a*radialMass d J) *
        ∫ x in U, ⟪G x,gradient φ x⟫)) := by
  let : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact transverse_limit H hj hK hJ hd ht (fun n => zero_meas hU _)
    (ambient_bound H.toPotential hj hJ hU hb hd he)
    (fun n => ((zero_integrable hU (z n)).sub (zero_integrable hU v)).norm)
    (zero_l1 hU hz) (zero_meas hU v) (zero_integrable hU v) hg hq
    (zero_mean hU hmean) hU hφ hk hs hl hL

#print axioms ambient_bound
#print axioms zero_mean
#print axioms scalar_limit

end NonLocalLib.Kernel.BondPassage
