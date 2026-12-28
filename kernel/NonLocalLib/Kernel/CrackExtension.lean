module

public import NonLocalLib.Kernel.CrackResolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Norm-preserving zero extension for the original displacement space -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FractureScale
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U A : Set (Body d)} {w : Body d → ℝ}
variable {f J : ℝ → ℝ} {a b ε M c K R C : ℝ}


theorem field_of_bound (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hM : 0 ≤ M) {u : SliceField U ℝ}
    (hu : ∀ᵐ x ∂volume.restrict U, ‖u x‖ ≤ M) : Field U (zeroOutside u) M := by
  refine ⟨hU,hb,zero_meas hU u,hM,?_,fun x hx => indicator_of_notMem hx _⟩
  filter_upwards [(ae_restrict_iff' hU.measurableSet).mp hu] with x hx
  by_cases h : x ∈ U
  · simpa [zeroOutside,h,Real.norm_eq_abs] using hx h
  simp [zeroOutside,h,hM]

theorem field_dist {u v : SliceField U ℝ}
    (hu : Field U (zeroOutside u) M) (hv : Field U (zeroOutside v) M) :
    dist u v = dist hu.square.asLp hv.square.asLp := by
  have he : ((⇑hu.square.asLp) - (⇑hv.square.asLp)) =ᵐ[volume]
      U.indicator ((⇑u)-(⇑v)) := by
    filter_upwards [hu.square.coe_asLp,hv.square.coe_asLp] with x hx hy
    rw [Pi.sub_apply,hx,hy]
    by_cases h : x ∈ U <;> simp [zeroOutside,h]
  rw [Lp.dist_def,Lp.dist_def,eLpNorm_congr_ae he,
    eLpNorm_indicator_eq_eLpNorm_restrict hu.openSet.measurableSet.nullMeasurableSet]

#print axioms field_of_bound
#print axioms field_dist
end NonLocalLib.Kernel.FractureScale
