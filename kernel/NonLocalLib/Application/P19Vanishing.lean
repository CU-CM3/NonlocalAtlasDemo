module
public import NonLocalLib.Kernel.SliceExitBound
public import NonLocalLib.Application.P19OuterLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing boundary contributions and the interior slice limit
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19Slicing
open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit
open scoped ENNReal
open NonLocalLib.Application.P19

variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {f J : ℝ → ℝ} {a b M K ε : ℝ} {δ : ℕ → ℝ}
variable {x : SliceField U (Body d)} {w : Body d → Body d}

variable (L : Material J f K a b) (hq : ‖q‖ = 1)
include L hq

-- claim: P19-t6-5@1
/-- A sufficient boundary condition in (6.33). If a squared
increment to an exterior point is controlled by distance squared
times an integrable function of the starting point, both conventions
give the interior slice limit on a convex body. The support may reach
the boundary. No positive gap to the exterior is required. -/
theorem vanishing_price
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hM : 0 ≤ M) (hw : BoundedVersion x w M)
    (hc : Convex ℝ U) {G : Body d → ℝ} (hG : IntegrableOn G U)
    (hg : ∀ᵐ y ∂volume.restrict U, 0 ≤ G y) (hex : ExitControl U w G) :
    Tendsto (fun n => ENNReal.ofReal (Horizon.PD (δ n) J f x)) atTop (𝓝 (price hq U J a b w)) ∧
    Tendsto (fun n => exteriorPrice hq J f (δ n) x) atTop (𝓝 (price hq U J a b w)) := by
  let P := longitudinal hq
  have he := P.exit_limit (tangential_limit L.concave L.continuous L.initial L.start L.stop)
    L.initial (normalization_nonneg d) L.cap (fun _ h => ⟨L.nonneg _ h,L.bound _ h⟩)
    L.meas L.profile.measurable hU hw.1 hd hdl hG hg hex
  have hi := P.core_limit hq (normalization_nonneg d) L.cap L.meas L.bound L.nonneg L.concave L.continuous L.initial L.start L.stop hU hb hd hdl hw.1 hw.mem hM hw.2.2.1 hc
  have h₁ : Tendsto (fun n => P.potential U (normalization d) J f (δ n) w)
      atTop (𝓝 (price hq U J a b w)) := by
    have h := hi.add he
    rw [add_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have hl := P.single_exit L.meas L.profile.measurable hw.1 hU.measurableSet (δ n)
      (normalization d)
    rw [P.potential_extend (hd n),P.paired_extend (hd n)] at hl
    exact hl.symm
  constructor
  · refine h₁.congr' (Eventually.of_forall fun n => ?_)
    exact (hw.cost P hU L.meas L.profile.measurable (hd n) _ _).trans
      (physical_slice L hq hU hb (hd n) x).symm
  have h := h₁.add he
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have hh := P.double_exit (longitudinal_even hq) L.meas L.profile.measurable
    L.profile.origin hw.1 hU.measurableSet hw.2.1 (δ n) (normalization d)
  rw [P.potential_extend (hd n),P.potential_extend (hd n)] at hh
  exact hh.symm.trans (hw.cost P hU L.meas L.profile.measurable (hd n) _ _)

theorem force_lower
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hM : 0 ≤ M) (hw : BoundedVersion x w M)
    {y : ℕ → SliceField U (Body d)} (hy : Tendsto y atTop (𝓝 x)) :
    price hq U J a b w ≤ liminf (fun n => exteriorPrice hq J f (δ n) (y n)) atTop :=
  outer_lower L hq hU hU hb hd hdl hM hw hy

-- claim: P19-t7-1@1
/-- Recovery and the unrestricted strong L² lower estimate at an
individual bounded target with controlled boundary decay. The
competitors obey no boundary decay assumption. The result is at
the level of the interior slice integral. -/
theorem decay_recovery
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hM : 0 ≤ M) (hw : BoundedVersion x w M)
    (hc : Convex ℝ U) {G : Body d → ℝ} (hG : IntegrableOn G U)
    (hg : ∀ᵐ y ∂volume.restrict U, 0 ≤ G y) (hex : ExitControl U w G) :
    Tendsto (fun n => ENNReal.ofReal (Horizon.PD (δ n) J f x)) atTop (𝓝 (price hq U J a b w)) ∧
    ∀ y : ℕ → SliceField U (Body d), Tendsto y atTop (𝓝 x) →
      price hq U J a b w ≤
        liminf (fun n => ENNReal.ofReal (Horizon.PD (δ n) J f (y n))) atTop := by
  refine ⟨(vanishing_price L hq hU hb hd hdl hM hw hc hG hg hex).1,?_⟩
  intro y hy
  have h := lower_price L hq hU hb hU hb hd hdl hM hw hy
  rwa [centerPrice,← two_mul,ENNReal.div_eq_inv_mul,← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by simp),one_mul] at h

#print axioms vanishing_price
#print axioms force_lower
#print axioms decay_recovery

end NonLocalLib.Application.P19Slicing
