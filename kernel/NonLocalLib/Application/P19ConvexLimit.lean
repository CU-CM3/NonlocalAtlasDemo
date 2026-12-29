module
public import NonLocalLib.Application.P19PhysicalPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two exact limiting inequalities for the physical cohesive potential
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
/-- Fixed fields in (6.33). For convex bodies, compute the limit
as a sum of two section integrals with specified observation sets.
The larger set contains the closure of the physical body. No equality
of its section cost with the interior price is used. -/
theorem fixed_price
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hM : 0 ≤ M) (hw : BoundedVersion x w M)
    (hi : closure U ⊆ O) (hc : Convex ℝ U) :
    Tendsto (fun n => ENNReal.ofReal (Horizon.PD (δ n) J f x)) atTop (𝓝 (centerPrice hq U O J a b w)) := by
  refine ((longitudinal hq).window_limit (longitudinal_even hq)
    hq (normalization_nonneg d) L.cap L.meas L.bound L.nonneg L.concave L.continuous L.initial L.start L.stop hU hb hd hdl hw.1 hw.mem hM hw.2.2.1 hO hB hi hw.2.1 hc).congr' ?_
  filter_upwards with n
  rw [physical_slice L hq hU hb (hd n)]
  exact hw.cost (longitudinal hq) hU L.meas L.profile.measurable (hd n) _ _

-- claim: P19-t7-1@1
/-- The lower inequality with the starting point in the body. Only
the limit field needs an essential bound. The lower target is the
average of a larger-window and an interior section integral. This
direction permits a nonconvex body and arbitrary strong L² competitors. -/
theorem lower_price
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hM : 0 ≤ M) (hw : BoundedVersion x w M)
    {y : ℕ → SliceField U (Body d)} (hy : Tendsto y atTop (𝓝 x)) :
    centerPrice hq U O J a b w ≤
      liminf (fun n => ENNReal.ofReal (Horizon.PD (δ n) J f (y n))) atTop := by
  have h := (longitudinal hq).window_lower (longitudinal_even hq)
    hq (normalization_nonneg d) L.cap L.meas L.bound L.nonneg L.concave L.continuous L.initial L.start L.stop hU hb hd hdl hw.1 hw.mem hM hw.2.2.1 hO hB hw.2.1 (fun n => zero_meas hU (y n))
    (hw.strong hU hy) (fun _ _ ht => indicator_of_notMem ht _)
  simp_rw [physical_slice L hq hU hb (hd _)]
  exact h

-- claim: P19-t7-1@1
/-- Equations (7.1) and (7.2) with explicitly specified sliced
energy on open convex bodies. For every bounded L² target, the
constant sequence realizes the price and competes with all strongly
convergent sequences. The identification with multidimensional
strain and surface measures is a separate step. -/
theorem physical_recovery
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M)
    (hi : closure U ⊆ O) (hc : Convex ℝ U) :
    ∃ w, BoundedVersion x w M ∧
      Tendsto (fun n => ENNReal.ofReal (Horizon.PD (δ n) J f x)) atTop (𝓝 (centerPrice hq U O J a b w)) ∧
      ∀ y : ℕ → SliceField U (Body d), Tendsto y atTop (𝓝 x) →
        centerPrice hq U O J a b w ≤
          liminf (fun n => ENNReal.ofReal (Horizon.PD (δ n) J f (y n))) atTop := by
  obtain ⟨u,hu⟩ := has_version hU hM hx
  exact ⟨u,hu,fixed_price L hq hU hb hO hB hd hdl hM hu hi hc,
    fun _ hy => lower_price L hq hU hb hO hB hd hdl hM hu hy⟩

#print axioms fixed_price
#print axioms lower_price
#print axioms physical_recovery

end NonLocalLib.Application.P19Slicing
