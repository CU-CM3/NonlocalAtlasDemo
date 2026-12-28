module

public import NonLocalLib.Application.I6FifthGauge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Central dilations and the boundary projection
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

namespace Hub
variable (P : Hub T)

def expand (r : ℝ) (x : Plane d) := P.o + r • (x-P.o)

theorem expand_cont (r : ℝ) : Continuous (P.expand r) :=
  by unfold expand; fun_prop

theorem chain (r s : ℝ) (x : Plane d) :
    P.expand r (P.expand s x) = P.expand (r*s) x := by
  simp [expand,mul_smul]

theorem expand_one (x : Plane d) : P.expand 1 x = x := by simp [expand]

theorem radius_expand {r : ℝ} (hr : 0 ≤ r) (x : Plane d) :
    P.radius (P.expand r x) = r * P.radius x := by
  simp [radius,expand,gauge_smul_of_nonneg hr]

def site (x : Plane d) := P.expand (P.radius x)⁻¹ x

theorem site_meas : Measurable P.site :=
  measurable_const.add ((P.radius_cont.measurable.inv).smul
    (measurable_id.sub measurable_const))

theorem site_expand {r : ℝ} (hr : 0 < r) (x : Plane d) :
    P.site (P.expand r x) = P.site x := by
  rw [site,site,P.radius_expand hr.le,P.chain,mul_inv_rev, mul_assoc,inv_mul_cancel₀ hr.ne',
    mul_one]

theorem recover (x : Plane d) : P.expand (P.radius x) (P.site x) = x := by
  by_cases hx : x = P.o
  · simp [hx,site,expand]
  rw [site,P.chain,mul_inv_cancel₀ (mt (P.radius_zero x).mp hx),P.expand_one]

theorem site_mem {x : Plane d} (hx : x ≠ P.o) : P.site x ∈ frontier (body T) := by
  rw [← P.edge,site,P.radius_expand (inv_nonneg.mpr (P.radius_nn x)),
    inv_mul_cancel₀ (mt (P.radius_zero x).mp hx)]

def joint (x : Plane d) := (P.site x,P.radius x)

theorem joint_meas : Measurable P.joint := P.site_meas.prodMk P.radius_cont.measurable

#print axioms site_mem
#print axioms recover

end Hub

end NonLocalLib.Application.I6.Graded.Fifth
