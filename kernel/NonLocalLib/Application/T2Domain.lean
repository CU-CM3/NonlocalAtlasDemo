module

public import NonLocalLib.Application.T2Gain
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
# T2 · A dense class of differentiable translation orbits

A time average of translates lies in the domain of the transport
generator, even for rough initial data in L¹. This avoids a regularity
hypothesis on the datum in the vanishing horizon result.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Upwind
open scoped Interval
open Set MeasureTheory Filter Topology

def orbit (u : X) (t : ℝ) := shift t u

def Tangent (u d : X) := ∀ t, HasDerivAt (orbit u) (shift t d) t

def primitive (u : X) (t : ℝ) := ∫ r in (0:ℝ)..t, shift r u

lemma prim_deriv (u : X) (t : ℝ) : HasDerivAt (primitive u) (shift t u) t :=
  intervalIntegral.integral_hasDerivAt_right (f := fun s => shift s u)
    ((continuous_shift u).intervalIntegrable _ _)
    ((continuous_shift u).aestronglyMeasurable.stronglyMeasurableAtFilter)
    (continuous_shift u).continuousAt

lemma prim_diff (u : X) (t r : ℝ) :
    shift t (primitive u r) = primitive u (t+r) - primitive u t := by
  have hi (a b) : IntervalIntegrable (fun s => shift s u) volume a b := (continuous_shift u).intervalIntegrable a b
  unfold primitive
  change (shift t).toContinuousLinearMap _ = _
  rw [← (shift t).toContinuousLinearMap.intervalIntegral_comp_comm (hi 0 r)]
  simp only [LinearIsometry.coe_toContinuousLinearMap,shift_add]
  rw [intervalIntegral.integral_comp_add_left (fun s => shift s u) t,
    add_zero,← intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t (t+r))]
  abel

theorem mean_tangent (u : X) (r : ℝ) :
    Tangent (r⁻¹ • primitive u r) (r⁻¹ • (shift r u - u)) := by
  intro t
  have e : orbit (r⁻¹ • primitive u r) =
      fun s => r⁻¹ • (primitive u (s+r) - primitive u s) := by
    ext1 s
    rw [orbit,map_smul,prim_diff]
  rw [e,map_smul,map_sub,shift_add]
  have v := (prim_deriv u (t+r)).scomp t ((hasDerivAt_id' t).add_const r)
  rw [one_smul] at v
  have d := (hasDerivAt_const t (r⁻¹)).smul (v.sub (prim_deriv u t))
  rw [zero_smul,add_zero] at d
  exact d

lemma small_move (u : X) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc (0:ℝ) r, ‖shift t u - u‖ ≤ ε := by
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp
    ((continuous_shift u).continuousAt (x := 0)) ε he
  refine ⟨r/2,half_pos hr,?_⟩
  intro t ht
  have b : dist t 0 < r := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ht.2 (half_lt_self hr)
  simpa only [shift_zero,dist_eq_norm] using (h b).le

theorem tangent_dense (u : X) {ε : ℝ} (he : 0 < ε) :
    ∃ v d, Tangent v d ∧ ‖v - u‖ ≤ ε := by
  obtain ⟨r,hr,h⟩ := small_move u he
  refine ⟨_,_,mean_tangent u r,?_⟩
  have diff : r⁻¹ • primitive u r - u =
      r⁻¹ • (∫ s in (0:ℝ)..r, shift s u - u) := by
    rw [intervalIntegral.integral_sub ((continuous_shift u).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const,sub_zero,smul_sub,
      inv_smul_smul₀ hr.ne']
    rfl
  have h' (t) (ht : t ∈ Ι (0:ℝ) r) : ‖shift t u - u‖ ≤ ε := by
    rw [uIoc_of_le hr.le] at ht
    exact h t ⟨ht.1.le,ht.2⟩
  have b := intervalIntegral.norm_integral_le_of_norm_le_const h'
  rw [diff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  exact (inv_mul_le_iff₀ hr).mpr (by simpa only [sub_zero,abs_of_pos hr,mul_comm] using b)

end NonLocalLib.Application.T2.Upwind
