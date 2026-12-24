module

public import NonLocalLib.Kernel.PowerConcentration
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N10 · The two normalizations of a truncated power law

For a one-dimensional test with homogeneous exterior extension,
q(t) stands for (2u(x) − u(x+t) − u(x−t))/t². Put q(0) = −u''(x).
Then r^(a−1)q(r), a = 2−2s, is the paired integrand in (5.13)–(5.14).
-/
@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N10PowerLimits
open Filter Topology MeasureTheory Set NonLocalLib.Kernel.PowerConcentration

def truncated (a : ℝ) (q : ℝ → ℝ) (h : ℝ) :=
  ∫ t in (0 : ℝ)..h, t ^ (a - 1) * q t

lemma rescale {a h : ℝ} (hh : 0 < h) (q : ℝ → ℝ) :
    a / h ^ a * truncated a q h = NonLocalLib.Kernel.PowerConcentration.average a (fun y => q (h * y)) := by
  let f := fun t : ℝ => t ^ (a - 1) * q t
  have changeV := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ)) f hh.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at changeV
  have eq : NonLocalLib.Kernel.PowerConcentration.average a (fun y => q (h * y)) =
      (a / h ^ (a - 1)) * ∫ y in (0 : ℝ)..1, f (h * y) := by
    unfold NonLocalLib.Kernel.PowerConcentration.average
    rw [← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    unfold f weight
    rw [Real.mul_rpow hh.le hy.1.le]
    have h0 := Real.rpow_pos_of_pos hh (a - 1)
    field_simp
  rw [eq, changeV, Real.rpow_sub hh, Real.rpow_one]
  unfold truncated f
  field_simp

-- claim: N10-result-3@1
/-- Figure 5.2 and (5.13)–(5.14), pp. 40–41. For a fixed 0 < s < 1,
the same paired integral tends to the whole half-line integral at
infinity with the fractional normalization, and to q(0) at zero after
normalizing its second moment. This proves the radial limit step.
Integrability and continuity of the centered quotient are hypotheses.
The angular calculation in higher dimensions is not included. -/
theorem both {s : ℝ} (hs : 0 < s) (hs' : s < 1) (C : ℝ) (q : ℝ → ℝ)
    (cont : ContinuousOn q (Icc 0 1))
    (int : IntegrableOn (fun t : ℝ => t ^ ((2 - 2 * s) - 1) * q t) (Ioi 0)) :
    let a := 2 - 2 * s
    Tendsto (fun h => C * truncated a q h) atTop
      (𝓝 (C * ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * q t)) ∧
    Tendsto (fun h => a / h ^ a * truncated a q h) (𝓝[>] 0) (𝓝 (q 0)) := by
  intro a
  have ha : a ∈ Ioo (0 : ℝ) 2 := by unfold a; constructor <;> linarith
  refine ⟨(intervalIntegral_tendsto_integral_Ioi 0 int tendsto_id).const_mul C, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r, hr, near⟩ := Metric.continuousWithinAt_iff.mp
    (cont 0 (left_mem_Icc.mpr zero_le_one)) (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr zero_lt_one)] with h hh
  have hl := hh.1
  have hm := (lt_min_iff.mp hh.2).2
  have mem (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : h * y ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hl.le hy.1, (mul_le_of_le_one_right hl.le hy.2).trans hm.le⟩
  have hq : ContinuousOn (fun y => q (h * y)) (Icc (0 : ℝ) 1) :=
    cont.comp (continuous_const.mul continuous_id).continuousOn mem
  rw [Real.dist_eq, rescale hl q]
  have e := moment_bound ha.1 hq (c := q 0) (b := ε / 2) (k := 0) (by
    intro y hy
    rw [zero_mul, add_zero]
    have small : dist (h * y) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hl.le hy.1.le)]
      exact (mul_le_of_le_one_right hl.le hy.2).trans_lt (lt_min_iff.mp hh.2).1
    simpa only [Real.dist_eq] using
      (near (mem y ⟨hy.1.le, hy.2⟩) small).le)
  exact e.trans_lt (by linarith)

#print axioms both
end NonLocalLib.Application.N10PowerLimits
