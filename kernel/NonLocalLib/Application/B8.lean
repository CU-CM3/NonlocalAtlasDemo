module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# B8 · evolution in energy eigenmodes

The coefficient calculation keeps the generator convention explicit. Each
nonnegative rate is the eigenvalue of the positive generator, so the scalar
equation has the negative rate. The identification with the integral kernel
and the normalization of its energy form must be justified separately.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace NonLocalLib.Application.B8

/-- The scalar coefficient system in a prescribed spectral representation. -/
structure Solves (rate initial : ℕ → ℝ) (T : ℝ) (u : ℕ → ℝ → ℝ) : Prop where
  start : ∀ n, u n 0 = initial n
  cont : ∀ n, ContinuousOn (u n) (Icc 0 T)
  equation : ∀ n t, t ∈ Ioo 0 T → HasDerivAt (u n) (-rate n * u n t) t

variable {rate initial : ℕ → ℝ} {T : ℝ}

theorem Solves.unique {u v : ℕ → ℝ → ℝ} (hu : Solves rate initial T u)
    (hv : Solves rate initial T v) (pos : ∀ n, 0 ≤ rate n) (n : ℕ) :
    EqOn (u n) (v n) (Icc 0 T) := by
  let d := fun t => (u n t - v n t) ^ 2
  have diff (t : ℝ) (ht : t ∈ interior (Icc 0 T)) :
      HasDerivAt d (-2 * rate n * d t) t := by
    rw [interior_Icc] at ht
    convert ((hu.equation n t ht).sub (hv.equation n t ht)).pow 2 using 1
    (unfold d; norm_num; ring)
  have decrease : AntitoneOn d (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (((hu.cont n).sub (hv.cont n)).pow 2)
      (fun t ht => (diff t ht).differentiableAt.differentiableWithinAt)
    intro t ht
    change deriv d t ≤ 0
    rw [(diff t ht).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pos n)) (sq_nonneg _)
  intro t ht
  have bound := decrease (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  unfold d at bound
  rw [hu.start, hv.start, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] at bound
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm bound (sq_nonneg _)))

/-- A single coefficient dissipates precisely half its energy drop in
the squared time-derivative norm. -/
theorem dissipation {a : ℝ} {g : ℝ → ℝ} (time : 0 ≤ T)
    (ode : ∀ t, HasDerivAt g (-a * g t) t) :
    (∫ t in Icc 0 T, (deriv g t) ^ 2) = (a * (g 0) ^ 2 - a * (g T) ^ 2) / 2 := by
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (ode t).continuousAt
  have cd : Continuous (deriv g) := by
    rw [show deriv g = fun t => -a * g t from funext fun t => (ode t).deriv]
    exact continuous_const.mul cg
  have primitive (t : ℝ) :
      HasDerivAt (fun x => (-a / 2) * (g x) ^ 2) ((deriv g t) ^ 2) t := by
    rw [(ode t).deriv]
    convert ((ode t).pow 2).const_mul (-a / 2) using 1
    (norm_num; ring)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le time,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitive t)
      ((cd.pow 2).intervalIntegrable _ _)]
  ring

-- claim: B8-t4-1@1
/-- Theorem 4.1, pp. 351–352. In countably many energy eigenmodes construct
the unique evolution, prove the uniform energy bound and sum the exact time
derivative dissipation identity. The spectral representation, the form
domain for zero exterior data and reconstruction of the Hilbert-valued
Sobolev path are inputs still needed for (4.5). The proof does not assume
the energy domain is closed in the ambient L² norm. -/
theorem evolution (time : 0 < T) (pos : ∀ n, 0 ≤ rate n)
    (finite : Summable (fun n => rate n * (initial n) ^ 2)) :
    ∃ u : ℕ → ℝ → ℝ, Solves rate initial T u ∧
      (∀ v, Solves rate initial T v → ∀ n, EqOn (u n) (v n) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, Summable (fun n => rate n * (u n t) ^ 2) ∧
        ∑' n, rate n * (u n t) ^ 2 ≤ ∑' n, rate n * (initial n) ^ 2) ∧
      Summable (fun n => ∫ t in Icc 0 T, (deriv (u n) t) ^ 2) ∧
      (∫ t in Icc 0 T, ∑' n, (deriv (u n) t) ^ 2) =
        ((∑' n, rate n * (initial n) ^ 2) - ∑' n, rate n * (u n T) ^ 2) / 2 := by
  let u := fun n t => initial n * Real.exp (-rate n * t)
  have start (n : ℕ) : u n 0 = initial n := by simp [u]
  have ode (n : ℕ) (t : ℝ) : HasDerivAt (u n) (-rate n * u n t) t := by
    convert (((hasDerivAt_id' t).const_mul (-rate n)).exp).const_mul (initial n) using 1
    (unfold u; ring)
  have cont (n : ℕ) : Continuous (u n) :=
    continuous_iff_continuousAt.mpr fun t => (ode n t).continuousAt
  have solved : Solves rate initial T u :=
    ⟨start, fun n => (cont n).continuousOn, fun n t _ => ode n t⟩
  have le (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
      rate n * (u n t) ^ 2 ≤ rate n * (initial n) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (pos n)
    have exp := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pos n)) ht)
    unfold u
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (Real.exp_pos _).le exp)
  have series (t : ℝ) (ht : 0 ≤ t) : Summable (fun n => rate n * (u n t) ^ 2) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (pos n) (sq_nonneg _)) (le t ht) finite
  have integrate (n : ℕ) : IntegrableOn (fun t => (deriv (u n) t) ^ 2) (Icc 0 T) := by
    rw [show deriv (u n) = fun t => -rate n * u n t from funext fun t => (ode n t).deriv]
    exact ((continuous_const.mul (cont n)).pow 2).integrableOn_Icc
  have sum : Summable (fun n => ∫ t in Icc 0 T, (deriv (u n) t) ^ 2) := by
    simpa only [fun n => dissipation time.le (ode n), start] using
      (finite.sub (series T time.le)).div_const 2
  refine ⟨u, solved, fun v hv => solved.unique hv pos, ?_, sum, ?_⟩
  · exact fun t ht => ⟨series t ht.1, (series t ht.1).tsum_le_tsum (le t ht.1) finite⟩
  · have normSum : Summable (fun n => ∫ t in Icc 0 T, ‖(deriv (u n) t) ^ 2‖) := by
      simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using sum
    rw [← integral_tsum_of_summable_integral_norm integrate normSum]
    simp_rw [fun n => dissipation time.le (ode n), start]
    rw [tsum_div_const, finite.tsum_sub (series T time.le)]

#print axioms evolution

end NonLocalLib.Application.B8
