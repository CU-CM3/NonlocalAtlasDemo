module

public import NonLocalLib.Application.F2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.F2

variable {X : Type*}

theorem supInfComparison {S : Set X} {u : X → ℝ} {C : ℝ} (hne : S.Nonempty)
    (hc : 0 < C) (h : ∀ x ∈ S, ∀ y ∈ S, u x ≤ C * u y) :
    sSup (u '' S) ≤ C * sInf (u '' S) := by
  apply csSup_le (hne.image u)
  rintro _ ⟨x,hx,rfl⟩
  rw [mul_comm, ← div_le_iff₀ hc]
  apply le_csInf (hne.image u)
  rintro _ ⟨y,hy,rfl⟩
  rw [div_le_iff₀ hc, mul_comm]
  exact h x hx y hy

section
variable [NormedAddCommGroup X]

/-- The x-dependent part of the ball Poisson kernel. -/
def poisson (r s : ℝ) (n : ℕ) (x z : X) := (r^2 - ‖x‖^2) ^ s / ‖x - z‖ ^ n

theorem poissonRatio {x y z : X} {r s : ℝ} (n : ℕ) (hr : 0 < r) (hs : 0 < s)
    (hx : ‖x‖ ≤ r/2) (hy : ‖y‖ ≤ r/2) (hz : r ≤ ‖z‖) :
    poisson r s n x z ≤ ((4/3:ℝ)^s * 3^n) * poisson r s n y z := by
  have hx' : 0 < ‖x-z‖ := by linarith [norm_sub_norm_le z x, norm_sub_rev z x]
  have hy' : 0 < ‖y-z‖ := by linarith [norm_sub_norm_le z y, norm_sub_rev z y]
  have hdist : ‖y-z‖ ≤ 3*‖x-z‖ := by
    linarith [norm_sub_le y z, norm_sub_norm_le z x, norm_sub_rev z x]
  have htop : r^2 - ‖x‖^2 ≤ (4/3:ℝ) * (r^2 - ‖y‖^2) := by
    nlinarith [sq_nonneg ‖x‖, pow_le_pow_left₀ (norm_nonneg _) hy 2]
  have hn : 0 ≤ r^2 - ‖x‖^2 := by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx 2]
  have hn' : 0 ≤ r^2 - ‖y‖^2 := by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hy 2]
  have h := Real.rpow_le_rpow hn htop hs.le
  rw [Real.mul_rpow (by norm_num) hn'] at h
  have h' := pow_le_pow_left₀ (norm_nonneg _) hdist n
  rw [mul_pow] at h'
  rw [poisson, poisson, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul h h' (by positivity) (by positivity)).trans_eq (by ring)

-- claim: F2-t5-1@1
/-- Theorem 5.1 for a nonnegative exterior Poisson representation.
Absorb the positive normalization and radial exterior weight in w. Prove
the interior kernel ratio, integrate it and derive the supremum-infimum
bound on the half-ball. The ball representation from fractional harmonicity
is an additional input, distinct from the extension proof in the paper. -/
theorem interiorHarnack [MeasurableSpace X] (μ : Measure X)
    (n : ℕ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (w f : X → ℝ) (hp : ∀ᵐ z ∂μ, 0 ≤ w z) (hz : ∀ᵐ z ∂μ, r ≤ ‖z‖)
    (hi : ∀ x, ‖x‖ < r/2 → Integrable (fun z => w z * poisson r s n x z) μ)
    (hf : ∀ x, ‖x‖ < r/2 → f x = ∫ z, w z * poisson r s n x z ∂μ) :
    sSup (f '' Metric.ball 0 (r/2)) ≤
      ((4/3:ℝ)^s * 3^n) * sInf (f '' Metric.ball 0 (r/2)) := by
  apply supInfComparison (Metric.nonempty_ball.mpr (half_pos hr)) (by positivity)
  intro x hx y hy
  rw [Metric.mem_ball,dist_zero_right] at hx hy
  rw [hf x hx, hf y hy, ← integral_const_mul]
  apply integral_mono_ae (hi x hx) ((hi y hy).const_mul _)
  filter_upwards [hp,hz] with z hw h
  rw [mul_left_comm ((4/3:ℝ)^s * 3^n)]
  exact mul_le_mul_of_nonneg_left (poissonRatio n hr hs hx.le hy.le h) hw

#print axioms interiorHarnack

end

-- claim: F2-t5-3@1
/-- Theorem 5.3, chaining boundary comparisons on overlapping charts.
Each transition controls the cross-products of the two positive traces.
A uniformly bounded chain length gives a uniform ratio Harnack inequality.
Constructing the charts, the boundary estimate on each chart and the
nonvanishing denominator are hypotheses. -/
theorem boundaryChain {S : Set X} (hne : S.Nonempty) (f g : X → ℝ)
    (hg : ∀ x ∈ S, 0 < g x) (N : ℕ) {C : ℝ} (hc : 0 < C)
    (path : ∀ x ∈ S, ∀ y ∈ S, ∃ a : ℕ → X, a 0 = x ∧ a N = y ∧
      (∀ k ≤ N, a k ∈ S) ∧
      ∀ k < N, f (a k) * g (a (k+1)) ≤ C * f (a (k+1)) * g (a k)) :
    sSup ((fun x => f x / g x) '' S) ≤
      C^N * sInf ((fun x => f x / g x) '' S) := by
  apply supInfComparison hne (pow_pos hc _)
  intro x hx y hy
  obtain ⟨a,rfl,rfl,ha,step⟩ := path x hx y hy
  have bound (k : ℕ) (hk : k ≤ N) : f (a 0) / g (a 0) ≤ C^k * (f (a k) / g (a k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h : f (a k) / g (a k) ≤ C * (f (a (k+1)) / g (a (k+1))) := by
        rw [← mul_div_assoc, div_le_div_iff₀ (hg _ (ha _ (by omega))) (hg _ (ha _ hk))]
        exact step k hk
      rw [pow_succ, mul_assoc]
      exact (ih (by omega)).trans (mul_le_mul_of_nonneg_left h (pow_pos hc _).le)
  exact bound N le_rfl

#print axioms boundaryChain

end NonLocalLib.Application.F2
