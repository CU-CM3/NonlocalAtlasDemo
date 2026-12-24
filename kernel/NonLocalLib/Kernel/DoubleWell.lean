module

public import NonLocalLib.Kernel.Evolution
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quartic double-well energy

One exact scalar identity underlies the stabilised Euler method and the
ETD energy estimate. The same cubic has a continuous inverse on its range
at and above the critical interaction strength.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.DoubleWell
open Filter Topology

def potential (x : ℝ) := (x ^ 2 - 1) ^ 2 / 4

def threshold (x y : ℝ) := x ^ 2 / 2 + (y + x) ^ 2 / 4 - 1 / 2

theorem increment (x y A : ℝ) :
    potential y - potential x + (A - threshold x y) * (y - x) ^ 2 =
      (x ^ 3 - x + A * (y - x)) * (y - x) := by
  unfold potential threshold
  ring

theorem threshold_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : threshold x y ≤ 1 := by
  have hxy : |y + x| ≤ 2 := (abs_add_le y x).trans (by linarith)
  have h1 := pow_le_pow_left₀ (abs_nonneg x) hx 2
  have h2 := pow_le_pow_left₀ (abs_nonneg (y + x)) hxy 2
  rw [sq_abs] at h1 h2
  unfold threshold
  linarith only [h1, h2]

/-- At the critical value a = 0 the inverse need not be Lipschitz, so we
use the uniform cubic modulus and do not divide by a. -/
theorem modulus {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    |x - y| ^ 3 ≤ 4 * |x ^ 3 + a * x - (y ^ 3 + a * y)| := by
  by_cases h : x = y
  · simp [h]
  apply le_of_mul_le_mul_right _ (abs_pos.mpr (sub_ne_zero.mpr h))
  rw [← pow_succ, mul_assoc, ← abs_mul]
  have h4 : |x - y| ^ 4 = (x - y) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  rw [h4]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  nlinarith only [Evolution.cubic_strong x y, mul_nonneg ha (sq_nonneg (x - y))]

theorem continuous_of_cubic {X : Type*} [TopologicalSpace X] {a : ℝ} (ha : 0 ≤ a)
    (u : X → ℝ) (hc : Continuous (fun x => u x ^ 3 + a * u x)) : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := Metric.tendsto_nhds.mp (hc.tendsto x) (ε ^ 3 / 4) (by positivity)
  filter_upwards [he] with y hy
  rw [Real.dist_eq] at hy ⊢
  by_contra! h
  have h3 := pow_le_pow_left₀ hε.le h 3
  linarith only [h3, modulus ha (u y) (u x), hy]

variable {ι : Type*} [Fintype ι]

def dot (x y : ι → ℝ) : ℝ := ∑ i, x i * y i

def energy (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (x : ι → ℝ) :=
  (∑ i, potential (x i)) + dot (L x) x / 2

def chemical (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (A : ℝ) (x y : ι → ℝ) (i : ι) :=
  L y i + (x i ^ 3 - x i + A * (y i - x i))

/-- Exact polarization of the nonlocal quadratic term; the operator may
already contain material constants such as ε². -/
theorem polarization (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (symm : ∀ u v, dot (L u) v = dot (L v) u) (x y : ι → ℝ) :
    dot (L y) y / 2 - dot (L x) x / 2 + dot (L (y - x)) (y - x) / 2 =
      dot (L y) (y - x) := by
  have h1 : dot (L (y - x)) (y - x) =
      dot (L y) y - dot (L y) x - dot (L x) y + dot (L x) x := by
    rw [map_sub]
    unfold dot
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    ring
  have h2 : dot (L y) (y - x) = dot (L y) y - dot (L y) x := by
    simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [h1, h2, symm x y]
  ring

/-- Full energy balance, including both nonnegative corrections. -/
theorem balance (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (symm : ∀ u v, dot (L u) v = dot (L v) u) (A : ℝ) (x y : ι → ℝ) :
    energy L y - energy L x + dot (L (y - x)) (y - x) / 2 +
      (∑ i, (A - threshold (x i) (y i)) * (y i - x i) ^ 2) =
      dot (chemical L A x y) (y - x) := by
  have hs : (∑ i, potential (y i)) - (∑ i, potential (x i)) +
      (∑ i, (A - threshold (x i) (y i)) * (y i - x i) ^ 2) =
      dot (chemical L A x y) (y - x) - dot (L y) (y - x) := by
    unfold dot
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [increment, chemical, Pi.sub_apply]
    ring
  unfold energy
  linarith only [hs, polarization L symm x y]

theorem decrease (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (symm : ∀ u v, dot (L u) v = dot (L v) u) (pos : ∀ u, 0 ≤ dot (L u) u)
    {A : ℝ} {x y : ι → ℝ} (ha : ∀ i, threshold (x i) (y i) ≤ A)
    (work : dot (chemical L A x y) (y - x) ≤ 0) :
    energy L y ≤ energy L x := by
  have hr := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    mul_nonneg (sub_nonneg.mpr (ha i)) (sq_nonneg (y i - x i)))
  linarith only [hr, pos (y - x), balance L symm A x y, work]

end NonLocalLib.Kernel.DoubleWell
