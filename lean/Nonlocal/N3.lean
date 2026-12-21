import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Tao–Tian–Du (2017), §3. The zero-mean space, kernel estimates and
boundary comparison principle are inputs. No boundary data are inferred from a simulation. -/
namespace Nonlocal.N3
open Filter Topology MeasureTheory

variable {H : Type*} [NormedAddCommGroup H]

-- claim: N3-t3-3@1
/-- Test the weak equation with the solution. A common Poincaré constant c gives
    the same operator bound for each solution map S on the zero-mean Hilbert space.
    还需证明实际解算子存在，以及 c 对视界一致。 -/
theorem inverseBound [InnerProductSpace ℝ H] (S : H →L[ℝ] H) (B : H → H → ℝ)
    {c : ℝ} (hc : 0 < c)
    (coercive : ∀ f, c * ‖S f‖ ^ 2 ≤ B (S f) (S f))
    (weak : ∀ f, B (S f) (S f) = inner ℝ f (S f)) :
    ‖S‖ ≤ 1 / c := by
  apply S.opNorm_le_bound (div_nonneg zero_le_one hc.le)
  intro f
  rcases (norm_nonneg (S f)).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg (div_nonneg zero_le_one hc.le) (norm_nonneg _)
  have h := (coercive f).trans ((weak f).trans_le (real_inner_le_norm _ _))
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [h]
#print axioms inverseBound

-- claim: N3-t3-5@1
/-- For every sequence of horizons, compactness and identification of all cluster
    points by the Neumann weak equation imply convergence, by uniqueness.
    极限方程、零均值及紧性传递是独立前提。 -/
theorem localLimit (u : ℕ → H) (u₀ : H) (B : H → H → ℝ) (F : H → ℝ)
    (compactness : ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
      ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∃ v, Tendsto (u ∘ n ∘ m) atTop (𝓝 v))
    (identify : ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ v, Tendsto (u ∘ n) atTop (𝓝 v) →
      ∀ w, B v w = F w)
    (localWeak : ∀ w, B u₀ w = F w)
    (sub : ∀ v w z, B (v - w) z = B v z - B w z)
    (definite : ∀ w, B w w = 0 → w = 0) :
    Tendsto u atTop (𝓝 u₀) := by
  apply tendsto_of_subseq_tendsto
  intro n hn
  obtain ⟨m, hm, v, hv⟩ := compactness n hn
  have hweak := identify (n ∘ m) (hn.comp hm) v hv
  have heq : v = u₀ := sub_eq_zero.mp (definite _ (by rw [sub, hweak, localWeak, sub_self]))
  exact ⟨m, heq ▸ hv⟩
#print axioms localLimit

-- claim: N3-t3-10@1
/-- A two-sided comparison argument on a domain including the constrained collar.
    L denotes the positive operator. The barrier need not have a uniform positive image.
    屏障构造、残差界和比较原理留给具体核。 -/
theorem barrierBound {X : Type*} (L : (X → ℝ) → (X → ℝ))
    (e b : X → ℝ) (δ C : ℝ)
    (Ω : Set X)
    (comparison : ∀ u v, (∀ x ∈ Ω, L u x ≤ L v x) → (∀ x ∉ Ω, u x ≤ v x) → u ≤ v)
    (collar : ∀ x ∉ Ω, e x = 0 ∧ 0 ≤ b x)
    (scale : ∀ (a : ℝ) x, L (fun y => a * b y) x = a * L b x)
    (residual : ∀ x ∈ Ω, |L e x| ≤ δ ^ 2 * L b x) (bounded : ∀ x ∈ Ω, b x ≤ C) :
    ∀ x ∈ Ω, |e x| ≤ C * δ ^ 2 := by
  have upper : e ≤ fun y => δ ^ 2 * b y := by
    apply comparison
    · intro x hx
      rw [scale]
      exact (abs_le.mp (residual x hx)).2
    · intro x hx
      rw [(collar x hx).1]
      exact mul_nonneg (sq_nonneg δ) (collar x hx).2
  have lower : (fun y => -(δ ^ 2) * b y) ≤ e := by
    apply comparison
    · intro x hx
      rw [scale, neg_mul]
      exact (abs_le.mp (residual x hx)).1
    · intro x hx
      rw [(collar x hx).1, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg (sq_nonneg δ) (collar x hx).2)
  intro x hx
  have h := mul_le_mul_of_nonneg_left (bounded x hx) (sq_nonneg δ)
  exact abs_le.mpr ⟨by nlinarith only [lower x, h], by nlinarith only [upper x, h]⟩
#print axioms barrierBound

-- claim: N3-t3-11@1
/-- Formula (31). Subtracting the load correction cancels the affine Taylor term.
    一阶矩必须可积。仅处理左端的线性项，余项及边界误差仍需估计。 -/
theorem fluxCancellation (ρ r : ℝ → ℝ) (x a δ : ℝ)
    (hm : IntegrableOn (fun y => ρ y * (y - x)) (Set.Ioo (-δ) 0))
    (hr : IntegrableOn r (Set.Ioo (-δ) 0)) :
    (∫ y in Set.Ioo (-δ) 0, (2 * a * ρ y * (y - x) + r y)) -
      2 * a * (∫ y in Set.Ioo (-δ) 0, ρ y * (y - x)) =
    ∫ y in Set.Ioo (-δ) 0, r y := by
  simp_rw [mul_assoc (2 * a)]
  rw [integral_add (hm.integrable.const_mul (2 * a)) hr.integrable,
    integral_const_mul, add_sub_cancel_left]
#print axioms fluxCancellation

end Nonlocal.N3
