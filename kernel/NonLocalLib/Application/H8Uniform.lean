module

public import NonLocalLib.Application.H8
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H8 · L1 consistency on a uniform grid

Stynes, O'Riordan and Gracia (2017), PDF pp. 7–8, (3.2)–(3.5).
For each cell use the restricted Lebesgue measure. The last
cell is treated separately because the Caputo kernel is singular.
-/

public section
namespace NonLocalLib.Application.H8Uniform
open MeasureTheory Real Finset NonLocalLib.Application.H8 NonLocalLib.Kernel.L1Formula

variable {Y : Type*} [MeasurableSpace Y] {τ M α : ℝ}

-- claim: H8-t3-2@1
/-- Temporal part of (3.5). The older cells enjoy cancellation against the constant
left-endpoint kernel. The increments of K telescope across cells.
In the application E is the time derivative minus its cell average.
Assume the cell-average properties and kernel bounds. The spatial
error and the scheme stability are separate from this estimate. -/
theorem truncation (n : ℕ) (μ : ℕ → Measure Y) [∀ i, IsFiniteMeasure (μ i)]
    (E W : ℕ → Y → ℝ) (K : ℕ → ℝ)
    (ht : 0 < τ) (hm : 0 ≤ M)
    (hk : 0 ≤ K 0) (hkn : K n ≤ τ^(-α))
    (mass : ∀ i < n, (μ i).real Set.univ = τ)
    (he : ∀ i ≤ n, ∀ᵐ x ∂(μ i), ‖E i x‖ ≤ M*τ)
    (hi : ∀ i < n, Integrable (E i) (μ i))
    (hc : ∀ i < n, (∫ x, E i x ∂(μ i)) = 0)
    (hw : ∀ i < n, ∀ᵐ x ∂(μ i), W i x ∈ Set.Icc (K i) (K (i+1)))
    (hf : ∀ i < n, Integrable (fun x => W i x * E i x) (μ i))
    (hl : Integrable (W n) (μ n)) (hn : ∀ᵐ x ∂(μ n), 0 ≤ W n x)
    (hs : (∫ x, W n x ∂(μ n)) ≤ τ^(1-α)/(1-α)) :
    |∑ i ∈ range (n+1), ∫ x, W i x * E i x ∂(μ i)| ≤
      M * (1 + (1-α)⁻¹) * τ^(2-α) := by
  have cell (i : ℕ) (h : i < n) :
      |∫ x, W i x * E i x ∂(μ i)| ≤ (K (i+1)-K i) * (M*τ) * τ := by
    have b : ∀ᵐ x ∂(μ i), ‖W i x * E i x - K i * E i x‖ ≤
        (K (i+1)-K i) * (M*τ) := by
      filter_upwards [hw i h, he i h.le] with x hx hy
      rw [← sub_mul, norm_mul, Real.norm_eq_abs (W i x-K i),
        abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact mul_le_mul (sub_le_sub_right hx.2 _) hy (norm_nonneg _)
        (sub_nonneg.mpr (hx.1.trans hx.2))
    have t := norm_integral_le_of_norm_le_const b
    rw [integral_sub (hf i h) ((hi i h).const_mul _), integral_const_mul,
      hc i h, mul_zero, sub_zero, Real.norm_eq_abs, mass i h] at t
    exact t
  have older : |∑ i ∈ range n, ∫ x, W i x * E i x ∂(μ i)| ≤ M * τ^(2-α) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (fun i h => cell i (mem_range.mp h))).trans ?_)
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_range_sub]
    have hs' : τ^(2-α) = τ^(-α) * τ^2 := by
      rw [show (2:ℝ)-α = -α + 2 by ring, rpow_add ht, rpow_two]
    rw [hs']
    linarith [mul_le_mul_of_nonneg_right ((sub_le_self _ hk).trans hkn)
      (show 0 ≤ M*τ^2 by positivity)]
  have last : |∫ x, W n x * E n x ∂(μ n)| ≤ τ^(1-α)/(1-α) * (M*τ) := by
    have b : ∀ᵐ x ∂(μ n), ‖W n x * E n x‖ ≤ W n x * (M*τ) := by
      filter_upwards [hn, he n le_rfl] with x hx hy
      rw [norm_mul, Real.norm_eq_abs (W n x), abs_of_nonneg hx]
      exact mul_le_mul_of_nonneg_left hy hx
    have t := norm_integral_le_of_norm_le (hl.mul_const _) b
    rw [integral_mul_const, Real.norm_eq_abs] at t
    exact t.trans (mul_le_mul_of_nonneg_right hs (by positivity))
  rw [sum_range_succ]
  refine (abs_add_le _ _).trans ((add_le_add older last).trans_eq ?_)
  rw [show τ^(2-α) = τ^(1-α)*τ by
    rw [show (2:ℝ)-α = 1-α+1 by ring, rpow_add_one ht.ne']]
  ring

#print axioms truncation

/-- The discrete stability estimate gives a mesh-independent
constant once the residual bound is available. Here the constant
B absorbs both the spatial consistency and the Caputo normalization. -/
theorem uniform_rate {X : Type*} [Fintype X]
    {u v f : ℕ → X → ℝ} {l d : X → X} {s : Set X} {c : X → ℝ}
    {N : ℕ} {T p h B : ℝ} {t : ℕ → ℝ}
    (ha : 0 < α) (ha' : α < 1) (ht0 : t 0 = 0)
    (ht : ∀ i j, i < j → j ≤ N → t i < t j) (hT : t N = T)
    (hT' : 0 < T) (hp : 0 < p) (hc : ∀ x, 0 ≤ c x)
    (hB : 0 ≤ B) (hτ : 0 < τ) (h0 : ∀ x, u 0 x = v 0 x)
    (hb : ∀ n ≤ N, ∀ x ∉ s, u n x = v n x)
    (hv : ∀ n, 0 < n → n ≤ N → ∀ x ∈ s, lineOp (weight α t) p h l d c v n x = f n x)
    (hu : ∀ n, 0 < n → n ≤ N → ∀ x ∈ s,
      |lineOp (weight α t) p h l d c u n x - f n x| ≤ B * (h^2 + τ^(2-α))) :
    ∀ n ≤ N, ∀ x, |u n x-v n x| ≤ gain α * (T^α * (B * (h^2 + τ^(2-α)))) := by
  apply transfer ha ha' ht0 ht hp hc (by positivity) h0 hb hv
  intro n hn hn' x hx
  have hl : t n ≤ T := by
    rw [← hT]
    rcases hn'.eq_or_lt with e|hh
    · rw [e]
    · exact (ht n N hh le_rfl).le
  have hpos : 0 ≤ t n := ht0 ▸ (ht 0 n hn hn').le
  exact mul_le_mul (rpow_le_rpow hpos hl ha.le) (hu n hn hn' x hx) (abs_nonneg _) (by positivity)

#print axioms uniform_rate

end NonLocalLib.Application.H8Uniform
