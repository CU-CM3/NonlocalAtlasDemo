module

public import NonLocalLib.Application.P6
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P6Fractional
open NonLocalLib.Application.P6

def weight (m : ℕ → ℝ) (n : ℕ) := 1 + (m n)^2

/-- A high-frequency estimate extends to all indices after inclusion
of the L² term. The new constant may depend on the finite low band. -/
theorem compare (f g : ℕ → ℝ) (N : ℕ) (C : ℝ)
    (h : ∀ n ≥ N, |f n| ≤ C * |g n|) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, weight f n ≤ K * weight g n := by
  have htail : ∃ K : ℝ, 0 < K ∧ ∀ n ≥ N, weight f n ≤ K * weight g n := by
    refine ⟨1+C^2, by positivity, fun n hn => ?_⟩
    have he := pow_le_pow_left₀ (abs_nonneg _) (h n hn) 2
    rw [sq_abs, mul_pow, sq_abs] at he
    unfold weight
    linarith only [he, sq_nonneg C, sq_nonneg (g n)]
  clear h
  induction N with
  | zero =>
    obtain ⟨K, hK, hk⟩ := htail
    exact ⟨K, hK, fun n => hk n (Nat.zero_le n)⟩
  | succ n ih =>
    obtain ⟨K, hK, hk⟩ := htail
    apply ih
    refine ⟨max K (weight f n), hK.trans_le (le_max_left _ _), fun j hj => ?_⟩
    have hg : 1 ≤ weight g j := by unfold weight; exact le_add_of_nonneg_right (sq_nonneg _)
    rcases hj.eq_or_lt with h | h
    · subst j
      exact (le_max_right _ _).trans (le_mul_of_one_le_right
        (hK.le.trans (le_max_left _ _)) hg)
    · exact (hk j h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))

theorem transfer {f g : ℕ → ℝ} {K : ℝ}
    (h : ∀ n, weight f n ≤ K * weight g n)
    {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (hs : Summable (fun n => weight g n * u n)) :
    Summable (fun n => weight f n * u n) ∧
    (∑' n, weight f n * u n) ≤ K * ∑' n, weight g n * u n := by
  have hle (n : ℕ) : weight f n * u n ≤ K * (weight g n * u n) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h n) (hu n)
  have hi := Summable.of_nonneg_of_le (fun n => mul_nonneg
    (show 0 ≤ weight f n by unfold weight; positivity) (hu n)) hle (hs.mul_left K)
  rw [← tsum_mul_left]
  exact ⟨hi, hi.tsum_le_tsum hle (hs.mul_left K)⟩

-- claim: P6-result-6@1
/-- Theorem 4 at a fixed horizon. Given the two tail symbol estimates,
derive equivalent inhomogeneous Fourier energies and equal finiteness
domains with constants independent of the field. u n combines the two
squared Fourier coefficients at ±n, counting zero only once. The tail
sine-integral estimates and the spatial Fourier identification are inputs. -/
theorem fractional {δ α : ℝ} (ρ : ℝ → ℝ)
    (N : ℕ) (a b : ℝ)
    (hupp : ∀ n : ℕ, n ≥ N → |factor δ ρ n| ≤ a * |(n : ℝ)^α|)
    (hlow : ∀ n : ℕ, n ≥ N → |(n : ℝ)^α| ≤ b * |factor δ ρ n|) :
    let m := fun n : ℕ => factor δ ρ n
    let p := fun n : ℕ => (n : ℝ)^α
    ∃ K L : ℝ, 0 < K ∧ 0 < L ∧ ∀ u : ℕ → ℝ, (∀ n, 0 ≤ u n) →
      (Summable (fun n => weight m n * u n) ↔ Summable (fun n => weight p n * u n)) ∧
      (Summable (fun n => weight p n * u n) →
        (∑' n, weight m n * u n) ≤ K * (∑' n, weight p n * u n) ∧
        (∑' n, weight p n * u n) ≤ L * (∑' n, weight m n * u n)) := by
  intro m p
  obtain ⟨K, hK, hk⟩ := compare m p N a hupp
  obtain ⟨L, hL, hl⟩ := compare p m N b hlow
  refine ⟨K, L, hK, hL, fun u hu => ⟨⟨fun h => (transfer hl hu h).1,
    fun h => (transfer hk hu h).1⟩, ?_⟩⟩
  intro h
  obtain ⟨h₁, h₂⟩ := transfer hk hu h
  exact ⟨h₂, (transfer hl hu h₁).2⟩
#print axioms fractional

end NonLocalLib.Application.P6Fractional
