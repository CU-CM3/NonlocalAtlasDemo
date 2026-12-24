module

public import NonLocalLib.Kernel.ExtensionFlux
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral assembly of the extension equation

The horizontal part is represented by any sequence of positive
eigenvalues. Convergence is proved directly in the weighted square sums,
including the negative-order space for the conormal derivative. Lifting
the coordinate equations to a chosen domain requires its spectral theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace NonLocalLib.Kernel.Extension

variable {s : ℝ} {e u v f : ℕ → ℝ}

def Finite (s : ℝ) (e u : ℕ → ℝ) := Summable (fun n => e n ^ s * u n ^ 2)

def action (s : ℝ) (e u : ℕ → ℝ) (n : ℕ) := e n ^ s * u n

def inverse (s : ℝ) (e f : ℕ → ℝ) (n : ℕ) := f n / e n ^ s

def conormal (s : ℝ) (e u : ℕ → ℝ) (y : ℝ) (n : ℕ) := flux s (e n) y * u n

def error (s : ℝ) (e u : ℕ → ℝ) (y : ℝ) (n : ℕ) :=
  e n ^ (-s) * (conormal s e u y n - constant s * action s e u n) ^ 2

def horizontal (s : ℝ) (e f : ℕ → ℝ) (n : ℕ) :=
  inverse s e f n ^ 2 * e n * ∫ y in Ioi (0 : ℝ), density s (e n) y

theorem error_bound (hs : s ∈ Ioo (0 : ℝ) 1) (he : ∀ n, 0 < e n)
    (u : ℕ → ℝ) {y : ℝ} (hy : 0 < y) (n : ℕ) :
    ‖error s e u y n‖ ≤ constant s ^ 2 * (e n ^ s * u n ^ 2) := by
  have h := mode_range (complement hs).1 (he n) y
  have b : (mode (1 - s) (e n) y - 1) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (show |mode (1 - s) (e n) y - 1| ≤ 1
      from abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩) 2
  have c := Real.rpow_pos_of_pos (he n) s
  have eq : error s e u y n =
      constant s ^ 2 * (e n ^ s * u n ^ 2) * (mode (1 - s) (e n) y - 1) ^ 2 := by
    rw [error, conormal, action, flux_formula hs (he n) hy, Real.rpow_neg (he n).le]
    field_simp
  rw [eq, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) b

theorem flux_strong (hs : s ∈ Ioo (0 : ℝ) 1) (he : ∀ n, 0 < e n) (hu : Finite s e u) :
    (∀ y > 0, Summable (error s e u y)) ∧
    Tendsto (fun y => ∑' n, error s e u y n) (𝓝[>] 0) (𝓝 0) := by
  have major := Summable.mul_left (constant s ^ 2) hu
  refine ⟨fun y hy => Summable.of_norm_bounded major (error_bound hs he u hy), ?_⟩
  have point (n : ℕ) : Tendsto (fun y => error s e u y n) (𝓝[>] 0) (𝓝 0) := by
    have lim := ((flux_limit hs (he n)).mul_const (u n)).sub_const
      (constant s * action s e u n)
    rw [action, mul_assoc, sub_self] at lim
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, error, conormal, action]
      using (lim.pow 2).const_mul (e n ^ (-s))
  have bound : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ n, ‖error s e u y n‖ ≤
      constant s ^ 2 * (e n ^ s * u n ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact error_bound hs he u hy
  have t := tendsto_tsum_of_dominated_convergence (f := error s e u) (g := fun _ => 0)
    major point bound
  simpa only [tsum_zero] using t

theorem inverse_finite (s : ℝ) (he : ∀ n, 0 < e n) (hf : Finite (-s) e f) :
    Finite s e (inverse s e f) := by
  apply Summable.congr hf
  intro n
  have p := Real.rpow_pos_of_pos (he n) s
  rw [inverse, Real.rpow_neg (he n).le]
  field_simp

theorem inverse_action (s : ℝ) (he : ∀ n, 0 < e n) (f : ℕ → ℝ) :
    action s e (inverse s e f) = f := by
  ext n
  exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos (he n) s).ne'

theorem energy_sum (hs : s ∈ Ioo (0 : ℝ) 1) (he : ∀ n, 0 < e n)
    (hf : Finite (1 - s) e f) :
    Summable (horizontal s e f) ∧
    (∑' n, horizontal s e f n) = constant s * ∑' n, e n ^ (1 - s) * f n ^ 2 := by
  have id (n : ℕ) : horizontal s e f n = constant s * (e n ^ (1 - s) * f n ^ 2) := by
    have p := Real.rpow_pos_of_pos (he n) s
    rw [horizontal, inverse, (energy hs (he n)).2, Real.rpow_sub (he n), Real.rpow_one]
    field_simp
  simp_rw [show horizontal s e f = fun n => constant s * (e n ^ (1 - s) * f n ^ 2)
    from funext id, tsum_mul_left]
  exact ⟨Summable.mul_left (constant s) hf, trivial⟩

theorem paired_limit (hs : s ∈ Ioo (0 : ℝ) 1) (he : ∀ n, 0 < e n)
    (hu : Finite s e u) (hv : Finite s e v) :
    Summable (fun n => action s e u n * v n) ∧
    (∀ y > 0, Summable (fun n => conormal s e u y n * v n)) ∧
    Tendsto (fun y => ∑' n, conormal s e u y n * v n) (𝓝[>] 0)
      (𝓝 (constant s * ∑' n, action s e u n * v n)) := by
  have p := constant_pos hs
  have major := Summable.add hu hv
  have bound (n : ℕ) : ‖action s e u n * v n‖ ≤
      e n ^ s * u n ^ 2 + e n ^ s * v n ^ 2 := by
    rw [action, mul_assoc, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (he n).le _),
      ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (he n).le _)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [sq_nonneg (u n + v n), sq_nonneg (u n), sq_nonneg (v n)],
      by linarith only [sq_nonneg (u n - v n), sq_nonneg (u n), sq_nonneg (v n)]⟩
  have large (y : ℝ) (hy : 0 < y) (n : ℕ) : ‖conormal s e u y n * v n‖ ≤
      constant s * (e n ^ s * u n ^ 2 + e n ^ s * v n ^ 2) := by
    have h := mode_range (complement hs).1 (he n) y
    have eq : conormal s e u y n * v n =
        constant s * (action s e u n * v n * mode (1 - s) (e n) y) := by
      rw [conormal, action, flux_formula hs (he n) hy]
      ring
    rw [eq, norm_mul, Real.norm_of_nonneg p.le, norm_mul, Real.norm_of_nonneg h.1]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (norm_nonneg _) h.2).trans (bound n)) p.le
  refine ⟨Summable.of_norm_bounded major bound, fun y hy =>
    Summable.of_norm_bounded (major.mul_left (constant s)) (large y hy), ?_⟩
  rw [← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence (major.mul_left (constant s)) ?_ ?_
  · intro n
    have h := ((flux_limit hs (he n)).mul_const (u n)).mul_const (v n)
    simp only [mul_assoc, action, conormal] at h ⊢
    exact h
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact large y hy

end NonLocalLib.Kernel.Extension
