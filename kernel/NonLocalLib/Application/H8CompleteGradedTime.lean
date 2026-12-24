module

public import NonLocalLib.Application.H8CompleteGradedSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H8 · Temporal consistency under an explicit derivative envelope

For the graded L1 formula of §3, derive the rate used in Lemma 5.2,
PDF pp. 14–17. The scale M in this module bounds the derivatives
by M t^(α−1) and M t^(α−2). It is retained in the final constant.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H8Complete.Graded
open NonLocalLib.Application.H8 Real Set NonLocalLib.Kernel.CaputoCell
open NonLocalLib.Kernel.CaputoInterpolation NonLocalLib.Kernel.CaputoInitial
open NonLocalLib.Kernel.L1Formula NonLocalLib.Kernel.MemoryStep

variable {n k N : ℕ} {r α T M : ℝ} {u v w : ℝ → ℝ}

def timeConstant (α r M : ℝ) :=
  (initialFactor α M + middleFactor α r M + terminalFactor α r M) / Gamma (1-α)

theorem timeConstant_nonneg (ha : 0 < α) (ha' : α < 1) (hm : 0 ≤ M) :
    0 ≤ timeConstant α r M := by
  have h := sub_pos.mpr ha'
  have hg := Gamma_pos_of_pos h
  have hf := factor_nonneg ha ha'
  unfold timeConstant initialFactor middleFactor terminalFactor coefficient
  positivity

theorem sum_bound (ha : 0 < α) (ha' : α < 1) (hT : 0 < T)
    (hr : 1 ≤ r) (hN : 0 < N) (hn : 0 < n) (hnN : n ≤ N)
    (H : Layer α T M u v w) :
    |∑ k ∈ Finset.range n, contribution α (grid T r N) n u v k| ≤
      (initialFactor α M + middleFactor α r M + terminalFactor α r M) *
      (n:ℝ)^(-order α r) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have tail :
      |∑ k ∈ Finset.range j, contribution α (grid T r N) (j+1) u v (k+1)| ≤
      (middleFactor α r M + terminalFactor α r M) * ((j+1:ℕ):ℝ)^(-order α r) := by
    cases j with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, abs_zero]
      have hm := H.nonneg
      have := sub_pos.mpr ha'
      unfold middleFactor terminalFactor coefficient
      positivity
    | succ k =>
      rw [Finset.sum_range_succ, add_mul]
      exact (abs_add_le _ _).trans (add_le_add (middle_estimate ha ha' hT hr hN hnN H)
        (terminal_estimate ha ha' hT hr hN (Nat.succ_pos k) hnN H))
  rw [Finset.sum_range_succ']
  exact (abs_add_le _ _).trans ((add_le_add tail
    (initial_estimate ha ha' hT hr hN hn hnN H)).trans_eq (by ring))

/-- The time truncation estimate for the specified power envelope
is uniform over the grid sizes, evaluation node and final time. -/
theorem time_error (ha : 0 < α) (ha' : α < 1) (hT : 0 < T)
    (hr : 1 ≤ r) (hN : 0 < N) (hn : 0 < n) (hnN : n ≤ N)
    (H : Layer α T M u v w) :
    |difference (weight α (grid T r N) n) (fun k => u (grid T r N k)) n -
      caputo α (grid T r N n) v| ≤ timeConstant α r M * (n:ℝ)^(-order α r) := by
  have hz := grid_strict hT hr hN
  have ht := (hz.monotone hnN).trans (grid_end hN).le
  have hg := Gamma_pos_of_pos (sub_pos.mpr ha')
  rw [abs_sub_comm, H.residual ha ha' (grid_zero T (zero_lt_one.trans_le hr) N) hz ht,
    abs_div, abs_of_pos hg, timeConstant, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (sum_bound ha ha' hT hr hN hn hnN H) hg.le

#print axioms time_error

end NonLocalLib.Application.H8Complete.Graded
