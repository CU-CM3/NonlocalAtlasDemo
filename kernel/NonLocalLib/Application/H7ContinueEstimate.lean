module

public import NonLocalLib.Application.H7ContinueDiscrete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · A simultaneous uniform scalar estimate

The argument is entirely in real time. The rough-data estimate is
uniform over all nonnegative eigenvalues. The smooth-data estimate
gains a factor of the eigenvalue, also with a uniform constant.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Finset

variable {α q : ℝ} {N n : ℕ} {u : ℝ → ℝ} {v : ℕ → ℝ}

def K (α : ℝ) := 8 * W α 0

theorem K_pos (ha : 0 < α) (ha' : α < 1) : 0 < K α :=
  mul_pos (by norm_num) (pos_W ha ha' 0)

theorem Mode.weighted_error (h : Mode α q N u) (ha : 0 < α) (ha' : α < 1)
    (hq : 0 ≤ q) (h₀ : 0 ≤ u 0) (hv : v 0 = u 0)
    (hstep : ∀ j < N, L1 α v j + q * v (j+1) = 0) (hn : n ≤ N) :
    let e := fun k => v k-nodes u k
    0 ≤ e n ∧ q * indexed e n ≤ K α * q * u 0 ∧
      indexed e n ≤ K α * q * u 0 * (n:ℝ)^α := by
  intro e
  have he₀ : e 0 = 0 := by simp [e,nodes,hv]
  have he (j : ℕ) (hj : j < N) : L1 α e j + q * e (j+1) = residual α q u j := by
    unfold residual e
    rw [L1_sub]
    linarith only [hstep j hj]
  have hpos (k : ℕ) (hk : k ≤ N) : 0 ≤ e k := by
    refine discrete_nonneg ha ha' hq he₀ ?_ hk
    intro j hj
    rw [he j hj]
    exact (h.residual_bounds ha ha' hq h₀ hj).1
  have hbound (j : ℕ) (hj : j < N) :
      L1 α (indexed e) j + q * indexed e (j+1) ≤ K α * q * u 0 := by
    have hb := indexed_bound (r := residual α q u) (n := j) ha ha' hq he₀
      (fun i hi => hpos i (hi.trans hj.le)) (fun i hi => he i (hi.trans_lt hj))
    have hr := h.residual_sum ha ha' hq h₀ hj
    rw [sum_range_succ] at hr
    have ht : 1 ≤ N := by omega
    have hc := h.first_cost ha ha' hq h₀ (by exact_mod_cast ht)
    unfold K
    linarith only [hb, hr, h.residual_weighted ha ha' hq h₀ hj,
      (h.residual_bounds ha ha' hq h₀ hj).1, mul_le_mul_of_nonneg_left hc (pos_W ha ha' 0).le]
  exact ⟨hpos _ hn, maximum ha ha' hq
    (mul_nonneg (mul_nonneg (K_pos ha ha').le hq) h₀)
    (by simp [indexed]) hbound hn⟩

theorem Mode.scalar_nonnegative (h : Mode α q N u) (ha : 0 < α) (ha' : α < 1)
    (hq : 0 ≤ q) (h₀ : 0 ≤ u 0) (hv : v 0 = u 0)
    (hstep : ∀ j < N, L1 α v j + q * v (j+1) = 0) (hn : n ≤ N) :
    (n:ℝ) * |v n-u n| ≤ K α * |u 0| ∧
      (n:ℝ) * |v n-u n| ≤ K α * q * (n:ℝ)^α * |u 0| := by
  obtain ⟨hx, hy, hz⟩ := h.weighted_error ha ha' hq h₀ hv hstep hn
  simp only [indexed,nodes] at hx hy hz
  rw [abs_of_nonneg hx, abs_of_nonneg h₀]
  constructor
  · rcases hq.eq_or_lt with rfl | hq'
    · rw [mul_zero,zero_mul,zero_mul] at hz
      exact hz.trans (mul_nonneg (K_pos ha ha').le h₀)
    · exact (mul_le_mul_iff_right₀ hq').mp (by linarith only [hy])
  · linarith only [hz]

/-- The two estimates hold simultaneously for each mode, with
arbitrary sign of its initial coefficient. -/
theorem Mode.scalar (h : Mode α q N u) (ha : 0 < α) (ha' : α < 1)
    (hq : 0 ≤ q) (hv : v 0 = u 0)
    (hstep : ∀ j < N, L1 α v j + q * v (j+1) = 0) (hn : n ≤ N) :
    (n:ℝ) * |v n-u n| ≤ K α * |u 0| ∧
      (n:ℝ) * |v n-u n| ≤ K α * q * (n:ℝ)^α * |u 0| := by
  rcases le_total 0 (u 0) with h₀ | h₀
  · exact h.scalar_nonnegative ha ha' hq h₀ hv hstep hn
  have he (j : ℕ) (hj : j < N) : L1 α (fun i => -v i) j + q * (-v (j+1)) = 0 := by
    rw [L1_neg]
    linarith only [hstep j hj]
  have hh := h.neg.scalar_nonnegative ha ha' hq (neg_nonneg.mpr h₀) (congrArg Neg.neg hv) he hn
  simpa only [neg_sub_neg,abs_sub_comm (u n) (v n),abs_neg] using hh

#print axioms Mode.scalar

end NonLocalLib.Application.H7Continue
