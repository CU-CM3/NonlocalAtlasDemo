module

public import NonLocalLib.Application.P12
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P12Theta

open NonLocalLib.Application.P12

/-- The margin η is a positive lower bound for 1 − τθL. -/
theorem absorb {x y θ τ L R η : ℝ}
    (hx : 0 ≤ x) (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hη : 0 < η) (hc : η ≤ 1 - τ*θ*L)
    (h : y ≤ x + τ * ((1-θ)*(L*x) + θ*(L*y) + R)) :
    y ≤ Real.exp (τ*(L/η)) * (x + τ*(R/η)) := by
  have hi : η*(y-x) ≤ τ*(L*x+R) := by
    by_cases hp : x ≤ y
    · linarith only [h, mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hp)]
    · exact (mul_nonpos_of_nonneg_of_nonpos hη.le (sub_nonpos.mpr (le_of_not_ge hp))).trans
        (by positivity)
  have hsub : y - x ≤ τ*(L/η)*x + τ*(R/η) := by
    rw [div_eq_mul_inv, div_eq_mul_inv,
      show τ*(L*η⁻¹)*x + τ*(R*η⁻¹) = τ*(L*x+R) / η by ring]
    rw [le_div_iff₀ hη, mul_comm]
    exact hi
  have h1 : 1 ≤ Real.exp (τ*(L/η)) := Real.one_le_exp_iff.mpr (by positivity)
  linarith only [hsub, mul_le_mul_of_nonneg_right (Real.add_one_le_exp (τ*(L/η))) hx,
    le_mul_of_one_le_left (show 0 ≤ τ*(R/η) by positivity) h1]

-- claim: P12-t4@2
/-- Theorem 4, (18)–(19). Estimate the error recursion for the
implicit θ update on pairs of reconstructed L² fields. Here F combines
the velocity and sampled acceleration, and r collects the reference
trajectory defects. One substitutes the rate Ct τ + Cs h^γ/ε² or the
midpoint rate into R after proving consistency separately. A positive
margin η at the step restriction is explicit. No solvability or
spatial approximation estimate is assumed to follow from this bound. -/
theorem thetaError {d N : ℕ} {D : Set (Space d)}
    (F : ℕ → P12.Field D × P12.Field D → P12.Field D × P12.Field D)
    (u p r : ℕ → P12.Field D × P12.Field D) {θ τ L R η : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hη : 0 < η) (hc : η ≤ 1 - τ*θ*L)
    (hu : ∀ k < N, u (k+1) = u k + τ • ((1-θ) • F k (u k) + θ • F (k+1) (u (k+1))))
    (hp : ∀ k < N, p (k+1) = p k +
      τ • ((1-θ) • F k (p k) + θ • F (k+1) (p (k+1)) + r k))
    (hr : ∀ k < N, ‖r k‖ ≤ R)
    (hf : ∀ k ≤ N, ‖F k (u k) - F k (p k)‖ ≤ L * ‖u k - p k‖)
    {n : ℕ} (hn : n ≤ N) :
    ‖u n - p n‖ ≤ Real.exp ((n : ℝ)*τ*(L/η)) * (‖u 0-p 0‖ + (n : ℝ)*τ*(R/η)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : n ≤ N := Nat.le_of_succ_le hn
    let e (j : ℕ) := F j (u j) - F j (p j)
    have hid : u (n+1)-p (n+1) =
        (u n-p n) + τ • ((1-θ) • e n + θ • e (n+1) - r n) := by
      calc
        _ = (u n + τ • ((1-θ) • F n (u n) + θ • F (n+1) (u (n+1)))) -
            (p n + τ • ((1-θ) • F n (p n) + θ • F (n+1) (p (n+1)) + r n)) :=
          congrArg₂ (· - ·) (hu n hn) (hp n hn)
        _ = _ := by rw [add_sub_add_comm, ← smul_sub, ← sub_sub, add_sub_add_comm
            ((1-θ) • F n (u n)), ← smul_sub, ← smul_sub]
    have step : ‖u (n+1)-p (n+1)‖ ≤
        Real.exp (τ*(L/η)) * (‖u n-p n‖ + τ*(R/η)) := by
      apply absorb (norm_nonneg _) hτ hL hR hη hc
      conv_lhs => rw [hid]
      apply (norm_add_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hτ)
      apply (norm_sub_le _ _).trans
      apply add_le_add _ (hr n hn)
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hθ, abs_of_nonneg (sub_nonneg.mpr hθ')]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hf n hn') (sub_nonneg.mpr hθ'))
        (mul_le_mul_of_nonneg_left (hf (n+1) hn) hθ)
    have he : 1 ≤ Real.exp ((n : ℝ)*τ*(L/η)) := Real.one_le_exp_iff.mpr (by positivity)
    refine step.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (ih hn') (le_mul_of_one_le_left (show 0 ≤ τ*(R/η) by positivity) he))
      (Real.exp_pos _).le).trans_eq ?_)
    rw [Nat.cast_succ, show ((n : ℝ)+1)*τ*(L/η) = τ*(L/η) + (n : ℝ)*τ*(L/η) by ring,
      Real.exp_add]
    ring
#print axioms thetaError

end NonLocalLib.Application.P12Theta
