module

public import NonLocalLib.Application.I3MomentLaplacian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Obtain every projected moment of the Kelvin transform, in any dimension
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I3.Moment
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace FourierTransform
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t : ℝ} {k : ℕ}
local notation "X" => Space n

variable {u g : Space n → ℝ} {w f : Space n → ℂ}
variable {x y v c : Space n} {Ω : Set (Space n)}

theorem higher (hu : Gap u Ω) (v : X) (k : ℕ)
    (hd : (n:ℝ) < d) (h : Vanish u Ω d 0 0) : Vanish u Ω (d+2*k) k v := by
  induction k using Nat.strong_induction_on generalizing d with
  | ind k ih =>
    cases k with
    | zero =>
      intro x hx
      rw [Nat.cast_zero,mul_zero,add_zero,moment_zero_dir]
      exact h x hx
    | succ k =>
      have h₁ := ih k (Nat.lt_succ_self k) hd h
      have h₂ : Vanish u Ω (d+2*k) (k-1) v := by
        cases k with
        | zero => simpa using h₁
        | succ j =>
          have h' := ih j (by omega) (show (n:ℝ) < d+2 by linarith) (raise hu hd h)
          rw [Nat.succ_sub_one,Nat.cast_succ,show d+2*((j:ℝ)+1) = d+2+2*j by ring]
          exact h'
      have hs : (n:ℝ) < d+2*k-k := by linarith [Nat.cast_nonneg (α:=ℝ) k]
      have hp : 0 < d+2*k := by linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) k]
      intro x hx
      have he := recurrence hu hs h₁ hx
      rw [h₂ x hx,mul_zero] at he
      rw [Nat.cast_succ,show d+2*((k:ℝ)+1) = d+2*k+2 by ring]
      exact (mul_eq_zero.mp he).resolve_left hp.ne'

def inverted (x y : X) := (‖y-x‖^2)⁻¹ • (y-x)

def density (u : X → ℝ) (d : ℝ) (x y : X) := u y * ‖y-x‖^(-d)

theorem inverted_term (hu : Gap u Ω) (hx : x ∈ Ω) (v y : X) (d : ℝ) (k : ℕ) :
    density u d x y * ⟪inverted x y,v⟫^k = term u (d+2*k) k v x y := by
  by_cases he : y = x
  · simp [term,density,he,hu.zero x hx]
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  rw [inverted,density,term,real_inner_smul_left,mul_pow,inv_pow,← pow_mul,
    show -(d+2*k) = -d - (((2*k:ℕ):ℝ)) by simp [sub_eq_add_neg,add_comm],
    rpow_sub hr,rpow_natCast,div_eq_mul_inv]
  ring

end NonLocalLib.Application.I3.Moment
