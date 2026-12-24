module

public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N11 · regularity threshold in a spectral model

A diagonal inverse of order 2s is combined with a boundary
coefficient of order n^(−1−s). This is an independent sequence
model. No eigenbasis or asymptotic expansion of an actual
Dirichlet solution is assumed to have been proved.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Threshold

def weight (r : ℝ) (n : ℕ) := ((n:ℝ)+1)^r
def Sobolev (r : ℝ) (f : ℕ → ℝ) := Summable fun n => (weight r n * f n)^2

theorem product (a b : ℝ) (n : ℕ) : weight a n * weight b n = weight (a+b) n :=
  (Real.rpow_add (by positivity : 0 < (n:ℝ)+1) _ _).symm

theorem p_test (r b : ℝ) : Sobolev r (weight b) ↔ r+b < -1/2 := by
  have f : (fun n => (weight r n*weight b n)^2) =
      (fun n : ℕ => ((n+1:ℕ):ℝ)^(2*(r+b))) := by
    funext n
    rw [sq,product,product,←two_mul]
    simp [weight]
  unfold Sobolev
  rw [f,summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^(2*(r+b))) 1,
    Real.summable_nat_rpow]
  constructor <;> intro h <;> linarith

theorem lower {a b : ℝ} (h : a ≤ b) {f : ℕ → ℝ} (hf : Sobolev b f) :
    Sobolev a f := by
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ hf
  intro n
  rw [mul_pow,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_rpow_of_exponent_le (by simp : (1:ℝ) ≤ n+1) h) _

def recovered (s : ℝ) (f : ℕ → ℝ) (n : ℕ) :=
  weight (-2*s) n * f n + weight (-1-s) n

theorem through {s r t : ℝ} {f : ℕ → ℝ} (hf : Sobolev r f)
    (ht : t ≤ 2*s+r) (hb : t < s+1/2) : Sobolev t (recovered s f) := by
  have h₁ : Sobolev (t + -2*s) f := lower (by linarith) hf
  have h₂ : Sobolev t (weight (-1-s)) := (p_test _ _).mpr (by linarith)
  have major := (h₁.add h₂).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) ?_ major
  intro n
  dsimp [recovered]
  rw [mul_add,←mul_assoc,product]
  nlinarith only [sq_nonneg (weight (t+ -2*s) n * f n - weight t n * weight (-1-s) n)]

-- claim: N11-t1@1
/-- The two regularity branches in a sequence model. The bulk
gain is 2s, while the explicit boundary tail belongs to every
order strictly below s+1/2 and fails at the endpoint. This
explains the loss of ε without identifying the Sobolev norms
of a domain or proving the PDE regularity theorem. -/
theorem branches {s r : ℝ} {f : ℕ → ℝ} (hf : Sobolev r f) :
    (s+r < 1/2 → Sobolev (2*s+r) (recovered s f)) ∧
    (1/2 ≤ s+r → ∀ ε : ℝ, 0 < ε → Sobolev (s+1/2-ε) (recovered s f)) ∧
    ¬ Sobolev (s+1/2) (weight (-1-s)) := by
  refine ⟨fun h => through hf le_rfl (by linarith),
    fun h ε he => through hf (by linarith) (by linarith),?_⟩
  rw [p_test]
  linarith

#print axioms branches
end NonLocalLib.Application.N11.Threshold
