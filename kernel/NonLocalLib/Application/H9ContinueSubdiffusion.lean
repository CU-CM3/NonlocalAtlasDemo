module

public import NonLocalLib.Application.H9ContinueAdmissible
public import NonLocalLib.Application.H9ContinueCorrection
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel

/-!
# H9 · Three integrals for the corrected subdiffusion recurrence

PDF pp. 4–5, 17–18. In (7)–(9), (14) and Appendix B, the Taylor
remainder follows m = k−2 nonconstant modes. The inner sum of
starting corrections in (14) has k−1 slots.

The remainder is extended by zero after the last sample N. Only
the finite equations through n ≤ N are needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open NonLocalLib.Application.H9Generating

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {Q : ℂ → E →L[ℂ] E}
  {k n m N : ℕ} {α τ δ R θ : ℝ} {W AW f : ℕ → E} {F G : ℂ → E}
  {v Av u Au : E} {U AU g D : ℕ → E} {a c : ℕ → ℂ} {b : ℕ → ℕ → ℂ}

theorem graph.sub (h : graph M v Av) (h' : graph M u Au) :
    graph M (v-u) (Av-Au) := M.sub_mem h h'

theorem graph.smul (h : graph M v Av) (z : ℂ) : graph M (z • v) (z • Av) :=
  M.smul_mem z h

theorem conv_initial (w : ℕ → ℂ) (h : W 0 = 0) : conv w W 0 = 0 := by
  simp [conv,h]

theorem conv_difference (w : ℕ → ℂ) (f g : ℕ → E) (n : ℕ) :
    conv w (fun j => f j - g j) n = conv w f n - conv w g n := by
  simp only [conv,smul_sub,sum_sub_distrib]

/-- Remainder (8), evaluated at the grid. D i denotes f^(i+1)(0). -/
def subRemainder (τ : ℝ) (m : ℕ) (D f : ℕ → E) (j : ℕ) :=
  f j - f 0 - taylorSample τ m D j

/-- A single equation for both rows in (7). The function start
vanishes outside 1, …, k−1. -/
def SubStep (k : ℕ) (τ α : ℝ) (m : ℕ) (v Av : E) (D f U AU : ℕ → E)
    (a : ℕ → ℂ) (b : ℕ → ℕ → ℂ) (j : ℕ) : Prop :=
  conv (weights k τ α) (fun i => U i-v) j - AU j =
    start k a j • (Av+f 0) + f j + startSample τ k m 1 b D j

theorem sub_equation (h₀ : U 0 = v) (ha₀ : AU 0 = Av)
    (step : ∀ j, 0 < j → j ≤ n → SubStep k τ α m v Av D f U AU a b j) (j : ℕ) (hj : j ≤ n) :
    conv (weights k τ α) (fun i => U i-v) j - (AU j-Av) =
      constantSample k a (Av+f 0) j + (taylorSample τ m D j + startSample τ k m 1 b D j)
        + subRemainder τ m D f j := by
  rcases eq_or_ne j 0 with rfl|h
  · rw [conv_initial _ (by simp [h₀])]
    simp [ha₀,constantSample,switched,start_zero,taylor_zero,starts_zero,subRemainder]
  · have e := step j (Nat.pos_of_ne_zero h) hj
    unfold SubStep at e
    rw [← sub_add, e]
    simp only [constantSample,switched,ite_eq_right h,add_smul,one_smul,subRemainder]
    abel

variable [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- Three contour integrals derived directly from the finite BDF
equations. Taking m = k−2 gives Appendix B, with the split (8).
The operator is represented by its graph. The input hQ is existence
of the two-sided bounded inverse (s−A)⁻¹ off the negative axis.
No analyticity or growth of a solution generating series is assumed. -/
theorem subdiffusion (sector : Sector τ δ R θ) (hα : 0 < α) (hα' : α < 1)
    (hk : 1 ≤ k) (hk' : k ≤ 6) (ht : Real.exp (-(2*τ*R*Real.cos θ)) ≤ 17/16)
    (hQ : ∀ z ∈ slitPlane, Resolvent (graph M) z (Q z))
    (hv : graph M v Av) (hU : ∀ j ≤ n, graph M (U j) (AU j))
    (h₀ : U 0 = v) (ha₀ : AU 0 = Av) (hn : n ≤ N)
    (step : ∀ j, 0 < j → j ≤ n → SubStep k τ α m v Av D f U AU a b j) :
    U n - v =
      integralTerm k τ α δ R θ Q n (constantTransform k a (Av+f 0)) +
      integralTerm k τ α δ R θ Q n (fun z =>
        taylorTransform τ m D z + startTransform τ k m 1 b D z) +
      integralTerm k τ α δ R θ Q n (prefixSum (subRemainder τ m D f) N) := by
  have h := sector.subdiffusion hα hα' hk hk' ht hQ
  have h₁ := sector.constant_diff k a (Av+f 0)
  have h₂ := (sector.taylor_diff m D).fun_add (starts_diff τ k m 1 b D _)
  have h₃ := prefix_entire (subRemainder τ m D f) N (sheet τ δ R θ)
  rw [← h.add h₁ h₂, ← h.add (h₁.fun_add h₂) h₃]
  exact h.invert (fun j hj => (hU j hj).sub hv)
    (((constant_expansion k n a (Av+f 0)).add
      ((taylor_expansion τ m n D).add (starts_expansion τ k m 1 n b D))).add
        (Expansion.truncated _ hn))
    (sub_equation h₀ ha₀ step) ((h₁.fun_add h₂).fun_add h₃)

#print axioms subdiffusion

end NonLocalLib.Application.H9Continue
