module

public import NonLocalLib.Kernel.FiniteDiffusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Du, Ju, Li and Qiao, arXiv:1902.04998v1

We use the exact in-step evolution for ETD1 and its linearly interpolated
forcing for ETDRK2. The finite-space maximum principle works without
computing an exponential matrix or assuming a semigroup norm estimate.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S13
open Set NonLocalLib.Kernel.FiniteDiffusion

def reaction (κ x : ℝ) := (κ + 1) * x - x ^ 3

/-- Lemma 3.3. Both endpoints are attained, with opposite signs. -/
theorem reaction_bound {κ x : ℝ} (hκ : 2 ≤ κ) (hx : |x| ≤ 1) :
    |reaction κ x| ≤ κ := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  have hxx : x ^ 2 ≤ 1 := by nlinarith
  rw [abs_le, reaction]
  constructor
  · nlinarith only [mul_nonneg (show 0 ≤ 1 + x by linarith)
      (show 0 ≤ κ + x - x ^ 2 by linarith)]
  · nlinarith only [mul_nonneg (show 0 ≤ 1 - x by linarith)
      (show 0 ≤ κ - x - x ^ 2 by linarith)]

theorem blend {x y r κ : ℝ} (hx : |x| ≤ κ) (hy : |y| ≤ κ) (hr : r ∈ Icc (0 : ℝ) 1) :
    |(1 - r) * x + r * y| ≤ κ := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hr.1, abs_of_nonneg (sub_nonneg.mpr hr.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hr.2))
    (mul_le_mul_of_nonneg_left hy hr.1)).trans_eq (by ring)

variable {ι : Type*} [Fintype ι]

/-- A stage solves the linear ODE exactly with prescribed time-dependent load. -/
def Stage (w : ι → ι → ℝ) (κ τ : ℝ) (x y : ι → ℝ) (F : ι → ℝ → ℝ) : Prop :=
  ∃ z : ι → ℝ → ℝ, (∀ i, ContinuousOn (z i) (Icc 0 τ)) ∧
    (∀ i, z i 0 = x i) ∧ (∀ i, z i τ = y i) ∧
    ∀ i t, t ∈ Ioc 0 τ → HasDerivAt (z i)
      (diffusion w (fun j => z j t) i - κ * z i t + F i t) t

def First (w : ι → ι → ℝ) (κ τ : ℝ) (x y : ι → ℝ) : Prop :=
  Stage w κ τ x y (fun i _ => reaction κ (x i))

def Second (w : ι → ι → ℝ) (κ τ : ℝ) (x y : ι → ℝ) : Prop :=
  ∃ p : ι → ℝ, First w κ τ x p ∧ Stage w κ τ x y (fun i t =>
    (1 - t / τ) * reaction κ (x i) + (t / τ) * reaction κ (p i))

variable {κ τ : ℝ} {w : ι → ι → ℝ} {x y : ι → ℝ}

theorem Stage.preserve {F : ι → ℝ → ℝ} (step : Stage w κ τ x y F)
    (hw : ∀ i j, 0 ≤ w i j) (hκ : 2 ≤ κ) (hτ : 0 < τ)
    (hx : ∀ i, |x i| ≤ 1) (hF : ∀ i t, t ∈ Ioc 0 τ → |F i t| ≤ κ) :
    ∀ i, |y i| ≤ 1 := by
  obtain ⟨z, hc, h0, h1, eq⟩ := step
  intro i
  rw [← h1]
  exact invariant hw hτ.le (by linarith : 0 < κ) z F hc (fun j => by rw [h0]; exact hx j)
    (fun j t ht => by rw [mul_one]; exact hF j t ht) eq i τ ⟨hτ.le, le_rfl⟩

theorem First.preserve (step : First w κ τ x y) (hw : ∀ i j, 0 ≤ w i j)
    (hκ : 2 ≤ κ) (hτ : 0 < τ) (hx : ∀ i, |x i| ≤ 1) :
    ∀ i, |y i| ≤ 1 :=
  Stage.preserve step hw hκ hτ hx (fun i _ _ => reaction_bound hκ (hx i))

-- claim: S13-result-1@2
/-- Theorems 3.4–3.5 in exact ODE stage form. Even a mixture of ETD1 and
ETDRK2 steps preserves the box. We prove the finite maximum principle and
the cubic bound. The grid-weight construction and equivalence between the
exponential formulas and exact stage solutions remain separate. -/
theorem maximumBound (hw : ∀ i j, 0 ≤ w i j) (hκ : 2 ≤ κ) (hτ : 0 < τ)
    (u : ℕ → ι → ℝ) (init : ∀ i, |u 0 i| ≤ 1)
    (steps : ∀ n, First w κ τ (u n) (u (n + 1)) ∨ Second w κ τ (u n) (u (n + 1))) :
    ∀ n i, |u n i| ≤ 1 := by
  intro n
  induction n with
  | zero => exact init
  | succ n ih =>
    rcases steps n with first | ⟨p, pred, final⟩
    · exact First.preserve first hw hκ hτ ih
    · have hp := First.preserve pred hw hκ hτ ih
      apply Stage.preserve final hw hκ hτ ih
      intro i t ht
      exact blend (reaction_bound hκ (ih i)) (reaction_bound hκ (hp i))
        ⟨div_nonneg ht.1.le hτ.le, (div_le_one hτ).2 ht.2⟩
#print axioms maximumBound

end NonLocalLib.Application.S13
