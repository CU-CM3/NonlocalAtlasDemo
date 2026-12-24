module

public import NonLocalLib.Kernel.FiniteDiffusion
public import NonLocalLib.Kernel.Quadrature
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite time accumulation and a semi-implicit cubic step

The spatial operator is kept separate from the reaction. An absolute row
bound also handles a signed kernel. In contrast, a stochastic stencil needs
no row growth term even when its entries depend on the mesh.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.TimeStep
open Real FiniteDiffusion

variable {ι : Type*}

/-- A coordinatewise discrete Grönwall estimate. No maximum needs to be
chosen, so it also works for infinite sets with a common pointwise bound. -/
theorem accumulate (e : ℕ → ι → ℝ) {N : ℕ} {a r B : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hB : 0 ≤ B) (init : ∀ i, |e 0 i| ≤ B)
    (step : ∀ n < N, ∀ b : ℝ, 0 ≤ b → (∀ i, |e n i| ≤ b) →
      ∀ i, |e (n + 1) i| ≤ (1 + a) * b + r) :
    ∀ i, |e N i| ≤ (B + N * r) * exp (N * a) := by
  have grow : ∀ n ≤ N, ∀ i, |e n i| ≤ (B + n * r) * exp (n * a) := by
    intro n
    induction n with
    | zero => intro _ i; simpa using init i
    | succ n ih =>
      intro hn i
      have hs := step n hn _ (by positivity) (ih (Nat.le_of_succ_le hn)) i
      have h1 : 1 + a ≤ exp a := by simpa only [add_comm] using Real.add_one_le_exp a
      have hx : 1 ≤ exp ((n + 1 : ℕ) * a) := Real.one_le_exp_iff.mpr (by positivity)
      refine hs.trans ((add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
        (le_mul_of_one_le_right hr hx)).trans_eq ?_)
      rw [Nat.cast_succ, add_mul (n : ℝ) 1 a, one_mul, exp_add]
      ring
  exact grow N le_rfl

/-- Spatial update S is Lipschitz in the uniform norm with constant 1 + a. -/
def Growth (S : (ι → ℝ) → ι → ℝ) (a : ℝ) : Prop :=
  ∀ x y : ι → ℝ, ∀ b : ℝ, 0 ≤ b → (∀ i, |x i - y i| ≤ b) →
    ∀ i, |S x i - S y i| ≤ (1 + a) * b

/-- Explicit finite diffusion, with no sign assumption on the weights. -/
def spatial [Fintype ι] (w : ι → ι → ℝ) (τ : ℝ) (x : ι → ℝ) (i : ι) :=
  x i + τ * diffusion w x i

theorem spatial_growth [Fintype ι] {w : ι → ι → ℝ} {C τ : ℝ} (hτ : 0 ≤ τ)
    (hw : ∀ i, Quadrature.variation Finset.univ (w i) ≤ C) :
    Growth (spatial w τ) (2 * τ * C) := by
  intro x y b hb hxy i
  have hd := Quadrature.perturbation Finset.univ (w i)
    (fun j => x j - x i) (fun j => y j - y i) (ε := 2 * b) (by
      intro j _
      rw [show x j - x i - (y j - y i) = (x j - y j) - (x i - y i) by ring]
      exact (abs_sub _ _).trans (by linarith only [hxy i, hxy j]))
  have hd' : |diffusion w x i - diffusion w y i| ≤ C * (2 * b) :=
    hd.trans (mul_le_mul_of_nonneg_right (hw i) (by positivity))
  unfold spatial
  rw [add_sub_add_comm, ← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hτ]
  exact (add_le_add (hxy i) (mul_le_mul_of_nonneg_left hd' hτ)).trans_eq (by ring)

/-- One lagged cubic step with a local consistency residual. -/
def Step (S : (ι → ℝ) → ι → ℝ) (τ : ℝ) (x y r : ι → ℝ) : Prop :=
  ∀ i, (1 + τ * (x i) ^ 2) * y i = S x i + τ * x i + τ * r i

theorem existsUnique_step (S : (ι → ℝ) → ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (x r : ι → ℝ) :
    ∃! y, Step S τ x y r := by
  refine ⟨fun i => (S x i + τ * x i + τ * r i) / (1 + τ * x i ^ 2), ?_, ?_⟩
  · intro i
    exact mul_div_cancel₀ _ (by positivity)
  · intro y hy
    funext i
    rw [eq_div_iff (by positivity), mul_comm]
    exact hy i

theorem stable {S : (ι → ℝ) → ι → ℝ} {a τ B : ℝ} {N : ℕ}
    (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hB : 0 ≤ B) (hS : Growth S a)
    (h0 : ∀ i, S 0 i = 0) (u : ℕ → ι → ℝ) (init : ∀ i, |u 0 i| ≤ B)
    (steps : ∀ n < N, Step S τ (u n) (u (n + 1)) 0) :
    ∀ i, |u N i| ≤ B * exp (N * (a + τ)) := by
  suffices h : ∀ i, |u N i| ≤ (B + N * (0 : ℝ)) * exp (N * (a + τ)) by simpa using h
  apply accumulate u (add_nonneg ha hτ) le_rfl hB init
  intro n hn b hb hu i
  have h := hS (u n) 0 b hb (by simpa using hu) i
  rw [h0, sub_zero] at h
  have den : 1 ≤ 1 + τ * (u n i) ^ 2 :=
    le_add_of_nonneg_right (mul_nonneg hτ (sq_nonneg _))
  refine (le_mul_of_one_le_left (abs_nonneg _) den).trans ?_
  rw [← abs_of_pos (zero_lt_one.trans_le den), ← abs_mul, steps n hn i,
      Pi.zero_apply, mul_zero, add_zero]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hτ]
  exact (add_le_add h (mul_le_mul_of_nonneg_left (hu i) hτ)).trans_eq (by ring)

/-- Stability between two trajectories. The nonlinear coefficient is
estimated against the reference state at the *next* time, not the old one. -/
theorem error {S : (ι → ℝ) → ι → ℝ} {a τ D R : ℝ} {N : ℕ}
    (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hD : 0 ≤ D) (hR : 0 ≤ R) (hS : Growth S a)
    (u v r : ℕ → ι → ℝ) (init : u 0 = v 0)
    (hu : ∀ n < N, Step S τ (u n) (u (n + 1)) 0)
    (hv : ∀ n < N, Step S τ (v n) (v (n + 1)) (r n))
    (hr : ∀ n < N, ∀ i, |r n i| ≤ R)
    (hcoef : ∀ n < N, ∀ i, |(u n i + v n i) * v (n + 1) i| ≤ D) :
    ∀ i, |u N i - v N i| ≤ N * (τ * R) * exp (N * (a + τ + τ * D)) := by
  rw [← zero_add ((N : ℝ) * (τ * R))]
  apply accumulate (fun n i => u n i - v n i) (by positivity) (by positivity)
    le_rfl (by simp [init])
  intro n hn b hb h i
  have den : 1 ≤ 1 + τ * (u n i) ^ 2 :=
    le_add_of_nonneg_right (mul_nonneg hτ (sq_nonneg _))
  have eq : (1 + τ * (u n i) ^ 2) * (u (n + 1) i - v (n + 1) i) =
      S (u n) i - S (v n) i + τ * (u n i - v n i) -
      τ * ((u n i + v n i) * v (n + 1) i) * (u n i - v n i) - τ * r n i := by
    have h1 := hu n hn i
    simp only [Pi.zero_apply, mul_zero, add_zero] at h1
    nlinarith only [h1, hv n hn i]
  refine (le_mul_of_one_le_left (abs_nonneg _) den).trans ?_
  rw [← abs_of_pos (zero_lt_one.trans_le den), ← abs_mul, eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul τ (r n i), abs_of_nonneg hτ]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (hr n hn i) hτ)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul (τ * _), abs_mul τ _, abs_of_nonneg hτ]
  have m := mul_le_mul (mul_le_mul_of_nonneg_left (hcoef n hn i) hτ) (h i)
    (abs_nonneg _) (mul_nonneg hτ hD)
  have lhs := abs_add_le (S (u n) i - S (v n) i) (τ * (u n i - v n i))
  rw [abs_mul τ _, abs_of_nonneg hτ] at lhs
  exact (add_le_add (lhs.trans (add_le_add (hS _ _ _ hb h i)
    (mul_le_mul_of_nonneg_left (h i) hτ))) m).trans_eq (by ring)

end NonLocalLib.Kernel.TimeStep
