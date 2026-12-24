module

public import NonLocalLib.Kernel.TimeStep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bates–Brown–Han (2009), §§2–3

The implicit cubic coefficient is frozen at the old time. In the nonlocal
scheme a row consists of trapezoidal weights times kernel values. In the
local scheme boundary reflection can repeat a neighbour.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.M5
open NonLocalLib.Kernel NonLocalLib.Kernel.TimeStep Real

variable {ι : Type*} {τ B C : ℝ} {N : ℕ}

-- claim: M5-t2-2@1
/-- Equations (8)–(14) as a finite row update. Each step exists uniquely.
The maximum bound on Nτ ≤ T is mesh independent if the absolute row sum is.
The input C controls absolute weights, not the absolute value of a signed
sum. Forming the trapezoidal rows from the continuous kernel is separate. -/
theorem nonlocalStable [Fintype ι] (w : ι → ι → ℝ) (hτ : 0 ≤ τ)
    (hC : 0 ≤ C) (hw : ∀ i, Quadrature.variation Finset.univ (w i) ≤ C)
    (u : ℕ → ι → ℝ) (hB : 0 ≤ B) (init : ∀ i, |u 0 i| ≤ B)
    (steps : ∀ n < N, Step (spatial w τ) τ (u n) (u (n + 1)) 0) :
    (∀ x, ∃! y, Step (spatial w τ) τ x y 0) ∧
    (∀ i, |u N i| ≤ B * exp (N * τ * (2 * C + 1))) := by
  refine ⟨fun x => existsUnique_step _ hτ x _, ?_⟩
  rw [show (N : ℝ) * τ * (2 * C + 1) = N * (2 * τ * C + τ) by ring]
  exact stable hτ (by positivity) hB (spatial_growth hτ hw)
    (by intro i; simp [spatial, FiniteDiffusion.diffusion]) u init steps
#print axioms nonlocalStable

-- claim: M5-t2-5@2
/-- Nonlocal error propagation. A local residual of order τ + dx² + dy²
gives a uniform global rate on a bounded time interval. Taylor remainder
bounds for the sampled PDE solution and the coefficient bound D are inputs,
not consequences asserted here of the stated regularity. -/
theorem nonlocalError [Fintype ι] (w : ι → ι → ℝ) (hτ : 0 ≤ τ)
    (hC : 0 ≤ C) (hw : ∀ i, Quadrature.variation Finset.univ (w i) ≤ C)
    {D R dx dy : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R)
    (u v r : ℕ → ι → ℝ) (init : u 0 = v 0)
    (hu : ∀ n < N, Step (spatial w τ) τ (u n) (u (n + 1)) 0)
    (hv : ∀ n < N, Step (spatial w τ) τ (v n) (v (n + 1)) (r n))
    (hr : ∀ n < N, ∀ i, |r n i| ≤ R * (τ + dx ^ 2 + dy ^ 2))
    (hc : ∀ n < N, ∀ i, |(u n i + v n i) * v (n + 1) i| ≤ D) (i : ι) :
    |u N i - v N i| ≤ (N * τ * R * exp (N * τ * (2 * C + 1 + D))) *
      (τ + dx ^ 2 + dy ^ 2) := by
  refine (TimeStep.error hτ (by positivity) hD (by positivity)
    (spatial_growth hτ hw) u v r init hu hv hr hc i).trans_eq ?_
  rw [show (N : ℝ) * (2 * τ * C + τ + τ * D) = N * τ * (2 * C + 1 + D) by ring]
  ring
#print axioms nonlocalError

/-- The four slots may coincide, so the same rule handles doubled boundary
weights in the homogeneous Neumann stencil. -/
structure Neighbours (ι : Type*) where
  left : ι → ι
  right : ι → ι
  down : ι → ι
  up : ι → ι

def stencil (g : Neighbours ι) (rx ry : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  (1 - 2 * rx - 2 * ry) * x i + rx * (x (g.left i) + x (g.right i)) +
    ry * (x (g.down i) + x (g.up i))

theorem stencil_growth (g : Neighbours ι) {rx ry : ℝ} (hx : 0 ≤ rx) (hy : 0 ≤ ry)
    (cfl : rx + ry ≤ 1 / 2) : Growth (stencil g rx ry) 0 := by
  intro x y b _ hb i
  have h0 : 0 ≤ 1 - 2 * rx - 2 * ry := by linarith
  have hp (j k : ι) : |x j + x k - (y j + y k)| ≤ b + b := by
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (hb j) (hb k))
  unfold stencil
  rw [add_sub_add_comm, add_sub_add_comm, ← mul_sub, ← mul_sub, ← mul_sub]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg hx, abs_of_nonneg hy]
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hb i) h0)
    (mul_le_mul_of_nonneg_left (hp _ _) hx))
    (mul_le_mul_of_nonneg_left (hp _ _) hy)).trans_eq (by ring)

-- claim: M5-t3-1@2
/-- Section 3. Under the stated CFL restriction the five-point stencil is
nonexpansive, including repeated neighbours at edges and corners. We prove
unique steps and the maximum bound for any such neighbour maps. -/
theorem localStable (g : Neighbours ι) {rx ry : ℝ} (hx : 0 ≤ rx) (hy : 0 ≤ ry)
    (cfl : rx + ry ≤ 1 / 2) (hτ : 0 ≤ τ) (u : ℕ → ι → ℝ)
    (hB : 0 ≤ B) (init : ∀ i, |u 0 i| ≤ B)
    (steps : ∀ n < N, Step (stencil g rx ry) τ (u n) (u (n + 1)) 0) :
    (∀ x, ∃! y, Step (stencil g rx ry) τ x y 0) ∧
    (∀ i, |u N i| ≤ B * exp (N * τ)) := by
  refine ⟨fun x => existsUnique_step _ hτ x _, ?_⟩
  simpa only [zero_add] using stable hτ le_rfl hB (stencil_growth g hx hy cfl)
    (by intro i; simp [stencil]) u init steps
#print axioms localStable

-- claim: M5-t3-2@2
/-- The local error recursion under the CFL bound of Theorem 3.1. This
explicit restriction, the consistency rate including boundary points, and
the bound D are assumptions here. No regularity implication is inferred. -/
theorem localError (g : Neighbours ι) {rx ry : ℝ} (hx : 0 ≤ rx) (hy : 0 ≤ ry)
    (cfl : rx + ry ≤ 1 / 2) (hτ : 0 ≤ τ)
    {D R dx dy : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R)
    (u v r : ℕ → ι → ℝ) (init : u 0 = v 0)
    (hu : ∀ n < N, Step (stencil g rx ry) τ (u n) (u (n + 1)) 0)
    (hv : ∀ n < N, Step (stencil g rx ry) τ (v n) (v (n + 1)) (r n))
    (hr : ∀ n < N, ∀ i, |r n i| ≤ R * (τ + dx ^ 2 + dy ^ 2))
    (hc : ∀ n < N, ∀ i, |(u n i + v n i) * v (n + 1) i| ≤ D) (i : ι) :
    |u N i - v N i| ≤ (N * τ * R * exp (N * τ * (1 + D))) *
      (τ + dx ^ 2 + dy ^ 2) := by
  refine (TimeStep.error hτ le_rfl hD (by positivity)
    (stencil_growth g hx hy cfl) u v r init hu hv hr hc i).trans_eq ?_
  rw [show (N : ℝ) * (0 + τ + τ * D) = N * τ * (1 + D) by ring]
  ring
#print axioms localError

end NonLocalLib.Application.M5
