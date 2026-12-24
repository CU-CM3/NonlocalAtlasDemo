module

public import NonLocalLib.Application.S13
public import NonLocalLib.Kernel.DoubleWell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The ETD1 energy proof, kept separate from the maximum bound.
The scalar argument below avoids inverting I − exp(−τL). -/

public section
namespace NonLocalLib.Application.S13
open NonLocalLib.Kernel.DoubleWell Real

/-- For a single positive mode, the ETD1 update implies nonpositive work. -/
theorem scalarWork {x y f τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (step : σ * y = exp (-τ * σ) * (σ * x) + (1 - exp (-τ * σ)) * f) :
    (σ * y - f) * (y - x) ≤ 0 := by
  let r := exp (-τ * σ)
  have hr : r ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hτ.le) hσ.le)
  have h1 : σ * y - f = r * (σ * x - f) := by unfold r; linarith
  have h2 : σ * (y - x) = (r - 1) * (σ * x - f) := by unfold r; linarith
  apply le_of_mul_le_mul_left _ hσ
  rw [mul_zero, h1, mul_left_comm, h2]
  refine le_trans (le_of_eq ?_) (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (exp_pos (-τ * σ)).le (sub_nonpos.mpr hr))
    (sq_nonneg (σ * x - f)))
  unfold r
  ring

-- claim: S13-result-4@1
/-- ETD1 energy decay in a real orthonormal eigenbasis. The linear operator
L contains the positive diffusion part but excludes stabilization. We use
the two box bounds, self-adjointness, nonnegativity, and a diagonalization
with the ETD1 modal equation as inputs. No ETDRK2 decay is inferred. -/
theorem energyETD1 {ι : Type*} [Fintype ι] (L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (symm : ∀ u v, dot (L u) v = dot (L v) u) (pos : ∀ u, 0 ≤ dot (L u) u)
    (U : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (parseval : ∀ u v, dot u v = dot (U u) (U v))
    {κ τ : ℝ} (hκ : 2 ≤ κ) (hτ : 0 < τ)
    (σ : ι → ℝ) (hp : ∀ i, 0 < σ i)
    (diag : ∀ u i, U (L u + κ • u) i = σ i * U u i)
    (x y : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (step : ∀ i, σ i * U y i =
      exp (-τ * σ i) * (σ i * U x i) + (1 - exp (-τ * σ i)) * U (reaction κ ∘ x) i) :
    energy L y ≤ energy L x := by
  apply decrease L symm pos (A := κ)
    (fun i => (threshold_le (hx i) (hy i)).trans (by linarith))
  have hchem : chemical L κ x y = L y + κ • y - reaction κ ∘ x := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      chemical, Function.comp_apply, reaction]
    ring
  rw [parseval, hchem, map_sub, map_sub]
  unfold dot
  apply Finset.sum_nonpos
  intro i _
  simp only [Pi.sub_apply, diag]
  exact scalarWork hτ (hp i) (step i)
#print axioms energyETD1

end NonLocalLib.Application.S13
