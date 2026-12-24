module

public import NonLocalLib.Application.P3
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# P3 · The stationary limit in Fourier variables

Du and Zhou, ESAIM: M2AN 45 (2011), 228–229. We need neither
commutation of the two matrix symbols nor measurable diagonalizers.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P3Static
open MeasureTheory Topology Filter
open scoped RealInnerProductSpace

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem expansive (A : E →ₗ[ℝ] E) (hp : ∀ v, 0 ≤ ⟪A v,v⟫) (v : E) :
    ‖v‖^2 ≤ ‖v + A v‖^2 := by
  rw [norm_add_sq_real, real_inner_comm (A v)]
  linarith only [hp v, sq_nonneg ‖A v‖]

-- claim: P3-t2-19@1
/-- Theorem 2.19. With ξ ranging over frequencies, let x and yₙ
solve the two Fourier resolvent equations. Nonnegative matrix symbols,
convergence on the limiting solution and an integrable load with a
uniform relative multiplier bound imply convergence of both squared
norms. This does not derive the symbol estimates from the radial
moments or prove Plancherel. Real and imaginary components can be
combined into a single real Hilbert space E. -/
theorem stationary {A : X → E →ₗ[ℝ] E} {M : ℕ → X → E →ₗ[ℝ] E}
    {x b : X → E} {y : ℕ → X → E} {C : ℝ}
    (hx : ∀ ξ, x ξ + A ξ (x ξ) = b ξ)
    (hy : ∀ n ξ, y n ξ + M n ξ (y n ξ) = b ξ)
    (hp : ∀ n ξ v, 0 ≤ ⟪M n ξ v,v⟫)
    (hl : ∀ᵐ ξ ∂μ, Tendsto (fun n => M n ξ (x ξ)) atTop (𝓝 (A ξ (x ξ))))
    (hbound : ∀ n, ∀ᵐ ξ ∂μ, ‖A ξ (x ξ) - M n ξ (x ξ)‖ ≤ C*‖b ξ‖)
    (hb : Integrable (fun ξ => ‖b ξ‖^2) μ)
    (hg : ∀ n, AEStronglyMeasurable
      (fun ξ => ‖y n ξ - x ξ + M n ξ (y n ξ - x ξ)‖^2) μ)
    (h₂ : ∀ n, AEStronglyMeasurable (fun ξ => ‖y n ξ - x ξ‖^2) μ) :
    Tendsto (fun n => ∫ ξ, ‖y n ξ - x ξ + M n ξ (y n ξ - x ξ)‖^2 ∂μ)
      atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ ξ, ‖y n ξ - x ξ‖^2 ∂μ) atTop (𝓝 0) := by
  let g (n : ℕ) (ξ : X) := ‖y n ξ - x ξ + M n ξ (y n ξ - x ξ)‖^2
  have he (n : ℕ) (ξ : X) : g n ξ = ‖A ξ (x ξ) - M n ξ (x ξ)‖^2 := by
    unfold g
    rw [map_sub, sub_add_sub_comm, hy, ← hx, add_sub_add_left_eq_sub]
  have hdom : ∀ n, ∀ᵐ ξ ∂μ, ‖g n ξ‖ ≤ C^2 * ‖b ξ‖^2 := by
    intro n
    filter_upwards [hbound n] with ξ hξ
    rw [Real.norm_eq_abs, he, abs_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hξ 2
  have hl' : ∀ᵐ ξ ∂μ, Tendsto (fun n => g n ξ) atTop (𝓝 ((fun _ => (0 : ℝ)) ξ)) := by
    filter_upwards [hl] with ξ hξ
    simp_rw [he]
    simpa using ((hξ.const_sub (A ξ (x ξ))).norm.pow 2)
  have ht := tendsto_integral_of_dominated_convergence (fun ξ => C^2 * ‖b ξ‖^2)
    (show ∀ n, AEStronglyMeasurable (g n) μ from hg) (hb.const_mul _) hdom hl'
  rw [integral_zero] at ht
  refine ⟨ht, tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ht (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_⟩
  intro n
  have hg' : Integrable (g n) μ := (hb.const_mul _).mono' (hg n) (hdom n)
  have hy' : Integrable (fun ξ => ‖y n ξ-x ξ‖^2) μ := by
    apply hg'.mono' (h₂ n)
    filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact expansive _ (hp n ξ) _
  exact integral_mono hy' hg' fun ξ => expansive _ (hp n ξ) _
#print axioms stationary

end NonLocalLib.Application.P3Static
