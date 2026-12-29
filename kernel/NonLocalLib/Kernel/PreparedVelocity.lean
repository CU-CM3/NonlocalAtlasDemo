module
public import NonLocalLib.Kernel.InitialKinetic
public import NonLocalLib.Kernel.DiagonalModulus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prepared initial energy implies the strong initial condition
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Trajectory
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ T C L B M : ℝ} {b u : ℝ → H} {p : ℕ → H → ℝ}
    {x w a g : ℕ → ℝ → H} {S : Set H} {x₀ v₀ : H}
    {j : ℕ → ℕ} {τ : ℕ → ℝ}

/-- No uniform L² acceleration estimate is needed. The lower bound is
only required at the initial field, along sequences of bounded energy. -/
theorem prepared_velocity (hT : 0 ≤ T) (hρ : 0 < ρ) (hb : ContinuousOn b (Icc 0 T))
    (hm : ∀ n, Motion ρ T b (p n) (x n) (w n) (a n) (g n))
    (he : ∀ n, ∀ t ∈ Icc 0 T, total ρ (p n) (x n) (w n) t ≤ C)
    (hs : Dense S) (ha : TestedBound T a S)
    (hx : ∀ n, x n 0 = x₀) (hv : ∀ n, w n 0 = v₀)
    (hi : Tendsto (fun n => p n x₀) atTop (𝓝 L))
    (hl : ∀ (j : ℕ → ℕ) (y : ℕ → H), Tendsto j atTop atTop → Tendsto y atTop (𝓝 x₀) →
      (∀ n, p (j n) (y n) ≤ C) → ∀ c < L, ∀ᶠ n in atTop, c < p (j n) (y n)) :
    ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧
      ∀ n s, s ∈ Icc 0 T → s < δ → ‖w n s - v₀‖ ≤ c := by
  let M := √(2*C/ρ)
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have hw (n) (t) (h : t ∈ Icc 0 T) : ‖w n t‖ ≤ M := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hρ]
    have h' := he n t h
    unfold total at h'
    linarith [(hm n).nonneg t h]
  have hw₀ : ‖v₀‖ ≤ M := by rw [← hv 0]; exact hw 0 0 h0
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  refine diagonal_modulus hv (fun n => ((hm n).acceleration 0 h0).continuousWithinAt) ?_
  intro j τ hj hτ ht
  let y := fun n => x (j n) (τ n)
  have hy : Tendsto y atTop (𝓝 x₀) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun n => norm_nonneg _) ?_
      (show Tendsto (fun n => M * |τ n|) atTop (𝓝 0) by simpa using ht.abs.const_mul M)
    intro n
    have h := (hm (j n)).time_bound hρ (he _) h0 (hτ n)
    rw [hx,sub_zero] at h
    exact h
  have hP (n) : p (j n) (y n) ≤ C :=
    (le_add_of_nonneg_right (mul_nonneg (half_pos hρ).le (sq_nonneg _))).trans (he _ _ (hτ n))
  have hA : Tendsto (fun n => p (j n) x₀ + B * M * τ n) atTop (𝓝 L) := by
    simpa [Function.comp_def] using (hi.comp hj).add (ht.const_mul (B*M))
  refine no_excess_kinetic hρ ?_ hA (hl j y hj hy hP)
    (dense_diagonal hs (Real.sqrt_nonneg _) (fun n => hw _ _ (hτ n))
      hw₀ (tested_diagonal hm ha hv hτ ht j) v₀)
  intro n
  have h' := power_modulus hm hB hw (j n) (hτ n)
  rw [total,total,hx,hv,add_right_comm (p (j n) x₀)] at h'
  exact h'

theorem prepared_derivative (hT : 0 ≤ T) (hρ : 0 < ρ) (hb : ContinuousOn b (Icc 0 T))
    (hm : ∀ n, Motion ρ T b (p n) (x n) (w n) (a n) (g n))
    (he : ∀ n, ∀ t ∈ Icc 0 T, total ρ (p n) (x n) (w n) t ≤ C)
    (hs : Dense S) (ha : TestedBound T a S)
    (hx : ∀ n, x n 0 = x₀) (hv : ∀ n, w n 0 = v₀)
    (hi : Tendsto (fun n => p n x₀) atTop (𝓝 L))
    (hl : ∀ (j : ℕ → ℕ) (y : ℕ → H), Tendsto j atTop atTop → Tendsto y atTop (𝓝 x₀) →
      (∀ n, p (j n) (y n) ≤ C) → ∀ c < L, ∀ᶠ n in atTop, c < p (j n) (y n))
    {φ : ℕ → ℕ} (hu : TendstoUniformlyOn (x ∘ φ) u atTop (Icc 0 T)) :
    HasDerivWithinAt u v₀ (Icc 0 T) 0 :=
  initial_derivative hm hu (prepared_velocity hT hρ hb hm he hs ha hx hv hi hl)

#print axioms prepared_velocity
#print axioms prepared_derivative

end NonLocalLib.Kernel.Trajectory
