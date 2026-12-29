module
public import NonLocalLib.Kernel.TestedVelocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tested velocities converge at moving times approaching the initial endpoint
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

theorem tested_diagonal (hm : ∀ n, Motion ρ T b (p n) (x n) (w n) (a n) (g n))
    (ha : TestedBound T a S) (hv : ∀ n, w n 0 = v₀)
    (hs : ∀ n, τ n ∈ Icc 0 T) (ht : Tendsto τ atTop (𝓝 0))
    (j : ℕ → ℕ) (q : H) (hq : q ∈ S) :
    Tendsto (fun n => ⟪w (j n) (τ n),q⟫) atTop (𝓝 ⟪v₀,q⟫) := by
  obtain ⟨K,_,bound⟩ := ha q hq
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, (hs 0).1.trans (hs 0).2⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) ?_ (show Tendsto
      (fun n => K * ‖τ n - 0‖) atTop (𝓝 0) by simpa using ht.norm.const_mul K)
  intro n
  rw [← hv (j n)]
  refine (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => ⟪w (j n) t,q⟫) ?_ (bound (j n)) h0 (hs n)
  intro t h
  simpa using ((hm (j n)).acceleration t h).inner ℝ (hasDerivWithinAt_const t (Icc 0 T) q)

theorem dense_diagonal (hs : Dense S) (hM : 0 ≤ M)
    {u : ℕ → H} (hu : ∀ n, ‖u n‖ ≤ M) (hv : ‖v₀‖ ≤ M)
    (ht : ∀ q ∈ S, Tendsto (fun n => ⟪u n,q⟫) atTop (𝓝 ⟪v₀,q⟫)) (y : H) :
    Tendsto (fun n => ⟪u n,y⟫) atTop (𝓝 ⟪v₀,y⟫) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨q,hq,dq⟩ := Metric.mem_closure_iff.mp (hs y) (ε / 3 / (M+1)) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀ (by linarith : 0 < M+1)] at dq
  have bd (v : H) (h : ‖v‖ ≤ M) : dist ⟪v,y⟫ ⟪v,q⟫ < ε/3 := by
    rw [dist_eq_norm,← inner_sub_right]
    apply lt_of_le_of_lt (norm_inner_le_norm _ _)
    nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg (y-q)),norm_nonneg (y-q)]
  filter_upwards [Metric.tendsto_nhds.mp (ht q hq) (ε/3) (by positivity)] with n hn
  exact (dist_triangle4 _ ⟪u n,q⟫ ⟪v₀,q⟫ _).trans_lt (by
    rw [dist_comm ⟪v₀,q⟫ ⟪v₀,y⟫]
    linarith [bd _ (hu n),bd _ hv])

#print axioms tested_diagonal
#print axioms dense_diagonal

end NonLocalLib.Kernel.Trajectory
