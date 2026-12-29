module
public import NonLocalLib.Kernel.DiagonalTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong recovery of a velocity from the initial energy budget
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

/-- Weak convergence in the single direction of the initial velocity
suffices when no excess kinetic energy is available. -/
theorem no_excess_kinetic {u : ℕ → H} {P A : ℕ → ℝ}
    (hρ : 0 < ρ)
    (h : ∀ n, P n + ρ/2 * ‖u n‖^2 ≤ A n + ρ/2 * ‖v₀‖^2)
    (ha : Tendsto A atTop (𝓝 L))
    (hl : ∀ c < L, ∀ᶠ n in atTop, c < P n)
    (hv : Tendsto (fun n => ⟪u n,v₀⟫) atTop (𝓝 ⟪v₀,v₀⟫)) :
    Tendsto u atTop (𝓝 v₀) := by
  rw [real_inner_self_eq_norm_sq] at hv
  have ht : Tendsto (fun n => A n - ρ * (⟪u n,v₀⟫ - ‖v₀‖^2)) atTop (𝓝 L) := by
    have h' := ha.sub ((hv.sub_const (‖v₀‖^2)).const_mul ρ)
    rw [sub_self,mul_zero,sub_zero] at h'
    exact h'
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hg : 0 < ρ/4 * ε^2 := by positivity
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_of_pos_right L hg)),
    hl _ (sub_lt_self L hg)] with n hn hp
  rw [dist_eq_norm]
  by_contra! hh
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hh 2) hρ.le
  rw [norm_sub_sq_real] at hu
  linarith [h n]

theorem power_modulus (hm : ∀ n, Motion ρ T b (p n) (x n) (w n) (a n) (g n))
    (hb : ∀ t ∈ Icc 0 T, ‖b t‖ ≤ B)
    (hw : ∀ n, ∀ t ∈ Icc 0 T, ‖w n t‖ ≤ M)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    total ρ (p n) (x n) (w n) t ≤ total ρ (p n) (x n) (w n) 0 + B * M * t := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
  have hp (r) (hr : r ∈ Icc 0 T) : ‖⟪b r,w n r⟫‖ ≤ B * M :=
    (norm_inner_le_norm _ _).trans
      (mul_le_mul (hb r hr) (hw n r hr) (norm_nonneg _) ((norm_nonneg _).trans (hb r hr)))
  have h := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hm n).power hs) hp h0 ht
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (sub_nonneg.mpr ht.1), sub_zero] at h
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans h)

#print axioms no_excess_kinetic
#print axioms power_modulus

end NonLocalLib.Kernel.Trajectory
