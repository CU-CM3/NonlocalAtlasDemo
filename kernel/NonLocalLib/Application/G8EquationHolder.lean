module

public import NonLocalLib.Application.G8EquationBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Hölder estimates for multiplication and addition
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.WeightedEq
open MeasureTheory Filter Topology Set Metric
open Module Interior Balls Balls.Variational
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y z : E} {R r M σ : ℝ}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {u v : E → Y} {a : E → ℝ}

def Around (u : E → Y) (x : E) (σ : ℝ) :=
  ∃ r > (0:ℝ), Regular u (ball x r) σ

theorem from_C1 (hu : ContDiffAt ℝ 1 u x) (hs : σ < 1) : Around u x σ := by
  obtain ⟨K,U,hU,h⟩ := hu.exists_lipschitzOnWith
  obtain ⟨r,hr,hi⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (ball_mem_nhds x
    (by norm_num : (0:ℝ) < 1/2)))
  refine ⟨r,hr,K+1,by positivity,fun y hy z hz => ?_⟩
  obtain ⟨hy₁,hy₂⟩ := hi hy
  obtain ⟨hz₁,hz₂⟩ := hi hz
  have e : ‖z-y‖ ≤ 1 := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right z y x,mem_ball.mp hy₂,mem_ball.mp hz₂]
  by_cases he : z = y
  · rw [he,sub_self,norm_zero]
    positivity
  refine (h.norm_sub_le hz₁ hy₁).trans (mul_le_mul (by linarith) ?_ (norm_nonneg _) (by positivity))
  simpa using Real.rpow_le_rpow_of_exponent_ge (norm_sub_pos_iff.mpr he) e hs.le

omit [NormedSpace ℝ E] [NormedSpace ℝ Y] in
theorem Around.congr (hu : Around u x σ) (h : u =ᶠ[𝓝 x] v) : Around v x σ := by
  obtain ⟨r,hr,h⟩ := let ⟨r,hr,hi⟩ := hu
    show ∃ s > (0:ℝ), Regular u (ball x s) σ ∧ EqOn u v (ball x s) from by
      obtain ⟨s,hs,h'⟩ := Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds x hr) h)
      exact ⟨s,hs,hi.mono (fun _ e => (h' e).1),fun _ e => (h' e).2⟩
  exact ⟨r,hr,h.1.congr h.2⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ Y] in
theorem Around.add (hu : Around u x σ) (hv : Around v x σ) :
    Around (fun y => u y + v y) x σ := by
  obtain ⟨r,hr,M,hM,hm⟩ := hu
  obtain ⟨s,hs,N,hN,hn⟩ := hv
  refine ⟨min r s,lt_min hr hs,M+N,by positivity,fun y hy z hz => ?_⟩
  simp only [mem_ball,lt_min_iff] at hy hz
  rw [add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hm y hy.1 z hz.1) (hn y hy.2 z hz.2))

omit [NormedSpace ℝ E] in
theorem Around.smul (ha : Around a x σ) (hu : Around u x σ) (hσ : 0 < σ) :
    Around (fun y => a y • u y) x σ := by
  obtain ⟨r,hr,ha⟩ := ha
  obtain ⟨s,hs,hu⟩ := hu
  obtain ⟨B,hB,hb⟩ := ha.bound hr hσ
  obtain ⟨C,hC,hc⟩ := hu.bound hs hσ
  obtain ⟨M,hM,hm⟩ := ha
  obtain ⟨N,hN,hn⟩ := hu
  refine ⟨min r s,lt_min hr hs,B*N+M*C,by positivity,fun y hy z hz => ?_⟩
  simp only [mem_ball,lt_min_iff] at hy hz
  have he : a z • u z - a y • u y =
      a z • (u z - u y) + (a z - a y) • u y := by rw [smul_sub,sub_smul,sub_add_sub_cancel]
  rw [he,add_mul,mul_assoc B,mul_right_comm M]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  exact add_le_add (mul_le_mul (hb z hz.1) (hn y hy.2 z hz.2) (norm_nonneg _) hB.le)
    (mul_le_mul (hm y hy.1 z hz.1) (hc y hy.2) (norm_nonneg _) (by positivity))

end NonLocalLib.Application.G8.WeightedEq
