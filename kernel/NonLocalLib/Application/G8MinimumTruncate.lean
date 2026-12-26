module

public import NonLocalLib.Application.G8MinimumRegularize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An ordinary C¹ approximant can be smoothed up to the boundary
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}


open scoped ContDiff
variable {γ : E → ℝ} {a b s L R : ℝ} {ι : Type*} {p : ι → E}

theorem smooth_on_set (μ : Measure E) [μ.IsAddHaarMeasure]
    (hb : Bornology.IsBounded Ω) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ Ω, |f x - g x| ≤ δ ∧
      ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ δ := by
  obtain ⟨r,hr,h⟩ := hb.subset_ball_lt 0 0
  let q : ContDiffBump (0:E) := ⟨r,r+1,hr,by linarith⟩
  have hc : ContDiff ℝ 1 (q : E → ℝ) := q.contDiff
  obtain ⟨g,hg,H⟩ := joint_approx μ hb (hc.mul hf) q.hasCompactSupport.mul_right hd
  refine ⟨g,hg,fun x hx => ?_⟩
  have he : (q:E → ℝ) * f =ᶠ[𝓝 x] f := by
    filter_upwards [isOpen_ball.mem_nhds (h hx)] with y hy
    rw [Pi.mul_apply,q.one_of_mem_closedBall (ball_subset_closedBall hy),one_mul]
  have ht : |((q : E → ℝ)*f) x - g x| ≤ δ ∧
      ‖fderiv ℝ ((q : E → ℝ)*f) x - fderiv ℝ g x‖ ≤ δ := H x hx
  rw [he.eq_of_nhds,he.fderiv_eq] at ht
  exact ht

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem smooth_error {f g : E → ℝ} {δ : ℝ} {x : E}
    (h : |f x - g x| ≤ δ ∧ ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ δ) :
    jetError (fun _ => 1) u G g x ≤ 2*jetError (fun _ => 1) u G f x + 4*δ^2 := by
  have hv := sq_plus (u x - f x) (f x - g x)
  have hg := sq_plus (G x - fderiv ℝ f x) (fderiv ℝ f x - fderiv ℝ g x)
  simp only [sub_add_sub_cancel,Real.norm_eq_abs,sq_abs] at hv
  rw [sub_add_sub_cancel] at hg
  have hs := pow_le_pow_left₀ (abs_nonneg _) h.1 2
  rw [sq_abs] at hs
  unfold jetError
  simp only [one_mul]
  linarith [pow_le_pow_left₀ (norm_nonneg _) h.2 2]

end NonLocalLib.Application.G8.Balls.Variational
