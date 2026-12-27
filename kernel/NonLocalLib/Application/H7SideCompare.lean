module

public import NonLocalLib.Application.H7SideClockBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer both local bounds to the same contour geometry
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {C D K M r t τ : ℝ}
variable {θ φ R d α : ℝ} {μ : Measure ℝ} {smooth : Bool} {ζ : ℂ}
    {L N J : ℂ → E}
open NonLocalLib.Application.H9Continue

theorem space_comparison (A : Narrow K d θ) (s : Sector τ t⁻¹ R θ)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (S : Sectorial T K) (Q : Sectorial U K)
    (l : Solves T K f L) (n : Solves U K f N) (hc : 0 ≤ C) (e : ∀ x, ‖T x-U x‖ ≤ C*‖x‖)
    (hs : onWhole (spatial smooth α T U f L N) t⁻¹ θ) :
    comparison 0 (spatial smooth α T U f L N) 0 t τ R θ (α-sigma smooth α)
      ((1+gain K^2)*C*‖f‖) := by
  have hθ := (pi_div_two_pos.trans s.angle).le
  refine ⟨by positivity,⟨fun _ _ => continuousOn_const,continuousOn_const⟩,hs,?_,?_,?_⟩
  · intro r φ hr _ h
    simp only [Pi.zero_apply,zero_sub,norm_neg,pow_zero,mul_one]
    exact spatial_bound A ha ha' S Q l n hc e smooth (s.radius.trans_le hr) (ray_angle hθ h)
  · intro r φ hr h
    simp only [Nat.cast_zero,sub_zero]
    exact spatial_bound A ha ha' S Q l n hc e smooth
      ((s.radius.trans_le s.ray).trans hr) (ray_angle hθ h)
  · intro φ h
    simp only [Pi.zero_apply,zero_sub,norm_neg,pow_zero,mul_one]
    exact spatial_bound A ha ha' S Q l n hc e smooth s.radius (abs_le.mpr h)

theorem time_comparison (A : Narrow K d θ) (s : Sector τ t⁻¹ R θ)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hD : 1 ≤ D) (clk : ClockBound D)
    (p : spectral μ τ t R θ α) (Q : Sectorial U K) (j : Solves U K g J)
    (hf : onPaths (discreteTime smooth τ μ U J) t⁻¹ R θ)
    (hg : onWhole (exactTime smooth α U J) t⁻¹ θ) :
    comparison (discreteTime smooth τ μ U J) (exactTime smooth α U J) 1 t τ R θ
      (1-sigma smooth α) (timeCost K (budget D)*‖g‖) := by
  refine ⟨mul_nonneg (A.cost hD) (norm_nonneg _),hf,hg,?_,?_,?_⟩
  · exact fun _ _ hr hR h => near_time A s hD clk p Q j smooth (ray_path s hr hR h)
  · exact fun _ _ hr h => far_time A ha ha' hD Q j smooth ((s.radius.trans_le s.ray).trans hr)
      (ray_angle (pi_div_two_pos.trans s.angle).le h)
  · exact fun _ h => near_time A s hD clk p Q j smooth (arc_path s h)

end NonLocalLib.Application.H7.OneSided
