module

public import NonLocalLib.Application.H7SideMixture
public import NonLocalLib.Application.H9ContinueErrorControl
public import NonLocalLib.Application.H9ContinueWaveCondition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choose the inversion contour once for a whole family of meshes
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {x ζ z w : ℂ} {C D K r t τ d s α : ℝ}
variable {j : ℝ}
variable {θ φ R : ℝ}
open NonLocalLib.Application.H9Continue

structure Narrow (K d θ : ℝ) : Prop where
  size : 1 ≤ K
  slope : 0 < d
  small : d ≤ 1
  tilt : (2*K+1)*d ≤ 1
  angle : π/2 < θ
  limit : θ < π
  height : 2/3 ≤ sin θ
  lower : 0 ≤ cos θ + d/2*sin θ

theorem narrow_exists (hk : 1 ≤ K) : ∃ d θ, Narrow K d θ := by
  let d := (2*K+1)⁻¹
  have hp : 0 < 2*K+1 := by linarith
  have hd : 0 < d := inv_pos.mpr hp
  have p : ∀ᶠ θ in 𝓝[>] (π/2), θ < π :=
    (gt_mem_nhds (show π/2 < π by linarith [pi_pos])).filter_mono nhdsWithin_le_nhds
  have q : ∀ᶠ θ in 𝓝[>] (π/2), (2:ℝ)/3 < sin θ :=
    ((continuous_sin.continuousAt (x := π/2)).eventually
      (lt_mem_nhds (by rw [sin_pi_div_two];norm_num : (2:ℝ)/3 < sin (π/2)))).filter_mono
        nhdsWithin_le_nhds
  have c : Continuous fun θ => cos θ+d/2*sin θ := by fun_prop
  have h : ∀ᶠ θ in 𝓝[>] (π/2), 0 < cos θ+d/2*sin θ :=
    ((c.continuousAt (x := π/2)).eventually
      (lt_mem_nhds (by rw [sin_pi_div_two,cos_pi_div_two];linarith :
        0 < cos (π/2)+d/2*sin (π/2)))).filter_mono nhdsWithin_le_nhds
  have u : ∀ᶠ θ in 𝓝[>] (π/2), π/2 < θ := self_mem_nhdsWithin
  obtain ⟨θ,e,l,m,n⟩ := (u.and (p.and (q.and h))).exists
  exact ⟨d,θ,hk,hd,inv_le_one_of_one_le₀ (by linarith), (mul_inv_cancel₀ hp.ne').le,e,l,m.le,n.le⟩

theorem Narrow.direction_bound (g : Narrow K d θ) (h : |φ| ≤ θ) :
    0 ≤ cos φ + d/2*|sin φ| := by
  have a := g.limit
  have b := g.slope
  rcases le_total |φ| (π/2) with u|u
  · exact add_nonneg (cos_nonneg_of_mem_Icc (abs_le.mp u)) (by positivity)
  have f := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) a.le h
  rw [cos_abs] at f
  have e := sin_le_sin_of_le_of_le_pi_div_two (show -(π/2) ≤ π-θ by linarith [pi_pos])
    (show π-|φ| ≤ π/2 by linarith) (by linarith)
  rw [sin_pi_sub,sin_pi_sub] at e
  have t : sin θ ≤ |sin φ| := by
    rcases le_total 0 φ with l|l
    · rw [abs_of_nonneg l] at e
      exact e.trans (le_abs_self _)
    · rw [abs_of_nonpos l,sin_neg] at e
      exact e.trans (neg_le_abs _)
  linarith [g.lower,mul_le_mul_of_nonneg_left t b.le]

end NonLocalLib.Application.H7.OneSided
