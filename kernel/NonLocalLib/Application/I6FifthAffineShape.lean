module

public import NonLocalLib.Application.I6FifthBarycentric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact scaled shape vectors on simplicial cells
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
open scoped Classical
variable {d : ℕ} {h C : ℝ} {K : Reference.Chart d h} {σ : Type*} {v : σ → Plane d}
namespace LinearCell
variable (L : LinearCell K C v)


include L in
theorem unique_gradient {r t : ℝ} {g w : Plane d}
    (he : EqOn (linearEval r g) (linearEval t w) K.R.cell) : g = w := by
  by_contra hn
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  obtain ⟨z,hz⟩ := L.radius
  have h₀ := he (hz (mem_closedBall_self L.rad_pos.le))
  have h₁ := he (hz (L.ball_step (g-w) (sub_ne_zero.mpr hn) z))
  simp only [linearEval,inner_add_right,real_inner_smul_right] at h₀ h₁
  have h₂ : h/C / ‖g-w‖ * ⟪g-w,g-w⟫ = 0 := by
    rw [inner_sub_left]
    linarith only [h₀,h₁]
  rw [real_inner_self_eq_norm_sq] at h₂
  exact (mul_pos (div_pos L.rad_pos hp) (sq_pos_of_pos hp)).ne' h₂

theorem interpolate_grad (r : ℝ) (g : Plane d) :
    (∑ j ∈ L.nodes, linearEval r g (v j) • L.g j) = g := by
  refine L.unique_gradient (r := ∑ j ∈ L.nodes, linearEval r g (v j) * L.a j) (t := r) ?_
  intro x hx
  rw [← L.combine_eq,L.interpolate r g hx]

def shape : Shape K C v where
  nodes := L.nodes
  size := L.size
  phi := L.phi
  smooth i := (continuous_const.add (continuous_const.inner continuous_id)).prodMk continuous_const
  bound _ hi _ hx := L.bound hi hx
  exactAffine r g x hx := by
    rw [L.loc hx,id_eq]
    apply Prod.ext
    · rw [Prod.fst_sum]
      exact L.interpolate r g hx
    rw [Prod.snd_sum]
    conv_rhs => rw [← L.interpolate_grad r g,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => smul_comm _ h (L.g i))

#print axioms shape

end LinearCell

end NonLocalLib.Application.I6.Graded.Fifth
