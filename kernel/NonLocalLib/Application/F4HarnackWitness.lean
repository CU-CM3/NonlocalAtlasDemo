module

public import NonLocalLib.Application.F4InteriorSides
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, a low quadratic contact for the Harnack estimate

A globally supporting paraboloid centered at zero is obtained by
minimizing a penalized function. A strict test at the minimizer
controls a weighted upper tail with no exterior continuity assumption.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


open NonLocalLib.Kernel NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {a b σ s C T r R t A B m : ℝ} {u v : Space n → ℝ}
  {x y z : Space n} {Ω : Set (Space n)}

def support (A d : ℝ) (x : X) := d - 4*A*‖x‖^2
def strictQuad (A d : ℝ) (x y : X) := support A d y - A*‖y-x‖^2

structure Witness (u : X → ℝ) (A d : ℝ) (x : X) : Prop where
  height : d ≤ A
  near : ‖x‖ ≤ 1
  equal : support A d x = u x
  below : ∀ z, support A d z ≤ u z

theorem witness_exists (hu : Lower a b σ C u (ball (0:X) 2))
    (hn : ∀ z, 0 ≤ u z) (hA : 0 < A) (h0 : u 0 ≤ A) :
    ∃ x d, Witness u A d x := by
  let f (z : X) := u z + 4*A*‖z‖^2
  have hl : LowerSemicontinuousOn f (closedBall (0:X) 1) := by
    intro z hz
    have hz' : z ∈ ball (0:X) 2 := closedBall_subset_ball (by norm_num) hz
    have hc : Continuous (fun z : X => 4*A*‖z‖^2) := by fun_prop
    exact ((hu.lsc z hz').add hc.continuousAt.lowerSemicontinuousAt).lowerSemicontinuousWithinAt _
  obtain ⟨x,hx,hm⟩ := hl.exists_isMinOn ⟨0,mem_closedBall_self zero_le_one⟩
    (isCompact_closedBall _ _)
  have hh : f x ≤ A := (hm (mem_closedBall_self zero_le_one)).trans (by simpa [f] using h0)
  refine ⟨x,f x,hh,by simpa using hx,by simp [support,f],?_⟩
  intro z
  unfold support
  by_cases h : z ∈ closedBall (0:X) 1
  · exact sub_le_iff_le_add.mpr (hm h)
  have h' : 1 < ‖z‖ := by simpa using h
  nlinarith [hn z,show 1 < ‖z‖^2 by nlinarith]

theorem strictQuad_smooth (A d : ℝ) (x : X) : ContDiff ℝ 2 (strictQuad A d x) :=
  (contDiff_const.sub (contDiff_const.mul (contDiff_id.norm_sq ℝ))).sub
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))

variable {d δ : ℝ}

theorem Witness.low (h : Witness u A d x) (hA : 0 < A) : u x ≤ A := by
  rw [← h.equal,support]
  exact (sub_le_self _ (by positivity)).trans h.height

theorem Witness.test (h : Witness u A d x) (hA : 0 < A)
    (hu : Lower a b σ C u (ball (0:X) 2))
    (hv : Lower a b σ C (-u) (ball (0:X) 2)) :
    ∃ δ ∈ Ioc (0:ℝ) (1/2), (∀ w ∈ ball x δ, u w ≤ 2*A) ∧
      Integrable (integrand a b σ (patch u (strictQuad A d x) x δ) x) ∧
      extremal a b σ (patch u (strictQuad A d x) x δ) x ≤ C := by
  have hx : x ∈ ball (0:X) 2 := mem_ball.mpr (by rw [dist_zero_right]; linarith [h.near])
  have hi := hv.lsc _ hx (-(2*A)) (show -(2*A) < -u x by linarith [h.low hA])
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hi
  let δ := min r (1/2)
  have hδ : 0 < δ := lt_min hr (by norm_num)
  have hδ' : δ ≤ 1/2 := min_le_right _ _
  have hd : closedBall x δ ⊆ ball (0:X) 2 := by
    intro w hw
    exact mem_ball.mpr (by
      linarith [dist_triangle w x 0,mem_closedBall.mp hw,dist_zero_right x,h.near])
  refine ⟨δ,⟨hδ,hδ'⟩,?_,hu.tests _ hx _ hδ hd _ (strictQuad_smooth A d x).contDiffOn
    (by simp [strictQuad,h.equal]) ?_⟩
  · intro w hw
    have he' : -(2*A) < -u w := hr' (ball_subset_ball (min_le_left _ _) hw)
    linarith
  intro w _ hw
  exact lt_of_lt_of_le (sub_lt_self _ (mul_pos hA
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw))))) (h.below w)

#print axioms Witness.test

end NonLocalLib.Application.F4.Weak
