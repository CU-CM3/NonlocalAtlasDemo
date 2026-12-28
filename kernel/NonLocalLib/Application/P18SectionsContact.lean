module

public import NonLocalLib.Application.P18SectionsArea
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-sided limits detected by disks approaching a jump
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.Sections
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
variable {D : Set Plane} {T t r : ℝ} {x : Plane}

variable {u : ℝ → State} {f : State} {d v z w : Plane} {a b : ℝ}

def offset (x d : Plane) (r : ℝ) := x + (2*r) • d

def half (x v : Plane) (r : ℝ) := {y ∈ ball x r | 0 < ⟪y-x,v⟫}

def regular (f : State) (x : Plane) : Prop :=
  ∃ a : ℝ, Tendsto (fun r => residual f (fun _ => a) (ball x r) r) (𝓝[>] 0) (𝓝 0)

def side (f : State) (x v : Plane) (a : ℝ) : Prop :=
  Tendsto (fun r => residual f (fun _ => a) (half x v r) r) (𝓝[>] 0) (𝓝 0)

def jump (f : State) (x : Plane) : Prop :=
  ∃ (v : Plane) (a b : ℝ), ‖v‖ = 1 ∧ a ≠ b ∧ side f x v a ∧ side f x (-v) b

def firstOrder (f : State) (x v : Plane) : Prop :=
  ∃ a : ℝ, Tendsto (fun r => residual f (affine a x v) (ball x r) r / r)
    (𝓝[>] 0) (𝓝 0)

theorem near (hd : ‖d‖ = 1) (x : Plane) (hr : 0 < r) :
    ball (offset x d r) r ⊆ ball x (3*r) := by
  intro y hy
  rw [mem_ball] at hy ⊢
  have he : dist (offset x d r) x = 2*r := by
    rw [dist_eq_norm,offset,add_sub_cancel_left,norm_smul,hd,Real.norm_eq_abs,
      abs_of_pos (by positivity),mul_one]
  linarith only [dist_triangle y (offset x d r) x,hy,he]

theorem inside (hd : ‖d‖ = 1) (hv : ‖v‖ = 1) (he : 1/2 ≤ ⟪d,v⟫)
    (x : Plane) (hr : 0 < r) : ball (offset x d r) r ⊆ half x v (3*r) := by
  intro y hy
  refine ⟨near hd x hr hy,?_⟩
  have h := abs_real_inner_le_norm (y - offset x d r) v
  rw [hv,mul_one,← dist_eq_norm] at h
  have hz := (abs_lt.mp (h.trans_lt (mem_ball.mp hy))).1
  rw [offset,inner_sub_left,inner_add_left,real_inner_smul_left] at hz
  rw [inner_sub_left]
  linarith only [hz,mul_le_mul_of_nonneg_left he hr.le]

theorem triple : Tendsto (fun r : ℝ => 3*r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [mul_zero] using
      (tendsto_const_nhds (x := (3:ℝ))).mul
        (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact mul_pos (by norm_num) hr

end NonLocalLib.Application.P18.Sections
