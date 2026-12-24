module

public import NonLocalLib.Application.S12InterpolationComplete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · From coordinate estimates to physical differences

For the consistency calculation of §4.2, we use the sup
norm on the coordinate space only as an intermediate
bound. Each coordinate displacement is at most this norm,
and the Euclidean bond length dominates it. A telescoping
path through the axes permits ordered partial derivatives
without assuming smoothness at third-order spline knots.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

def dim (ι : Type*) [Fintype ι] : ℝ := Fintype.card ι

theorem dim_nonneg (ι : Type*) [Fintype ι] : 0 ≤ dim ι := by unfold dim; positivity

def C0 (ι : Type*) [Fintype ι] : ℝ := 80+4*dim ι

theorem C0_nonneg (ι : Type*) [Fintype ι] : 0 ≤ C0 ι :=
  add_nonneg (by norm_num) (mul_nonneg (by norm_num) (dim_nonneg ι))

def AxisBound (u : ScalarMap ι) (M : ℝ) : Prop :=
  ∀ i, Partial i u (PD i u) ∧ BoundedBy (PD i u) M

def Lip (u : ScalarMap ι) (L : ℝ) : Prop :=
  ∀ x y, |u y-u x| ≤ L*‖y-x‖

omit [DecidableEq ι] in
theorem Lip.cont {L : ℝ} (a : Lip u L) : Continuous u := by
  apply LipschitzWith.continuous (K := Real.toNNReal L)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,dist_eq_norm]
  exact (a y x).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))

omit [Fintype ι] in
theorem AxisBound.replace (a : AxisBound u M) (hm : 0 ≤ M) (x : ι → ℝ) (i : ι)
    (t : ℝ) : |u (update x i t)-u x| ≤ M*|t-x i| := by
  have e := first_error ((a i).1 x) hm (fun _ => (a i).2 _) (le_refl |t-x i|)
  rw [line_self] at e
  exact e

theorem telescope (a : AxisBound u M) (hm : 0 ≤ M) (x y : ι → ℝ)
    (l : List ι) (d : l.Nodup) :
    |u (fun i => if i ∈ l then y i else x i)-u x| ≤ (l.length:ℝ)*M*‖y-x‖ := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨ni,dl⟩ := List.nodup_cons.mp d
    let z := fun j => if j ∈ l then y j else x j
    have zi : z i = x i := by simp [z,ni]
    have e : (fun j => if j ∈ i::l then y j else x j) = update z i (y i) := by
      funext j
      by_cases he : j = i
      · subst j; simp
      simp [he,z]
    have step := a.replace hm z i (y i)
    rw [zi] at step
    have b : |y i-x i| ≤ ‖y-x‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (y-x) i
    rw [e,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine (abs_sub_le _ (u z) _).trans ?_
    exact (add_le_add (step.trans (mul_le_mul_of_nonneg_left b hm)) (ih dl)).trans_eq (by ring)

theorem AxisBound.lip (a : AxisBound u M) (hm : 0 ≤ M) : Lip u (dim ι*M) := by
  intro x y
  simpa [axes,dim] using telescope a hm x y (axes ι) (Finset.nodup_toList _)

#print axioms AxisBound.lip

end NonLocalLib.Application.S12.Interpolation
