module

public import NonLocalLib.Application.F4CoverRoof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, open cubes, closed faces and their diameters
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.ABP
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity Weak
open NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {α β A B C D E M R r d L a b s σ c ε δ F : ℝ}
  {u f q H : Space n → ℝ} {x y z w p v : Space n} {Ω : Set (Space n)}

structure Cube (n : ℕ) where
  center : Space n
  half : ℝ
  positive : 0 < half

namespace Cube

variable {Q P : Cube n}

def body (Q : Cube n) := {z : X | ∀ i : Fin n, |z i-Q.center i| < Q.half}

def lid (Q : Cube n) := {z : X | ∀ i : Fin n, |z i-Q.center i| ≤ Q.half}

def stretch (Q : Cube n) := {z : X | ∀ i : Fin n, |z i-Q.center i| < 8*Real.sqrt n*Q.half}

def width (Q : Cube n) := 2*Real.sqrt n*Q.half

theorem open_body (Q : Cube n) : IsOpen Q.body := by
  simp only [body,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (((EuclideanSpace.proj i).continuous.sub continuous_const).abs) continuous_const

theorem closed_lid (Q : Cube n) : IsClosed Q.lid := by
  simp only [lid,Set.ofPred_forall]
  exact isClosed_iInter fun i =>
    isClosed_le (((EuclideanSpace.proj i).continuous.sub continuous_const).abs) continuous_const

theorem subset_lid (Q : Cube n) : Q.body ⊆ Q.lid := fun _ hz i => (hz i).le

theorem closure_body (Q : Cube n) : closure Q.body = Q.lid := by
  refine Subset.antisymm (closure_minimal Q.subset_lid Q.closed_lid) ?_
  intro x hx
  let g (t : ℝ) := Q.center + t • (x-Q.center)
  have hg : Continuous g := by unfold g; fun_prop
  have hl : Tendsto g (𝓝[<] (1:ℝ)) (𝓝 x) := by
    have ht : Tendsto g (𝓝[<] (1:ℝ)) (𝓝 (g 1)) := hg.continuousAt.continuousWithinAt
    rwa [show g 1 = x by simp [g]] at ht
  apply mem_closure_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with t ht ht'
  have ht1 : t < 1 := ht
  have ht0 : 0 < t := ht'
  intro i
  simp only [g,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,
    add_sub_cancel_left,abs_mul,abs_of_pos ht0]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hx i) ht0.le)
    (mul_lt_of_lt_one_left Q.positive ht1)

theorem coord_le (z : X) (i : Fin n) : |z i| ≤ ‖z‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i

theorem coord_distance (x y : X) (i : Fin n) : |x i-y i| ≤ dist x y := by
  rw [dist_eq_norm]
  exact coord_le (x-y) i

theorem norm_coord (h : ∀ i : Fin n, |x i| ≤ r) (hr : 0 ≤ r) :
    ‖x‖ ≤ Real.sqrt n*r := by
  rw [EuclideanSpace.norm_eq,← Real.sqrt_sq hr,← Real.sqrt_mul (Nat.cast_nonneg n)]
  apply Real.sqrt_le_sqrt
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (abs_nonneg (x i)) (h i) 2)
  simpa [Real.norm_eq_abs] using hh

theorem inner_ball (Q : Cube n) : ball Q.center Q.half ⊆ Q.body :=
  fun _ hz i => (coord_distance _ _ i).trans_lt (mem_ball.mp hz)

theorem outer_ball (Q : Cube n) : Q.lid ⊆ closedBall Q.center (Q.width/2) := by
  intro z hz
  rw [mem_closedBall,dist_eq_norm,width]
  have h : ‖z-Q.center‖ ≤ Real.sqrt n*Q.half := norm_coord hz Q.positive.le
  linarith

theorem compact_lid (Q : Cube n) : IsCompact Q.lid :=
  (isCompact_closedBall _ _).of_isClosed_subset Q.closed_lid Q.outer_ball

theorem dist_lid (hx : x ∈ Q.lid) (hy : y ∈ Q.lid) : dist x y ≤ Q.width := by
  have h1 := mem_closedBall.mp (Q.outer_ball hx)
  have h2 := mem_closedBall.mp (Q.outer_ball hy)
  linarith [dist_triangle x Q.center y,dist_comm Q.center y]

def diagonal (n : ℕ) (r : ℝ) : Space n := WithLp.toLp 2 fun _ => r

theorem diagonal_norm (n : ℕ) (hr : 0 ≤ r) :
    ‖diagonal n r‖ = Real.sqrt n*r := by
  rw [EuclideanSpace.norm_eq,← Real.sqrt_sq hr,← Real.sqrt_mul (Nat.cast_nonneg n)]
  simp [diagonal,Real.norm_eq_abs]

theorem diameter (Q : Cube n) : diam Q.body = Q.width := by
  rw [← diam_closure,Q.closure_body]
  have h := Q.positive
  refine le_antisymm (diam_le_of_forall_dist_le (by unfold width; positivity)
    (fun _ hx _ hy => dist_lid hx hy)) ?_
  let v := diagonal n Q.half
  have hp : Q.center+v ∈ Q.lid := by
    intro i
    simp [v,diagonal,abs_of_pos h]
  have hm : Q.center-v ∈ Q.lid := by
    intro i
    simp [v,diagonal,sub_right_comm (Q.center i) Q.half,abs_of_pos h]
  have hh := dist_le_diam_of_mem Q.compact_lid.isBounded hp hm
  rw [dist_eq_norm,show Q.center+v-(Q.center-v) = (2:ℝ) • v by rw [two_smul]; abel,
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),diagonal_norm n h.le] at hh
  unfold width
  linarith

#print axioms diameter

end Cube

end NonLocalLib.Application.F4.ABP
