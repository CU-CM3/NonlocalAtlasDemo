module

public import NonLocalLib.Application.A7FifthMeanDecay
public import NonLocalLib.Kernel.RadialMoment
public import NonLocalLib.Kernel.CosineMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · A threshold on the five-dimensional unit ball

The measure here is ordinary volume restricted to the ball. The factor
V is retained in every moment, row and variational formula.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

abbrev Space := EuclideanSpace ℝ (Fin 5)
def Ω : Set Space := ball 0 1
abbrev μ := (volume : Measure Space).restrict Ω
def V := μ.real univ
abbrev State := Lp ℝ 2 μ

theorem opened : IsOpen Ω := isOpen_ball
theorem bounded : Bornology.IsBounded Ω := isBounded_ball
theorem origin : (0:Space) ∈ Ω := mem_ball_self one_pos
theorem inhabited : Ω.Nonempty := ⟨0,origin⟩
scoped instance finite : IsFiniteMeasure μ := finite_volume bounded

theorem vol_pos : 0 < V := by
  rw [V,measureReal_def,Measure.restrict_apply_univ]
  exact ENNReal.toReal_pos (opened.measure_pos volume inhabited).ne'
    (isFiniteMeasure_restrict.mp finite)

theorem vol_eq : volume.real Ω = V := by
  rw [V,measureReal_def,measureReal_def,Measure.restrict_apply_univ]

theorem inside : ∀ᵐ x ∂μ, x ∈ Ω := ae_restrict_mem opened.measurableSet

theorem punctured : ∀ᵐ x ∂μ, x ≠ (0:Space) :=
  ae_restrict_of_ae (by simp [ae_iff])

def q (x : Space) := ‖x‖^2
def D (a : ℝ) (x : Space) := q x * (q x+a)
def h (a : ℝ) (x : Space) := (2-a)-4*q x
def p (a s : ℝ) := 2 - (2-a)*s + s^2

theorem q_lt {x : Space} (hx : x ∈ Ω) : q x < 1 := by
  rw [Ω,mem_ball,dist_zero_right] at hx
  exact pow_lt_one₀ (norm_nonneg _) hx (by decide)

theorem q_pos {x : Space} (hx : x ≠ 0) : 0 < q x := by unfold q; positivity
theorem q_nonneg (x : Space) : 0 ≤ q x := sq_nonneg _
theorem regular : ∀ᵐ x ∂μ, 0 < q x ∧ q x < 1 := by
  filter_upwards [inside,punctured] with x hx hy
  exact ⟨q_pos hy,q_lt hx⟩

@[fun_prop] theorem q_cont : Continuous q := by unfold q; fun_prop
@[fun_prop] theorem D_cont (a : ℝ) : Continuous (D a) := by unfold D; fun_prop
@[fun_prop] theorem h_cont (a : ℝ) : Continuous (h a) := by unfold h; fun_prop

theorem q_neg (x : Space) : q (-x) = q x := by rw [q,q,norm_neg]

theorem local_mem {Y : Type*} [NormedAddCommGroup Y] {f : Space → Y}
    (hf : Continuous f) : MemLp f 2 μ := by
  obtain ⟨M,hM⟩ := bounded.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M (inside.mono fun x hx => hM x (subset_closure hx))

theorem local_int {Y : Type*} [NormedAddCommGroup Y] {f : Space → Y}
    (hf : Continuous f) : Integrable f μ := (local_mem hf).integrable (by norm_num)

end NonLocalLib.Application.A7.Threshold
