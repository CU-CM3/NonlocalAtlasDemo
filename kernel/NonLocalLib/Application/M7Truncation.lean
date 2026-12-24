module

public import NonLocalLib.Application.M7Phases
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import NonLocalLib.Application.M7Minimum
public import NonLocalLib.Kernel.CellBox
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace NonLocalLib.Application.M7.Phases

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-!
# M7 · Upgrading weak tests on the obstacle to L¹ tests

Truncate a nonnegative L¹ kernel row at a fixed height. The truncated
row is a valid L² test and the tail is uniformly small over the box.
-/

def cut (f : X → ℝ) (n : ℕ) (x : X) : ℝ := min (f x) n

omit [IsFiniteMeasure μ] in
theorem cut_tail {f : X → ℝ} (i : Integrable f μ) (p : ∀ x, 0 ≤ f x) :
    Tendsto (fun n : ℕ => ∫ x, f x - cut f n x ∂μ) atTop (𝓝 0) := by
  have me (n : ℕ) : AEStronglyMeasurable (cut f n) μ :=
    i.aestronglyMeasurable.inf aestronglyMeasurable_const
  rw [← show (∫ _ : X, (0 : ℝ) ∂μ) = 0 by simp]
  apply tendsto_integral_of_dominated_convergence f
    (fun n => i.aestronglyMeasurable.sub (me n)) i
  · intro n
    apply Eventually.of_forall
    intro x
    simp only [Pi.sub_apply]
    rw [cut,Real.norm_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    exact sub_le_self _ (le_min (p x) (Nat.cast_nonneg _))
  · apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))]
      with n hn
    simp only [Pi.sub_apply,cut,min_eq_left hn,sub_self]

omit [IsFiniteMeasure μ] in
theorem row_bound {f : X → ℝ} (i : Integrable f μ) (p : ∀ x, 0 ≤ f x)
    (u : Phase μ) (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1) :
    Integrable (fun x => f x * u x) μ ∧ ‖∫ x, f x * u x ∂μ‖ ≤ ∫ x, f x ∂μ := by
  have j : ∀ᵐ x ∂μ, ‖f x * u x‖ ≤ f x := by
    filter_upwards [h] with x hx
    rw [norm_mul,Real.norm_of_nonneg (p x)]
    exact mul_le_of_le_one_right (p x) hx
  exact ⟨i.mono' (i.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) j,
    norm_integral_le_of_norm_le i j⟩

omit [IsFiniteMeasure μ] in
theorem cut_error {f : X → ℝ} (i : Integrable f μ) (p : ∀ x, 0 ≤ f x)
    (n : ℕ) (u : Phase μ) (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1) :
    dist (∫ x, f x * u x ∂μ) (∫ x, cut f n x * u x ∂μ) ≤ ∫ x, f x - cut f n x ∂μ := by
  have q (x : X) : 0 ≤ cut f n x := le_min (p x) (Nat.cast_nonneg _)
  have r : Integrable (cut f n) μ :=
    i.mono' (i.aestronglyMeasurable.inf aestronglyMeasurable_const) (Eventually.of_forall
      fun x => by rw [Real.norm_of_nonneg (q x)]; exact min_le_left _ _)
  rw [dist_eq_norm,← integral_sub (row_bound i p u h).1 (row_bound r q u h).1]
  simp_rw [← sub_mul]
  exact (row_bound (i.sub r) (fun _ => sub_nonneg.mpr (min_le_left _ _)) u h).2

theorem row_tendsto {f : X → ℝ} (i : Integrable f μ) (p : ∀ x, 0 ≤ f x)
    {u : Phase μ} {v : ℕ → Phase μ}
    (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1) (g : ∀ n, ∀ᵐ x ∂μ, ‖v n x‖ ≤ 1)
    (w : ∀ z : Phase μ, Tendsto (fun n => ⟪z,v n⟫) atTop (𝓝 ⟪z,u⟫)) :
    Tendsto (fun n => ∫ x, f x * v n x ∂μ) atTop (𝓝 (∫ x, f x * u x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε ep
  have b : 0 < ε/3 := by positivity
  obtain ⟨r,hr⟩ := ((cut_tail i p).eventually (gt_mem_nhds b)).exists
  have m : MemLp (cut f r) 2 μ := by
    apply MemLp.of_bound (i.aestronglyMeasurable.inf aestronglyMeasurable_const) r
    apply Eventually.of_forall
    intro x
    change ‖cut f r x‖ ≤ _
    rw [Real.norm_of_nonneg (show 0 ≤ cut f r x from le_min (p x) (Nat.cast_nonneg _))]
    exact min_le_right _ _
  let z := m.toLp _
  have e (a : Phase μ) : ⟪z,a⟫ = ∫ x, cut f r x * a x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [m.coeFn_toLp] with x hx
    rw [Real.inner_apply,show z x = _ from hx,mul_comm]
  have wt := w z
  simp_rw [e] at wt
  filter_upwards [Metric.tendsto_nhds.mp wt _ b] with n hn
  have A := (cut_error i p r (v n) (g n)).trans_lt hr
  have B := (cut_error i p r u h).trans_lt hr
  rw [dist_comm] at B
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add A hn) B).trans_eq (by ring))

#print axioms row_tendsto

end NonLocalLib.Application.M7.Phases
end
