module

public import NonLocalLib.Application.M7Truncation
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

open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.WeakMinimum

/-!
# M7 · Weak continuity of the convolution energy on the obstacle

Bounded subsets of the L² weak dual are metrizable for the domains
in (H1). Pointwise convergence of the convolution follows by testing
against a truncated row. The remaining term uses only weak convergence.
-/

variable {X E : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Phases μ ν E) {m : ℝ}

/-- Proposition 3.2 for the Neumann extension, or the identity in Case 2. -/
def Preserves := ∀ u ∈ box μ (-1) 1, ∀ᵐ y ∂ν, ‖L.ext u y‖ ≤ 1

theorem interior_bound {u : Phase μ} (h : u ∈ feasible μ m) :
    ∀ᵐ x ∂μ, ‖u x‖ ≤ 1 :=
  (show ∀ᵐ x ∂μ, u x ∈ Icc (-1 : ℝ) 1 from h.1).mono
    (fun _ hx => by rw [Real.norm_eq_abs]; exact abs_le.mpr hx)

theorem norm_bound {u : Phase μ} (h : u ∈ feasible μ m) [IsFiniteMeasure μ] :
    ‖u‖ ≤ Real.sqrt (μ.real univ) := by
  apply Real.le_sqrt_of_sq_le
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine (integral_mono_ae (L2.integrable_inner _ _) (integrable_const (1 : ℝ)) ?_).trans_eq
    (by rw [integral_const,smul_eq_mul,mul_one])
  filter_upwards [interior_bound h] with x hx
  rw [real_inner_self_eq_norm_sq]
  simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hx 2

theorem convolution_bound (p : L.Preserves) {u : Phase μ} (h : u ∈ feasible μ m) :
    ∀ᵐ x ∂μ, ‖L.C u x‖ ≤ L.mass := by
  filter_upwards [L.convolution u,L.rows.row] with x hx hr
  rw [hx]
  exact (row_bound hr.1 (L.rows.pos x) _ (p u h.1)).2.trans hr.2

variable [IsFiniteMeasure ν] {u : Phase μ} {v : ℕ → Phase μ}

theorem rows_ae (p : L.Preserves) (h : u ∈ feasible μ m) (g : ∀ n, v n ∈ feasible μ m)
    (w : ∀ d : StrongDual ℝ (Phase μ), Tendsto (fun n => d (v n)) atTop (𝓝 (d u))) :
    ∀ᵐ x ∂μ, Tendsto (fun n => L.C (v n) x) atTop (𝓝 (L.C u x)) := by
  have q : ∀ᵐ x ∂μ, ∀ n, L.C (v n) x = ∫ y, L.k x y * L.ext (v n) y ∂ν :=
    ae_all_iff.mpr (fun n => L.convolution (v n))
  filter_upwards [q,L.convolution u,L.rows.row] with x hx hu hr
  simp_rw [hx,hu]
  exact row_tendsto hr.1 (L.rows.pos x) (p u h.1) (fun n => p _ (g n).1)
    (fun z => w ((innerSL ℝ z).comp L.ext))

variable [IsFiniteMeasure μ]

theorem quadratic_seq (p : L.Preserves) (h : u ∈ feasible μ m) (g : ∀ n, v n ∈ feasible μ m)
    (w : ∀ d : StrongDual ℝ (Phase μ), Tendsto (fun n => d (v n)) atTop (𝓝 (d u))) :
    Tendsto (fun n => ⟪L.C (v n),v n⟫) atTop (𝓝 ⟪L.C u,u⟫) := by
  let F (n : ℕ) (x : X) := (L.C (v n) x - L.C u x) * v n x
  have d : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 0) := by
    rw [← show (∫ _ : X, (0 : ℝ) ∂μ) = 0 by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ => L.mass + L.mass)
      (fun n => ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).mul
        (Lp.aestronglyMeasurable _)) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [L.convolution_bound p h,L.convolution_bound p (g n),
        interior_bound (g n)] with x hx hy hz
      unfold F
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans
        ((norm_sub_le _ _).trans (add_le_add hy hx))
    · have q : ∀ᵐ x ∂μ, ∀ n, ‖v n x‖ ≤ 1 := ae_all_iff.mpr (fun n => interior_bound (g n))
      filter_upwards [L.rows_ae p h g w,q] with x hx hy
      apply squeeze_zero_norm' _ (tendsto_iff_norm_sub_tendsto_zero.mp hx)
      exact Eventually.of_forall fun n => by
        unfold F
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hy n)
  have e (n : ℕ) : (∫ x, F n x ∂μ) = ⟪L.C (v n),v n⟫ - ⟪L.C u,v n⟫ := by
    rw [← inner_sub_left,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (L.C (v n)) (L.C u)] with x hx
    rw [hx,Real.inner_apply]
    simp only [F,Pi.sub_apply,mul_comm]
  simp_rw [e] at d
  have j : Tendsto (fun n => ⟪L.C u,v n⟫) atTop (𝓝 ⟪L.C u,u⟫) := w (innerSL ℝ (L.C u))
  simpa only [sub_add_cancel,zero_add] using d.add j

theorem quadratic_weak [TopologicalSpace.SeparableSpace (Phase μ)] (p : L.Preserves) :
    ContinuousOn (fun w : WeakDual ℝ (Phase μ) => ⟪L.C (point w),point w⟫)
      (point ⁻¹' feasible μ m) := by
  let B := WeakDual.toStrongDual ⁻¹'
    Metric.closedBall (0 : StrongDual ℝ (Phase μ)) (Real.sqrt (μ.real univ))
  have sub : point ⁻¹' feasible μ m ⊆ B := by
    intro w hw
    have e : ‖point w‖ = ‖w.toStrongDual‖ :=
      (InnerProductSpace.toDual ℝ (Phase μ)).symm.norm_map _
    rw [show w ∈ B ↔ w.toStrongDual ∈ Metric.closedBall (0 : StrongDual ℝ (Phase μ))
      (Real.sqrt (μ.real univ)) from Iff.rfl,Metric.mem_closedBall,dist_zero_right,← e]
    exact norm_bound hw
  let _ := WeakDual.metrizable_of_isCompact ℝ (Phase μ) B (WeakDual.isCompact_closedBall _ _)
  let _ := (Topology.IsEmbedding.inclusion sub).metrizableSpace
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_seqContinuous]
  intro v u h
  exact L.quadratic_seq (v := fun n => point (v n).val) (u := point u.val)
    p u.property (fun n => (v n).property)
    (fun d => ((test d).tendsto _).comp (tendsto_subtype_rng.mp h))

#print axioms quadratic_weak

end NonLocalLib.Application.M7.Phases
end
