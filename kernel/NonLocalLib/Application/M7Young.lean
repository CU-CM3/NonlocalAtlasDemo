module

public import NonLocalLib.Application.M7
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

namespace NonLocalLib.Application.M7

/-!
# M7 · Convolution from one region to another

The norm of the kernel may be scalar or vector-valued. In the latter
case it is the norm of the weak gradient of the interaction kernel.
Row and column bounds are inherited from the whole-space L¹ norm.
-/

structure Rows {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    (k : X → X → ℝ) (M : ℝ) : Prop where
  meas : Measurable (Function.uncurry k)
  pos : ∀ x y, 0 ≤ k x y
  nonneg : 0 ≤ M
  row : ∀ᵐ x ∂μ, Integrable (k x) ν ∧ (∫ y, k x y ∂ν) ≤ M
  col : ∀ᵐ y ∂ν, Integrable (fun x => k x y) μ ∧ (∫ x, k x y ∂μ) ≤ M

end NonLocalLib.Application.M7

namespace NonLocalLib.Application.M7.Rows

variable {X E : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {k : X → X → ℝ} {M : ℝ} (r : Rows μ ν k M)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

include r

theorem weighted (u : Lp E 2 μ) :
    Integrable (fun p : X × X => k p.1 p.2 * ‖u p.1‖^2) (μ.prod ν) ∧
    (∫ p : X × X, k p.1 p.2 * ‖u p.1‖^2 ∂μ.prod ν) ≤ M*‖u‖^2 := by
  let f (p : X × X) := k p.1 p.2 * ‖u p.1‖^2
  have m : Measurable f := r.meas.mul
    (((Lp.stronglyMeasurable u).measurable.comp measurable_fst).norm.pow_const 2)
  have p (x y : X) : ‖f (x,y)‖ = f (x,y) :=
    Real.norm_of_nonneg (mul_nonneg (r.pos x y) (sq_nonneg _))
  have i := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have e : ∀ᵐ x ∂μ, ‖∫ y, f (x,y) ∂ν‖ ≤ M*‖u x‖^2 := by
    filter_upwards [r.row] with x h
    rw [Real.norm_of_nonneg (integral_nonneg fun y => mul_nonneg (r.pos x y) (sq_nonneg _))]
    change (∫ y, k x y * ‖u x‖^2 ∂ν) ≤ _
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)
  have j : Integrable f (μ.prod ν) := by
    apply (integrable_prod_iff m.aestronglyMeasurable).mpr
    refine ⟨r.row.mono fun x hx => hx.1.mul_const (‖u x‖^2),?_⟩
    simp_rw [p]
    exact (i.const_mul M).mono' m.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable e
  refine ⟨j,?_⟩
  rw [integral_prod f j,← real_inner_self_eq_norm_sq u,L2.inner_def,← integral_const_mul]
  simp_rw [real_inner_self_eq_norm_sq]
  exact (le_abs_self _).trans (norm_integral_le_of_norm_le (i.const_mul _) e)

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem swap : Rows ν μ (fun x y => k y x) M :=
  ⟨r.meas.comp measurable_swap,fun x y => r.pos y x,r.nonneg,r.col,r.row⟩

theorem other (u : Lp ℝ 2 ν) :
    Integrable (fun p : X × X => k p.1 p.2 * ‖u p.2‖^2) (μ.prod ν) ∧
    (∫ p : X × X, k p.1 p.2 * ‖u p.2‖^2 ∂μ.prod ν) ≤ M*‖u‖^2 := by
  have h := r.swap.weighted u
  exact ⟨h.1.swap,(integral_prod_swap (fun p : X × X => k p.2 p.1 * ‖u p.1‖^2)).le.trans
    h.2⟩

theorem estimate (u : Lp ℝ 2 ν) (v : Lp E 2 μ) (f : X × X → ℝ)
    (h : ∀ᵐ p ∂μ.prod ν, ‖f p‖ ≤ k p.1 p.2 * ‖u p.2‖ * ‖v p.1‖) :
    |∫ p, f p ∂μ.prod ν| ≤ M * ‖u‖ * ‖v‖ := by
  rcases (norm_nonneg u).eq_or_lt with e|a
  · have q := norm_eq_zero.mp e.symm
    have z : ∀ᵐ y ∂ν, u y = 0 := by rw [q]; exact Lp.coeFn_zero _ _ _
    rw [integral_eq_zero_of_ae (f := f),← e]
    · simp
    filter_upwards [h,Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually z] with p hp hz
    simp only [hz,norm_zero,mul_zero,zero_mul] at hp
    exact norm_eq_zero.mp (le_antisymm hp (norm_nonneg _))
  rcases (norm_nonneg v).eq_or_lt with e|b
  · have q := norm_eq_zero.mp e.symm
    have z : ∀ᵐ x ∂μ, v x = 0 := by rw [q]; exact Lp.coeFn_zero _ _ _
    rw [integral_eq_zero_of_ae (f := f),← e]
    · simp
    filter_upwards [h,Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually z] with p hp hz
    simp only [hz,norm_zero,mul_zero] at hp
    exact norm_eq_zero.mp (le_antisymm hp (norm_nonneg _))
  let c := 2 * ‖u‖ * ‖v‖
  have cp : 0 < c := by unfold c; positivity
  obtain ⟨i,e⟩ := r.other u
  obtain ⟨j,d⟩ := r.weighted v
  apply le_of_mul_le_mul_left _ cp
  rw [← abs_of_pos cp,← abs_mul,← integral_const_mul,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((i.const_mul (‖v‖^2)).add (j.const_mul (‖u‖^2))) ?_).trans ?_
  · filter_upwards [h] with p hp
    simp only [norm_mul,Real.norm_of_nonneg cp.le,Pi.add_apply]
    refine (mul_le_mul_of_nonneg_left hp cp.le).trans ?_
    unfold c
    linarith only [mul_nonneg (r.pos p.1 p.2)
      (sq_nonneg (‖v‖ * ‖u p.2‖ - ‖u‖ * ‖v p.1‖))]
  simp only [Pi.add_apply]
  rw [integral_add (i.const_mul _) (j.const_mul _),integral_const_mul,integral_const_mul,
    abs_of_pos cp]
  unfold c
  linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_left d (sq_nonneg ‖u‖)]

theorem scalar (u : Lp ℝ 2 ν) (v : Lp ℝ 2 μ) :
    |∫ p : X × X, k p.1 p.2 * u p.2 * v p.1 ∂μ.prod ν| ≤ M*‖u‖*‖v‖ := by
  apply r.estimate u v
  exact .of_forall fun p => by rw [norm_mul,norm_mul,Real.norm_of_nonneg (r.pos _ _)]

omit r [IsFiniteMeasure μ] [IsFiniteMeasure ν] [MeasurableSpace E] [BorelSpace E] in
theorem vectorAux (F : E) (x : ℝ) (v : E) :
    ‖x * ⟪F,v⟫‖ ≤ ‖F‖ * ‖x‖ * ‖v‖ := by
  rw [norm_mul,mul_comm ‖F‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (norm_nonneg _)

theorem vector (u : Lp ℝ 2 ν) (v : Lp E 2 μ) (F : X → X → E)
    (dom : ∀ x y, ‖F x y‖ = k x y) :
    |∫ p : X × X, u p.2 * ⟪F p.1 p.2,v p.1⟫ ∂μ.prod ν| ≤ M*‖u‖*‖v‖ := by
  apply r.estimate u v
  refine .of_forall fun p => ?_
  rw [← dom]
  exact vectorAux _ _ _

#print axioms vector

end NonLocalLib.Application.M7.Rows
end
