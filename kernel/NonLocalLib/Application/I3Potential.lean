module

public import NonLocalLib.Application.I3
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace NonLocalLib.Application.I3

/-!
# I3 · Real bounded potentials on Ω

The multiplier acts on equivalence classes of L² functions. All bounds
and identities for the underlying potentials are almost everywhere.
-/

abbrev Field {X : Type*} [MeasurableSpace X] (μ : Measure X) := Lp ℝ 2 μ

structure Potential {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  q : X → ℝ
  bound : ℝ
  measurable : AEStronglyMeasurable q μ
  bounded : ∀ᵐ x ∂μ, ‖q x‖ ≤ bound

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (a : Potential μ)

theorem Potential.product (u : Field μ) : MemLp (fun x => a.q x * u x) 2 μ := by
  refine ((Lp.memLp u).norm.const_mul a.bound).mono'
    (a.measurable.mul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [a.bounded] with x h
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

def Potential.linear : Field μ →ₗ[ℝ] Field μ where
  toFun u := (a.product u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(a.product (u + v)).coeFn_toLp,Lp.coeFn_add u v,
      Lp.coeFn_add ((a.product u).toLp _) ((a.product v).toLp _),
      (a.product u).coeFn_toLp,(a.product v).coeFn_toLp] with x h e k s t
    simp only [Pi.add_apply] at h e k s t
    rw [h,e,k,s,t,mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(a.product (c • u)).coeFn_toLp,Lp.coeFn_smul c u,
      Lp.coeFn_smul c ((a.product u).toLp _),(a.product u).coeFn_toLp] with x h e k s
    simp only [Pi.smul_apply,smul_eq_mul] at h e k s
    change ((a.product (c • u)).toLp _) x = (c • (a.product u).toLp _) x
    rw [h,e,k,s,mul_left_comm]

theorem Potential.norm_bound (u : Field μ) : ‖a.linear u‖ ≤ a.bound * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(a.product u).coeFn_toLp,a.bounded] with x h e
  change ‖((a.product u).toLp _) x‖ ≤ _
  rw [h,norm_mul]
  exact mul_le_mul_of_nonneg_right e (norm_nonneg _)

def Potential.op : Field μ →L[ℝ] Field μ :=
  a.linear.mkContinuous a.bound a.norm_bound

theorem Potential.action (u : Field μ) : ∀ᵐ x ∂μ, a.op u x = a.q x * u x :=
  (a.product u).coeFn_toLp

theorem Potential.symm (u v : Field μ) : ⟪a.op u,v⟫ = ⟪a.op v,u⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a.action u,a.action v] with x h g
  rw [h,g,Real.inner_apply,Real.inner_apply]
  ring

theorem Potential.lower (u : Field μ) : -a.bound * ‖u‖^2 ≤ ⟪a.op u,u⟫ := by
  have h := (real_inner_le_norm (-(a.op u)) u)
  rw [inner_neg_left,norm_neg] at h
  have c : ‖a.op u‖ ≤ a.bound * ‖u‖ := a.norm_bound u
  linarith only [h,mul_le_mul_of_nonneg_right c (norm_nonneg u)]

def constant (μ : Measure X) [IsFiniteMeasure μ] : Field μ :=
  (memLp_const (1 : ℝ)).toLp _

theorem Potential.identify [IsFiniteMeasure μ] (b : Potential μ)
    (e : a.op (constant μ) = b.op (constant μ)) : a.q =ᵐ[μ] b.q := by
  have c : ∀ᵐ x ∂μ, constant μ x = 1 := (memLp_const (1 : ℝ)).coeFn_toLp
  filter_upwards [a.action (constant μ),b.action (constant μ),c] with x i j k
  rw [e,j,k,mul_one,mul_one] at i
  exact i.symm

#print axioms Potential.identify

end NonLocalLib.Application.I3
end
