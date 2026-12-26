module

public import NonLocalLib.Application.E6JetsComponents
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Weighted components of every finite sum
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Jets

open E5Harmonic E5Physical Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {F : E × ℝ → ℝ} {r R σ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}

omit [Nontrivial E] in
theorem read_add (i : Label E) (A B : E5Physical.Field E) :
    read i (A+B) = read i A + read i B := by cases i <;> rfl

omit [Nontrivial E] in
theorem read_smul (i : Label E) (r : ℝ) (A : E5Physical.Field E) :
    read i (r • A) = r • read i A := by cases i <;> rfl

omit [Nontrivial E] in
theorem sum_gradient (hσ : σ ∈ Ioo (0:ℝ) 2) (a : SumTest E) (i : Label E) :
    ⇑(read i (Layer.realSum E hσ a)) =ᵐ[cylinder E]
      fun z => Column.weight σ z.2 * (jetSum E a z).2 (basis E i) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    have h : read i (0 : E5Physical.Field E) = 0 := by cases i <;> rfl
    simp only [map_zero,h,Pi.zero_apply,Prod.snd_zero,zero_apply,mul_zero]
    exact Lp.coeFn_zero _ _ _
  | add a b ha hb =>
    rw [map_add,read_add,map_add]
    filter_upwards [ha,hb,Lp.coeFn_add (read i (Layer.realSum E hσ a))
      (read i (Layer.realSum E hσ b))] with z h₁ h₂ he
    simp only [he,Pi.add_apply,h₁,h₂,Prod.snd_add,add_apply,mul_add]
  | single x r =>
    have h : Finsupp.single x r = r • Finsupp.single x (1:ℝ) := by simp
    rw [h,map_smul,Layer.real_one,read_smul,map_smul]
    simp only [jetSum,Finsupp.linearCombination_single,one_smul]
    filter_upwards [single_gradient hσ x i,Lp.coeFn_smul r
      (read i (Layer.gradient hσ x.1 x.2))] with z h₁ he
    simp only [he,Pi.smul_apply,h₁,smul_eq_mul]
    change _ = Column.weight σ z.2 * (r * ((jet (tensor x) z).2 (basis E i)))
    ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem sum_boundary (a : SumTest E) (x : E) :
    (traceSum E a).val x = (jetSum E a (x,0)).1 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add,map_add,Pi.add_apply,Prod.fst_add,← ha,← hb]
    rfl
  | single z r =>
    rw [traceSum,jetSum,Finsupp.linearCombination_single,Finsupp.linearCombination_single]
    change r*(z.1.val 0*z.2.val x) = r*(z.2.val x*z.1.val 0)
    rw [mul_comm (z.1.val 0)]

#print axioms sum_gradient
#print axioms sum_boundary

end Jets

end NonLocalLib.Application.E6Continue
