module

public import NonLocalLib.Kernel.CellAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Weighted Jensen inequality on every transport cell -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.CellAverage
open MeasureTheory Set Filter Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X → X} {p : ℕ} {u : X → ℝ} {S : Finset X}

variable [MeasurableSingletonClass X]

/-- Replace the function by its average on every fiber. The target and
weight are constant on that fiber, including when both depend on a
second point. The finite set may contain labels of mass zero. -/
theorem weighted (hp : 1 ≤ p) (hu : MemLp u p μ) (hT : Measurable T)
    (hS : ∀ x, T x ∈ S) (w c : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∫ x, w (T x) * ‖sample μ S T u (T x) - c (T x)‖^p ∂μ) ≤
      ∫ x, w (T x) * ‖u x - c (T x)‖^p ∂μ := by
  let f := fun x => w (T x) * ‖sample μ S T u (T x) - c (T x)‖^p
  let g := fun x => w (T x) * ‖u x - c (T x)‖^p
  have hme := measurable_cell hT
  have cover : (⋃ a ∈ S, cell T a) = univ :=
    eq_univ_of_forall fun x => mem_biUnion (hS x) (show x ∈ cell T (T x) from rfl)
  have dis : (S : Set X).Pairwise (Function.onFun Disjoint (cell T)) := by
    intro a _ b _ hab
    exact disjoint_left.mpr fun x ha hb => hab ((show T x = a from ha).symm.trans hb)
  have hf (a : X) (_ : a ∈ S) : IntegrableOn f (cell T a) μ := by
    refine (integrable_const (w a * ‖sample μ S T u a - c a‖^p)).integrableOn.congr_fun ?_ (hme a)
    intro x hx
    simp only [f,show T x = a from hx]
  have hg (a : X) (_ : a ∈ S) : IntegrableOn g (cell T a) μ := by
    have hi := (hu.sub (memLp_const (c a))).integrable_norm_pow'
    refine (hi.const_mul (w a)).integrableOn.congr_fun ?_ (hme a)
    intro x hx
    simp only [g,Pi.sub_apply,show T x = a from hx]
  have ef := integral_biUnion_finset S (fun a _ => hme a) dis hf
  have eg := integral_biUnion_finset S (fun a _ => hme a) dis hg
  rw [cover,setIntegral_univ] at ef eg
  change (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ
  rw [ef,eg]
  apply Finset.sum_le_sum
  intro a ha
  have hf' : (∫ x in cell T a, f x ∂μ) =
      ∫ _ in cell T a, w a * ‖sample μ S T u a - c a‖^p ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hme a)] with x hx
    simp only [f,show T x = a from hx]
  have hg' : (∫ x in cell T a, g x ∂μ) =
      ∫ x in cell T a, w a * ‖u x - c a‖^p ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hme a)] with x hx
    simp only [g,show T x = a from hx]
  rw [hf',hg',integral_const_mul,integral_const_mul,sample_value ha]
  exact mul_le_mul_of_nonneg_left (power hp (hu.restrict (cell T a)) (c a)) (hw a)

#print axioms weighted
end NonLocalLib.Kernel.CellAverage
