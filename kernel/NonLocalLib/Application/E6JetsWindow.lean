module

public import NonLocalLib.Application.E6JetsProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · A common support bound for all finite separated approximants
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

variable (E)
def jetSum : SumTest E →ₗ[ℝ] (E × ℝ → Values (E × ℝ)) :=
  Finsupp.linearCombination ℝ (fun z => jet (tensor z))

def restrictSum (R : ℝ) : SumTest E →ₗ[ℝ] Chart (E × ℝ) R :=
  Finsupp.linearCombination ℝ (fun z => visible R (tensor_diff z))

def bounded (R : ℝ) : Submodule ℝ (SumTest E) where
  carrier := {a | ∀ x, x ∉ Metric.closedBall (0:E × ℝ) R → jetSum E a x = 0}
  add_mem' := by
    intro a b ha hb x hx
    rw [map_add,Pi.add_apply,ha x hx,hb x hx,add_zero]
  smul_mem' := by
    intro c a ha x hx
    rw [map_smul,Pi.smul_apply,ha x hx,smul_zero]
  zero_mem' := by
    intro x _
    rw [map_zero,Pi.zero_apply]

def smoothSpace : Submodule ℝ (SumTest E) :=
  Submodule.span ℝ {s | ∃ a : Atom E, ContDiff ℝ ∞ a.1.val ∧ s = Finsupp.single a 1}

variable {E}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem restriction (a : SumTest E) (x : Patch (E × ℝ) R) :
    restrictSum E R a x = jetSum E a x.val := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,add_apply,Pi.add_apply,ha,hb]
  | single z c =>
    rw [restrictSum,jetSum,Finsupp.linearCombination_single,Finsupp.linearCombination_single]
    rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem zero_outside (a : Atom E) (h : Function.support (tensor a) ⊆ Metric.closedBall 0 R)
    (x : E × ℝ) (hx : x ∉ Metric.closedBall 0 R) : jet (tensor a) x = 0 := by
  have hz : tensor a =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds (show x ∈ (Metric.closedBall 0 R)ᶜ from hx)] with z hz
    exact not_not.mp fun hn => (show z ∉ Metric.closedBall 0 R from hz) (h hn)
  exact Prod.ext hz.self_of_nhds (((hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x).congr_of_eventuallyEq hz).fderiv)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem visible_mem (a : Atom E) (ha : ContDiff ℝ ∞ a.1.val)
    (h : Function.support (tensor a) ⊆ Metric.closedBall 0 R) :
    visible R (tensor_diff a) ∈ (bounded E R ⊓ smoothSpace E).map (restrictSum E R) := by
  refine ⟨Finsupp.single a 1,⟨?_,Submodule.subset_span ⟨a,ha,rfl⟩⟩,?_⟩
  · intro x hx
    rw [jetSum,Finsupp.linearCombination_single,one_smul]
    exact zero_outside a h x hx
  rw [restrictSum,Finsupp.linearCombination_single,one_smul]

#print axioms visible_mem

end Jets

end NonLocalLib.Application.E6Continue
