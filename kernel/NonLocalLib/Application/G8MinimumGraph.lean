module

public import NonLocalLib.Application.G8MinimumCoercive
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import NonLocalLib.Application.P10ContinueOperators
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The unweighted Sobolev space as a closed graph
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}

local notation "𝓥" => Lp ℝ 2 μ
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 μ
local notation "𝓕" => Lp E 2 μ

theorem sq_norm {S V : Type*} [MeasurableSpace S] {m : Measure S} [NormedAddCommGroup V]
    (v : Lp V 2 m) : ‖v‖^2 = ∫ x, ‖v x‖^2 ∂m := by
  simpa using NonLocalLib.Application.P10.Periodic.norm_power (by norm_num : (2:ℝ≥0∞) ≠ ∞) v

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem sq_real (v : 𝓥) : ‖v‖^2 = ∫ x, v x^2 ∂μ := by
  simpa only [Real.norm_eq_abs,sq_abs] using sq_norm v

def smoothPairs (μ : Measure E) :
    Submodule ℝ (Lp ℝ 2 μ × Lp (E →L[ℝ] ℝ) 2 μ) where
  carrier := {x | ∃ f : E → ℝ, ContDiff ℝ 1 f ∧ ⇑x.1 =ᵐ[μ] f ∧ ⇑x.2 =ᵐ[μ] fderiv ℝ f}
  zero_mem' := by
    refine ⟨Function.const E (0:ℝ),contDiff_const,Lp.coeFn_zero _ _ _,?_⟩
    simp only [fderiv_const]
    exact Lp.coeFn_zero _ _ _
  add_mem' := by
    rintro x y ⟨f,hf,hx,hx'⟩ ⟨g,hg,hy,hy'⟩
    refine ⟨f+g,hf.add hg,(Lp.coeFn_add x.1 y.1).trans (hx.add hy),?_⟩
    refine (Lp.coeFn_add x.2 y.2).trans ?_
    filter_upwards [hx',hy'] with z h k
    rw [Pi.add_apply,h,k,fderiv_add (hf.differentiable one_ne_zero z) (hg.differentiable one_ne_zero z)]
  smul_mem' := by
    rintro c x ⟨f,hf,hx,hx'⟩
    refine ⟨c • f,(contDiff_const (c := c)).smul hf,?_,?_⟩
    · refine (Lp.coeFn_smul c x.1).trans ?_
      filter_upwards [hx] with z h
      simp only [Pi.smul_apply,h]
    refine (Lp.coeFn_smul c x.2).trans ?_
    filter_upwards [hx'] with z h
    rw [Pi.smul_apply,h]
    exact (fderiv_const_smul (hf.differentiable one_ne_zero z) c).symm

def hPairs (μ : Measure E) := (smoothPairs μ).topologicalClosure

theorem approximated {v : 𝓥} {D : 𝓓} (h : (v,D) ∈ hPairs μ) :
    ∃ x : ℕ → (𝓥 × 𝓓), (∀ n, x n ∈ smoothPairs μ) ∧ Tendsto x atTop (𝓝 (v,D)) :=
  mem_closure_iff_seq_limit.mp h

end NonLocalLib.Application.G8.Balls.Variational
