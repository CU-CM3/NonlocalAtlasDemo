module

public import NonLocalLib.Application.G6Operator
public import NonLocalLib.Kernel.GraphConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The normalized Laplacian with the mean-degree correction -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G6.SamplingLimit
open MeasureTheory Filter Topology Module NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.VariationalSpectrum NonLocalLib.Kernel.GraphOperator

open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure]
    {μ : Measure E} {η : ℝ → ℝ} {ρ : E → ℝ} {M r : ℝ}

variable [IsProbabilityMeasure μ] {ν : ℕ → Measure E} [∀ n, IsProbabilityMeasure (ν n)]
    {ε : ℕ → ℝ}

variable {S : Sampling μ ν ε} {G : (E → ℝ) → ℝ≥0∞}

omit [IsProbabilityMeasure μ] in
-- claim: G6-t1-5@1
/-- Theorem 1.5(1), (1.22), (4.1). The degree uses the raw sum of
weights, the empirical norm uses equal masses. This gives precisely
2/ε² in front of the normalized operator. -/
theorem norm_pair (h : Profile η) (C : Cloud S) :
    Represents C (normalized η ν ε) (normalizedOp η (finrank ℝ E) C) (normScale ε) := by
  let d := finrank ℝ E
  refine ⟨fun n => symmetric (weight_symm _ _ _ _) _,fun n =>
    positive (weight_symm _ _ _ _) (weight_pos h _ (S.pos _) _) _,
    fun n => by unfold normScale; positivity, fun n v => ?_⟩
  have hr := S.pos n
  let w := weight η d (ε n) (C.x n)
  have eq := coords_pairing (weight_symm η d (ε n) (C.x n))
    (fun i => (Real.sqrt (∑ j, w i j))⁻¹) (C.x n) v
  rw [normalized,normalized_sum (v := v) h d hr (C.push n) (S.finite_mem n _)]
  dsimp only [normalizedOp,normScale]
  rw [div_mul_eq_mul_div,eq]
  simp only [← div_eq_inv_mul,w,d]
  ring

#print axioms norm_pair
end NonLocalLib.Application.G6.SamplingLimit
