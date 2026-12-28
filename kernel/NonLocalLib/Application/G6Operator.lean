module

public import NonLocalLib.Kernel.GraphLevels
public import NonLocalLib.Application.G6NormalizedLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Identifying the ordered graph eigenvalues with their exact scaling -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G6.SamplingLimit
open MeasureTheory Filter Topology Module NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.VariationalSpectrum NonLocalLib.Kernel.GraphOperator

open scoped RealInnerProductSpace ENNReal
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : ℕ → Measure X} [∀ n, IsProbabilityMeasure (ν n)]
    {ε : ℕ → ℝ} {F : ℕ → (X → ℝ) → ℝ} {G : (X → ℝ) → ℝ≥0∞}
    {S : Sampling μ ν ε}
variable {η : ℝ → ℝ} {d : ℕ}

def raw (η : ℝ → ℝ) (d : ℕ) (ν : ℕ → Measure X) (ε : ℕ → ℝ)
    (n : ℕ) (u : X → ℝ) := energy η (ν n) d 2 (ε n) u

def originalOp (η : ℝ → ℝ) (d : ℕ) (C : Cloud S) : Matrices :=
  fun n => op (weight η d (ε n) (C.x n)) (fun _ => 1)

def normalizedOp (η : ℝ → ℝ) (d : ℕ) (C : Cloud S) : Matrices :=
  fun n => let w := weight η d (ε n) (C.x n)
           op w (fun i => (Real.sqrt (∑ j, w i j))⁻¹)

def rawScale (ε : ℕ → ℝ) (n : ℕ) : ℝ := 2 / (((n:ℝ)+1) * ε n ^ 2)
def normScale (ε : ℕ → ℝ) (n : ℕ) : ℝ := 2 / ε n ^ 2

omit [IsProbabilityMeasure μ] in
-- claim: G6-t1-2@1
/-- Theorem 1.2(1), (3.7). Compute the entire bilinear normalization
for the unnormalized graph. Index n corresponds to n+1 points. -/
theorem original_pair (h : Profile η) (d : ℕ) (C : Cloud S) :
    Represents C (raw η d ν ε) (originalOp η d C) (rawScale ε) := by
  refine ⟨fun n => symmetric (weight_symm _ _ _ _) _,fun n =>
    positive (weight_symm _ _ _ _) (weight_pos h d (S.pos _) _) _,
    fun n => by unfold rawScale; positivity, fun n v => ?_⟩
  have hr := S.pos n
  have eq := coords_pairing (weight_symm η d (ε n) (C.x n)) (fun _ => 1) (C.x n) v
  rw [raw,h.empirical_energy d hr (C.push n) (by simpa using S.finite_mem n v)]
  simp only [Labels,Fintype.card_fin,Nat.cast_add,Nat.cast_one,one_mul,Real.norm_eq_abs,sq_abs] at eq ⊢
  rw [originalOp,rawScale,div_mul_eq_mul_div,eq]
  field_simp

#print axioms original_pair
end NonLocalLib.Application.G6.SamplingLimit
