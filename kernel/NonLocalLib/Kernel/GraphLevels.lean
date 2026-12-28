module

public import NonLocalLib.Kernel.GraphPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Sampled operators on a growing family of finite spaces -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open MeasureTheory Filter Topology Module VariationalSpectrum GraphOperator

open scoped RealInnerProductSpace ENNReal
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : ℕ → Measure X} [∀ n, IsProbabilityMeasure (ν n)]
    {ε : ℕ → ℝ} {F : ℕ → (X → ℝ) → ℝ} {G : (X → ℝ) → ℝ≥0∞}
    {S : Sampling μ ν ε}

/-- Cardinalities are shifted by one to avoid an empty empirical measure.
Indices of eigenvalues start at zero, with repetitions. -/
abbrev Labels (n : ℕ) := Fin (n+1)

structure Cloud (S : Sampling μ ν ε) where
  x : ∀ n, Labels n → X
  push : ∀ n, MeasurePreserving (x n) (equalMass (Labels n)) (ν n)
  inj : ∀ n, Function.Injective (x n)

abbrev Matrices := ∀ n : ℕ, EuclideanSpace ℝ (Labels n) →ₗ[ℝ] EuclideanSpace ℝ (Labels n)

structure Represents (C : Cloud S) (F : ℕ → (X → ℝ) → ℝ)
    (T : Matrices) (s : ℕ → ℝ) : Prop where
  symm : ∀ n, (T n).IsSymmetric
  positive : ∀ n u, 0 ≤ ⟪T n u,u⟫
  scale : ∀ n, 0 ≤ s n
  pair : ∀ n v, F n v = s n * ⟪T n (coords (C.x n) v),coords (C.x n) v⟫

variable {C : Cloud S} {T : Matrices} {s : ℕ → ℝ}

def Represents.value (A : Represents C F T s) (k n : ℕ) : ℝ :=
  if h : k < Fintype.card (Labels n)
  then (A.symm n).eigenvalues (dimension (Labels n)) (Fin.rev ⟨k,h⟩) else 0

omit [IsProbabilityMeasure μ] [SecondCountableTopology X] in
theorem Represents.level (A : Represents C F T s) (k : ℕ) :
    ∀ᶠ n in atTop, Nonempty (Level (graphForm S F n) k (s n * A.value k n)) := by
  filter_upwards [eventually_ge_atTop k] with n hn
  have h : k < Fintype.card (Labels n) := by simp [Labels,hn]
  rw [Represents.value,dite_eq_left h]
  exact level_of_symmetric (dimension _) (coords_onto (C.inj n)) (graph_inner S F (C.push n))
    (A.symm n) (A.positive n) (A.scale n) (fun v => congrArg ENNReal.ofReal (A.pair n v)) ⟨k,h⟩

omit [IsProbabilityMeasure μ] [SecondCountableTopology X] in
theorem Represents.mode (A : Represents C F T s) {n : ℕ} {v : X → ℝ} {a : ℝ}
    (hu : ‖coords (C.x n) v‖ = 1)
    (hv : T n (coords (C.x n) v) = a • coords (C.x n) v) :
    Mode (graphForm S F n) (s n * a) v :=
  mode_of_eigen (graph_inner S F (C.push n)) (A.symm n) (A.positive n)
    (A.scale n) (fun u => congrArg ENNReal.ofReal (A.pair n u)) v hu hv

#print axioms Represents.level
#print axioms Represents.mode
end NonLocalLib.Kernel.RadialGraph
