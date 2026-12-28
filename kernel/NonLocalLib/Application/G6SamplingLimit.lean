module

public import NonLocalLib.Kernel.EmpiricalEnergy
public import NonLocalLib.Application.G6Energies
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Unnormalized and normalized limits for graph Laplacians on a fixed outcome -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G6.SamplingLimit
open MeasureTheory Filter Topology Module NonLocalLib.Kernel.RadialGraph

open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : ℕ → Measure X} [∀ n, IsProbabilityMeasure (ν n)]
    {η : ℝ → ℝ} {d p : ℕ} {ε : ℕ → ℝ}

-- claim: G6-t1-4@1
/-- Theorem 1.4, manuscript pp. 9 and 25–27. A deterministic
reduction for the full radial profile. On a matching outcome, pass
the continuum lower bound, recovery and compactness to the point
cloud without assuming sampled recovery or piecewise constant test
data. The continuum theorem and random matching are separate. -/
theorem dirichlet (h : Profile η) (S : Sampling μ ν ε) {G : (X → ℝ) → ℝ≥0∞}
    (H : LocalLimit μ η d 2 G) (J : LocalCompact μ η d 2) :
    SampleLimit 2 S (fun n => energy η (ν n) d 2 (ε n)) G ∧
    SampleCompact 2 S (fun n => energy η (ν n) d 2 (ε n)) :=
  ⟨H.discrete h (by decide) S,J.discrete h S⟩

-- claim: G6-t1-6@1
/-- Formula (1.22) from the transported energy using the actual
degrees, p. 33, (4.1). The weight already contains the factor r⁻ᵈ.
In the ordered sum the denominator is n r², not n² r². -/
theorem normalized_sum {I : Type*} [Fintype I] [Nonempty I] [MeasurableSpace I]
    [MeasurableSingletonClass I] {x : I → X} {r : ℝ} {v : X → ℝ}
    (h : Profile η) (d : ℕ) (hr : 0 < r)
    (H : MeasurePreserving x (equalMass I) μ)
    (hv : MemLp (down (degree η μ d r) v) 2 μ) :
    let D := fun i => ∑ j, weight η d r x i j
    energy η μ d 2 r (down (degree η μ d r) v) =
      (∑ i, ∑ j, weight η d r x i j * (v (x i)/√(D i)-v (x j)/√(D j))^2) /
        ((Fintype.card I:ℝ) * r^2) := by
  intro D
  have hn : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have hd (i : I) : 0 ≤ D i :=
    Finset.sum_nonneg fun _ _ => div_nonneg (h.nonneg _) (by positivity)
  rw [h.empirical_energy (p := 2) d hr H (by simpa using hv)]
  have hz (i : I) : down (degree η μ d r) v (x i) =
      v (x i)/√(D i/(Fintype.card I:ℝ)) := by
    rw [down,h.empirical_degree d hr H,div_eq_inv_mul (v (x i))]
  simp only [hz,Real.norm_eq_abs,sq_abs]
  exact G6Energies.average_degree _ (v ∘ x) D hn hr hd

#print axioms normalized_sum
#print axioms dirichlet

end NonLocalLib.Application.G6.SamplingLimit
