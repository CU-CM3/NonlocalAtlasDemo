module

public import NonLocalLib.Application.N2ElasticMain
public import NonLocalLib.Application.N2ElasticState
public import NonLocalLib.Application.N2Domain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace ContDiff NNReal Classical

namespace NonLocalLib.Application.N2
open Isotropic BondScale SourceForm

open NonLocalLib.Application.C10.Average
open NonLocalLib.Application.C10 (Space)
variable {n : ℕ}
local notation "R" => Space n
local notation "Y" => Lp ℝ 2 (volume : Measure (Space n))

variable {Ω K : Set (Space n)} {u : Space n → ℝ}
    {d : Fin (finrank ℝ (Space n)) → Space n → ℝ}

namespace Elastic

-- claim: N2-theorem-4-5@2
/-- N2, Tian and Du, Theorem 4.5, revised full-neighborhood statement.
The horizon sequence is arbitrary and W is the sequence of trial spaces
on any joint horizon/mesh path. Joint uses the assumed H¹ approximation
by the conforming subspaces on that path. Exterior values are zero.
Both the finite and local weak solutions exist and are unique. The
unscaled L² error tends to zero, with no ratio constraint on the path.

The neighbor integrals in (4.1), in the weighted volume, and in the
dilatation all use the full ball. The limiting stress uses μ=α/(d+2)
and λ=K−2α/(d(d+2)). The proof does not apply to the regional
integrals or the different printed pointwise operator in Lemma 4.2. -/
theorem elasticLimit [NeZero n] (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (geo : GraphBoundary Ω)
    {k : ℝ → ℝ} (p : Profile R k) (mono : AntitoneOn k (Ioc 0 1))
    {K α : R → ℝ} (h : Coeff Ω K α)
    (radii : ℕ → ℝ) (hr : ∀ j, radii j ∈ Ioc (0:ℝ) 1) (shrinks : Tendsto radii atTop (𝓝 0))
    (W : ℕ → Submodule ℝ (VectorField R)) [∀ j, FiniteDimensional ℝ (W j)]
    (adm : ∀ j, ∀ U ∈ W j, EnergySpace Ω k (radii j) U)
    (approx : Joint Ω W) (f : VectorField R) :
    let discrete := fun j => BondGalerkin Ω k K α (W j) f (radii j)
    ∃ (u : ℕ → VectorField R) (U : LocalField R),
      (∀ j, discrete j (u j)) ∧ (∀ j v, discrete j v → v = u j) ∧
      LameWeak Ω K α f U ∧ (∀ V, LameWeak Ω K α f V → V = U) ∧
      Tendsto u atTop (𝓝 (values U)) ∧
      Tendsto (fun j => errorL2 Ω (u j) (values U)) atTop (𝓝 0) := by
  intro discrete
  have tr := trace_of_segments o bounded geo.segments (⊤ : Submodule ℝ Y)
  obtain ⟨u,U,hu,uniq,hU,only,lim⟩ := joint_limit o bounded tr p mono h radii hr shrinks W
    (fun j v hv => (energy_iff o.measurableSet p (hr j).1 v).mp (adm j v hv)) approx f
  have iffSol (j) := bond_iff o.measurableSet p (hr j).1 h (adm j) f
  exact ⟨u,U,fun j => (iffSol j _).mpr (hu j),fun j v hv => uniq j v ((iffSol j _).mp hv),
    hU,only,lim,error_tendsto lim Ω⟩

#print axioms elasticLimit

end Elastic

end NonLocalLib.Application.N2
