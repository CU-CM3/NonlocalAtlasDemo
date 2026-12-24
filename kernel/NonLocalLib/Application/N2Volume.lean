module

public import NonLocalLib.Application.N2
public import NonLocalLib.Kernel.SourceInverse

/-!
# N2 · Tian & Du (2014), volume-constrained weak problems

We use the integration domain of (3.7) and the load of (3.8) or
(3.10). Every solution is represented on the ambient space by zero
extension. No identification with the pointwise integral of (3.2)
at a fixed positive horizon is assumed.
-/

public section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology

namespace NonLocalLib.Application.N2Volume

open Isotropic BondScale SourceForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

-- claim: N2-lemma-3-2@1
/-- Applying Lemma 3.2, p. 1651, to (3.7) and (3.8), obtain a coercive
graph form and a uniformly bounded linear solution operator for ambient
L² loads. The operator ignores the exterior load. The weak problem uses
zero-extended representatives with finite displacement energy and has a
unique solution up to null sets. This uses the first endpoint restriction
in (3.7), without identifying a different integration domain in (3.2). -/
theorem volumeInverse (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioc (0 : ℝ) 1,
      IsCoercive (sourceOperator o.measurableSet bounded.measure_lt_top.ne k δ) ∧
      ∃ A : X →L[ℝ] X, ‖A‖ ≤ C ∧ Solver Ω k δ A := by
  obtain ⟨a, c, core⟩ := core_of_profile p mono
  obtain ⟨C, pos, bound⟩ := NonLocalLib.Application.N2.volumePoincare o bounded p mono
  refine ⟨C, pos, fun δ hδ => ?_⟩
  have est : Estimate Ω k δ C := fun u hu =>
    bound δ hδ u hu.square hu.outside hu.finite
  exact ⟨coercive core o.measurableSet bounded.measure_lt_top.ne p hδ.1 pos.le est,
    inverse core o.measurableSet bounded.measure_lt_top.ne p hδ.1 pos.le est⟩

#print axioms volumeInverse

-- claim: N2-lemma-3-3@2
/-- Applying Lemma 3.3, p. 1651, to the solutions of (3.10), construct
the unique conforming Galerkin solution up to null sets on every complete
trial subspace and derive relative compactness as the horizon shrinks.
Every cluster point has L² first weak derivatives and vanishes outside Ω.
No mesh approximation or identification of the limiting equation is used. -/
theorem volumeGalerkinCompact (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1))
    (δ : ℕ → ℝ) (hδ : ∀ n, δ n ∈ Ioc (0 : ℝ) 1) (lim : Tendsto δ atTop (𝓝 0))
    (W : ∀ n, Submodule ℝ (BondGraph.space univ Ω False bounded.measure_lt_top.ne k (δ n)))
    [∀ n, CompleteSpace (W n)] (f : X) :
    ∃ (u : ℕ → E → ℝ) (hu : ∀ n, Discrete (W n) f (u n)),
      (∀ n v, Discrete (W n) f v → u n =ᵐ[volume] v) ∧
      IsCompact (closure (range (fun n => (hu n).square.asLp))) ∧
      ∀ g, MapClusterPt g atTop (fun n => (hu n).square.asLp) →
        FirstOrder univ g ∧ ∀ᵐ x ∂volume, x ∉ Ω → g x = 0 := by
  obtain ⟨a, c, core⟩ := core_of_profile p mono
  obtain ⟨C, pos, bound⟩ := NonLocalLib.Application.N2.volumePoincare o bounded p mono
  have est (n : ℕ) : Estimate Ω k (δ n) C := fun u hu =>
    bound _ (hδ n) u hu.square hu.outside hu.finite
  choose u hu energy unique using fun n =>
    discrete core o.measurableSet p (hδ n).1 pos.le (est n) (W n) f
  refine ⟨u, hu, unique, ?_⟩
  exact NonLocalLib.Application.N2.volumeCompact o bounded p mono δ (fun n => (hδ n).1) lim u
    (fun n => (hu n).square) (fun n => (hu n).outside) (fun n => (hu n).finite) energy

#print axioms volumeGalerkinCompact

end NonLocalLib.Application.N2Volume
