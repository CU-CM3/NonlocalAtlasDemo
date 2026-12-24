module

public import NonLocalLib.Application.N2Weak
public import NonLocalLib.Kernel.SourceAffine

/-!
# N2 · Tian & Du (2014), a geometric sufficient condition for Theorem 3.8
-/

public section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology

namespace NonLocalLib.Application.N2Interpolation

open Isotropic BondScale SourceForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

-- claim: N2-theorem-3-8@2
/-- Theorem 3.8, p. 1652, for subspaces satisfying an explicit affine
interpolation criterion. Each segment splits into finitely many pieces
with exact nodal increments, affine reproduction and uniformly controlled
variation of the nodal weights, or zero endpoint errors. This gives an
O(h) Lipschitz interpolation error and an O(h²) squared energy error,
independent of the horizon. The larger conforming spaces then give a
strong L² limit with no ratio constraint. The trace density and geometric
criterion must still be checked for a concrete domain and mesh family. -/
theorem affineLimit (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1))
    (δ : ℕ → ℝ) (hδ : ∀ n, δ n ∈ Ioc (0 : ℝ) 1) (lim : Tendsto δ atTop (𝓝 0))
    (V W : ∀ n, Submodule ℝ (BondGraph.space univ Ω False bounded.measure_lt_top.ne k (δ n)))
    [∀ n, CompleteSpace (W n)] (includeV : ∀ n, V n ≤ W n)
    (h : ℕ → ℝ) (size : ∀ n, h n ∈ Icc (0 : ℝ) 1) (refineMesh : Tendsto h atTop (𝓝 0))
    (mesh : AffineFamily V h) (f : X) (trace : TraceDensity Ω) :
    ∃ (u : ℕ → E → ℝ) (hu : ∀ n, Discrete (W n) f (u n)) (g : X),
      Poisson Ω f g ∧ (∀ q : X, Poisson Ω f q → q = g) ∧
      Tendsto (fun n => (hu n).square.asLp) atTop (𝓝 g) := by
  obtain ⟨a, c, core⟩ := core_of_profile p mono
  have approx := affine_approximation core o.measurableSet p (fun n => (hδ n).1)
    V W includeV h size refineMesh mesh
  exact NonLocalLib.Application.N2Weak.volumeLimit o bounded p mono δ hδ lim W f approx trace

#print axioms affineLimit

end NonLocalLib.Application.N2Interpolation
