module

public import NonLocalLib.Application.N2Volume
public import NonLocalLib.Kernel.SourceTrace

/-!
# N2 · Tian & Du (2014), identifying the weak limit

The forms and the tested equations are physical integrals. The open
region and the trial spaces retain explicit density hypotheses. No
identification of all mesh families with those hypotheses is assumed.
-/

public section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology

namespace NonLocalLib.Application.N2Weak

open Isotropic BondScale SourceForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

-- claim: N2-theorem-3-8@2
/-- Theorem 3.8, p. 1652, identification step. Along a given path, construct
the conforming Galerkin solutions of (3.10) and prove that all their L²
cluster points solve the distributional Poisson equation, possess global
L² weak derivatives and vanish off Ω. Assume approximation of each smooth
interior test in the physical energy. No identification of the boundary
trace or derivation of this approximation from a given mesh is included. -/
theorem volumeWeak (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1))
    (δ : ℕ → ℝ) (hδ : ∀ n, δ n ∈ Ioc (0 : ℝ) 1) (lim : Tendsto δ atTop (𝓝 0))
    (W : ∀ n, Submodule ℝ (BondGraph.space univ Ω False bounded.measure_lt_top.ne k (δ n)))
    [∀ n, CompleteSpace (W n)] (f : X) (approx : Approximates W) :
    ∃ (u : ℕ → E → ℝ) (hu : ∀ n, Discrete (W n) f (u n)),
      IsCompact (closure (range (fun n => (hu n).square.asLp))) ∧
      ∀ g, MapClusterPt g atTop (fun n => (hu n).square.asLp) → Poisson Ω f g := by
  obtain ⟨u, hu, _, compact, admissible⟩ :=
    NonLocalLib.Application.N2Volume.volumeGalerkinCompact o bounded p mono δ hδ lim W f
  obtain ⟨a, c, core⟩ := core_of_profile p mono
  obtain ⟨C, pos, bound⟩ := NonLocalLib.Application.N2.volumePoincare o bounded p mono
  have est (n : ℕ) : Estimate Ω k (δ n) C := fun v hv =>
    bound _ (hδ n) v hv.square hv.outside hv.finite
  exact ⟨u, hu, compact, cluster_poisson core o bounded p (fun n => (hδ n).1)
    lim pos.le est approx hu admissible⟩

#print axioms volumeWeak

-- claim: N2-theorem-3-8@2
/-- Theorem 3.8, p. 1652, strong limit for (3.7) and (3.10) along an
arbitrary shrinking path satisfying the two stated density hypotheses.
Smooth interior functions must be approximable in physical energy along
this path. For uniqueness, each zero-extended ambient H¹ function needs
an L² approximation by smooth interior functions Cauchy in Dirichlet
energy. The proof derives uniqueness and the strong limit under these
conditions. Checking them from the paper's boundary and P1 mesh assumptions
remains a separate step. -/
theorem volumeLimit (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1))
    (δ : ℕ → ℝ) (hδ : ∀ n, δ n ∈ Ioc (0 : ℝ) 1) (lim : Tendsto δ atTop (𝓝 0))
    (W : ∀ n, Submodule ℝ (BondGraph.space univ Ω False bounded.measure_lt_top.ne k (δ n)))
    [∀ n, CompleteSpace (W n)] (f : X) (approx : Approximates W) (trace : TraceDensity Ω) :
    ∃ (u : ℕ → E → ℝ) (hu : ∀ n, Discrete (W n) f (u n)) (g : X),
      Poisson Ω f g ∧ (∀ q : X, Poisson Ω f q → q = g) ∧
      Tendsto (fun n => (hu n).square.asLp) atTop (𝓝 g) := by
  obtain ⟨u, hu, compact, identify⟩ := volumeWeak o bounded p mono δ hδ lim W f approx
  have h : CompactAlong (fun n => (hu n).square.asLp) {g | Poisson Ω f g} :=
    along compact identify
  obtain ⟨ψ, g, _, hg, _⟩ := h id tendsto_id
  obtain ⟨a, c, core⟩ := core_of_profile p mono
  obtain ⟨C, pos, bound⟩ := NonLocalLib.Application.N2.volumePoincare o bounded p mono
  have est (n : ℕ) : Estimate Ω k (δ n) C := fun v hv =>
    bound _ (hδ n) v hv.square hv.outside hv.finite
  have unique (q : X) (hq : Poisson Ω f q) : q = g :=
    hq.unique hg core o bounded p (fun n => (hδ n).1) lim pos.le est trace
  exact ⟨u, hu, g, hg, unique, h.tendsto_of_unique g (Poisson Ω f)
    (fun _ _ _ hq _ => hq) (fun q _ => unique q)⟩

#print axioms volumeLimit

end NonLocalLib.Application.N2Weak
