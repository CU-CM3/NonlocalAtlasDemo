module

public import NonLocalLib.Application.G8EquationEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weak Neumann problem and all label exponents of the revised Theorem 2.10

The proof treats the singular points without imposing any approximation
by classical solutions on perforated domains. It combines local Schauder
estimates for the drift equation with a weighted mean estimate, clipping,
and a direct comparison on a ball centered at a label.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.WeightedEq
open MeasureTheory Filter Topology Set Metric
open Module Interior Balls Balls.Variational
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable {γ ρ W : E → ℝ} {ι : Type*} [Fintype ι] {p₀ : ι → E} {g : ι → ℝ}
local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
variable {f : Lp ℝ 2 (μ.restrict Ω) × Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)}

local notation "O" => Ω \ range p₀
local notation "J" => LinearIsometryEquiv.symm (InnerProductSpace.toDual ℝ E)

omit [MeasurableSpace E] [BorelSpace E] in
theorem ClassicalOn.twice (hu : ClassicalOn U W u G σ) (ho : IsOpen U) (hσ : 0 < σ) :
    ContDiffOn ℝ 2 u U ∧ ∀ x ∈ U, Around (fderiv ℝ (fderiv ℝ u)) x σ := by
  have hh (x) (hx : x ∈ U) := hu.second ho hx
  refine ⟨?_,fun x hx => (hh x hx).2.2⟩
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n:=1) ho).mpr
  refine ⟨fun x hx => (hh x hx).1.differentiableWithinAt,by simp,?_⟩
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n:=0) ho).mpr
  refine ⟨fun x hx => (hh x hx).2.1.differentiableWithinAt,by simp,contDiffOn_zero.mpr ?_⟩
  intro x hx
  obtain ⟨r,hr,h⟩ := (hh x hx).2.2
  exact ((h.continuous hσ).continuousAt (ball_mem_nhds x hr)).continuousWithinAt

def Solves (μ : Measure E) (Ω : Set E) (γ ρ : E → ℝ) (p₀ : ι → E) (g : ι → ℝ)
    (f : Lp ℝ 2 (μ.restrict Ω) × Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)) : Prop :=
  (admissible μ Ω γ f ∧ ∀ i, Balls.trace μ f.1 (p₀ i) = g i) ∧ Stationary μ Ω γ ρ p₀ f

variable [Nontrivial E] [Nonempty ι]

-- claim: G8-t2-10@2
/-- The conclusion concerns the Atlas revision with nonnegative weight exponent,
nonempty finite labels and a connected domain. The Neumann condition is the
weak one in (38), with every weighted test of zero trace at the labels.
The density exponent is in the Schauder range 0 < σ < 1.
The representative is independent of β. Uniqueness concerns the entire
weak solution class, before any regularity is imposed on the solution. -/
theorem regular_solution (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsPreconnected Ω) (hd : Charts Ω)
    (D : Densities μ Ω γ ρ) (Z : LabelData μ Ω γ p₀ a b s)
    (h : SmoothData Ω γ ρ p₀ σ) (g : ι → ℝ) :
    (∃! f : 𝓥 × 𝓓, Solves μ Ω γ ρ p₀ g f) ∧
    ∀ f : 𝓥 × 𝓓, Solves μ Ω γ ρ p₀ g f →
      ∃ u : E → ℝ, ⇑f.1 =ᵐ[m] u ∧ (∀ i, u (p₀ i) = g i) ∧ ContinuousOn u Ω ∧
        ContDiffOn ℝ 2 u O ∧ (∀ x ∈ O, Around (fderiv ℝ (fderiv ℝ u)) x σ) ∧
        ∀ β : ℝ, 0 < β → β < a + 2 - dim →
          ∃ C > (0:ℝ), ∀ i, ∀ x ∈ Ω, |u x - u (p₀ i)| ≤ C * ‖x - p₀ i‖ ^ β := by
  refine ⟨weak_solution ho hb hc hd D Z g,?_⟩
  rintro f ⟨⟨hf,ht⟩,hv⟩
  obtain ⟨u,he,hu,hcl,hcont⟩ := continuous_version ho hb D Z h hf hv
  obtain ⟨h₂,hh⟩ := hcl.twice (region ho _) h.exponent
  obtain ⟨M,hM,hm⟩ := bounded_version ⟨ho,hb,hc,hd.inward ho⟩ D Z hf hv he hcont
  exact ⟨u,he,fun i => (hu i).symm.trans (ht i),hcont,h₂,hh,
    fun _ h₁ h₂ => estimate ho Z h hcl hcont hM hm h₁ h₂⟩

#print axioms regular_solution

end NonLocalLib.Application.G8.WeightedEq
