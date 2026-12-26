module

public import NonLocalLib.Application.G8MinimumEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unique minimizer of the properly weighted continuum energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}

variable {γ ρ : E → ℝ} {a b s : ℝ}
    {ι : Type*} [Fintype ι] {p : ι → E}
local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
local notation "𝓕" => Lp E 2 m


variable [Nontrivial E] [μ.IsAddHaarMeasure] [Nonempty ι]

-- claim: G8-t2-7@2
/-- Theorem 2.7 with connected domain and a nonempty label set, equations (20)–(21) and (25). The H¹ space is the
unweighted graph closure of C¹ functions. Integrability is required
only afterwards, on the gradient. The labels are values of the limit
of ball averages. LabelData uses the local formula for (11), with s
chosen below the separation of the labels. Charts requires only the
interior and exterior of a graph, so Lipschitz boundary suffices. -/
theorem unique_minimizer (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsPreconnected Ω) (hd : Charts Ω)
    (D : Densities μ Ω γ ρ) (h : LabelData μ Ω γ p a b s) (g : ι → ℝ) :
    ∃! x : 𝓥 × 𝓓, (admissible μ Ω γ x ∧ ∀ i, trace μ x.1 (p i) = g i) ∧
      ∀ y : 𝓥 × 𝓓, admissible μ Ω γ y → (∀ i, trace μ y.1 (p i) = g i) →
        objective μ Ω γ ρ x ≤ objective μ Ω γ ρ y := by
  have d : Region Ω := ⟨ho,hb,hc,hd.inward ho⟩
  obtain ⟨Z⟩ := D.sites ho h
  obtain ⟨x,⟨hx,hm⟩,hu⟩ := D.scale.attained d Z (D.collars h) g
  refine ⟨D.unpack x,⟨⟨D.finite x,hx⟩,?_⟩,?_⟩
  · intro y hy hgy
    obtain ⟨z,rfl⟩ := D.covers hy
    rw [← D.energy,← D.energy]
    exact hm _ hgy
  rintro y ⟨⟨hy,hgy⟩,hm'⟩
  obtain ⟨z,rfl⟩ := D.covers hy
  apply congrArg D.unpack
  apply hu
  refine ⟨hgy,?_⟩
  intro w hw
  rw [D.energy,D.energy]
  exact hm' _ (D.finite w) hw

#print axioms unique_minimizer

end NonLocalLib.Application.G8.Balls.Variational
