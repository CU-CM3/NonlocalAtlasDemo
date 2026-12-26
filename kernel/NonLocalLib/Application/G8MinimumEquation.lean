module

public import NonLocalLib.Application.G8MinimumCharacterization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euler–Lagrange equation for tests in the actual smooth closure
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


open scoped ContDiff
variable {γ : E → ℝ} {a b s L R : ℝ} {ι : Type*} {p : ι → E}

variable [Fintype ι] [μ.IsAddHaarMeasure] [Nontrivial E] [Nonempty ι]
  {ρ : E → ℝ}
local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
local notation "𝓕" => Lp E 2 m



-- claim: G8-t2-10@2
/-- The variational part of Theorem 2.10 with precisely the test
space from p. 7 and Definition 2.8. No pointwise regularity of the
solution is inferred from this weak formulation. -/
theorem equation_38 (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsPreconnected Ω) (hd : Charts Ω)
    (D : Densities μ Ω γ ρ) (h : LabelData μ Ω γ p a b s)
    (hγ : ContinuousOn γ (closure Ω \ range p)) (g : ι → ℝ) :
    ∃! x : 𝓥 × 𝓓, (admissible μ Ω γ x ∧ ∀ i, trace μ x.1 (p i) = g i) ∧
      ∀ y : 𝓥 × 𝓓, admissible μ Ω γ y → labelClosure μ Ω γ p y.1 y.2 →
        variation μ Ω γ ρ x y = 0 := by
  have he (y : 𝓥 × 𝓓) (hy : admissible μ Ω γ y) :
      labelClosure μ Ω γ p y.1 y.2 ↔ ∀ i, trace μ y.1 (p i) = 0 :=
    trace_characterization ho hb h D.measurable hγ
      ⟨graph_h1 hy.1,D.base.mono (fun _ hx => zero_le_one.trans hx),hy.2⟩
  obtain ⟨x,⟨hx,hw⟩,hu⟩ := weak_solution ho hb hc hd D h g
  exact ⟨x,⟨hx,fun y hy hm => hw y hy ((he y hy).mp hm)⟩,
    fun y h₁ => hu y ⟨h₁.1,fun z hz ht => h₁.2 z hz ((he z hz).mpr ht)⟩⟩

#print axioms equation_38

end NonLocalLib.Application.G8.Balls.Variational
