module

public import NonLocalLib.Application.G8EquationContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One continuous version with the prescribed values at all labels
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

variable [Nontrivial E]

theorem pasting (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (f : 𝓥 × 𝓓) (p₀ : ι → E) :
    ∃ u : E → ℝ, ⇑f.1 =ᵐ[m] u ∧ (∀ i, Balls.trace μ f.1 (p₀ i) = u (p₀ i)) ∧
      EqOn (precise μ (value μ Ω f)) u (Ω \ range p₀) := by
  let u := fun x => if x ∈ range p₀ then Balls.trace μ f.1 x else precise μ (value μ Ω f) x
  refine ⟨u,?_,fun i => (ite_eq_left (mem_range_self i)).symm,fun _ hx => (ite_eq_right hx.2).symm⟩
  have hh : ∀ᵐ x ∂μ, x ∉ range p₀ := by
    rw [ae_iff]
    simp only [not_not]
    exact (finite_range p₀).measure_zero μ
  filter_upwards [ae_restrict_mem ho.measurableSet,
    ae_restrict_of_ae (precise_ae (extended ho hb f).1),ae_restrict_of_ae hh] with x hx he hn
  rw [value,indicator_of_mem hx] at he
  rw [he]
  exact (ite_eq_right hn).symm

theorem local_labels (ho : IsOpen Ω) (Z : LabelData μ Ω γ p₀ a b s) :
    ∃ R > (0:ℝ), ∀ i, Label μ Ω γ (p₀ i) a ((b^a)⁻¹) R := by
  refine interior_labels ho Z.interior Z.radius Z.length Z.exponent ?_
  filter_upwards [Z.formula] with x hx
  intro i hi
  rw [hx i (hi.trans (by linarith [Z.radius]))]
  linarith

theorem continuous_version (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (D : Densities μ Ω γ ρ) (Z : LabelData μ Ω γ p₀ a b s)
    (h : SmoothData Ω γ ρ p₀ σ) (hf : admissible μ Ω γ f)
    (hv : Stationary μ Ω γ ρ p₀ f) :
    ∃ u : E → ℝ, ⇑f.1 =ᵐ[m] u ∧ (∀ i, Balls.trace μ f.1 (p₀ i) = u (p₀ i)) ∧
      ClassicalOn O (weight γ ρ) u (precise μ (grad μ Ω f)) σ ∧ ContinuousOn u Ω := by
  obtain ⟨u,he,ht,hu⟩ := pasting ho hb f p₀
  have hu' := (interior ho hb Z.interior hf hv h).replace (region ho _) hu
  refine ⟨u,he,ht,hu',?_⟩
  obtain ⟨T,_,hT⟩ := local_labels ho Z
  intro x hx
  by_cases hn : x ∈ range p₀
  · obtain ⟨i,rfl⟩ := hn
    obtain ⟨R,hR,B,hB,hh⟩ := near_label ho Z h i
    obtain ⟨M,_,hw⟩ := oscillation_near ho hb Z.interior hf hv h hu' hB hh
    exact (at_label (hT i) (energy_space D hf) Z.critical he (ht i) hR hw).continuousWithinAt
  exact (hu' x ⟨hx,hn⟩).1.continuousAt.continuousWithinAt

#print axioms continuous_version

end NonLocalLib.Application.G8.WeightedEq
