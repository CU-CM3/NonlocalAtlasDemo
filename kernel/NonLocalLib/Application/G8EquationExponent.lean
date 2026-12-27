module

public import NonLocalLib.Application.G8EquationSolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The existential regularity exponent on page 12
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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [InnerProductSpace ℝ E] in
theorem lower_exponent {Y : Type*} [NormedAddCommGroup Y] {v : E → Y}
    (h : Around v x s) (hs : σ ≤ s) : Around v x σ := by
  obtain ⟨r,hr,M,hM,hm⟩ := h
  refine ⟨min r (1/2),by positivity,M,hM,?_⟩
  intro y hy z hz
  simp only [mem_ball,lt_min_iff] at hy hz
  by_cases he : z = y
  · rw [he,sub_self,norm_zero]
    positivity
  have ht : ‖z-y‖ ≤ 1 := by
    rw [← dist_eq_norm]
    linarith [hy.2,hz.2,dist_triangle_right z y x]
  exact (hm y hy.1 z hz.1).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (norm_sub_pos_iff.mpr he) ht hs) hM.le)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype ι] in
/-- The existence of a positive density exponent suffices to choose
one in the open Schauder range. For data with a prescribed exponent in
that range, regular_solution uses the prescribed value without loss. -/
theorem choose_exponent (hp : ∀ x ∈ O, 0 < γ x)
    (hγ : ∀ x ∈ O, ContDiffAt ℝ ∞ γ x)
    (hρ : ∀ x ∈ Ω, 0 < ρ x) (hc : ∀ x ∈ Ω, ContDiffAt ℝ 1 ρ x)
    (hs : ∃ s > (0:ℝ), ∀ x ∈ Ω, Around (fderiv ℝ ρ) x s) :
    ∃ σ > (0:ℝ), SmoothData Ω γ ρ p₀ σ := by
  obtain ⟨t,ht,h⟩ := hs
  have ha : 0 < min t (1/2) := by positivity
  exact ⟨_,ha,ha,(min_le_right t (1/2)).trans_lt (by norm_num),hp,hγ,hρ,hc,
    fun x hx => lower_exponent (h x hx) (min_le_left _ _)⟩

variable [Nontrivial E] [Nonempty ι]

-- claim: G8-t2-10@2
/-- In the existential formulation on page 12 the same positive exponent
works for the first derivative of the density and, off the labels, the
second derivative of the continuous representative. The label estimate
holds for all exponents in (40) independently of this choice. -/
theorem for_some_exponent (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsPreconnected Ω) (hd : Charts Ω)
    (D : Densities μ Ω γ ρ) (Z : LabelData μ Ω γ p₀ a b s)
    (hp : ∀ x ∈ O, 0 < γ x) (hγ : ∀ x ∈ O, ContDiffAt ℝ ∞ γ x)
    (hρ : ∀ x ∈ Ω, 0 < ρ x) (h₁ : ∀ x ∈ Ω, ContDiffAt ℝ 1 ρ x)
    (hs : ∃ t > (0:ℝ), ∀ x ∈ Ω, Around (fderiv ℝ ρ) x t) (g : ι → ℝ) :
    ∃ σ > (0:ℝ), (∀ x ∈ Ω, Around (fderiv ℝ ρ) x σ) ∧
      (∃! f : 𝓥 × 𝓓, Solves μ Ω γ ρ p₀ g f) ∧
      ∀ f : 𝓥 × 𝓓, Solves μ Ω γ ρ p₀ g f →
        ∃ u : E → ℝ, ⇑f.1 =ᵐ[m] u ∧ (∀ i, u (p₀ i) = g i) ∧ ContinuousOn u Ω ∧
          ContDiffOn ℝ 2 u O ∧ (∀ x ∈ O, Around (fderiv ℝ (fderiv ℝ u)) x σ) ∧
          ∀ β : ℝ, 0 < β → β < a + 2 - dim →
            ∃ C > (0:ℝ), ∀ i, ∀ x ∈ Ω, |u x - u (p₀ i)| ≤ C * ‖x - p₀ i‖ ^ β := by
  obtain ⟨σ,hσ,h⟩ := choose_exponent hp hγ hρ h₁ hs
  exact ⟨σ,hσ,h.modulus,regular_solution ho hb hc hd D Z h g⟩

#print axioms for_some_exponent

end NonLocalLib.Application.G8.WeightedEq
