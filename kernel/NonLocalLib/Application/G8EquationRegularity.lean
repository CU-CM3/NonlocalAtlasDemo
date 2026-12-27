module

public import NonLocalLib.Application.G8EquationCoefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise Schauder conclusion for the precise Sobolev representative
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

def ClassicalOn (U : Set E) (W u : E → ℝ) (G : E → E →L[ℝ] ℝ) (σ : ℝ) :=
  ∀ x ∈ U, HasFDerivAt u (G x) x ∧ DifferentiableAt ℝ G x ∧
    Around (fderiv ℝ G) x σ ∧
    ∀ B : OrthonormalBasis (Fin dim) ℝ E,
      ∑ i, fderiv ℝ G x (B i) (B i) = G x (drift W x)

theorem local_balance (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hp : ∀ i, p₀ i ∈ Ω) (hf : admissible μ Ω γ f) (hv : Stationary μ Ω γ ρ p₀ f)
    (h : SmoothData Ω γ ρ p₀ σ) (hU : IsOpen U) (hi : U ⊆ O)
    (hK : ∀ y ∈ U, ‖drift (weight γ ρ) y‖ ≤ K) :
    Weak μ U (value μ Ω f) (grad μ Ω f) (forcing U (grad μ Ω f) (weight γ ρ)) := by
  refine balance ho hb hp hf hv hU (hi.trans sdiff_subset)
    (fun i he => (hi he).2 ⟨i,rfl⟩) ?_ (fun _ hx => h.regularity (hi hx))
    ((h.drift_continuous ho).mono hi) hK
  exact fun _ hx => (h.weight_smooth _ (hi hx)).continuousAt.continuousWithinAt

theorem interior [Nontrivial E] (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hp : ∀ i, p₀ i ∈ Ω) (hf : admissible μ Ω γ f) (hv : Stationary μ Ω γ ρ p₀ f)
    (h : SmoothData Ω γ ρ p₀ σ) :
    ClassicalOn O (weight γ ρ) (precise μ (value μ Ω f)) (precise μ (grad μ Ω f)) σ := by
  intro x hx
  obtain ⟨r,hr,hreg⟩ := h.local_drift ho hx
  obtain ⟨s,hs,hi⟩ := Metric.isOpen_iff.mp (region ho p₀) x hx
  let U := ball x (min r s)
  have h₀ : 0 < min r s := lt_min hr hs
  have h₁ : U ⊆ O := (ball_subset_ball (min_le_right r s)).trans hi
  have h₂ := hreg.mono (ball_subset_ball (min_le_left r s))
  obtain ⟨K,hK,hk⟩ := h₂.bound h₀ h.exponent
  have hw := local_balance ho hb hp hf hv h isOpen_ball h₁ hk
  obtain ⟨t,ht,_,he,hp⟩ := schauder hw isOpen_ball (mem_ball_self h₀)
    h.exponent h.below h₂ hK hk (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact indicator_of_mem hy _)
  obtain ⟨hd,hg,hh⟩ := hp x (mem_ball_self ht)
  exact ⟨hd,hg,⟨t,ht,he⟩,hh⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem ClassicalOn.replace {v : E → ℝ} (hu : ClassicalOn U W u G σ)
    (ho : IsOpen U) (he : EqOn u v U) : ClassicalOn U W v G σ := by
  intro x hx
  exact ⟨(hu x hx).1.congr_of_eventuallyEq
    ((ho.eventually_mem hx).mono (fun _ hy => (he hy).symm)),(hu x hx).2⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem ClassicalOn.second (hu : ClassicalOn U W u G σ) (ho : IsOpen U) (hx : x ∈ U) :
    DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (fderiv ℝ u) x ∧
      Around (fderiv ℝ (fderiv ℝ u)) x σ := by
  have he : fderiv ℝ u =ᶠ[𝓝 x] G := (ho.eventually_mem hx).mono fun _ hy => (hu _ hy).1.fderiv
  exact ⟨(hu _ hx).1.differentiableAt,(hu _ hx).2.1.congr_of_eventuallyEq he,
    (hu _ hx).2.2.1.congr he.symm.fderiv⟩

end NonLocalLib.Application.G8.WeightedEq
