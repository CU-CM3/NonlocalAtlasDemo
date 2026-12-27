module

public import NonLocalLib.Application.E6ChamberZeroExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The smoothing bound on a sufficiently fine bounded-domain grid
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E5Harmonic E6Continue E6Continue.Spectral E5Physical Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P Q : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
variable {b : ℝ} {a : tests Ω}
local notation "𝕌" => (volume : Measure E)
open SignTest

variable {U : chamber (volume : Measure E) Ω hσ}

open E6Mild E6MildTests E5Tests OrderGap
open E6Continue.Clock (mu mu_pos)
variable {X Y : Lp ℝ 1 (volume : Measure E)} {G : Energy (bond E σ)}

open E6StepIteration E6StepRows E6EulerGrid E6EulerContinuity
variable {J : Resolver (volume.restrict Ω)} {K : Resolver (volume : Measure E)}
  {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}
  {T : ℝ≥0 → bounded (volume.restrict Ω) → bounded (volume.restrict Ω)}
  {p : ℝ} {t s : ℝ≥0}

open E6StepBarrier

section
variable {μ : Measure E} [μ.IsAddHaarMeasure] {J : Resolver μ} {f : bounded μ}
theorem fine_grids (hm : 0 < m) (hp : 1 ≤ p) (hσ : 0 < σ) (hc : 0 < c)
    (hβ : 0 < decay E m p σ) (hJ : Stationary μ (jumps μ σ c) m J)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᶠ n in atTop, Cap μ ((J (width t n))^[n+1] f).val (E6StepIteration.scale μ m p σ c * (t:ℝ)^(-(decay E m p σ)⁻¹) *
      normP μ p f.val ^ (p * ratio E σ * (decay E m p σ)⁻¹)) := by
  obtain ⟨B,hB,hf⟩ := E6StepMoment.bound f
  have hw (n : ℕ) : 0 < width t n :=
    div_pos (NNReal.coe_pos.mpr ht) (by positivity)
  filter_upwards [fine (decay E m p σ) (rate μ m p σ c (mass μ p f.val)) B t] with n hn
  by_cases hM : 0 < mass μ p f.val
  · rw [← formula hm hp hc hβ ht hM]
    have hD := rate_pos μ hm hc hM p σ
    exact (grid hm hp hσ hc hβ hJ (hw n) hB hf hM hn (n+1)).mono fun _ hx =>
      hx.trans (finish hβ hB hD ht n)
  apply zero_bound hp _ ((moments hJ hm hp (hw n) f (n+1)).trans (not_lt.mp hM))
  have hs := E6StepIteration.scale_pos μ hm hc hβ
  have h₀ : 0 ≤ mass μ p f.val := integral_nonneg fun _ => by positivity
  unfold normP
  positivity
end

def regularity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (m p : ℝ) (hσ : σ ∈ Ioo (0:ℝ) 2) :=
  E6StepIteration.scale (volume : Measure E) m p σ (coefficient E σ) *
    (Clock.scale hσ)^(-(decay E m p σ)⁻¹)

theorem regularity_pos (hm : 0 < m) (hβ : 0 < decay E m p σ) :
    0 < regularity E m p hσ :=
  mul_pos (E6StepIteration.scale_pos volume hm (coefficient_pos hσ) hβ)
    (Real.rpow_pos_of_pos (Clock.scale_pos hσ) _)

end NonLocalLib.Application.E6Cylinder.Trajectories
