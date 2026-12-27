module

public import NonLocalLib.Application.E6ChamberLayers
public import NonLocalLib.Application.E6ChamberLevel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotone power testing on the two sides of zero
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

variable {R : Flow (bounded (volume.restrict Ω))} {x y : Lp ℝ 1 (volume.restrict Ω)}

theorem positive_power (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hm : 0 < m) (hh : 0 < h) (hu : Balance h U g)
    (hf : Measurable f) (hc : Cap ν₀ f B)
    (he : ∀ᵐ x ∂ν₀, tr volume hb hσ U x = pressure m (f x)) {q : ℝ} (hq : 0 < q) :
    Integrable (fun x => g x * (max (f x) 0)^q) ν₀ ∧
      (∫ x, g x * (max (f x) 0)^q ∂ν₀) ≤ 0 := by
  refine layer_test (B := B^q) hu.finite ((hf.max measurable_const).pow_const q)
    ?_ (fun _ ht => at_level ho hb hm hh hu he hq ht)
  filter_upwards [hc] with x hx
  have ha : 0 ≤ max (f x) 0 := le_max_right _ _
  exact ⟨Real.rpow_nonneg ha _,Real.rpow_le_rpow ha
    (max_le ((le_abs_self _).trans hx) ((abs_nonneg _).trans hx)) hq.le⟩

theorem power_test (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hm : 0 < m) (hh : 0 < h) (hu : Balance h U g)
    (hf : Measurable f) (hc : Cap ν₀ f B)
    (he : ∀ᵐ x ∂ν₀, tr volume hb hσ U x = pressure m (f x)) {q : ℝ} (hq : 0 < q) :
    Integrable (fun x => g x * pressure q (f x)) ν₀ ∧
      (∫ x, g x * pressure q (f x) ∂ν₀) ≤ 0 := by
  have hc' : Cap ν₀ (-f) B := by simpa only [Cap,Pi.neg_apply,abs_neg] using hc
  have he' : ∀ᵐ x ∂ν₀, tr volume hb hσ (-U) x = pressure m ((-f) x) := by
    rw [map_neg]
    filter_upwards [he,Lp.coeFn_neg (tr volume hb hσ U)] with x hx hy
    simp only [hy,Pi.neg_apply,hx,pressure,neg_neg,neg_sub]
  obtain ⟨h₁,h₂⟩ := positive_power ho hb hm hh hu hf hc he hq
  obtain ⟨h₃,h₄⟩ := positive_power ho hb hm hh hu.neg hf.neg hc' he' hq
  have eq : (fun x => g x * pressure q (f x)) = (fun x => g x * (max (f x) 0)^q) +
      (fun x => (-g) x * (max ((-f) x) 0)^q) := by
    funext x
    simp only [Pi.add_apply,Pi.neg_apply,pressure]
    ring
  rw [eq]
  exact ⟨h₁.add h₃,(integral_add h₁ h₃).trans_le (add_nonpos h₂ h₄)⟩

end NonLocalLib.Application.E6Cylinder.Trajectories
