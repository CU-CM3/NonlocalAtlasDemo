module

public import NonLocalLib.Application.E1OscPointwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Two-sided local bounds in the homogeneous equation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1.Osc
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

variable [Nontrivial E]

variable {θ α : ℝ}

theorem null_source {X : Type*} [MeasurableSpace X] (ν : Measure X) (b : ℝ) :
    Source ν b 0 0 :=
  ⟨le_rfl,integrable_zero _ _ _,by simp⟩

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] in
theorem remote_mono (hu : Remote μ p (dim E+σ) u) (o : E) (hr : 0 < r) (hR : r ≤ R) :
    outside μ p σ u o R ≤ outside μ p σ u o r :=
  setIntegral_mono_set (hu o r hr) (Eventually.of_forall (far_nn _ _ _ _))
    (Eventually.of_forall (compl_subset_compl.mpr (ball_subset_ball hR)))

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem outer_le (hp : 1 < p) (hu : Measurable u) (hf : Remote μ p (dim E+σ) u)
    (o : E) (hr : 0 < r) :
    outer μ p σ u o r ≤ outside μ p σ u o r :=
  integral_mono (side_integrable hp hu hf _ hr) (hf _ _ hr) (side_le hp _ _ _)

theorem Scheme.positive_side (h : Scheme μ p σ (cost μ p σ L 1) D Z)
    (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hin : ball o R ⊆ Ω) (hR : 0 < R) (hH : 0 < H)
    (hτ : 1/2 ≤ τ) (ht : τ < 1) (hD : 4/(1-τ) ≤ D)
    (hJ : (∫ x in ball o R, |u x|^p ∂μ) ≤ unit μ p Z D * R^(dim E) * H^p)
    (hT : R^σ * outside μ p σ u o (R/2) ≤ H^(p-1)) :
    ∀ᵐ x ∂μ.restrict (ball o (τ*R)), u x ≤ H := by
  have hg : dim E*0 < σ := by simpa using hs
  obtain ⟨P,hP,hf⟩ := h.forcing hp zero_le_one hg
  have h₀ := (mul_le_mul_of_nonneg_left (outer_le hp hu.measurable hu.tail o (half_pos hR))
    (rpow_nonneg hR.le σ)).trans hT
  have hc := hu.budgeted hp hs hs' hin hR hH (T₀ := 1) (by simpa using h₀)
  have hi := hu.inside o R hin
  have hp' := zero_lt_one.trans hp
  exact h.integrate hp hs hs' zero_le_one hg
    (cost_nn μ hp' σ (zero_le_one.trans hu.contrast) zero_le_one) hR hH hi hc
    hu.meas (null_source _ _) hτ ht hD (hf R H 0 hR hH le_rfl (by rw [mul_zero];positivity))
    ((moment_le_full hp' le_rfl le_rfl hi).trans hJ)

theorem Scheme.both (h : Scheme μ p σ (cost μ p σ L 1) D Z)
    (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hu : Solution μ Ω p (dim E+σ) L K₀ 0 u)
    (hin : ball o R ⊆ Ω) (hR : 0 < R) (hH : 0 < H)
    (hτ : 1/2 ≤ τ) (ht : τ < 1) (hD : 4/(1-τ) ≤ D)
    (hJ : (∫ x in ball o R, |u x|^p ∂μ) ≤ unit μ p Z D * R^(dim E) * H^p)
    (hT : R^σ * outside μ p σ u o (R/2) ≤ H^(p-1)) :
    ∀ᵐ x ∂μ.restrict (ball o (τ*R)), |u x| ≤ H := by
  have h₁ := h.positive_side hp hs hs' hu hin hR hH hτ ht hD hJ hT
  have hn : Solution μ Ω p (dim E+σ) L K₀ 0 (fun x => -u x) := by
    simpa only [Pi.zero_apply,neg_zero,Pi.zero_def] using hu.neg
  have h₂ := h.positive_side hp hs hs' hn hin hR hH hτ ht hD
    (by simpa only [abs_neg] using hJ) (by rwa [outside_neg])
  filter_upwards [h₁,h₂] with x hx hy
  exact abs_le.mpr ⟨neg_le.mp hy,hx⟩

end NonLocalLib.Application.E1.Osc
