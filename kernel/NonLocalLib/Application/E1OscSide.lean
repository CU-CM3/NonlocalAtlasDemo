module

public import NonLocalLib.Application.E1OscInside
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · The exterior term sees only positive values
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

def side (p a : ℝ) (u : E → ℝ) (o y : E) := shell a o y * clip (u y)^(p-1)

def outer (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (r : ℝ) :=
  ∫ y in (ball o r)ᶜ, side p (dim E+σ) u o y ∂μ

def loss (a L d : ℝ) := 2*L*(2*d)^a

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem side_nn (p a : ℝ) (u : E → ℝ) (o y : E) : 0 ≤ side p a u o y :=
  mul_nonneg (rad_nn _ _) (rpow_nonneg (nonneg _) _)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem outer_nn (μ : Measure E) (p σ : ℝ) (u : E → ℝ) (o : E) (r : ℝ) :
    0 ≤ outer μ p σ u o r := integral_nonneg (side_nn _ _ _ _)

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem side_le (hp : 1 < p) (a : ℝ) (u : E → ℝ) (o y : E) :
    side p a u o y ≤ far p a u o y :=
  mul_le_mul_of_nonneg_left (rpow_le_rpow (nonneg _)
    (max_le (le_abs_self _) (abs_nonneg _)) (sub_nonneg.mpr hp.le)) (rad_nn _ _)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [μ.IsAddHaarMeasure] in
theorem side_integrable (hp : 1 < p) (hu : Measurable u) (hf : Remote μ p a u)
    (o : E) (hr : 0 < r) :
    Integrable (side p a u o) (μ.restrict (ball o r)ᶜ) :=
  (hf o r hr).mono_nonneg (show Measurable (side p a u o) by
    unfold side shell radial clip;fun_prop).aestronglyMeasurable
    (Eventually.of_forall (side_nn _ _ _ _)) (Eventually.of_forall (side_le hp _ _ _))

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem outer_mono (hp : 1 < p) (hu : Solution μ Ω p (dim E+σ) L K₀ f u)
    (o : E) (hρ : 0 < ρ) (hr : ρ ≤ r) :
    outer μ p σ u o r ≤ outer μ p σ u o ρ :=
  setIntegral_mono_set (side_integrable hp hu.measurable hu.tail o hρ)
    (Eventually.of_forall (side_nn _ _ _ _))
    (Eventually.of_forall (compl_subset_compl.mpr (ball_subset_ball hr)))

omit [BorelSpace E] in
theorem symmetric_pair (B S : Set E) (hK : Elliptic μ a L K₀) :
    ∀ᵐ z : E × E ∂(μ.restrict B).prod (μ.restrict S),
      shell a z.1 z.2 ≤ K₀ z.1 z.2 + K₀ z.2 z.1 ∧
      K₀ z.1 z.2 + K₀ z.2 z.1 ≤ 2*L*shell a z.1 z.2 := by
  have h₁ := restricted_kernel B S hK
  have h₂ := Measure.measurePreserving_swap.quasiMeasurePreserving.ae (restricted_kernel S B hK)
  filter_upwards [h₁,h₂] with z hz h
  simp only [Prod.fst_swap,Prod.snd_swap,shell,norm_sub_rev z.2 z.1,radial] at h hz ⊢
  have h₀ : 0 ≤ ‖z.1-z.2‖^(-a) := by positivity
  constructor <;> linarith only [hz.1,hz.2,h.1,h.2,h₀]

end NonLocalLib.Application.E1.Osc
