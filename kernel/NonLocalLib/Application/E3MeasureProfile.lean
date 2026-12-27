module

public import NonLocalLib.Application.E3MeasureComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Comparing functions without assuming an energy norm for the limit
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.MeasureData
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

open E1.Osc
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open NonLocalLib.Kernel.ImplicitFlow
variable {ξ z₀ y₀ x₀ : E} {ψ κ : E → ℝ} {b₁ j₀ r₁ r₂ r₀ H₀ H₁ : ℝ}

variable {Q : ℝ≥0∞} {d₁ d₂ lam₀ L₀ C₀ J₁ G₀ I₀ P₀ V₀ Y₁ M₁ H₂ C₁ C₂ U₀ : ℝ}

open E3.Excess E3Signed E3Transfer
open scoped ContDiff
variable {ν : Measure E} {Φ : ℝ → ℝ}
variable {J₂ P₂ T₂ γ₀ A₀ D₀ X₀ O₀ δ₁ τ₀ b₂ J₃ K₁ : ℝ}

structure Profile (μ : Measure E) (p σ : ℝ) (u : E → ℝ) : Prop where
  measurable : Measurable u
  localQ : ∀ o r, 0 < r → Integrable (fun x => |u x|^(expo p)) (μ.restrict (ball o r))
  remote : Remote μ p (dim E+σ) u

structure Orders (μ : Measure E) (p σ : ℝ) : Prop where
  exp : 1 < p
  pos : 0 < σ
  integrable : Integrable (gain p (dim E+σ)) μ

theorem orders (μ : Measure E) [μ.IsAddHaarMeasure] (hp : 1 < p)
    (hs : s ∈ Ioo (0:ℝ) 1) : Orders μ p (s*p) := by
  have hp' := zero_lt_one.trans hp
  have hσ := mul_pos hs.1 hp'
  exact ⟨hp,hσ,gain_int μ (lt_add_of_pos_right _ hσ)
    (add_lt_add_right (mul_lt_of_lt_one_left hp' hs.2) _)⟩

omit [Nontrivial E] in
theorem Orders.of_space (h : Orders μ p σ) (hu : Space μ p (dim E+σ) u) :
    Profile μ p σ u :=
  ⟨hu.measurable,fun _ _ _ => moment_int (localize hu _) (expo_pos p) (expo_lt h.exp).le,
    whole_tail hu h.exp (add_nonneg (Nat.cast_nonneg _) h.pos.le) h.integrable⟩

omit [Nontrivial E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E]
    [μ.IsAddHaarMeasure] [NormedAddCommGroup E] in
theorem diff_finite (hq : 0 < q) (hu : Measurable u) (hv : Measurable v)
    (hi : Integrable (fun x => |u x|^q) ν) (hj : Integrable (fun x => |v x|^q) ν) :
    Integrable (fun x => |u x-v x|^q) ν := by
  refine ((hi.add hj).const_mul (2^q)).mono_nonneg
    (show Measurable (fun x => |u x-v x|^q) by fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun _ => by positivity) ?_
  exact Eventually.of_forall (fun x => E1Admissible.split_bound hq.le (abs_sub _ _))

omit [Nontrivial E] in
theorem Profile.shift (hu : Profile μ p σ u) (h : Orders μ p σ) (c : ℝ) :
    Profile μ p σ (delta u c) := by
  refine ⟨hu.measurable.sub measurable_const,?_,hu.remote.shift hu.measurable h.exp h.integrable c⟩
  intro o r hr
  let _ := finite_ball μ o r
  exact diff_finite (expo_pos p) hu.measurable measurable_const (hu.localQ o r hr)
    (integrable_const _)

omit [Nontrivial E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Profile.sub (hu : Profile μ p σ u) (hv : Profile μ p σ v) (hp : 1 < p) :
    Profile μ p σ (u-v) := by
  refine ⟨hu.measurable.sub hv.measurable,fun o r hr =>
    diff_finite (expo_pos p) hu.measurable hv.measurable (hu.localQ o r hr) (hv.localQ o r hr),?_⟩
  intro o r hr
  have hm := hu.measurable
  have hn := hv.measurable
  refine (((hu.remote o r hr).add (hv.remote o r hr)).const_mul (2^(p-1))).mono_nonneg
    (by unfold far radial; simp only [Pi.sub_apply];apply Measurable.aestronglyMeasurable;fun_prop)
    (Eventually.of_forall (far_nn _ _ _ _)) ?_
  filter_upwards with y
  have hh := E1Admissible.split_bound (sub_nonneg.mpr hp.le) (abs_sub (u y) (v y))
  exact (mul_le_mul_of_nonneg_left hh (rad_nn (dim E+σ) (o-y))).trans_eq (by
    simp only [Pi.add_apply,far];ring)

end NonLocalLib.Application.E3.MeasureData
