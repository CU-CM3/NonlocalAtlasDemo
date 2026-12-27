module

public import NonLocalLib.Application.E3MeasureFrozen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · The homogeneous comparison solution for the frozen kernel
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

structure Replacement (μ : Measure E) (p a : ℝ) (K : E → E → ℝ)
    (B : Set E) (u v : E → ℝ) : Prop where
  energy : Space μ p a v
  equal : ∀ᵐ y ∂μ, y ∉ B → v y = u y
  tests : E1Dirichlet.Solution μ B p a K v

theorem Frame.complete (h : Frame μ a L K₀) :
    ∀ᵐ z ∂μ.prod μ, 1 ≤ K₀ z.1 z.2*‖z.1-z.2‖^a ∧ K₀ z.1 z.2*‖z.1-z.2‖^a ≤ L := by
  filter_upwards [E4.Force.normalized_kernel μ a,h.upper.bound] with z hn hz
  refine ⟨hn.1.trans (mul_le_mul_of_nonneg_right (h.lower _ _) (by positivity)),?_⟩
  refine (mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ ‖z.1-z.2‖^a)).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_right h.upper.constant hn.2

theorem frame_solution (hp : 1 < p) (hs : s ∈ Ioo (0:ℝ) 1)
    (h : Frame μ (dim E+s*p) L K₀) (hu : Space μ p (dim E+s*p) u)
    (o : E) (r : ℝ) :
    ∃ v, Replacement μ p (dim E+s*p) K₀ (ball o r) u v := by
  obtain ⟨⟨v,hv,hm,_⟩,hh⟩ := E1Dirichlet.dirichlet hs hp isOpen_ball isBounded_ball
    (Ω:=ball o r) hu one_pos h.one h.upper.meas h.upper.pos h.complete
  exact ⟨v,hv.1,hv.2,(hh _ hv).mp hm⟩

omit [Nontrivial E] in
theorem Replacement.sol (h : Replacement μ p (dim E+σ) K₀ B u v)
    (hp : 1 < p) (ha : 0 ≤ dim E+σ) (hk : Frame μ (dim E+σ) L K₀)
    (hg : Integrable (gain p (dim E+σ)) μ) :
    E1.Osc.Solution μ B p (dim E+σ) L K₀ 0 v := by
  refine ⟨hk.one,?_,measurable_const,h.energy.measurable,
    fun _ _ _ => localize h.energy _,whole_tail h.energy hp ha hg,?_⟩
  · filter_upwards [hk.upper.bound] with z hz
    exact ⟨hk.lower _ _,hz⟩
  intro η hη _ ht _
  refine ⟨test_int hp h.energy hη hk.upper h.energy.measurable (fun _ _ => rfl),?_⟩
  simp only [Pi.zero_apply,zero_mul,integral_zero]
  exact h.tests η ⟨hη,Eventually.of_forall fun _ hx =>
    image_eq_zero_of_notMem_tsupport (fun hh => hx (ht hh))⟩

end NonLocalLib.Application.E3.MeasureData
