module

public import NonLocalLib.Application.F2HarmonicTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F2 · Positive harmonic approximations on concentric subballs
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F2.Harmonic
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

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open E2.Harnack E3Transfer
open scoped ContDiff Convolution Pointwise
variable {ψ κ : E → ℝ} {z₀ ξ : E}

variable {V₀ : ℕ → E → ℝ}
structure Approx (μ : Measure E) (σ : ℝ) (Ω : Set E) (u : E → ℝ) (V : ℕ → E → ℝ) : Prop where
  conv : ∀ᵐ x ∂μ, Tendsto (fun i => V i x) atTop (𝓝 (u x))
  cont : ∀ i, Continuous (V i)
  pos : ∀ i x, 0 ≤ V i x
  interior : ∀ (x : E) (r R : ℝ), r < R → ball x R ⊆ Ω → ∀ᶠ i in atTop,
    Solution μ (ball x r) 2 (dim E+σ) 1 (kernel (dim E+σ)) 0 (V i)

theorem approximate (hs : 0 < σ) (hs' : σ < 2)
    (hu : Measurable u) (hi : Integrable (weighted (dim E+σ) u) μ)
    (hn : ∀ x, 0 ≤ u x) (hd : Distribution μ (dim E+σ) u Ω) :
    ∃ V : ℕ → E → ℝ, Approx μ σ Ω u V := by
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have hd' (n : ℕ) : 0 < d n := by unfold d;positivity
  let b : ℕ → ContDiffBump (0:E) :=
    fun n => ⟨d n/2,d n,half_pos (hd' n),half_lt_self (hd' n)⟩
  have hb : Tendsto (fun i => (b i).rOut) atTop (𝓝 (0:ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have he : ∀ᶠ i in atTop, (b i).rOut ≤ 2*(b i).rIn :=
    Eventually.of_forall (fun i => by change d i ≤ 2*(d i/2); linarith)
  have hl := weighted_local (add_nonneg (Nat.cast_nonneg _) hs.le) hu hi
  refine ⟨fun i => mollify μ ((b i).normed μ) u,?_,?_,?_,?_⟩
  · exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hb he hl
  · intro i
    exact ((b i).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.mul ℝ ℝ) (b i).contDiff_normed hl (n := ⊤)).continuous
  · exact fun i => smooth_positive μ (b i).nonneg_normed hn
  intro x r R hr hin
  filter_upwards [hb.eventually (gt_mem_nhds (sub_pos.mpr hr))] with i h
  refine transfer_equation hs hs' hu hi hd (b i).contDiff_normed
    (b i).hasCompactSupport_normed (b i).normed_neg ?_
  rw [(b i).tsupport_normed_eq]
  rintro _ ⟨z,hz,y,hy,rfl⟩
  apply hin
  have hz' : ‖z‖ ≤ (b i).rOut := by simpa using hz
  have hy' := mem_ball.mp hy
  have h₀ : (b i).rOut < R-r := h
  rw [mem_ball,dist_eq_norm,add_sub_assoc]
  rw [dist_eq_norm] at hy'
  linarith [norm_add_le z (y-x)]

end NonLocalLib.Application.F2.Harmonic
