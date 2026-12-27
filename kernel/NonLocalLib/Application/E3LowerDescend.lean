module

public import NonLocalLib.Application.E3LowerCoarse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E3 · Descending heights using only the positive part
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E3.Lower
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


open E3.MeasureData E2.Harnack
variable {A₁ K₂ c₁ d₃ d₄ z₁ θ₀ d₀' : ℝ}

omit [Nontrivial E] [BorelSpace E] in
theorem sub_interpolate (hp : 1 < p) (ht : t ≤ R) (hH : 0 < H)
    (hu : Space (μ.restrict (ball o R)) p a u)
    (hh : ∀ᵐ x ∂μ.restrict (ball o t), clip (u x) ≤ H) :
    moment μ (ball o t) p 0 u ≤ H * ∫ x in ball o R, clip (u x)^(p-1) ∂μ := by
  have h₀ := moment_int hu (sub_pos.mpr hp) (by linarith)
  have hj : Integrable (fun x => clip (u x)^(p-1)) (μ.restrict (ball o R)) := by
    refine h₀.mono_nonneg (by
      have := hu.measurable
      apply Measurable.aestronglyMeasurable
      unfold clip
      fun_prop) (Eventually.of_forall fun _ => rpow_nonneg (nonneg _) _) ?_
    filter_upwards with x
    exact rpow_le_rpow (nonneg _) (max_le (le_abs_self _) (abs_nonneg _))
      (sub_nonneg.mpr hp.le)
  have hs : ball o t ⊆ ball o R := ball_subset_ball ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (setIntegral_mono_set hj
    (Eventually.of_forall fun x => rpow_nonneg (nonneg _) _) (Eventually.of_forall hs)) hH.le)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall (trunc_pos _ _ _))
    ((hj.mono_measure (Measure.restrict_mono hs le_rfl)).const_mul _) ?_
  filter_upwards [hh] with x hx
  rw [trunc,sub_zero,split_power hp (nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right hx (rpow_nonneg (nonneg _) _)

theorem sub_descend (h : Scheme μ p σ (cost μ p σ L 1) D Z) (hD : 32 ≤ D)
    (hp : 1 < p) (hs : 0 < σ) (hs' : σ < p)
    (hu : Solution μ Ω p (dim E+σ) L K₀ f u) (hf₀ : ∀ x, f x ≤ 0)
    (hin : ball o (2*r) ⊆ Ω) (hr : 0 < r) (hH : 0 < H)
    (hG : 1 < G) (hg : jump (dim E) p Z ≤ G^(p-1))
    (hP : 1 ≤ P) (hk : G*2^(dim E) ≤ unit μ p Z D*P^(p-1))
    (hJ : (∫ x in ball o (2*r), clip (u x)^(p-1) ∂μ) ≤ (2*r)^(dim E) * H^(p-1))
    (hT : (2*r)^σ * outer μ p σ u o (2*r/4) ≤ H^(p-1))
    (i : ℕ) (hh : ∀ᵐ x ∂μ.restrict (ball o (inner r (i+1))), clip (u x) ≤ G^(i+1)*(P*H)) :
    ∀ᵐ x ∂μ.restrict (ball o (inner r i)), clip (u x) ≤ G^i*(P*H) := by
  have hG' := zero_lt_one.trans hG
  have hP' := zero_lt_one.trans_le hP
  have hle : H ≤ G^i*(P*H) := (le_mul_of_one_le_left hH.le hP).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hG.le))
  have ht := inner_ge hr (i+1)
  have ht' := hr.trans_le ht
  have ht₀ : inner r (i+1) ≤ 2*r := by linarith [inner_le hr (i+1)]
  obtain ⟨hτ,hτ',hd⟩ := inner_step hr hD i
  have hj₀ := sub_interpolate hp ht₀ (by positivity) (hu.inside o _ hin) hh
  have hj₁ := (hj₀.trans (mul_le_mul_of_nonneg_left hJ (by positivity))).trans
    (pay h.pos hr ht hG hg hP hk hH i)
  have hf := outer_mono hp hu o (by positivity : 0 < 2*r/4)
    (by linarith : 2*r/4 ≤ inner r (i+1)/2)
  have hf' := (mul_le_mul (rpow_le_rpow ht'.le ht₀ hs.le) hf
    (outer_nn _ _ _ _ _ _) (by positivity)).trans (hT.trans
      (rpow_le_rpow hH.le hle (sub_nonneg.mpr hp.le)))
  have h' := one_side (h.raise (zero_lt_one.trans hp) (scale_ge h.pos i)) hp hs hs' hu hf₀
    ((ball_subset_ball ht₀).trans hin) ht' (hH.trans_le hle) hτ hτ' hd hj₁ hf'
  rw [div_mul_cancel₀ _ ht'.ne'] at h'
  exact h'.mono fun _ hx => max_le hx (by positivity)

end NonLocalLib.Application.E3.Lower
