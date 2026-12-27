module

public import NonLocalLib.Application.F2HarmonicSequence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F2 · From one interior value to uniform local and exterior bounds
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
theorem current (hc : Family μ 2 σ 1 θ α C)
    (hu : Solution μ (ball o R) 2 (dim E+σ) 1 (kernel (dim E+σ)) 0 u)
    (hf : Continuous u) :
    EqOn (precise μ u) u (ball o R) := by
  obtain ⟨hh,ht,_⟩ := hc.representative (around_of_open hu isOpen_ball)
  exact Measure.eqOn_open_of_ae_eq hh isOpen_ball ht hf.continuousOn

omit [Nontrivial E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem no_negative (hn : ∀ x, 0 ≤ u x) (μ : Measure E) (σ : ℝ) (o : E) (R : ℝ) :
    outside μ 2 σ (E2.Harnack.minus u) o R = 0 := by
  have he (x : E) : E2.Harnack.minus u x = 0 := max_eq_right (neg_nonpos.mpr (hn _))
  norm_num [E4.Bound.outside,E4.Bound.far,he]

theorem heights (hc : Family μ 2 σ 1 θ α C) (hK : 0 < K) (hk : Low μ 2 σ 1 K)
    (hP : 0 < P) (hp : High μ 2 σ 1 P)
    (hu : Solution μ (ball o (2*r)) 2 (dim E+σ) 1 (kernel (dim E+σ)) 0 u)
    (hf : Continuous u) (hn : ∀ z, 0 ≤ u z)
    (hr : 0 < r) (hy : y ∈ ball o r) (hH : 0 < H) (hle : u y ≤ H) :
    Band μ 2 σ u o r ((P+1)*K*4*H) := by
  have ht : 0 < 2*r := by positivity
  have hh : 0 < 4*H := by positivity
  have h₀ := current hc hu hf (ball_subset_ball (by linarith : r ≤ 2*r) hy)
  obtain ⟨_,_,hb⟩ := hc.exists_band hu (Subset.refl _) hr
  have hl : ¬ ∀ᵐ x ∂μ.restrict (ball o (2*r/2)), 4*H/2 ≤ u x := by
    rw [show 2*r/2 = r by ring]
    intro h
    linarith only [hle,hH,h₀,exact_lower hb.near h hy]
  have h₁ : (2*r)^σ * outside μ 2 σ (E2.Harnack.minus u) o (2*r) ≤ (4*H)^((2:ℝ)-1) :=
    by rw [no_negative hn,mul_zero]; positivity
  obtain ⟨hj,ht'⟩ := hk _ _ _ _ _ _ _ hu (Subset.refl _) ht le_rfl hh
    (Eventually.of_forall hn) h₁ hl
  have hn' := hp _ _ _ _ _ _ hu (Subset.refl _) hr (mul_pos hK hh) hj ht'
  refine ⟨hn'.mono fun x hx => by nlinarith only [hx,mul_pos hK hH],?_⟩
  have ht₀ := remote_mono hu.tail o (by positivity : 0 < 2*r/4) (by linarith : 2*r/4 ≤ r)
  refine (mul_le_mul (rpow_le_rpow hr.le (by linarith : r ≤ 2*r) hc.order.le) ht₀
    (outside_nn _ _ _ _ _ _) (by positivity)).trans (ht'.trans ?_)
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (allowance_ge _ _ _))
  apply rpow_le_rpow (by positivity) _ (by norm_num)
  nlinarith only [mul_pos hP (mul_pos hK hH)]

end NonLocalLib.Application.F2.Harmonic
