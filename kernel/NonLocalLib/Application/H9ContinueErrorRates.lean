module

public import NonLocalLib.Application.H9ContinueErrorTaylor
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# H9 · One common constant independent of all data, steps and grid indices
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E} {a : ℝ}

open NonLocalLib.Application.H9Generating

variable {F G : ℂ → E} {u v : ℕ → E} {P : ℂ → E →L[ℂ] E}
  {B : ℕ → E →L[ℂ] E} {f : ℂ → ℂ} {w : ℕ → ℂ} {t : ℝ}

open MeasureTheory

variable {D : ℝ → E} {T ξ q : ℝ}

omit [NormedSpace ℂ E] in
theorem error_add {u₁ v₁ u₂ v₂ : E} {a₁ a₂ c : ℝ}
    (h₁ : ‖u₁-v₁‖ ≤ c*a₁) (h₂ : ‖u₂-v₂‖ ≤ c*a₂) :
    ‖(u₁+u₂)-(v₁+v₂)‖ ≤ c*(a₁+a₂) := by
  rw [add_sub_add_comm,mul_add]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

omit [NormedSpace ℂ E] in
theorem error_sum {u v : ℕ → E} {p : ℕ → ℝ} {c : ℝ}
    (h : ∀ i ∈ range n, ‖u i-v i‖ ≤ c*p i) :
    ‖(∑ i ∈ range n, u i)-(∑ i ∈ range n, v i)‖ ≤ c*(∑ i ∈ range n, p i) := by
  rw [← sum_sub_distrib,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum h)

def modeRate (M : Submodule ℂ (E × E)) (k m : ℕ) (α θ : ℝ) (cfl : Prop) (a : ℝ)
    (f : ℂ → ℂ) (C : ℝ) : Prop :=
  ∀ τ t : ℝ, 0 < τ → τ ≤ t → smallStep M α cfl a τ → ∀ x : E,
    ‖discretePulse M k m α θ τ t f x-exactPulse M m α θ t x‖ ≤
      C*τ^k*(t^(α+(m:ℝ)-1-k)*‖x‖)

theorem modeIntegral.uniform (h : modeIntegral M k m α θ cfl a f) :
    ∀ᶠ C : ℝ in atTop, modeRate M k m α θ cfl a f C := by
  obtain ⟨c,_,h⟩ := h
  filter_upwards [eventually_ge_atTop c] with C hC
  intro τ t hτ ht hs x
  have hp := hτ.trans_le ht
  rw [← mul_assoc]
  apply lag_est_apply
  exact (h τ t hτ ht hs).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity))
      (by positivity))

def residualRate (M : Submodule ℂ (E × E)) (k m : ℕ) (α θ q : ℝ) (cfl : Prop) (a : ℝ)
    (K : ℝ → ℕ → E →L[ℂ] E) (C : ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → smallStep M α cfl a τ →
    ∀ n : ℕ, 0 < n → ∀ x : E, ∀ D : ℝ → E,
    IntegrableOn D (Ioo 0 (n*τ)) → IntegrableOn (weighted (n*τ) q D) (Ioo 0 (n*τ)) →
    ‖transfer (K τ) (samples (residual k x D) τ) n -
      exactResidual M m α θ x D (n*τ)‖ ≤
      C * τ^k * ((n*τ)^q * ‖x‖ + weightedNorm (n*τ) q D)

theorem tailOrder.uniform {K : ℝ → ℕ → E →L[ℂ] E}
    (h : tailOrder M k m α θ q cfl a K) :
    ∀ᶠ C : ℝ in atTop, residualRate M k m α θ q cfl a K C := by
  obtain ⟨c,_,h⟩ := h
  filter_upwards [eventually_ge_atTop c] with C hC
  intro τ hτ hs n hn x D hD hw
  exact (h τ hτ hs n hn x D hD hw).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity))
      (add_nonneg (by positivity) (weighted_nonneg _ _ _)))

theorem modeRate.initial (h : modeRate M k 1 α θ cfl a f C) (hτ : 0 < τ) (ht : τ ≤ t)
    (hs : smallStep M α cfl a τ) (x : E) :
    ‖discretePulse M k 1 α θ τ t f x-exactPulse M 1 α θ t x‖ ≤ C*τ^k*(t^(α-k)*‖x‖) := by
  simpa only [Nat.cast_one,add_sub_cancel_right] using h τ t hτ ht hs x

theorem modeRate.velocity (h : modeRate M k 2 α θ cfl a f C) (hτ : 0 < τ) (ht : τ ≤ t)
    (hs : smallStep M α cfl a τ) (x : E) :
    ‖discretePulse M k 2 α θ τ t f x-exactPulse M 2 α θ t x‖ ≤ C*τ^k*(t^(α+1-k)*‖x‖) := by
  have he : α+(↑(2:ℕ):ℝ)-1 = α+1 := by norm_num; ring
  simpa only [he] using h τ t hτ ht hs x

theorem modeRate.derivatives {A : ℕ → ℂ → ℂ}
    (h : ∀ i ∈ range m, modeRate M k (i+2) α θ cfl a (A i) C) (hτ : 0 < τ) (ht : τ ≤ t)
    (hs : smallStep M α cfl a τ) (x : ℕ → E) :
    ‖(∑ i ∈ range m, discretePulse M k (i+2) α θ τ t (A i) (x i)) -
      (∑ i ∈ range m, exactPulse M (i+2) α θ t (x i))‖ ≤
      C*τ^k*(∑ i ∈ range m, t^(α+(i:ℝ)+1-k)*‖x i‖) := by
  apply error_sum
  intro i hi
  have he : α+(↑(i+2):ℝ)-1 = α+i+1 := by push_cast; ring
  simpa only [he] using h i hi τ t hτ ht hs (x i)

#print axioms modeRate.derivatives

end NonLocalLib.Application.H9Continue
