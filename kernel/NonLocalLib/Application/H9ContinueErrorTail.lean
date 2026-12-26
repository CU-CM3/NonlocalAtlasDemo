module

public import NonLocalLib.Application.H9ContinueErrorLagOrder
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# H9 · High-order consistency for the full integral remainder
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

def residual (k : ℕ) (x : E) (D : ℝ → E) (t : ℝ) :=
  positivePower k t • x + taylorTail D k t

def exactResidual (M : Submodule ℂ (E × E)) (m : ℕ) (α θ : ℝ)
    (x : E) (D : ℝ → E) (t : ℝ) :=
  exactPulse M m α θ t x + ∫ s in Ioo 0 t, exactPulse M m α θ (t-s) (D s)

def tailOrder (M : Submodule ℂ (E × E)) (k m : ℕ) (α θ q : ℝ) (cfl : Prop) (a : ℝ)
    (B : ℝ → ℕ → E →L[ℂ] E) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → smallStep M α cfl a τ →
    ∀ n : ℕ, 0 < n → ∀ x : E, ∀ D : ℝ → E,
    IntegrableOn D (Ioo 0 (n*τ)) → IntegrableOn (weighted (n*τ) q D) (Ioo 0 (n*τ)) →
    ‖transfer (B τ) (fun j => residual k x D (j*τ)) n -
      exactResidual M m α θ x D (n*τ)‖ ≤
      C * τ^k * ((n*τ)^q * ‖x‖ + weightedNorm (n*τ) q D)

theorem lag_polynomial (B : ℕ → E →L[ℂ] E) (k n : ℕ) (τ : ℝ) (x : E) :
    transfer B (fun j => positivePower k (j*τ) • x) n =
      lagResponse B k n τ (n*τ) x := by
  have h := lag_apply B k n τ (n*τ) 0 x
  simp only [sub_zero] at h
  rw [h,transfer,← sum_range_reflect (fun j => B (n-j) (positivePower k (j*τ) • x)) (n+1)]
  apply sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self hi',Nat.cast_sub hi',sub_mul]

theorem lag_est_apply {P Q : E →L[ℂ] E} {c : ℝ} (h : ‖P-Q‖ ≤ c) (x : E) :
    ‖P x-Q x‖ ≤ c*‖x‖ :=
  ((P-Q).le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem integral_est {u v : ℝ → E} {c : ℝ}
    (hu : IntegrableOn u (Ioo 0 T))
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo 0 T)))
    (hw : IntegrableOn (weighted T q D) (Ioo 0 T))
    (he : ∀ s ∈ Ioo 0 T, ‖u s-v s‖ ≤ c*(T-s)^q*‖D s‖) :
    ‖(∫ s in Ioo 0 T, u s) - (∫ s in Ioo 0 T, v s)‖ ≤ c * weightedNorm T q D := by
  have hb := Integrable.const_mul hw c
  have ha : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ‖(u-v) s‖ ≤ c * weighted T q D s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [weighted,← mul_assoc]
    exact he s hs
  have hi : Integrable (u-v) (volume.restrict (Ioo 0 T)) :=
    hb.mono' ((Integrable.aestronglyMeasurable hu).sub hv) ha
  have hj : Integrable v (volume.restrict (Ioo 0 T)) := by
    simpa only [sub_sub_cancel] using Integrable.sub hu hi
  rw [← integral_sub hu hj,weightedNorm,← integral_const_mul]
  exact norm_integral_le_of_norm_le hb ha

variable [CompleteSpace E]

theorem lagBound.source {K : ℝ → ℕ → E →L[ℂ] E}
    (h : Stable k α cfl β θ) (hm : sectorial M) (hk : 2 ≤ k)
    (he : lagBound M k m α θ q cfl a K) : tailOrder M k m α θ q cfl a K := by
  obtain ⟨C,hC,hb⟩ := he
  refine ⟨C,hC,fun τ hτ hs n hn x D hD hw => ?_⟩
  have ht : 0 < n*τ := by positivity
  simp only [residual,transfer_add,lag_exchange _ hk hτ hD,lag_polynomial,exactResidual]
  rw [add_sub_add_comm,mul_add,← mul_assoc]
  refine (norm_add_le _ _).trans (add_le_add (lag_est_apply (hb τ hτ hs n _ ht le_rfl) x)
    (integral_est (lag_integrable _ hk n τ hD) (exactPulse_meas h hm hD m) hw ?_))
  exact fun s h => lag_est_apply (hb τ hτ hs n (n*τ-s)
    (sub_pos.mpr h.2) (sub_le_self _ h.1.le)) (D s)

#print axioms lagBound.source

end NonLocalLib.Application.H9Continue
