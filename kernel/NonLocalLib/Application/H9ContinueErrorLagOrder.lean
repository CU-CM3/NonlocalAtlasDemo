module

public import NonLocalLib.Application.H9ContinueErrorExchange
public import NonLocalLib.Application.H9ContinueErrorMeasured
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# H9 · A common operator bound for the two compatible-data remainders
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

def weighted (T q : ℝ) (D : ℝ → E) (s : ℝ) := (T-s)^q * ‖D s‖

def weightedNorm (T q : ℝ) (D : ℝ → E) :=
  ∫ s in Ioo 0 T, weighted T q D s

omit [NormedSpace ℂ E] in
theorem regular_weight (ht : 0 < T) (hq : q ≤ 0)
    (hd : AEStronglyMeasurable D (volume.restrict (Ioo 0 T)))
    (hi : IntegrableOn (weighted T q D) (Ioo 0 T)) :
    IntegrableOn D (Ioo 0 T) := by
  refine (Integrable.const_mul hi (T^q)⁻¹).mono' hd ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [weighted,le_inv_mul_iff₀ (Real.rpow_pos_of_pos ht q)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2) (sub_le_self _ hs.1.le) hq)
    (norm_nonneg _)

omit [NormedSpace ℂ E] in
theorem weighted_nonneg (T q : ℝ) (D : ℝ → E) : 0 ≤ weightedNorm T q D :=
  integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioo).mono (fun _ h =>
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr h.2.le) q) (norm_nonneg _)))

theorem derivative_identity (M : Submodule ℂ (E × E)) (hk : 2 ≤ k) (α : ℝ) :
    derivativeMode M k α = continuousMode M (k-1) α := by
  funext z
  rw [derivativeMode,continuousMode,continuousMode,smul_smul]
  rcases eq_or_ne z 0 with rfl|hz
  · rw [zero_mul,inv_zero,zero_pow (by omega)]
  have he : (z⁻¹)^k = z⁻¹ * (z⁻¹)^(k-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [he,mul_inv_cancel_left₀ hz]

def lagBound (M : Submodule ℂ (E × E)) (k m : ℕ) (α θ q : ℝ) (cfl : Prop) (a : ℝ)
    (B : ℝ → ℕ → E →L[ℂ] E) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → smallStep M α cfl a τ →
    ∀ n : ℕ, ∀ T : ℝ, 0 < T → T ≤ n*τ →
      ‖lagResponse (B τ) k n τ T - exactPulse M m α θ T‖ ≤ C * τ^k * T^q

variable [CompleteSpace E]

theorem lag_bound_sub (h : Stable k α cfl β θ) (hm : sectorial M) (ha : 0 ≤ a) (hb : a < β)
    (hα : α < 1) :
    lagBound M k k α θ (α-1) cfl a (fun τ => discreteResponse M k τ α) := by
  obtain ⟨C,hC,he⟩ := pulse_order h hm ha hb hα
  refine ⟨C,hC,fun τ hτ hs n T hT hn => ?_⟩
  rw [lag_sub h hm hb hs hτ hT hn]
  exact he _ _ _ hτ hT hs (offset_range hτ hT)

theorem lag_bound_wave (h : Stable k α cfl β θ) (hm : sectorial M) (ha : 0 ≤ a) (hb : a < β)
    (hk : 2 ≤ k) (hα : α < 2) :
    lagBound M k (k-1) α θ (α-2) cfl a (fun τ => waveResponse M k τ α) := by
  obtain ⟨C,hC,he⟩ := wave_pulse_order h hm ha hb hα
  refine ⟨C,hC,fun τ hτ hs n T hT hn => ?_⟩
  rw [lag_wave h hm hb hs hτ hT hn,exactPulse,← derivative_identity M hk α]
  exact he _ _ _ hτ hT hs (offset_range hτ hT)

theorem exactPulse_meas (h : Stable k α cfl β θ) (hm : sectorial M)
    (hD : IntegrableOn D (Ioo 0 T)) (m : ℕ) :
    AEStronglyMeasurable (fun s => exactPulse M m α θ (T-s) (D s))
      (volume.restrict (Ioo 0 T)) :=
  (show Continuous (fun p : (E →L[ℂ] E) × E => p.1 p.2) from
    continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    ((measured_contour (Real.pi_div_two_pos.trans h.angle) (exact_cont h hm m) T).prodMk
      hD.aestronglyMeasurable)

#print axioms lag_bound_wave
#print axioms exactPulse_meas

end NonLocalLib.Application.H9Continue
