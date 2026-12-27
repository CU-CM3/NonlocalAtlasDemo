module

public import NonLocalLib.Application.C9ScalePartial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identify the limit multiplier from the scalar series
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Scale
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


def base (ξ : X) := (1+freqSq ξ)⁻¹
def ratio (a : ℝ) (ξ : X) : ℂ := ((1-base ξ)^a : ℝ)

theorem freq_ne {ξ : X} (hξ : ξ ≠ 0) : 0 < freqSq ξ := by
  have h := norm_pos_iff.mpr hξ
  unfold freqSq
  positivity

theorem base_pos (ξ : X) : 0 < base ξ := by
  unfold base freqSq
  positivity

theorem base_lt {ξ : X} (hξ : ξ ≠ 0) : base ξ < 1 :=
  inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (freq_ne hξ))

theorem depth_mask (ξ : X) (i : ℕ) : mask (depth i) ξ = base ξ ^ (i+1) := by
  have h : 0 < 1+freqSq ξ := by unfold freqSq; positivity
  rw [mask,depth,base,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.rpow_neg h.le,inv_pow,← Nat.cast_add_one,Real.rpow_natCast]

theorem term_ae (a : ℝ) (U : Field n) (i : ℕ) :
    ∀ᵐ ξ, trans n (term a U i) ξ = (↑(coeff a i * base ξ ^ (i+1)) : ℂ) * trans n U ξ := by
  rw [term,map_smul]
  filter_upwards [Lp.coeFn_smul (coeff a i) (trans n (J n (depth i) U)),
    (bessel_symbol (depth_pos i).le).apply U] with ξ h1 h2
  rw [h1,Pi.smul_apply,Complex.real_smul,J,h2,bessel,depth_mask,Complex.ofReal_mul,mul_assoc]

theorem partial_ae (a : ℝ) (U : Field n) (k : ℕ) :
    ∀ᵐ ξ, trans n (partialOp a U k) ξ =
      trans n U ξ - (↑(∑ i ∈ Finset.range k, coeff a i * base ξ ^ (i+1)) : ℂ) * trans n U ξ := by
  rw [partialOp,map_sub,map_sum]
  filter_upwards [Lp.coeFn_sub (trans n U) (∑ i ∈ Finset.range k, trans n (term a U i)),
    Lp.coeFn_fun_finsetSum (Finset.range k) (fun i => trans n (term a U i)),
    ae_all_iff.mpr (term_ae a U)] with ξ h1 h2 h
  rw [h1,Pi.sub_apply,h2,Complex.ofReal_sum,Finset.sum_mul]
  simp only [h]

theorem residual_ae [NeZero n] (ha : 0 ≤ a) (hl : a ≤ 1) (U : Field n) :
    ∀ᵐ ξ, trans n (residual a U) ξ = ratio a ξ * trans n U ξ := by
  have h := (trans n).continuous.continuousAt.tendsto.comp (partial_limit ha hl U)
  obtain ⟨σ,hσ,he⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  filter_upwards [nonzero,he,ae_all_iff.mpr (partial_ae a U)] with ξ hx hu hv
  have hm := (expansion a (base_pos ξ).le (base_lt hx)).tendsto_sum_nat
  have hm' := (Complex.continuous_ofReal.continuousAt.tendsto.comp hm).mul_const (trans n U ξ)
  have h0 := (hm'.const_sub (trans n U ξ)).comp hσ.tendsto_atTop
  have hy := tendsto_nhds_unique (hu.congr' (Eventually.of_forall fun i => hv (σ i))) h0
  refine hy.trans ?_
  rw [ratio,Complex.ofReal_sub,Complex.ofReal_one]
  ring

end NonLocalLib.Application.C9.Scale
