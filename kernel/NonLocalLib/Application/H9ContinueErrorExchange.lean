module

public import NonLocalLib.Application.H9ContinueErrorInversion
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# H9 · Exchanging the sampled Taylor integral with discrete convolution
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

theorem positivePower_cont (hk : 2 ≤ k) : Continuous (positivePower k) := by
  have he : positivePower k =
      fun T : ℝ => ((max T 0:ℝ):ℂ)^(k-1) / ((k-1).factorial:ℂ) := by
    funext T
    rw [positivePower]
    split
    next h => rw [max_eq_left h]
    next h => rw [max_eq_right (le_of_not_ge h),ofReal_zero,zero_pow (by omega),zero_div]
  rw [he]
  fun_prop

def taylorTail (D : ℝ → E) (k : ℕ) (t : ℝ) :=
  ∫ s in Ioo 0 t, positivePower k (t-s) • D s

theorem tail_at (hk : 2 ≤ k) (D : ℝ → E) (ht : t ≤ T) :
    taylorTail D k t = ∫ s in Ioo 0 T, positivePower k (t-s) • D s := by
  let H := fun s => positivePower k (t-s) • D s
  have he : (∫ s in Ioo 0 T, (Ioo 0 t).indicator H s) = taylorTail D k t := by
    rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right (Ioo_subset_Ioo le_rfl ht)]
    rfl
  rw [← he]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  by_cases h : s < t
  · exact indicator_of_mem (show s ∈ Ioo 0 t from ⟨hs.1,h⟩) _
  rw [indicator_of_notMem (show s ∉ Ioo 0 t from fun hi => h hi.2)]
  dsimp only
  rw [positivePower]
  rcases (le_of_not_gt h).eq_or_lt with rfl|h'
  · simp [zero_pow (show k-1 ≠ 0 by omega)]
  · rw [ite_eq_right (not_le.mpr (sub_neg.mpr h')),zero_smul]

theorem weight_prod {f : ℝ → ℂ} (hf : Continuous f) (hD : IntegrableOn D (Ioo 0 T)) :
    IntegrableOn (fun s => f s • D s) (Ioo 0 T) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.bdd_smul hD C hf.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono (fun _ h => hC _ (Ioo_subset_Icc_self h)))

theorem lag_apply (B : ℕ → E →L[ℂ] E) (k n : ℕ) (τ T s : ℝ) (y : E) :
    lagResponse B k n τ (T-s) y =
      ∑ i ∈ range (n+1), B i (positivePower k (T-i*τ-s) • y) := by
  change evaluation y (lagResponse B k n τ (T-s)) = _
  simp only [lagResponse,map_sum,map_smul,sub_right_comm T s]
  rfl

theorem lag_integrable (B : ℕ → E →L[ℂ] E) (hk : 2 ≤ k) (n : ℕ) (τ : ℝ)
    (hD : IntegrableOn D (Ioo 0 T)) :
    IntegrableOn (fun s => lagResponse B k n τ (T-s) (D s)) (Ioo 0 T) := by
  simp only [lag_apply]
  apply integrable_finsetSum
  intro i _
  exact (B i).integrable_comp
    (weight_prod ((positivePower_cont hk).comp (continuous_const.sub continuous_id)) hD)

variable [CompleteSpace E]

theorem lag_exchange (B : ℕ → E →L[ℂ] E) (hk : 2 ≤ k) (hτ : 0 < τ)
    (hD : IntegrableOn D (Ioo 0 (n*τ))) :
    transfer B (fun j => taylorTail D k (j*τ)) n =
      ∫ s in Ioo 0 (n*τ), lagResponse B k n τ (n*τ-s) (D s) := by
  simp only [lag_apply]
  rw [integral_finsetSum,transfer,← sum_range_reflect
    (fun j => B (n-j) (taylorTail D k (j*τ))) (n+1)]
  · apply sum_congr rfl
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have hlt : ((n-i:ℕ):ℝ)*τ ≤ n*τ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n i)) hτ.le
    rw [Nat.add_sub_cancel,Nat.sub_sub_self hi',tail_at hk D hlt,Nat.cast_sub hi',sub_mul,
      ContinuousLinearMap.integral_comp_comm]
    exact weight_prod ((positivePower_cont hk).comp (continuous_const.sub continuous_id)) hD
  · intro i _
    exact (B i).integrable_comp
      (weight_prod ((positivePower_cont hk).comp (continuous_const.sub continuous_id)) hD)

#print axioms lag_exchange

end NonLocalLib.Application.H9Continue
