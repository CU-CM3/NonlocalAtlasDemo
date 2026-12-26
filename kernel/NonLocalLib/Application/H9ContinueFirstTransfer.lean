module

public import NonLocalLib.Application.H9ContinueWeakScheme
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · The step function at degree zero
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

theorem sampled_step (D : ℝ → E) (t : ℝ) :
    (fun r => positivePower 1 (t-r) • D r) = (Iic t).indicator D := by
  funext r
  by_cases h : r ≤ t
  · rw [indicator_of_mem (show r ∈ Iic t from h)]
    simp [positivePower,sub_nonneg.mpr h]
  rw [indicator_of_notMem (show r ∉ Iic t from h)]
  simp [positivePower,show ¬ 0 ≤ t-r from mt sub_nonneg.mp h]

theorem first_tail_at (D : ℝ → E) (ht : t ≤ T) :
    taylorTail D 1 t = ∫ s in Ioo 0 T, positivePower 1 (t-s) • D s := by
  rw [taylor_integral D 0]
  simp only [divided,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_smul]
  rw [sampled_step,setIntegral_indicator measurableSet_Iic]
  rcases ht.eq_or_lt with rfl | ht
  · rw [inter_eq_self_of_subset_left (show Ioo 0 t ⊆ Iic t from fun _ h => h.2.le)]
  have he : Ioo 0 T ∩ Iic t = Ioc 0 t := by
    ext s
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_lt ht⟩,h.2⟩⟩
  rw [he,integral_Ioc_eq_integral_Ioo]

theorem first_weight (hD : IntegrableOn D (Ioo 0 T)) (t : ℝ) :
    IntegrableOn (fun s => positivePower 1 (t-s) • D s) (Ioo 0 T) := by
  rw [sampled_step]
  exact Integrable.indicator hD measurableSet_Iic

theorem first_integrable (B : ℕ → E →L[ℂ] E) (n : ℕ) (τ : ℝ)
    (hD : IntegrableOn D (Ioo 0 T)) :
    IntegrableOn (fun s => lagResponse B 1 n τ (T-s) (D s)) (Ioo 0 T) := by
  simp only [lag_apply]
  apply integrable_finsetSum
  intro i _
  exact (B i).integrable_comp (first_weight hD _)

variable [CompleteSpace E]

theorem first_exchange (B : ℕ → E →L[ℂ] E) (hτ : 0 < τ)
    (hD : IntegrableOn D (Ioo 0 (n*τ))) :
    transfer B (fun j => taylorTail D 1 (j*τ)) n =
      ∫ s in Ioo 0 (n*τ), lagResponse B 1 n τ (n*τ-s) (D s) := by
  simp only [lag_apply]
  rw [integral_finsetSum,transfer,← sum_range_reflect
    (fun j => B (n-j) (taylorTail D 1 (j*τ))) (n+1)]
  · apply sum_congr rfl
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have hlt : ((n-i:ℕ):ℝ)*τ ≤ n*τ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n i)) hτ.le
    rw [Nat.add_sub_cancel,Nat.sub_sub_self hi',first_tail_at D hlt,Nat.cast_sub hi',sub_mul,
      ContinuousLinearMap.integral_comp_comm (B i) (first_weight hD _)]
  · intro i _
    exact (B i).integrable_comp (first_weight hD _)

#print axioms first_exchange

end NonLocalLib.Application.H9Continue
