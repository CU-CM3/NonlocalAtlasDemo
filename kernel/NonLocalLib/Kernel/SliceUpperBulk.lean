module

public import NonLocalLib.Kernel.SliceUpperRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Squared increments are bounded by the local bulk budget -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric

open scoped ENNReal RealInnerProductSpace

variable {f : ℝ → ℝ} {a b h x A B : ℝ} {D : Set ℝ} {u : ℝ → ℝ}
variable {R : Derivative D u}


theorem interval_cauchy (g : ScalarField) (x : ℝ) (hh : 0 < h) :
    (∫ t in Ioc x (x+h), g t)^2 / h ≤ ∫ t in Ioc x (x+h), (g t)^2 := by
  let I := Ioc x (x+h)
  let m := (∫ t in I, g t)/h
  have h₀ : x ≤ x+h := by linarith
  have h₁ : IntegrableOn (⇑g) I := (density_interval g x (x+h)).1
  have h₂ : IntegrableOn (fun t => (g t)^2) I := (Lp.memLp g).integrable_sq.integrableOn
  have h₃ : IntegrableOn (fun _ : ℝ => m^2) I := integrableOn_const measure_Ioc_lt_top.ne
  have hs : (∫ t in I, 2*m*g t) ≤ ∫ t in I, (g t)^2 + m^2 :=
    integral_mono (h₁.const_mul (2*m)) (h₂.add h₃)
      (fun t => by nlinarith [sq_nonneg (g t-m)])
  rw [integral_const_mul,integral_add h₂ h₃,setIntegral_const,smul_eq_mul] at hs
  have hm : volume.real I = h := by
    simp [I,Real.volume_real_Ioc,hh.le]
  rw [hm] at hs
  have he : (∫ t in I, g t) = m*h := (div_mul_cancel₀ _ hh.ne').symm
  change (∫ t in I, g t)^2 / h ≤ _
  rw [he,div_le_iff₀ hh]
  rw [he] at hs
  have hk : m^2*h ≤ ∫ t in I, (g t)^2 := by linarith
  rw [mul_pow,sq h,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk hh.le

def meanBulk (G : ℝ → ℝ) (h x : ℝ) := ∫ t in Ioc x (x+h), G t

def areaDensity (R : Derivative D u) : ℝ → ℝ := D.indicator (fun t => (R.g t)^2)

theorem density_nonneg (R : Derivative D u) (s : ℝ) : 0 ≤ areaDensity R s :=
  indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem regular_rate (R : Derivative D u) (hD : IsOpen D) (hu : IntegrableOn u D)
    (hh : 0 < h) (ha : 0 < a) (hf : ∀ r ≥ 0, f r ≤ a*r) :
    ∀ᵐ x ∂volume, Icc x (x+h) ⊆ smoothSet R →
      rate f h u x ≤ a/h*meanBulk (areaDensity R) h x := by
  filter_upwards [regular_segment R hu hD hh] with x hx hs
  have he : meanBulk (areaDensity R) h x = ∫ t in Ioc x (x+h), (R.g t)^2 := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    exact indicator_of_mem (hs (Ioc_subset_Icc_self ht)).1 _
  rw [rate,hx hs,he]
  refine (div_le_div_of_nonneg_right (hf _ (by positivity)) hh.le).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (interval_cauchy R.g x hh) (by positivity)

#print axioms interval_cauchy
#print axioms density_nonneg
#print axioms regular_rate
end NonLocalLib.Kernel.SliceLimit
