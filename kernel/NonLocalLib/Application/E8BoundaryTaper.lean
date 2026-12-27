module

public import NonLocalLib.Application.E8BoundaryScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise and integral cost for compactly supported Lipschitz cutoffs
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8.Boundary
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ContDiff
open C10 (Space)
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t δ ε K L : ℝ} {k m : ℕ}
local notation "X" => Space n

variable {u f g : Space n → ℝ} {x y v c h : Space n} {Ω S : Set (Space n)}

structure Taper (δ : ℝ) (S : Set X) (f : X → ℝ) : Prop where
  meas : Measurable f
  values : ∀ x, f x ∈ Icc (0:ℝ) 1
  lip : ∀ x y, |f x-f y| ≤ dist x y/δ
  supp : ∀ x, x ∉ S → f x = 0

def mark (S : Set X) : X → ℝ := S.indicator (fun _ => 1)

theorem mark_nn (S : Set X) (x : X) : 0 ≤ mark S x :=
  indicator_nonneg (fun _ _ => one_pos.le) _

theorem mark_int (hm : MeasurableSet S) (hi : volume S ≠ ⊤) :
    Integrable (mark S) ∧ (∫ x, mark S x) = volume.real S := by
  rw [mark,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
  exact ⟨(integrable_indicator_iff hm).mpr (integrableOn_const hi),rfl⟩

def cost (s δ : ℝ) (S : Set X) (z : X × X) := mark S z.1 * taperCost s δ z.2

def shifted (z : X × X) := (z.1+z.2,z.2)

theorem Taper.bound (hf : Taper δ S f) (s : ℝ) (z : X × X) :
    jump s f z ^ 2 ≤ cost s δ S z + cost s δ S (shifted z) := by
  obtain ⟨x,h⟩ := z
  have hv := hf.values (x+h)
  have hv' := hf.values x
  have hdist : dist (x+h) x = ‖h‖ := by rw [dist_eq_norm,add_sub_cancel_left]
  have hh := hf.lip (x+h) x
  rw [hdist] at hh
  have h₁ : |f (x+h)-f x| ≤ min (‖h‖/δ) 1 :=
    le_min hh (abs_le.mpr ⟨by linarith [hv.1,hv'.2],by linarith [hv.2,hv'.1]⟩)
  have h₂ : jump s f (x,h)^2 ≤ taperCost s δ h := by
    rw [jump_sq,taperCost,mul_comm]
    exact mul_le_mul_of_nonneg_left ((sq_abs _).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) h₁ _)) (rpow_nonneg (norm_nonneg _) _)
  change _ ≤ mark S x * taperCost s δ h + mark S (x+h) * taperCost s δ h
  by_cases hx : x ∈ S
  · rw [show mark S x = 1 from indicator_of_mem hx _,one_mul]
    exact h₂.trans (le_add_of_nonneg_right (mul_nonneg (mark_nn _ _) (taper_nn _ _ _)))
  rw [show mark S x = 0 from indicator_of_notMem hx _,zero_mul,zero_add]
  by_cases hh' : x+h ∈ S
  · rwa [show mark S (x+h) = 1 from indicator_of_mem hh' _,one_mul]
  simp [jump,hf.supp _ hx,hf.supp _ hh',mark,hh']

end NonLocalLib.Application.E8.Boundary
