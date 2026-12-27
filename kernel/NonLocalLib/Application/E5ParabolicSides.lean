module

public import NonLocalLib.Application.E5ParabolicPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two oriented gaps in the pressure interval
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {a b e j s t h k d c p m w l u v A B C D L M K H α β δ κ θ ε q r R : ℝ}

def Side (b A e j : ℝ) := (e = b-A ∧ j = 1) ∨ (e = b ∧ j = -1)

def gauge (p b A : ℝ) := b^(p-1) * A

def price (p : ℝ) := 2*(p+1)

theorem gauge_pos (p : ℝ) (hA : 0 < A) (hb : A ≤ b) : 0 < gauge p b A :=
  mul_pos (Real.rpow_pos_of_pos (hA.trans_le hb) _) hA

theorem price_pos (hp : 0 < p) : 0 < price p := by unfold price; positivity

theorem span_upper (hp : 0 < p) (hA : 0 < A) (hb : A ≤ b) :
    b^p - (b-A)^p ≤ price p * gauge p b A := by
  have hb' := hA.trans_le hb
  unfold gauge price
  rcases le_total (b/2) (b-A) with h|h
  · have h₁ := slope_top hp hb' (sub_nonneg.mpr hb)
      (by linarith : b-A ≤ b) le_rfl (.inr h)
    exact h₁.trans (by
      rw [sub_sub_cancel]
      nlinarith only [show 0 ≤ b^(p-1) * A by positivity])
  apply le_trans (sub_le_self _ (Real.rpow_nonneg (sub_nonneg.mpr hb) p))
  have ht : b^p = b^(p-1) * b := by
    rw [Real.rpow_sub_one hb'.ne',div_mul_cancel₀ _ hb'.ne']
  rw [ht]
  have he : b ≤ 2*(p+1)*A := by nlinarith
  apply (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hb'.le (p-1))).trans_eq
  ring

theorem Side.square (h : Side b A e j) : j*j = 1 := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num

theorem Side.gap (h : Side b A e j) (hu : u ∈ Icc (b-A) b) :
    j*(u-e) ∈ Icc (0:ℝ) A := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;> linarith [hu.1,hu.2]

theorem Side.value (h : Side b A e j) (hp : 0 < p) (hb : A ≤ b)
    (hu : u ∈ Icc (b-A) b) :
    j*(u^p-e^p) ∈ Icc (0:ℝ) (b^p-(b-A)^p) := by
  have h₁ := Real.rpow_le_rpow (sub_nonneg.mpr hb) hu.1 hp.le
  have h₂ := Real.rpow_le_rpow ((sub_nonneg.mpr hb).trans hu.1) hu.2 hp.le
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;> linarith

theorem Side.level (h : Side b A e j) (hd : d ∈ Icc (0:ℝ) A) :
    e+j*d ∈ Icc (b-A) b := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;> linarith [hd.1,hd.2]

theorem Side.compare (h : Side b A e j) (hp : 0 < p) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : j*(u-e) ≤ j*(v-e)) : j*(u^p-e^p) ≤ j*(v^p-e^p) := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
  · linarith [Real.rpow_le_rpow hu (by linarith : u ≤ v) hp.le]
  linarith [Real.rpow_le_rpow hv (by linarith : v ≤ u) hp.le]

end NonLocalLib.Application.E5Parabolic
