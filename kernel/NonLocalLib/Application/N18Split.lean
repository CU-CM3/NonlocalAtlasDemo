module

public import NonLocalLib.Application.N18Regions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The projected Bochner formula separates the full solution and
its spatial approximation. Combine the range estimates at t₀. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NonLocalLib.Kernel.Resolvent

namespace NonLocalLib.Application.N18Bounds.Spatial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T U P : E →L[ℝ] E} {f : E} {R : First T U P f} {S : Second T U P f}
  {h α β η F C : ℝ}

def part (β : ℝ) (g : ℝ → E) := ∫ t in (0:ℝ)..1, weighted β g t

lemma Comparison.left (D : Comparison R S h α η F C) (hh : 0 < h)
    (hc : 0 ≤ C) (ha : 0 < α) (hb : 0 < β) (hs : h ≤ 1)
    (hi : IntervalIntegrable (weighted β R.difference) volume 0 1) :
    ‖part β R.difference‖ ≤ scale h α * F / β +
      integralFactor h α β (β-α+η) * (C * scale h α * F) := by
  have ht := Real.rpow_pos_of_pos hh (α/β)
  have he := Real.rpow_le_one hh.le hs (div_pos ha hb).le
  have small := low_integral hb ht (g := R.difference) (B := 2*F)
    (fun t b => D.near ⟨b.1,b.2.trans he⟩)
  have h1 : (h^(α/β))^(2*β)/(2*β) * (2*F) = scale h α * F / β := by
    rw [← Real.rpow_mul hh.le, show (α/β)*(2*β) = 2*α by field_simp]
    unfold scale
    field_simp
  rw [h1] at small
  have u := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi
  have l1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
    (u.mono_set (Ioc_subset_Ioc le_rfl he))
  have l2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le he).mpr
    (u.mono_set (Ioc_subset_Ioc ht.le le_rfl))
  rw [part,← intervalIntegral.integral_add_adjacent_intervals l1 l2]
  exact (norm_add_le _ _).trans (add_le_add small (D.range hh hc ha hb hs))

lemma Comparison.right (D : Comparison R S h α η F C) (hh : 0 < h)
    (hc : 0 ≤ C) (hb : β < 1) :
    ‖part (1-β) S.difference‖ ≤ (C * scale h α * F) / (2-2*β) := by
  have p := low_integral (sub_pos.mpr hb) zero_lt_one (g := S.difference)
    (B := C * scale h α * F) (fun _ ht => D.far hh hc ht)
  rw [Real.one_rpow,show 2*(1-β) = 2-2*β by ring,one_div,inv_mul_eq_div] at p
  exact p

def factor (h α β η : ℝ) := if β-α+η = 0 then α/β * Real.log (1/h)
  else 1/(2*(β-α+η))

lemma gap (hh : 0 < h) (ha : 0 < α) (hb : 0 < β) (hs : h ≤ 1)
    (hg : 0 ≤ β-α+η) :
    integralFactor h α β (β-α+η) ≤ factor h α β η := by
  unfold factor
  split
  next e => rw [e,(borderline hh hs ha hb).1]
  next e => exact (borderline hh hs ha hb).2 _ (lt_of_le_of_ne hg (Ne.symm e))

end NonLocalLib.Application.N18Bounds.Spatial
