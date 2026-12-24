module

public import NonLocalLib.Application.N19LocalShapes
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The A₂ product for a positive vertical interval, with the constant
computed uniformly up to the singular boundary a = 0. -/

@[expose] public section
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N19.Local
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*} [Fintype ι]
    {u v A c p B D hx hy X Y : ℝ}

variable {α a d : ℝ}

def mean (α a d : ℝ) := (∫ x in a..d, x^α) / (d-a)

lemma identity (α : ℝ) (ha : 0 ≤ a) :
    a ^ (α+1) * a ^ (-α+1) = a^2 := by
  rw [← Real.rpow_add' ha (by linarith),show α+1+(-α+1) = 2 by ring,Real.rpow_two]

lemma product (α : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    (d^(α+1) - a^(α+1)) * (d^(-α+1) - a^(-α+1)) ≤ (d-a)^2 := by
  let s := d^(α+1) * a^(-α+1)
  let t := a^(α+1) * d^(-α+1)
  have hs : 0 ≤ s := by unfold s; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have h : s*t = (a*d)^2 := by
    unfold s t
    rw [mul_mul_mul_comm,mul_comm (d^(α+1)),mul_mul_mul_comm,identity α ha,identity α hd,
      mul_pow]
  have k : 2*(a*d) ≤ s+t := by
    apply le_of_sq_le_sq _ (add_nonneg hs ht)
    nlinarith only [sq_nonneg (s-t),h]
  unfold s t at k
  linarith only [k,identity α ha,identity α hd]

theorem interval (ha : 0 ≤ a) (had : a < d) (hl : -1 < α) (hr : α < 1) :
    mean α a d * mean (-α) a d ≤ (1-α^2)⁻¹ := by
  have x : 0 < α+1 := by linarith
  have y : 0 < -α+1 := by linarith
  have b : 0 < d-a := sub_pos.mpr had
  unfold mean
  rw [integral_rpow (.inl hl),integral_rpow (.inl (by linarith : -1 < -α)),
    show 1-α^2 = (α+1)*(-α+1) by ring]
  field_simp
  linarith only [product α ha (ha.trans had.le)]

structure Scaled (b : ι → H) (l : ι → V) (A c : ℝ) where
  α : ℝ
  a : ℝ
  d : ℝ
  base : 0 ≤ a
  top : a < d
  low : -1 < α
  high : α < 1
  uniform : (1-α^2)⁻¹ ≤ A
  coeff : 0 ≤ c
  direct : ∀ i, ‖l i‖^2 ≤ mean α a d
  dual : ∀ i, ‖b i‖^2 ≤ c^2*mean (-α) a d

variable {b : ι → H} {l : ι → V}

omit [InnerProductSpace ℝ H] [NormedSpace ℝ V] [Fintype ι] in
theorem Scaled.bounds (h : Scaled b l A c) :
    Bounds b l (mean h.α h.a h.d) (mean (-h.α) h.a h.d) A c where
  direct := h.direct
  dual := h.dual
  product := (interval h.base h.top h.low h.high).trans h.uniform
  positive := by
    have x : 0 < h.α + 1 := by linarith only [h.low]
    rw [mean,integral_rpow (.inl h.low)]
    exact div_nonneg (div_nonneg (sub_nonneg.mpr
      (Real.rpow_le_rpow h.base h.top.le x.le)) x.le) (sub_nonneg.mpr h.top.le)
  coeff := h.coeff
  weight := (inv_nonneg.mpr (show 0 ≤ 1-h.α^2 by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.high.le)
      (show 0 ≤ 1+h.α by linarith only [h.low])])).trans h.uniform

end NonLocalLib.Application.N19.Local
