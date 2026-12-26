module

public import NonLocalLib.Application.F4InteriorPositive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, one-step changes of the negative tail

If a lower barrier increases by d and remains below u in the smaller
ball, the new negative values differ by at most d outside a fixed
neighborhood of the center. The exact radial integral quantifies the
loss, uniformly up to order two.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


open NonLocalLib.Kernel NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {a b σ s C T r R t A B m : ℝ} {u v q : Space n → ℝ}
  {x y z : Space n} {Ω : Set (Space n)}

variable {m' d : ℝ}

def far (σ r : ℝ) (z : X) := if ‖z‖ ≤ r then 0 else weight σ z

def P (n : ℕ) (s : ℝ) := (n:ℝ) * V n * 2/s

theorem P_pos (n : ℕ) [NeZero n] (hs : 0 < s) : 0 < P n s := by
  have hn := NeZero.pos n
  have hv := V_pos n
  unfold P
  positivity

theorem far_cost [NeZero n] (hs : 0 < s) (hσ : σ ∈ Ico s 2) (hr : 0 < r) :
    Integrable (far σ r : X → ℝ) ∧
    (2-σ)*(∫ z : X, far σ r z) ≤ P n s * r^(-σ) := by
  have he : (far σ r : X → ℝ) = bill σ 0 r := by
    ext z
    unfold far bill
    split <;> simp
  obtain ⟨hi,hh⟩ := bill_integral (n := n) (p := 0) (hs.trans_le hσ.1) hσ.2 hr
  rw [he]
  refine ⟨hi,?_⟩
  have hv := V_pos n
  have hσ' := hs.trans_le hσ.1
  have h : (2-σ)/σ ≤ 2/s := by
    rw [div_le_div_iff₀ hσ' hs]
    nlinarith [hσ.1]
  rw [hh,P,zero_mul,zero_add]
  convert mul_le_mul_of_nonneg_right h (show 0 ≤ (n:ℝ)*V n*r^(-σ) by positivity) using 1 <;>
    ring

def liftBy (u : X → ℝ) (m : ℝ) (z : X) := u z - m

theorem lift_meas (hu : Measurable u) (m : ℝ) : Measurable (liftBy u m) :=
  hu.sub measurable_const

theorem debt_increase (hm : m' ≤ m+d) (hd : 0 ≤ d)
    (hnew : ∀ z ∈ closedBall x r, m' ≤ u z) (σ : ℝ) (z : X) :
    debt σ (liftBy u m') x z ≤ debt σ (liftBy u m) x z + d*far σ r z := by
  have hw := weight_nonneg σ z
  rw [debt,debt,far,liftBy,liftBy]
  split
  next hz =>
    have h := hnew (x+z) (by simpa using hz)
    rw [max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr h)),mul_zero,mul_zero,add_zero]
    exact mul_nonneg hw (le_max_right _ _)
  rw [mul_comm d,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hw
  refine max_le ?_ (add_nonneg (le_max_right _ _) hd)
  linarith [le_max_left (-(u (x+z)-m)) 0]

theorem Drain.increase [NeZero n] (h : Drain σ (liftBy u m) x T) (hu : Measurable u)
    (hs : 0 < s) (hσ : σ ∈ Ico s 2) (hr : 0 < r)
    (hm : m' ≤ m+d) (hd : 0 ≤ d) (hnew : ∀ z ∈ closedBall x r, m' ≤ u z) :
    Drain σ (liftBy u m') x (T+d*P n s*r^(-σ)) := by
  obtain ⟨hi,hb⟩ := far_cost (n := n) hs hσ hr
  have hsum := h.finite.fun_add (hi.const_mul d)
  have hk := debt_increase hm hd hnew σ
  have hi' : Integrable (debt σ (liftBy u m') x) := by
    refine hsum.mono' (debt_meas _ (lift_meas hu m') _).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (debt_nonneg _ _ _ _)]
    exact hk z
  have hh := integral_mono hi' hsum hk
  rw [integral_add h.finite (hi.const_mul d),integral_const_mul] at hh
  refine ⟨hi',?_⟩
  linarith [h.bound,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hσ.2.le),
    mul_le_mul_of_nonneg_left hb hd]

theorem drain_zero (h : ∀ z, 0 ≤ u z) (σ : ℝ) (x : X) : Drain σ u x 0 := by
  have he : debt σ u x = fun _ => 0 := by
    ext z
    rw [debt,max_eq_right (neg_nonpos.mpr (h _)),mul_zero]
  constructor <;> rw [he] <;> simp

#print axioms Drain.increase

end NonLocalLib.Application.F4.Weak
