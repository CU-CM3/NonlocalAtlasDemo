module

public import NonLocalLib.Application.F4HarnackWitness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, a uniform upper-tail budget

The excess above twice the normalization is zero inside the chosen
strict test patch. Outside it the actual solution controls that excess
in the centered jump. The near and far correction has an explicit
integral at all orders.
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

variable {a b σ s C T r R t A B m : ℝ} {u v : Space n → ℝ}
  {x y z : Space n} {Ω : Set (Space n)}

variable {d δ N : ℝ}

def reverseGap (u : X → ℝ) (A : ℝ) := liftBy (-u) (-A)

theorem reverse_at (u : X → ℝ) (A : ℝ) (z : X) : reverseGap u A z = A - u z := by
  unfold reverseGap liftBy
  rw [Pi.neg_apply]
  ring

theorem reverse_lower (hu : Lower a b σ C (-u) (ball (0:X) r)) (A : ℝ) :
    Lower a b σ C (reverseGap u A) (ball 0 r) := hu.lift _

theorem reverse_debt (σ : ℝ) (u : X → ℝ) (A : ℝ) (x z : X) :
    debt σ (reverseGap u A) x z = weight σ z * max (u (x+z)-A) 0 := by
  rw [debt,reverse_at,neg_sub]

def touched (u : X → ℝ) (A d : ℝ) (x : X) (δ : ℝ) := patch u (strictQuad A d x) x δ

theorem Witness.touched_at (h : Witness u A d x) (hδ : 0 < δ) :
    touched u A d x δ x = u x := by simp [touched,patch,hδ,strictQuad,h.equal]

theorem Witness.gap (h : Witness u A d x) (hA : 0 < A)
    (hl : ∀ w ∈ ball x δ, u w ≤ 2*A) (z : X) :
    max (u z-2*A) 0 ≤ touched u A d x δ z - strictQuad A d x z := by
  unfold touched patch
  split
  next hz =>
    rw [sub_self,max_eq_right (sub_nonpos.mpr (hl z hz))]
  have hs : strictQuad A d x z ≤ support A d z := sub_le_self _ (by positivity)
  have hs' := hs.trans (h.below z)
  have hs'' : support A d z ≤ A := (sub_le_self _ (by positivity)).trans h.height
  exact max_le (by linarith) (sub_nonneg.mpr hs')

theorem Witness.delta_low (h : Witness u A d x) (hA : 0 < A)
    (hl : ∀ w ∈ ball x δ, u w ≤ 2*A) (hn : ∀ w, 0 ≤ u w)
    (hδ : δ ∈ Ioc 0 (1/2)) (z : X) :
    max (u (x+z)-2*A) 0 - 10*A*(if ‖z‖ ≤ 1 then ‖z‖^2 else 1) ≤
      delta (touched u A d x δ) x z := by
  rw [delta_eq,h.touched_at hδ.1]
  split
  · have hp := h.gap hA hl (x+z)
    have hm := (le_max_right _ _).trans (h.gap hA hl (x-z))
    have he := h.equal
    rw [strictQuad,support,norm_add_sq_real,add_sub_cancel_left] at hp
    rw [strictQuad,support,norm_sub_sq_real,sub_right_comm x z x,sub_self,zero_sub,norm_neg] at hm
    rw [support] at he
    linarith
  next hz =>
    have hfar : ¬ ‖z‖ < δ := by linarith [hδ.2]
    simp only [touched,patch,dist_eq_norm,add_sub_cancel_left,sub_right_comm x z x,
      sub_self,zero_sub,norm_neg,ite_eq_right hfar]
    have hx := h.low hA
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [hn (x-z)]) (by linarith [hn (x-z),hn (x+z)])

theorem Witness.point_bound (h : Witness u A d x) (hA : 0 < A)
    (hl : ∀ w ∈ ball x δ, u w ≤ 2*A) (hn : ∀ w, 0 ≤ u w)
    (hδ : δ ∈ Ioc 0 (1/2)) (ha : 0 < a) (hab : a ≤ b) (σ : ℝ) (z : X) :
    a * debt σ (reverseGap u (2*A)) x z ≤
      integrand a b σ (touched u A d x δ) x z + 10*A*b*bill σ 1 1 z := by
  have hh := mix_lower ha hab (le_max_right _ _)
    (by split <;> positivity) (h.delta_low hA hl hn hδ z)
  have hq := mul_le_mul_of_nonneg_left hh (weight_nonneg σ z)
  rw [reverse_debt,integrand,bill]
  simp only [one_mul]
  linarith

#print axioms Witness.point_bound

theorem bill_one [NeZero n] (hs : 0 < s) (hσ : σ ∈ Ico s 2) :
    (2-σ) * (∫ z : X, bill σ 1 1 z) ≤ polarCost n s := by
  have h := hs.trans_le hσ.1
  have h' := sub_pos.mpr hσ.2
  have hv := V_pos n
  have hn := NeZero.pos n
  have hc : (2-σ)/σ ≤ 4/s := by
    rw [div_le_div_iff₀ h hs]
    nlinarith [hσ.1]
  rw [(bill_integral h hσ.2 zero_lt_one).2,polarCost,Real.one_rpow,Real.one_rpow,one_mul]
  rw [show (2-σ) * ((n:ℝ)*V n*(1/(2-σ)+1/σ)) =
    (n:ℝ)*V n*(1+(2-σ)/σ) by field_simp]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) (by positivity)

def tailRate (n : ℕ) (a b s : ℝ) := (1+10*b*polarCost n s)/a

theorem tailRate_pos (n : ℕ) [NeZero n] (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    0 < tailRate n a b s := by
  have hp := polarCost_pos n hs
  unfold tailRate
  positivity

theorem Witness.drain [NeZero n] (h : Witness u A d x)
    (hu : Lower a b σ C u (ball (0:X) 2))
    (hv : Lower a b σ C (-u) (ball (0:X) 2))
    (hn : ∀ z, 0 ≤ u z) (ha : 0 < a) (hab : a ≤ b)
    (hs : 0 < s) (hσ : σ ∈ Ico s 2) (hA : 0 < A) (hC : C ≤ A) :
    Drain σ (reverseGap u (2*A)) x (tailRate n a b s * A) := by
  obtain ⟨δ,hδ,hl,hi,hh⟩ := h.test hA hu hv
  have hb := ha.trans_le hab
  have hj := ((bill_integral (n := n) (p := 1)
    (hs.trans_le hσ.1) hσ.2 zero_lt_one).1).const_mul (10*A*b)
  have hsum := hi.fun_add hj
  have hp := h.point_bound hA hl hn hδ ha hab σ
  have hi' : Integrable (debt σ (reverseGap u (2*A)) x) := by
    refine (hsum.div_const a).mono'
      (debt_meas _ (lift_meas hv.meas _) _).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (debt_nonneg _ _ _ _)]
    exact (le_div_iff₀ ha).mpr (by rw [mul_comm]; exact hp z)
  have he := integral_mono (hi'.const_mul a) hsum hp
  rw [integral_const_mul,integral_add hi hj,integral_const_mul] at he
  refine ⟨hi',?_⟩
  unfold extremal at hh
  rw [tailRate,div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hσ.2.le),
    mul_le_mul_of_nonneg_left (bill_one (n := n) hs hσ) (show 0 ≤ 10*A*b by positivity)]

#print axioms Witness.drain

end NonLocalLib.Application.F4.Weak
