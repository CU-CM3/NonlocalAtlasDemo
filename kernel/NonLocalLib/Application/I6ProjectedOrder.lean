module
public import NonLocalLib.Application.I6ProjectedDual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Count the two powers in the projected adjoint route

Use m layers, height Y and N cylinder elements. The adjoint estimate
is required only for loads in the base finite element space.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Mesh
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Base H F} {s Y h K L γ R : ℝ} {M : ℕ}

variable {a c k Q N : ℝ} {n : ℕ}

theorem load_rate (hs : s ∈ Ioo (0:ℝ) 1) (hy : 1 ≤ Y) (hm : 0 < M)
    (ha : 0 < a) (hk : 0 < k) :
    (a/(M:ℝ))^s + c * rate Y s 1 M * (k*(M:ℝ))^(1-s) ≤
      (a^s + c*k^(1-s)) * rate Y s s M := by
  have h := Nat.cast_pos (α := ℝ) |>.mpr hm
  have hY := Real.one_le_rpow hy hs.1.le
  have he : (M:ℝ)^(1-s) = (M:ℝ)/(M:ℝ)^s := by
    rw [Real.rpow_sub h,Real.rpow_one]
  unfold rate
  rw [Real.rpow_one,Real.div_rpow ha.le h.le,Real.mul_rpow hk.le h.le,he,add_mul]
  apply add_le_add
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hY) (by positivity)
  · apply le_of_eq
    field_simp

variable [CompleteSpace H] [CompleteSpace E] [CompleteSpace F]
  {W : Submodule ℝ H} [W.HasOrthogonalProjection] {V : Submodule ℝ E}
  [V.HasOrthogonalProjection] {D : Slab B E s Y}

theorem projected_count (hy : 1 ≤ Y) (hm : 0 < M) (ha : 0 < a) (hk : 0 < k)
    (hc : 0 ≤ c) (hN : 0 < N) (hq : 0 ≤ Q) (count : N ≤ (Q * M)^(n+1))
    (pa : B.Means W (a/M)) (iv : B.Inverse W (k*M)) {x : H}
    (pr : ‖D.J.adjoint x - extension D.J V x‖ ≤ c * rate Y s 1 M * R)
    (du : ∀ p ∈ W, ∀ r : ℝ, B.sob (1-s) p r →
      ∃ v ∈ V, ‖D.J.adjoint p - v‖ ≤ c * rate Y s 1 M * r) (hR : 0 ≤ R) :
    ‖state D.J x - discrete D.J V x‖ ≤
      (a^s+c*k^(1-s))*c*Q^(1+s) * countRate Y (2*s) (1+s) N n * R := by
  have hY := D.height
  have hc' := mul_nonneg hc (rate_nonneg hY M s 1)
  have hv := D.projected_data (by positivity) (by positivity) hc' pa iv du pr
  have ht := mul_le_mul_of_nonneg_right (load_rate (c:=c) D.order hy hm ha hk)
    (mul_nonneg hc' hR)
  apply (hv.trans ht).trans
  have h := by_count hY hm hN hq count (2*s) (show 0 ≤ 1+s by linarith [D.order.1])
  calc
    _ = (a^s+c*k^(1-s))*c * rate Y (2*s) (1+s) M * R := by
      rw [← rate_product hY hm]; ring
    _ ≤ (a^s+c*k^(1-s))*c * (Q^(1+s) * countRate Y (2*s) (1+s) N n) * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) hR
    _ = _ := by ring

#print axioms load_rate
#print axioms projected_count

end NonLocalLib.Application.I6.Graded.Mesh
