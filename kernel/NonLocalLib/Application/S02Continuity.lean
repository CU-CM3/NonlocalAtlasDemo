module

public import NonLocalLib.Application.S02PowerKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# S02, Proposition 6 · continuity at the critical mass

Both the convolution and the steady equation refer to the actual truncated
power density. We permit the equation to hold only almost everywhere.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S02.Interface
open MeasureTheory Set Real Filter Topology NonLocalLib.Kernel.Smoothing
open NonLocalLib.Kernel.DoubleWell

theorem cubic_onto {a : ℝ} (ha : 0 ≤ a) (y : ℝ) : ∃ t : ℝ, t ^ 3 + a * t = y := by
  let p (x : ℝ) := x ^ 3 + a * x
  let w := |y| + 1
  have h1 : 1 ≤ w := by unfold w; linarith [abs_nonneg y]
  have hw : 0 < w := by linarith
  have lower : w ≤ w ^ 3 := by
    nlinarith [mul_nonneg hw.le (show 0 ≤ w^2 - 1 by nlinarith)]
  have hp : Continuous p := by unfold p; fun_prop
  have h : y ∈ Icc (p (-w)) (p w) := by
    have hl : |y| ≤ w := by unfold w; linarith
    unfold p
    constructor <;> nlinarith [mul_nonneg ha hw.le, le_abs_self y, neg_le_abs y]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show -w ≤ w by linarith) hp.continuousOn h
  exact ⟨x,hx⟩

theorem cubic_injective {a : ℝ} (ha : 0 ≤ a) :
    Function.Injective (fun t : ℝ => t ^ 3 + a * t) := by
  intro x y h
  change x ^ 3 + a * x = y ^ 3 + a * y at h
  by_contra ne
  have H := modulus ha x y
  rw [h, sub_self, abs_zero, mul_zero] at H
  exact (not_lt.mpr H) (pow_pos (abs_pos.mpr (sub_ne_zero.mpr ne)) 3)

-- claim: S02-proposition-6@1
/-- Proposition 6, pp. 1912–1913. The periodic extension of a bounded
measurable steady solution has a continuous periodic representative.
The actual power kernel is integrable for 0 ≤ α < 1. An almost everywhere
steady identity suffices. Equality in the mass threshold is allowed. -/
theorem continuous_representative {α δ ε B : ℝ} {u : ℝ → ℝ}
    (_ha : 0 ≤ α) (ha' : α < 1) (hd : 0 < δ)
    (hu : AEStronglyMeasurable u volume) (hb : ∀ᵐ y ∂volume, |u y| ≤ B)
    (periodic : Function.Periodic u (2 * π))
    (hm : 1 ≤ ε ^ 2 * (∫ t, density α δ t))
    (he : ∀ᵐ x ∂volume, steady (density α δ) u ε x) :
    ∃ v : ℝ → ℝ, Continuous v ∧ Function.Periodic v (2 * π) ∧ u =ᵐ[volume] v := by
  let k := density α δ
  let a := ε ^ 2 * (∫ s, k s) - 1
  have ha0 : 0 ≤ a := sub_nonneg.mpr hm
  have hi := density_integrable ha' hd
  have bound : ∀ᵐ y ∂volume, ‖u y‖ ≤ B := by simpa only [Real.norm_eq_abs] using hb
  let F := fun x => ε ^ 2 * NonLocalLib.Kernel.Smoothing.average k u x
  have hc : Continuous F := continuous_const.mul
    (continuous_average hi (density_continuous _ _) hu bound)
  choose root hroot using cubic_onto ha0
  let v := fun x => root (F x)
  have hv (x : ℝ) : v x ^ 3 + a * v x = F x := hroot _
  refine ⟨v,continuous_of_cubic ha0 v ?_,?_,?_⟩
  · simp_rw [hv]
    exact hc
  · intro x
    apply congrArg root
    unfold F NonLocalLib.Kernel.Smoothing.average
    congr 1
    apply integral_congr_ae
    exact .of_forall fun s => by
      change k s * u (x + 2*π + s) = k s * u (x+s)
      rw [add_right_comm x (2 * π) s, periodic (x + s)]
  · filter_upwards [he] with x hx
    exact cubic_injective ha0 ((physical hi hu bound x hx).trans (hv x).symm)

#print axioms continuous_representative

end NonLocalLib.Application.S02.Interface
