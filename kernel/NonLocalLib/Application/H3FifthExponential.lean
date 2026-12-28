module

public import NonLocalLib.Application.H3FifthMultiplicative
public import Mathlib.Analysis.Calculus.Deriv.Shift

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · A continuous multiplicative time law is exponential
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Kinetic
variable {g : ℝ → ℝ} {κ a y : ℝ} {z : ℂ}

variable {F : ℝ → ℂ}

theorem MultiplicativeTime.derivatives (h : MultiplicativeTime F) :
    ∃ z : ℂ, ∀ t ≥ 0, HasDerivWithinAt F (-z*F t) (Ici 0) t := by
  obtain ⟨a,ha,hn⟩ := h.nonzero
  refine ⟨-((F a - 1) / primitive F a),?_⟩
  intro t ht
  have hd := (((h.primitive_derivative (a+t)).comp_const_add a t).sub (h.primitive_derivative t)).div_const (primitive F a)
  have he (u : ℝ) (hu : 0 ≤ u) :
      F u = (primitive F (a+u)-primitive F u)/primitive F a := by
    rw [h.shift ha hu,mul_comm,mul_div_cancel_right₀ _ hn]
  rw [h.mul a ha.le t ht] at hd
  rw [show - -((F a - 1) / primitive F a)*F t =
      (F a * F t - F t)/primitive F a by ring]
  exact hd.hasDerivWithinAt.congr he (he t ht)

theorem MultiplicativeTime.exponential (h : MultiplicativeTime F) :
    ∃ z : ℂ, ∀ t > 0, F t = Complex.exp (-z*t) := by
  obtain ⟨z,hz⟩ := h.derivatives
  refine ⟨z,fun t ht => ?_⟩
  let W (x : ℝ) := F x * Complex.exp (z*x)
  have hd (x : ℝ) (hx : x ∈ Icc 0 t) : HasDerivWithinAt W 0 (Icc 0 t) x := by
    have hh := (((hasDerivAt_id' x).ofReal_comp.const_mul z).cexp).hasDerivWithinAt
      (s := Ici 0)
    have h₁ := ((hz x hx.1).mul hh).mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self)
    convert h₁ using 1
    simp only [Complex.ofReal_one,mul_one]
    ring
  have hc : W t = 1 := by
    apply eq_of_derivWithin_eq (f := W) (g := Function.const ℝ (1:ℂ))
      (fun x hx => (hd x hx).differentiableWithinAt) (differentiableOn_const _)
      _ _ _ (right_mem_Icc.mpr ht.le)
    · intro x hx
      rw [(hd x (Ico_subset_Icc_self hx)).derivWithin (uniqueDiffOn_Icc ht x
        (Ico_subset_Icc_self hx)),derivWithin_const]
      rfl
    simp [W,h.initial]
  rw [neg_mul,Complex.exp_neg]
  exact eq_inv_of_mul_eq_one_left hc

#print axioms MultiplicativeTime.exponential

end Kinetic

end NonLocalLib.Application.H3Fifth
