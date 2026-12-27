module

public import NonLocalLib.Application.E5ParabolicConversions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative growth of a pressure barrier in the state variable
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Parabolic
open MeasureTheory Filter Topology Set Metric
open Module Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {a b e j s t h k d c p m w l u v A B C D L M K H α β δ κ θ ε q r R : ℝ}
theorem Side.between (h : Side b A e j) (hpq : PowerPair p q)
    (hA : 0 < A) (hb : A ≤ b) (hφ : w ∈ Icc (0:ℝ) 1)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1/2)
    (hv : 0 ≤ v) (hu : 0 ≤ u)
    (h₀ : A*s^q*w ≤ j*(v-e)) (h₁ : j*(u-e) ≤ A*t^q*w) :
    j*(u^p-e^p) - j*(v^p-e^p) ≤ speed p q*gauge p b A*(t-s) := by
  have hL : A*w ∈ Icc (0:ℝ) A :=
    ⟨mul_nonneg hA.le hφ.1,mul_le_of_le_one_right hA.le hφ.2⟩
  have hn : ∀ r ∈ Icc (0:ℝ) (1/2), 0 ≤ e+j*(A*w*r^q) := by
    intro r hr
    have hi := ramp_range hpq.2.1 hL hr
    exact (sub_nonneg.mpr hb).trans (h.level ⟨hi.1,hi.2.trans (by linarith)⟩).1
  refine le_trans (sub_le_sub (h.compare hpq.1 hu (hn t ⟨hs.trans hst,ht⟩) ?_)
    (h.compare hpq.1 (hn s ⟨hs,hst.trans ht⟩) hv ?_))
    (h.increment hpq hA hb hL hs hst ht)
  · rw [add_sub_cancel_left,← mul_assoc j,h.square,one_mul,mul_right_comm A]
    exact h₁
  rw [add_sub_cancel_left,← mul_assoc j,h.square,one_mul,mul_right_comm A]
  exact h₀

end NonLocalLib.Application.E5Parabolic
