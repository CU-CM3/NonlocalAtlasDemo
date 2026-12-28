module

public import NonLocalLib.Kernel.SliceMotion
public import NonLocalLib.Kernel.BondCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Linear control of a bounded increment across both strain regimes -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FractureScale
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U A : Set (Body d)} {w : Body d → ℝ}
variable {f J : ℝ → ℝ} {a b ε M c K R C : ℝ}


def gauge (f : ℝ → ℝ) (M L : ℝ) : Prop :=
  0 < L ∧ ∀ z ε r : ℝ, |z| ≤ 2*M → 0 < ε → r ∈ Ioc (0:ℝ) 1 →
    |z| ≤ ε + L * f (z^2/(ε*r))

theorem gauge_exists (H : Potential f a b) :
    ∃ L, gauge f M L := by
  have ha := H.pos
  obtain ⟨Q⟩ := H.cut (half_pos ha) (half_lt_self ha)
  let L := max (a/2)⁻¹ (2*M / f Q.low)
  have hL : 0 < L := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨L,hL,?_⟩
  intro z e r hz he hr
  have h₁ := hr.1
  let t := z^2/(e*r)
  have ht : 0 ≤ t := by unfold t; positivity
  rcases le_total t Q.low with h|h
  · have hq := Q.small _ ht h
    have hx : t ≤ L * f t := by
      calc
        t = (a/2)⁻¹ * ((a-a/2)*t) := by field_simp; ring
        _ ≤ L * f t := mul_le_mul (le_max_left _ _) hq
          (mul_nonneg (by linarith) ht) hL.le
    have hz' : |z| ≤ e + z^2/e := by
      rw [← sub_le_iff_le_add',le_div_iff₀ he]
      nlinarith [sq_nonneg (|z|-e),sq_abs z,mul_nonneg (abs_nonneg z) he.le]
    have hh : z^2/e ≤ t := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_of_le_one_right he.le hr.2)
    exact hz'.trans (add_le_add_right (hh.trans hx) _)
  · have hq := Q.floor
    have hx : 2*M ≤ L * f t := by
      calc
        _ = (2*M / f Q.low)*f Q.low := (div_mul_cancel₀ _ hq.ne').symm
        _ ≤ _ := mul_le_mul (le_max_right _ _) (H.mono Q.positive.le ht h) hq.le hL.le
    exact hz.trans (hx.trans (le_add_of_nonneg_left he.le))

def active (d : ℕ) (J : ℝ → ℝ) (c : ℝ) :=
  {ξ : Body d | ‖ξ‖ ∈ Ioo (0:ℝ) 1 ∧ c ≤ J ‖ξ‖}

theorem active_meas (hj : Measurable J) (c : ℝ) :
    MeasurableSet (active d J c) :=
  (measurableSet_Ioo.preimage measurable_norm).inter
    (measurableSet_le measurable_const (hj.comp measurable_norm))

theorem active_near : active d J c ⊆ ball (0:Body d) 1 := fun ξ hξ => by
  rw [mem_ball,dist_zero_right]; exact hξ.1.2

theorem active_neg (ξ : Body d) : -ξ ∈ active d J c ↔ ξ ∈ active d J c := by
  simp [active]

#print axioms gauge_exists
#print axioms active_meas
#print axioms active_near
#print axioms active_neg
end NonLocalLib.Kernel.FractureScale
