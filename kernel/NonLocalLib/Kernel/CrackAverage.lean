module

public import NonLocalLib.Kernel.CrackMean
public import NonLocalLib.Kernel.CrackDirections
public import NonLocalLib.Kernel.CrackBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A uniform L¹ translation modulus on the scale of the horizon -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FractureScale
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U A : Set (Body d)} {w : Body d → ℝ}
variable {f J : ℝ → ℝ} {a b ε M c K R C : ℝ}


def size (U : Set (Body d)) (J : ℝ → ℝ) (c L R : ℝ) :=
  2 * (volume.real (active d J c) * volume.real U + L/c*R)

theorem size_nonneg (hR : 0 ≤ R) (hc : 0 < c) {L : ℝ} (hL : 0 < L) :
    0 ≤ size U J c L R := by unfold size; positivity

theorem average (hw : Field U w M) (H : Potential f a b)
    {L : ℝ} (hg : gauge f M L) (hj : Measurable J) (hc : 0 < c)
    (he : 0 < ε) (hR : 0 ≤ R)
    (hb : (transverse d).potential U 1 J f ε w ≤ ENNReal.ofReal R) :
    (∫ ξ in active d J c, variation w (ε • ξ)) ≤ size U J c L R * ε := by
  have hb' := (mean_cost hw H hg hc he (active_meas hj c) (Subset.refl _)).trans
    (add_le_add le_rfl (mul_le_mul_right hb _))
  have hl := hg.1
  rw [← ENNReal.ofReal_toReal (active_finite (d := d) (J := J) (c := c)),
    ← ENNReal.ofReal_toReal (hw.bounded.measure_lt_top (μ := volume)).ne,
    ← ENNReal.ofReal_mul he.le,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at hb'
  have hx := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb'
  refine (incoming hw hj).trans ((mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  unfold size
  simp only [measureReal_def]
  ring

theorem on_ball (hw : Field U w M) (hA : IsCompact A) (hp : 0 < volume A)
    (hmean : (∫ ξ in A, variation w (ε • ξ)) ≤ C * ε)
    {v : Body d} (ho : volume.real A/2 ≤ volume.real (meetAt A v)) :
    variation w (ε • v) ≤ 4 * C / volume.real A * ε := by
  have ha : 0 < volume.real A := ENNReal.toReal_pos hp.ne' hA.measure_lt_top.ne
  apply le_of_mul_le_mul_left _ (half_pos ha)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right ho (variation_nonneg w (ε • v))
    _ ≤ _ := mean_short hw hA v
    _ ≤ 2 * (C * ε) := by gcongr
    _ = _ := by field_simp; ring

#print axioms size_nonneg
#print axioms average
#print axioms on_ball
end NonLocalLib.Kernel.FractureScale
