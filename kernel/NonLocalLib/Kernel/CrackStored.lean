module

public import NonLocalLib.Kernel.CrackZeroWeight
public import NonLocalLib.Kernel.CrackFree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Scalar material energy on the complete L² state space -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FractureScale
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U A : Set (Body d)} {w : Body d → ℝ}
variable {f J : ℝ → ℝ} {a b ε M c K R C : ℝ}


def stored (U : Set (Body d)) (J f : ℝ → ℝ) (ε : ℝ) (u : SliceField U ℝ) :=
  ((transverse d).potential U 1 J f ε (zeroOutside u)).toReal

theorem stored_exact (hb : Bornology.IsBounded U) (H : Potential f a b)
    (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ∈ Icc 0 K) (he : 0 < ε) (u : SliceField U ℝ) :
    ENNReal.ofReal (stored U J f ε u) =
      (transverse d).potential U 1 J f ε (zeroOutside u) := by
  apply ENNReal.ofReal_toReal
  have ht : (∫⁻ _x in U, ∫⁻ _ξ in ball (0:Body d) 1, ENNReal.ofReal (K/ε*b)) < ∞ := by
    have hu := hb.measure_lt_top (μ := volume)
    simp only [lintegral_const,Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top) hu
  apply ne_of_lt
  refine lt_of_le_of_lt ?_ ht
  apply lintegral_mono
  intro x
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
  rw [mem_ball,dist_zero_right] at hξ
  have hh := hJ ‖ξ‖ ⟨norm_nonneg _,hξ⟩
  apply ENNReal.ofReal_le_ofReal
  rw [one_mul]
  exact mul_le_mul (div_le_div_of_nonneg_right hh.2 he.le) (H.le (by positivity))
    (H.nonneg (by positivity)) (div_nonneg (hh.1.trans hh.2) he.le)

theorem actual_energy (hb : Bornology.IsBounded U)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ∈ Icc 0 K) (he : 0 < ε) (u : SliceField U ℝ) :
    ENNReal.ofReal (stored U J f ε u) =
      (transverse d).potential U 1 J f ε (zeroOutside u) := by
  have hh := stored_exact hb (extended hc hf ha hr ht) hJ he u
  unfold stored at *
  rwa [(transverse d).potential_extend he] at hh

#print axioms stored_exact
#print axioms actual_energy
end NonLocalLib.Kernel.FractureScale
