module

public import NonLocalLib.Kernel.CrackDirections
public import NonLocalLib.Kernel.SliceRadialMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Positive radial mass supplies a compact set of active bonds -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FractureScale
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U A : Set (Body d)} {w : Body d → ℝ}
variable {f J : ℝ → ℝ} {a b ε M c K R C : ℝ}


theorem some_active [NeZero d] (hp : 0 < radialMass d J)
    (hn : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ J t) :
    ∃ c > (0:ℝ), 0 < volume (active d J c) := by
  by_contra! h
  have ha (n : ℕ) : ∀ᵐ ξ : Body d, ξ ∉ active d J (1/((n:ℝ)+1)) := by
    rw [ae_iff]
    simpa using le_antisymm (h (1/((n:ℝ)+1)) (by positivity)) bot_le
  have hz : (∫ ξ : Body d, quotient J ‖ξ‖ * ‖ξ‖^2) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_all_iff.mpr ha] with ξ hx
    by_cases hξ : ξ = 0
    · simp [hξ]
    have ht := norm_pos_iff.mpr hξ
    by_cases hs : ‖ξ‖ < 1
    · have hj : J ‖ξ‖ = 0 := by
        refine le_antisymm (le_of_not_gt ?_) (hn _ ⟨ht.le,hs⟩)
        intro hj
        obtain ⟨n,hₙ⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hj)).exists
        exact hx n ⟨⟨ht,hs⟩,le_of_lt hₙ⟩
      simp [quotient,hj]
    simp [quotient,hs]
  rw [quotient_trace] at hz
  have h₁ : 0 < volume.real (ball (0:Body d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  exact (show 0 < (d:ℝ) * volume.real (ball (0:Body d) 1) * radialMass d J
    by have := NeZero.pos d; positivity).ne hz.symm

theorem active_core [NeZero d] (hp : 0 < radialMass d J) (hj : Measurable J)
    (hn : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ J t) :
    ∃ c > (0:ℝ), ∃ A ⊆ active d J c, IsCompact A ∧ 0 < volume A := by
  obtain ⟨c,hc,hs⟩ := some_active hp hn
  exact ⟨c,hc,(active_meas hj c).exists_lt_isCompact_of_ne_top active_finite hs⟩

#print axioms some_active
#print axioms active_core
end NonLocalLib.Kernel.FractureScale
