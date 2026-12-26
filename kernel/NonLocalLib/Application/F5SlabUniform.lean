module

public import NonLocalLib.Application.F5SlabFactor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, uniform area control and pointwise height recovery
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

theorem uniform_ratio (n : ℕ) [NeZero n] :
    ∃ d > (0:ℝ), ∃ η > (0:ℝ),
      (∀ e : Space n, ‖e‖ = 1 → 4*(factor n^2+factor n)*η = flatCost e) ∧
      ∀ ⦃b : OrthonormalBasis (Fin n) ℝ (Space n)⦄ ⦃E : Set (Space n)⦄
        ⦃x e : Space n⦄ ⦃ε : ℝ⦄ (m : Approx b (ball 0 1) E),
        MeasurableSet E → Representative (ball 0 1) E → ‖e‖ = 1 →
        UnitBand E e ε → ε ≤ d → ‖x‖ ≤ 51/100 → x ∈ frontier E →
        m.ratioArea x (9/20) ≤ flatCost e + η := by
  let u : Space n := EuclideanSpace.single ⟨0,NeZero.pos n⟩ 1
  have hu : ‖u‖ = 1 := by simp [u]
  have hp := zero_lt_one.trans_le (factor_lower n)
  let η := flatCost u/(4*(factor n^2+factor n))
  have hη : 0 < η := div_pos (flat_positive hu) (by positivity)
  obtain ⟨δ,hd,hh⟩ := flat_threshold (n:=n) hη
  refine ⟨δ/5,div_pos hd.1 (by norm_num),η,hη,?_,?_⟩
  · intro e he
    rw [flatCost_eq he hu]
    exact mul_div_cancel₀ _ (by positivity)
  intro b E x e ε m he hrep he' h hε hz hz'
  have hb := hrep _ (small_overlap hz (mem_closedBall_self (by norm_num))) hz'
  have hv := hh m he he' (by norm_num) (small_overlap hz) hb
    (h.center hz hz' (by linarith [hd.1]))
  linarith [(abs_le.mp hv).2]

theorem lower_at_point [NeZero n] (m : Approx b (ball 0 1) E)
    (he : MeasurableSet E) (hrep : Representative (ball 0 1) E)
    (h₀ : (0:X) ∈ frontier E) (hu : ‖e‖ = 1) (hband : UnitBand E e ε)
    (hx : x ∈ frontier E) (hz : z ∈ frontier E)
    (hn : ‖x‖ ≤ 51/100) (hd : dist z x ≤ 27/100) (hz' : ‖z‖ ≤ 27/100)
    (hη : 4*(factor n^2+factor n)*η = flatCost e)
    (h₁ : m.ratioArea x (9/20) ≤ flatCost e + η)
    (h₂ : m.ratioArea z (9/20) ≤ flatCost e + η) :
    improvement n * ε ≤ planeHeight e ε x := by
  have hh := transfer_one m he hrep h₀ hu hband hx hz hn hd h₁
  have hh' := transfer_one m he hrep h₀ hu hband hz h₀ (by linarith)
    (by rwa [dist_zero_left]) h₂
  rw [show planeHeight e ε 0 = ε by simp [planeHeight]] at hh'
  exact chain_gain n (flat_positive hu) hη hh hh'

#print axioms uniform_ratio
#print axioms lower_at_point

end NonLocalLib.Application.F5.ClassicalArea
