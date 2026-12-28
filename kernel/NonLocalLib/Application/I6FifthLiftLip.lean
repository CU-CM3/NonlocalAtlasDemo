module

public import NonLocalLib.Application.I6FifthRealTrace
public import NonLocalLib.Application.I6FifthLipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lipschitz data with their literal boundary values in the completed space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

namespace Strips
variable {τ : Measure (Plane d)} [IsFiniteMeasure τ] {L : ℝ} (S : Strips T τ L)
    {k : ℝ≥0} {g : Plane d → ℝ}

theorem lift_lipschitz (hg : LipschitzWith k g) :
    ∃ w : HOne T, values T w = readField T hg.continuous ∧
      S.trace w = S.read hg.continuous := by
  let δ (n : ℕ) := (1/2:ℝ)^n
  have hd : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  choose f hf hh using fun n => approximate_lip hg (show 0 < δ n by unfold δ; positivity)
  have hv : Tendsto (fun n => values T (joined T (f n))) atTop
      (𝓝 (readField T hg.continuous)) := by
    apply l2_uniform hd
    intro n
    change ∀ᵐ x ∂baseVol T, dist (readField T (f n).cont x)
      (readField T hg.continuous x) ≤ δ n
    filter_upwards [read_ae T (f n).cont,read_ae T hg.continuous] with x hn hw
    rw [hn,hw]
    exact hf n x
  have hs : Tendsto (fun n => S.trace (joined T (f n))) atTop
      (𝓝 (S.read hg.continuous)) := by
    apply l2_uniform hd
    intro n
    rw [S.trace_smooth]
    filter_upwards [S.read_eq (f n).cont,S.read_eq hg.continuous] with x hn hw
    rw [hn,hw]
    exact hf n x
  let C := (baseVol T).real univ * (k:ℝ)^2
  have hb (n : ℕ) : ‖joined T (f n)‖^2 ≤ ‖values T (joined T (f n))‖^2 + C := by
    rw [ordinary_norm]
    apply add_le_add le_rfl
    change ‖readField T (f n).cgrad‖^2 ≤ _
    rw [norm_sq_int]
    apply (integral_mono_ae (l2_sq _) (integrable_const ((k:ℝ)^2)) ?_).trans_eq
    · rw [integral_const,smul_eq_mul]
    filter_upwards [read_ae T (f n).cgrad] with x hx
    rw [hx]
    exact pow_le_pow_left₀ (norm_nonneg _) (hh n x) 2
  obtain ⟨w,hw,ht,_⟩ := pair_limit (values T) S.trace (value_injective T) hb
    ((hv.norm.pow 2).add_const C) hv hs
  exact ⟨w,hw,ht⟩

#print axioms lift_lipschitz

end Strips

end NonLocalLib.Application.I6.Graded.Fifth
