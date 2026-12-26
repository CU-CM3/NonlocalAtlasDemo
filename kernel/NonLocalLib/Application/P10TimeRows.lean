module

public import NonLocalLib.Application.P10TimeTails
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Duality for signed integral operators on Lᵖ
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {ε : ℕ → ℝ}
variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} {k : S → S → ℝ}

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]

namespace TimeFilter
variable {Ω : Set X} {T : ℝ} {g : X → ℝ}

variable [IsFiniteMeasure μ]

theorem weak_bounded (h : Bound μ k C) (hp : p ≠ ∞)
    {M : ℝ} (hk : ∀ x y, ‖k x y‖ ≤ M)
    {a : ℕ → Lp ℝ p μ} {L : ℝ} (ha : ∀ n, ‖a n‖ ≤ L)
    (hw : ∀ v : Lp ℝ q μ, Tendsto (fun n => pair μ p q (a n) v) atTop (𝓝 0)) :
    Tendsto (fun n => h.op hp (a n)) atTop (𝓝 0) := by
  have hm (x) : MemLp (k x) q μ := by
    have hmeas : Measurable (k x) := h.measurable.comp (measurable_const.prodMk measurable_id)
    exact MemLp.of_bound hmeas.aestronglyMeasurable M (Eventually.of_forall <| hk x)
  let v (x) : Lp ℝ q μ := (hm x).toLp _
  have hv (x) : ⇑(v x) =ᵐ[μ] k x := (hm x).coeFn_toLp
  let D : Lp ℝ q μ := (memLp_const M).toLp _
  have hd (x) : ‖v x‖ ≤ ‖D‖ := by
    apply Lp.norm_le_norm_of_ae_le
    have he : ⇑D =ᵐ[μ] fun _ => M := (memLp_const M).coeFn_toLp
    filter_upwards [hv x,he] with y hy hy'
    rw [hy,hy']
    exact (hk x y).trans (le_abs_self _)
  have he (n) : ⇑(h.op hp (a n)) =ᵐ[μ] (fun x => pair μ p q (a n) (v x)) := by
    filter_upwards [h.op_apply hp (a n)] with x hx
    rw [hx,pair_eq]
    apply integral_congr_ae
    filter_upwards [hv x] with y hy
    rw [hy,mul_comm]
  have hL : 0 ≤ L := (norm_nonneg _).trans (ha 0)
  apply dominated hp (memLp_const (‖pair μ p q‖ * L * ‖D‖))
  · intro n
    filter_upwards [he n] with x hx
    rw [hx]
    apply ((pair μ p q (a n)).le_opNorm _).trans
    exact mul_le_mul ((pair μ p q).le_of_opNorm_le le_rfl _ |>.trans
      (mul_le_mul_of_nonneg_left (ha n) (norm_nonneg _))) (hd x) (norm_nonneg _) (by positivity)
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact (hw (v x)).congr' (Eventually.of_forall fun n => (hx n).symm)

end TimeFilter
end NonLocalLib.Application.P10.Periodic
