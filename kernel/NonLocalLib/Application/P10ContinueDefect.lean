module

public import NonLocalLib.Application.P10ContinueSpatial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplication and restriction to the fast variable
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
namespace Coeff
variable {Ω : Set X} {B C : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [IsFiniteMeasure (m.restrict Ω)] (D : Coeff (m.restrict Ω) Y C B)
    (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    (P : Cell X Y) (hp : p ≠ ∞)

local notation "μ" => m.restrict Ω
local notation "U" => Lp C(Y,ℝ) p μ
local notation "V" => Lp ℝ p μ

def atScale (e : ℝ) := D.micro hp (P.phase e) (P.phase_cont e).stronglyMeasurable

omit [FiniteDimensional ℝ X] [m.IsAddHaarMeasure] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] in
theorem loss_comm (e : ℝ) (z : U) :
    D.loss.applyLp (reconstruct μ P e z) =
      reconstruct μ P e (D.slowLoss.applyLp z) := by
  apply Lp.ext
  filter_upwards [D.loss.coe (reconstruct μ P e z),reconstruct_coe μ P e (D.slowLoss.applyLp z),
    reconstruct_coe μ P e z, D.slowLoss.coe z] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  rfl

omit [FiniteDimensional ℝ X] [m.IsAddHaarMeasure] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsFiniteMeasure (m.restrict Ω)] in
theorem medium_comm (e : ℝ) (z : U) :
    (D.fastMedium (P.phase e) (P.phase_cont e).stronglyMeasurable).applyLp (reconstruct μ P e z) =
      reconstruct μ P e (D.medium.applyLp z) := by
  apply Lp.ext
  filter_upwards [(D.fastMedium _ (P.phase_cont e).stronglyMeasurable).coe (reconstruct μ P e z),
    reconstruct_coe μ P e (D.medium.applyLp z),reconstruct_coe μ P e z,
    D.medium.coe z] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  rfl

omit [FiniteDimensional ℝ X] [m.IsAddHaarMeasure] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsFiniteMeasure (m.restrict Ω)] in
theorem lift_id (e : ℝ) (z : V) : reconstruct μ P e (lift p μ Y z) = z := by
  apply Lp.ext
  filter_upwards [reconstruct_coe μ P e (lift p μ Y z),(constant μ Y).coe z]
    with x hx hy
  change lift p μ Y z x = _ at hy
  rw [hx,hy]
  rfl

theorem gain_limit (hΩ : MeasurableSet Ω) (he : ∀ n, ε n ≠ 0) (hε : Tendsto ε atTop (𝓝 0))
    (z : U) : Tendsto (fun n =>
      D.kernel_bound.op hp (reconstruct μ P (ε n) z) - reconstruct μ P (ε n) (D.gain ν hp z))
    atTop (𝓝 0) := by
  simp only [gain,ContinuousLinearMap.comp_apply,lift_id]
  exact tendsto_sub_nhds_zero_iff.mpr (filtered_limit ν hΩ P D.kernel_bound hp he hε z)

omit [FiniteDimensional ℝ X] [m.IsAddHaarMeasure] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] in
theorem op_bound (e : ℝ) : ‖D.atScale P hp e‖ ≤ (C+C)*B := by
  let G := D.kernel_bound.op hp
  let M := D.loss.applyLp (p := p)
  let Q := (D.fastMedium _ (P.phase_cont e).stronglyMeasurable).applyLp (p := p)
  apply ((G-M).opNorm_comp_le Q).trans
  exact mul_le_mul ((norm_sub_le G M).trans
    (add_le_add (D.kernel_bound.op_norm hp) (D.loss.boundLp p)))
    ((D.fastMedium _ (P.phase_cont e).stronglyMeasurable).boundLp p)
    (norm_nonneg _) (add_nonneg D.kernel_bound.positive.le D.kernel_bound.positive.le)

theorem defect (hΩ : MeasurableSet Ω) (he : ∀ n, ε n ≠ 0) (hε : Tendsto ε atTop (𝓝 0))
    (z : U) : Tendsto (fun n =>
      D.atScale P hp (ε n) (reconstruct μ P (ε n) z) -
        reconstruct μ P (ε n) (D.effective ν hp z)) atTop (𝓝 0) := by
  let Q := fun e => (D.fastMedium _ (P.phase_cont e).stronglyMeasurable).applyLp (p := p)
  let R := fun e => reconstruct (p := p) μ P e
  change Tendsto (fun n => D.kernel_bound.op hp (Q (ε n) (R (ε n) z)) -
    D.loss.applyLp (Q (ε n) (R (ε n) z)) -
    R (ε n) (D.gain ν hp (D.medium.applyLp z) - D.slowLoss.applyLp (D.medium.applyLp z)))
    atTop (𝓝 0)
  simp only [Q,R,medium_comm,loss_comm,map_sub,sub_sub_sub_cancel_right]
  exact D.gain_limit ν P hp hΩ he hε _

end Coeff

end NonLocalLib.Application.P10.Periodic
