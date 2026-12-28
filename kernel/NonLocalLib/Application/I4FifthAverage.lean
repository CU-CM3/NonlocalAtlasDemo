module

public import NonLocalLib.Application.I4FifthEquation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Constructive local recovery for continuous potentials

Given the field and the load recovered from interior tests, average
their real product over balls and divide by the local square mass.
There is no division by pointwise values of a Sobolev representative.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Application.I4.Exterior
open NonLocalLib.Kernel RadialDerivative FractionalObservation I3.Moment I3.Exterior Optimality

variable {n : ℕ} {s : ℝ}
local notation "X" => Space n
variable {U W : Set (Space n)}

open Metric

variable {W₁ W₂ : Set (Space n)} {u v f g k : Data (Space n)}
    {q p : Space n → ℝ}

def average (s : ℝ) (u g : Data X) (B : Set X) :=
  (∫ y in B, inner ℝ (field s u y) (g y)) / mass s u B

theorem Solution.error (ht : Solution s U q f u g) (ho : IsOpen W)
    (hw : W ⊆ U) (hp : 0 < mass s u W) (c : ℝ) {ε : ℝ}
    (hb : ∀ y ∈ W, |q y - c| ≤ ε) : |average s u g W - c| ≤ ε := by
  have hi := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (field s u))).mp (Lp.memLp _)
  have hg := L2.integrable_inner (𝕜:=ℝ) (field s u) g
  rw [average,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  unfold mass
  rw [mul_comm _ c,← integral_const_mul,← integral_sub hg.integrableOn
    (hi.integrableOn.const_mul c),← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans ?_
  apply integral_mono_ae (hg.integrableOn.sub (hi.integrableOn.const_mul _)).abs
    (hi.integrableOn.const_mul _)
  filter_upwards [ae_restrict_of_ae ht.load,ae_restrict_mem ho.measurableSet] with y hy hy'
  simp only [Pi.sub_apply]
  rw [hy (hw hy'),real_inner_smul_right,real_inner_self_eq_norm_sq,← sub_mul,
    abs_mul,abs_of_nonneg (sq_nonneg ‖field s u y‖)]
  exact mul_le_mul_of_nonneg_right (hb y hy') (sq_nonneg _)

theorem Solution.recover [NeZero n] (ht : Solution s U q f u g)
    (hs : 0 < s) (hs' : s < 1) (hn : u ≠ 0) (ho : IsOpen U)
    {x : X} (hx : x ∈ U) (hc : ContinuousWithinAt q U x) :
    Tendsto (fun r => average s u g (ball x r)) (𝓝[>] 0) (𝓝 (q x)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,hδ,hb⟩ := Metric.continuousWithinAt_iff.mp hc (ε/2) (half_pos he)
  obtain ⟨ρ,hρ,hr⟩ := Metric.isOpen_iff.mp ho x hx
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hρ)]
    with r (hh : 0 < r) (hd : r < δ) (h : r < ρ)
  have hw := Set.Subset.trans (ball_subset_ball h.le) hr
  have hp := ht.positive hs hs' hn isOpen_ball ⟨x,mem_ball_self hh⟩ hw
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply ht.error isOpen_ball hw hp
  intro y hy
  rw [← Real.dist_eq]
  exact (hb (hw hy) ((mem_ball.mp hy).trans hd)).le

#print axioms Solution.recover

end NonLocalLib.Application.I4.Exterior
