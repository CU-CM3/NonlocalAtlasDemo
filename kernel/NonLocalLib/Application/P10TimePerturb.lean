module

public import NonLocalLib.Application.P10TimeWeak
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

local notation "λΩ" => m.restrict Ω
local notation "V" => Lp ℝ p λΩ
local notation "W" => Lp ℝ q λΩ
local notation "Z" => Lp C(Y,ℝ) q λΩ
local notation "τ" => volume.restrict (Icc 0 T)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [BorelSpace X] [m.IsAddHaarMeasure] in
theorem perturb {a : ℕ → ℝ → V} {b : ℕ → ℝ → W} {L D : ℝ} {r : ℝ → ℝ}
    (ha : ∀ n, ContinuousOn (a n) (Icc 0 T)) (hl : ∀ n t, t ∈ Icc 0 T → ‖a n t‖ ≤ L)
    (hb : ∀ n, MemLp (b n) q τ)
    (hr : Integrable r τ)
    (hd : ∀ n t, ‖b n t‖ ≤ D * r t)
    (ht : ∀ t, Tendsto (fun n => b n t) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ s in Icc 0 T, pair λΩ p q (a n s) (b n s)) atTop (𝓝 0) := by
  have hz : (0:ℝ) = ∫ _ in Icc 0 T, (0:ℝ) := by simp
  conv_rhs => rw [hz]
  apply tendsto_integral_of_dominated_convergence _ _
    ((hr.const_mul D).const_mul (‖pair λΩ p q‖ * |L|))
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    apply ((pair λΩ p q (a n s)).le_opNorm _).trans
    exact mul_le_mul (((pair λΩ p q).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((hl n s hs).trans (le_abs_self _)) (norm_nonneg _)))
      (hd n s) (norm_nonneg _) (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have ht' := (ht s).norm.const_mul (‖pair λΩ p q‖ * L)
    rw [norm_zero,mul_zero] at ht'
    apply squeeze_zero_norm _ ht'
    intro n
    exact ((pair λΩ p q (a n s)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (((pair λΩ p q).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hl n s hs) (norm_nonneg _))) (norm_nonneg _))
  intro n
  exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    (((pair λΩ p q).continuous.comp_aestronglyMeasurable
      ((ha n).aestronglyMeasurable measurableSet_Icc)).prodMk (hb n).aestronglyMeasurable)

variable [IsFiniteMeasure (m.restrict Ω)]
    (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]

theorem filtered_time (P : Cell X Y) (hΩ : MeasurableSet Ω)
    (he : ∀ n, ε n ≠ 0) (hε : Tendsto ε atTop (𝓝 0))
    {K : X → X → ℝ} (h : Bound λΩ K C) (hp : p ≠ ∞) (hq : q ≠ ∞)
    {a : ℕ → ℝ → V} {v : ℝ → V} {L : ℝ}
    (ha : ∀ n, ContinuousOn (a n) (Icc 0 T))
    (hb : ∀ n t, t ∈ Icc 0 T → ‖a n t‖ ≤ L)
    (hw : slow T q a v) (z : ℝ → Z) (hz : MemLp z q τ) :
    Tendsto (fun n => ∫ t in Icc 0 T,
      pair λΩ p q (h.op hp (a n t)) (reconstruct λΩ P (ε n) (z t))) atTop
      (𝓝 (∫ t in Icc 0 T, pair λΩ p q (h.op hp (v t)) (avg λΩ ν (z t)))) := by
  let R := fun n => reconstruct (p := q) λΩ P (ε n)
  let F := avg (p := q) λΩ ν
  let B := (transpose h).op hq
  let b := fun n t => B (R n (z t)) - B (F (z t))
  have hf := (hz.continuousLinearMap_comp F).continuousLinearMap_comp B
  have hm (n) : MemLp (b n) q τ :=
    ((hz.continuousLinearMap_comp (R n)).continuousLinearMap_comp B).sub hf
  have h0 (t) : Tendsto (fun n => b n t) atTop (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.mpr (filtered_limit ν hΩ P (transpose h) hq he hε (z t))
  have hd (n t) : ‖b n t‖ ≤ (C + C*‖F‖)*‖z t‖ := by
    have hR : ‖R n (z t)‖ ≤ ‖z t‖ := by
      simpa only [one_mul] using (R n).le_of_opNorm_le (reconstruct_norm λΩ P (ε n)) (z t)
    have hB := B.le_of_opNorm_le ((transpose h).op_norm hq)
    rw [add_mul,mul_assoc]
    exact (norm_sub_le _ _).trans (add_le_add
      ((hB _).trans (mul_le_mul_of_nonneg_left hR h.positive.le))
      ((hB _).trans (mul_le_mul_of_nonneg_left (F.le_opNorm _) h.positive.le)))
  have hh := perturb ha hb hm ((hz.integrable (Fact.out : 1 ≤ q)).norm) hd h0
  have hi (n) : MemLp (a n) p τ :=
    MemLp.of_bound ((ha n).aestronglyMeasurable measurableSet_Icc) L
      (ae_restrict_of_forall_mem measurableSet_Icc (hb n))
  have hj := hh.add (hw _ hf)
  rw [zero_add] at hj
  simp_rw [transpose_pair h hp hq]
  refine hj.congr' (Eventually.of_forall fun n => ?_)
  have integr (w : ℝ → W) (hw' : MemLp w q τ) :
      Integrable (fun t => pair λΩ p q (a n t) (w t)) τ :=
    (pair λΩ p q).integrable_of_bilin_of_bdd_left L (hi n).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc (hb n))
      (hw'.integrable (Fact.out : 1 ≤ q))
  rw [← integral_add (integr _ (hm n)) (integr _ hf)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [b,map_sub,sub_add_cancel,B,F,R]

end TimeFilter
end NonLocalLib.Application.P10.Periodic
