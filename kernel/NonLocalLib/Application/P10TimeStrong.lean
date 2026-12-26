module

public import NonLocalLib.Application.P10TimeWeak
public import NonLocalLib.Application.P10TimeCompact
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

theorem power_limit {V : Type*} [NormedAddCommGroup V] {r : ℝ} (hr : 0 < r)
    {a : ℕ → ℝ → V} {v : ℝ → V} {L : ℝ}
    (ha : ∀ n, ContinuousOn (a n) (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hb : ∀ n t, t ∈ Icc 0 T → ‖a n t‖ ≤ L)
    (ht : ∀ t ∈ Icc 0 T, Tendsto (fun n => a n t) atTop (𝓝 (v t))) :
    Tendsto (fun n => ∫ t in Icc 0 T, ‖a n t - v t‖ ^ r) atTop (𝓝 0) := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hz : (0:ℝ) = ∫ _ in Icc 0 T, (0:ℝ) := by simp
  conv_rhs => rw [hz]
  apply tendsto_integral_of_dominated_convergence (fun _ => (L + D)^r)
    _ (integrable_const _)
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hb n t h) (hD t h))) hr.le
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t h
    simpa only [sub_self,norm_zero,Real.zero_rpow hr.ne'] using
      ((ht t h).sub_const (v t)).norm.rpow_const (p := r) (Or.inr hr.le)
  intro n
  exact ((((ha n).sub hv).norm.aestronglyMeasurable (μ := volume) measurableSet_Icc).aemeasurable.pow_const r).aestronglyMeasurable

variable [m.IsNegInvariant] [IsFiniteMeasure (m.restrict Ω)]
local notation "λΩ" => m.restrict Ω
local notation "V" => Lp ℝ p λΩ

theorem strong_time (hg : Measurable g) (hi : Integrable g m)
    (h : Bound λΩ (conv g) C) (hp : p ≠ ∞)
    {a : ℕ → ℝ → V} {v : ℝ → V} {L : ℝ}
    (ha : ∀ n, ContinuousOn (a n) (Icc 0 T))
    (hb : ∀ n t, t ∈ Icc 0 T → ‖a n t‖ ≤ L)
    (hv : IntegrableOn v (Icc 0 T) volume) (hw : slow T q a v)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 T)) :
    Tendsto (fun n => ∫ t in Icc 0 T, ‖future T φ (fun s => h.op hp (a n s)) t -
      future T φ (fun s => h.op hp (v s)) t‖ ^ p.toReal) atTop (𝓝 0) := by
  have hc := h.positive
  have ha' (n) : IntegrableOn (a n) (Icc 0 T) volume :=
    (ha n).integrableOn_compact isCompact_Icc
  have hs (n t) (ht : t ∈ Icc 0 T) : ‖h.op hp (a n t)‖ ≤ C * |L| :=
    ((h.op hp).le_of_opNorm_le (h.op_norm hp) _).trans
      (mul_le_mul_of_nonneg_left ((hb n t ht).trans (le_abs_self L)) hc.le)
  have hx (n t) (ht : t ∈ Icc 0 T) := future_bound (by positivity : 0 ≤ C * |L|) (hs n) hφ t ht
  refine power_limit (ENNReal.toReal_pos (index_pos p).ne' hp)
    (fun n => future_cont ((h.op hp).integrable_comp (ha' n)) hφ)
    (future_cont ((h.op hp).integrable_comp hv) hφ) hx ?_
  intro t ht
  simp_rw [← future_map hv hφ t ht,fun n => (future_map (ha' n) hφ t ht (h.op hp)).symm]
  apply compact_limit (q := q) (a := fun n => future T φ (a n) t) hg hi h hp
    (fun n => future_bound (abs_nonneg L) (fun s h => (hb n s h).trans (le_abs_self _)) hφ t ht)
  exact weak_time ha hv hw hφ t ht

end TimeFilter
end NonLocalLib.Application.P10.Periodic
