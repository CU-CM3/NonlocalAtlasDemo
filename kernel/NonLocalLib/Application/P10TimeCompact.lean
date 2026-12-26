module

public import NonLocalLib.Application.P10TimeRows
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

variable [m.IsNegInvariant] [IsFiniteMeasure (m.restrict Ω)]
local notation "λΩ" => m.restrict Ω
local notation "V" => Lp ℝ p λΩ
local notation "Z" => Lp ℝ q λΩ

theorem compact_zero (hg : Measurable g) (hi : Integrable g m)
    (h : Bound λΩ (conv g) C) (hp : p ≠ ∞)
    {a : ℕ → V} {L : ℝ} (ha : ∀ n, ‖a n‖ ≤ L)
    (hw : ∀ v : Z, Tendsto (fun n => pair λΩ p q (a n) v) atTop (𝓝 0)) :
    Tendsto (fun n => h.op hp (a n)) atTop (𝓝 0) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (ha 0)
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let δ := (η/2)/(L+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨b,hb,hj,⟨M,hM⟩,hl⟩ := cutoff hg hi hd
  have hh := convBound Ω hb hj
    (show 0 < (∫ x, |b x| ∂m) + 1 from add_pos_of_nonneg_of_pos
      (integral_nonneg fun _ => abs_nonneg _) one_pos) (le_add_of_nonneg_right zero_le_one)
  have hr : Bound λΩ (conv g - conv b) δ := convBound Ω (hg.sub hb) (hi.sub hj) hd hl
  have h0 := weak_bounded hh hp (fun x y => hM (x-y)) ha hw
  filter_upwards [(Metric.tendsto_nhds.mp h0 (η/2) (by positivity))] with n hn
  rw [dist_zero_right] at hn ⊢
  apply (norm_le_norm_sub_add (h.op hp (a n)) (hh.op hp (a n))).trans_lt
  have h1 := (op_sub h hh hr hp (a n)).trans (mul_le_mul_of_nonneg_left (ha n) hd.le)
  have h2 : δ * L ≤ η/2 := by
    apply (mul_le_mul_of_nonneg_left (show L ≤ L+1 by linarith) hd.le).trans_eq
    exact div_mul_cancel₀ _ (by positivity : L+1 ≠ 0)
  linarith

theorem compact_limit (hg : Measurable g) (hi : Integrable g m)
    (h : Bound λΩ (conv g) C) (hp : p ≠ ∞)
    {a : ℕ → V} {u : V} {L : ℝ} (ha : ∀ n, ‖a n‖ ≤ L)
    (hw : ∀ v : Z, Tendsto (fun n => pair λΩ p q (a n) v) atTop (𝓝 (pair λΩ p q u v))) :
    Tendsto (fun n => h.op hp (a n)) atTop (𝓝 (h.op hp u)) := by
  have hz : ∀ v : Z, Tendsto (fun n => pair λΩ p q (a n - u) v) atTop (𝓝 0) := by
    intro v
    have ht := (hw v).sub_const (pair λΩ p q u v)
    rw [sub_self] at ht
    apply ht.congr' (Eventually.of_forall fun n => ?_)
    exact ((pair λΩ p q).flip v |>.map_sub (a n) u).symm
  have ht := compact_zero (a := fun n => a n - u) hg hi h hp
    (fun n => (norm_sub_le _ _).trans (add_le_add (ha n) le_rfl)) hz
  rw [← tendsto_sub_nhds_zero_iff]
  simpa only [map_sub] using ht

end TimeFilter
end NonLocalLib.Application.P10.Periodic
