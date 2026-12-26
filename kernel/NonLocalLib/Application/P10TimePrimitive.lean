module

public import NonLocalLib.Application.P10TimeConvolution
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

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {u : ℝ → V} {φ : ℝ → ℝ}

def future (T : ℝ) (φ : ℝ → ℝ) (u : ℝ → V) (t : ℝ) :=
  ∫ s in Icc t T, φ s • u s

omit [CompleteSpace V] in
theorem future_cont (hu : IntegrableOn u (Icc 0 T) volume) (hφ : ContinuousOn φ (Icc 0 T)) :
    ContinuousOn (future T φ u) (Icc 0 T) := by
  by_cases ht : 0 ≤ T
  · have hi := hu.continuousOn_smul hφ isCompact_Icc
    rw [← uIcc_of_le ht] at hi
    have hc := intervalIntegral.continuousOn_primitive_interval_left hi
    rw [uIcc_of_le ht] at hc
    refine hc.congr ?_
    intro t h
    dsimp only
    rw [future,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le h.2]
  simp only [Icc_eq_empty ht,continuousOn_empty]

omit [CompleteSpace V] in
theorem future_bound {M : ℝ} (hM : 0 ≤ M) (hu : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M)
    (hφ : ContinuousOn φ (Icc 0 T)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖future T φ u t‖ ≤ ∫ s in Icc 0 T, ‖φ s‖ * M := by
  have hs : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht.1
  have hi : IntegrableOn (fun s => ‖φ s‖ * M) (Icc 0 T) volume :=
    (hφ.norm.mul continuousOn_const).integrableOn_compact isCompact_Icc
  apply (norm_integral_le_of_norm_le (hi.mono_set hs) ?_).trans
  · exact setIntegral_mono_set hi (Eventually.of_forall fun s =>
      mul_nonneg (norm_nonneg (φ s)) hM) (Eventually.of_forall hs)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hu _ (hs hs')) (norm_nonneg _)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

theorem future_map (hu : IntegrableOn u (Icc 0 T) volume) (hφ : ContinuousOn φ (Icc 0 T))
    (t : ℝ) (ht : t ∈ Icc 0 T) (L : V →L[ℝ] W) :
    L (future T φ u t) = future T φ (fun s => L (u s)) t := by
  have hi := hu.continuousOn_smul hφ isCompact_Icc
  unfold future
  rw [← L.integral_comp_comm (hi.mono_set (Icc_subset_Icc_left ht.1))]
  simp only [map_smul]

omit [CompleteSpace V] [Fact (1 ≤ q)] in
theorem time_test (hφ : ContinuousOn φ (Icc 0 T)) (t : ℝ) (z : V) :
    MemLp ((Ici t).indicator (fun s => φ s • z)) q (volume.restrict (Icc 0 T)) := by
  have hc := hφ.smul (continuousOn_const (c := z))
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  apply MemLp.indicator measurableSet_Ici.nullMeasurableSet
  exact MemLp.of_bound (hc.aestronglyMeasurable measurableSet_Icc) M
    (ae_restrict_of_forall_mem measurableSet_Icc hM)

end TimeFilter
end NonLocalLib.Application.P10.Periodic
