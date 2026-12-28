module

public import NonLocalLib.Application.G8VoidsGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing the discrete label constraint to the transported sample field
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    [Fintype ι] {z : ℕ → E} {L : ι → E} {g : ι → ℝ} {η : ℝ → ℝ}
    {μ : Measure E} {T : E → E} {u : E → ℝ}
    {d n : ℕ} {r : ℝ} {w : E → ℝ≥0∞} {M ζ : ℝ≥0∞} {x : E}

theorem push_sum (h : MeasurePreserving T μ (empirical z n)) (F : E → ℝ≥0∞) :
    (∫⁻ y, F (T y) ∂μ) = (∑ j ∈ Finset.range n, F (z j)) / n := by
  let G := (range z).indicator F
  have hm : Measurable G := by
    apply (measurable_const (a := (0:ℝ≥0∞))).measurable_of_countable_ne
    apply (countable_range z).mono
    intro x hx
    by_contra hn
    exact hx (indicator_of_notMem hn _).symm
  have he : (∫⁻ y, F (T y) ∂μ) = ∫⁻ y, G (T y) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [h.quasiMeasurePreserving.ae (empirical_ae z n)] with y hy
    obtain ⟨i,_,hi⟩ := hy
    exact (indicator_of_mem (show T y ∈ range z from ⟨i,hi.symm⟩) F).symm
  rw [he,h.lintegral_comp hm,empirical,lintegral_smul_measure,lintegral_finsetSum_measure,
    smul_eq_mul,ENNReal.div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_dirac]
  exact indicator_of_mem (mem_range_self i) _

theorem local_pull (ht : MeasurePreserving T μ (empirical z n)) (x : E)
    (hd : ∀ᵐ y ∂μ, dist (T y) y ≤ r/2) (F : E → ℝ≥0∞) :
    (∫⁻ y in ball x (r/2), F (T y) ∂μ) ≤
      (∑ i ∈ Finset.range n, (ball x r).indicator F (z i)) / n := by
  rw [← push_sum ht ((ball x r).indicator F),← lintegral_indicator measurableSet_ball]
  apply lintegral_mono_ae
  filter_upwards [hd] with y hy
  by_cases he : y ∈ ball x (r/2)
  · have h : T y ∈ ball x r := by
      rw [mem_ball] at he ⊢
      linarith only [dist_triangle (T y) y x,hy,he]
    rw [indicator_of_mem he,indicator_of_mem h]
  rw [indicator_of_notMem he]
  exact zero_le

end NonLocalLib.Application.G8.Voids
