module

public import NonLocalLib.Application.H3FifthSubsequence
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · A full law detects nonvanishing matrix subsequences
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Variation
open Spatial LimitWalk
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E} {n m L : ℕ} {C d a : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Y : ℕ → Ω → E} {A : W → ℝ → E} {V : W → E}

omit [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure Q] in
theorem unit_norm [ProperSpace (E →L[ℝ] E)] {S : ℕ → E →L[ℝ] E}
    (h : Full Q V) (hs : ∀ n, ‖S n‖ = 1)
    (ht : ∀ᵐ w ∂Q, Tendsto (fun n => S n (V w)) atTop (𝓝 0)) : False := by
  have hs' (n : ℕ) : S n ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere,dist_zero_right,hs]
  obtain ⟨T,hT,σ,hσ,hσ'⟩ := (isCompact_sphere _ _).tendsto_subseq hs'
  have hz : T = 0 := by
    apply h
    apply Measure.map_congr
    filter_upwards [ht] with w hw
    have hc : Continuous (fun U : E →L[ℝ] E => U (V w)) := by fun_prop
    exact tendsto_nhds_unique ((hc.tendsto _).comp hσ')
      (hw.comp hσ.tendsto_atTop)
  rw [Metric.mem_sphere,dist_zero_right,hz,norm_zero] at hT
  exact zero_ne_one hT

omit [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure Q] in
theorem detected [ProperSpace (E →L[ℝ] E)] {S : ℕ → E →L[ℝ] E}
    (h : Full Q V)
    (ht : TendstoInMeasure Q (fun n => fun w => S n (V w)) atTop (fun _ => (0:E))) :
    Tendsto S atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  simp only [dist_zero_right]
  by_contra hn
  have h₁ := frequently_atTop.mp (not_eventually.mp hn)
  choose r hr hr' using h₁
  have h₂ := tendsto_atTop_mono hr tendsto_id
  have hh : TendstoInMeasure Q (fun n => fun w => S (r n) (V w)) atTop (fun _ => (0:E)) :=
    fun a ha => (ht a ha).comp h₂
  obtain ⟨σ,_,hσ⟩ := hh.exists_seq_tendsto_ae
  let U (n : ℕ) := S (r (σ n))
  have hu (n : ℕ) : ε ≤ ‖U n‖ := le_of_not_gt (hr' (σ n))
  apply unit_norm (S := fun n => ‖U n‖⁻¹ • U n) h
  · intro n
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (he.trans_le (hu n)).ne']
  filter_upwards [hσ] with w hw
  exact controlled_action he hu _ hw

#print axioms detected

end Variation

end NonLocalLib.Application.H3Fifth
