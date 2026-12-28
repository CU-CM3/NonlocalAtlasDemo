module

public import NonLocalLib.Application.H3FifthClosedTail

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Selecting two nearby times outside a small exceptional set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
namespace Direct
open Spatial LimitWalk Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E} {n m L : ℕ} {C d a : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Y : ℕ → Ω → E} {A : W → ℝ → E} {V : W → E}
variable {η : ℝ≥0∞} {u : ℕ → ℝ}

theorem translate {S : Set ℝ} (hd : 0 < d)
    (hs : volume S ≤ ENNReal.ofReal (d/8)) (hr : 0 ≤ r) (hr' : r ≤ d/2) :
    ∃ t ∈ Ioc (0:ℝ) d, t ∉ S ∧ t+r ∈ Ioc (0:ℝ) d ∧ t+r ∉ S := by
  have h : ¬ Ioc (0:ℝ) (d/2) ⊆ S ∪ (·+r) ⁻¹' S := by
    intro ht
    have h₁ : volume (Ioc (0:ℝ) (d/2)) ≤ volume S + volume ((·+r) ⁻¹' S) :=
      (measure_mono ht).trans (measure_union_le _ _)
    rw [Real.volume_Ioc,sub_zero,measure_preimage_add_right] at h₁
    have h₂ := h₁.trans (add_le_add hs hs)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h₂
    exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hd)).mpr
      (by linarith : d/8+d/8 < d/2) |>.not_ge h₂
  obtain ⟨t,ht,hn⟩ := Set.not_subset.mp h
  exact ⟨t,⟨ht.1,ht.2.trans (half_le_self hd.le)⟩,fun h => hn (Or.inl h),
    ⟨add_pos_of_pos_of_nonneg ht.1 hr,by linarith [ht.2]⟩,fun h => hn (Or.inr h)⟩

theorem translated_bound {f : ℕ → ℝ → ℝ≥0∞}
    (hm : ∀ n, Measurable (f n))
    (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, f n t < η) :
    ∃ d > 0, ∀ᶠ n : ℕ in atTop, ∀ r ∈ Icc (0:ℝ) d,
      ∃ t > 0, f n t < η ∧ f n (t+r) < η := by
  obtain ⟨d,hd,hf'⟩ := (nhdsGT_basis_Ioc 0).eventually_iff.mp hf
  let g (n : ℕ) (t : ℝ) := if f n t < η then (0:ℝ) else 1
  have hg (n : ℕ) : Measurable (g n) :=
    Measurable.ite (measurableSet_lt (hm n) measurable_const) measurable_const measurable_const
  have ht : ∀ᵐ t : ℝ ∂volume, t ∈ Ioc (0:ℝ) d →
      Tendsto (fun n => g n t) atTop (𝓝 ((fun _ : ℝ => (0:ℝ)) t)) := by
    refine Eventually.of_forall fun t h₁ => ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [hf' h₁] with n hn
    simp only [g,hn,↓reduceIte]
  obtain ⟨S,_,_,hs,hu⟩ := tendstoUniformlyOn_of_ae_tendsto_of_measurable_edist
    (fun n => (hg n).edist measurable_const) measurableSet_Ioc
    measure_Ioc_lt_top.ne ht (ENNReal.ofReal_pos.mpr (by positivity : 0 < d/8))
  refine ⟨d/2,half_pos hd,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one] with n hn
  have hh (t : ℝ) (h₁ : t ∈ Ioc (0:ℝ) d) (h₂ : t ∉ S) : f n t < η := by
    have hb := hn t ⟨h₁,h₂⟩
    by_contra hi
    simp [g,hi] at hb
  intro r hr
  obtain ⟨t,h₁,h₂,h₃,h₄⟩ := translate hd hs hr.1 hr.2
  exact ⟨t,h₁.1,hh t h₁ h₂,hh _ h₃ h₄⟩

#print axioms translated_bound

end Direct

end NonLocalLib.Application.H3Fifth
