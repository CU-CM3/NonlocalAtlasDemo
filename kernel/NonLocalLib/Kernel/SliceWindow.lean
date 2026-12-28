module

public import NonLocalLib.Kernel.SliceExhaustion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Local restrictions with energy bounded by the global liminf -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ} {L : ℝ}

variable {U : Set ℝ}

theorem Potential.monotone_domain (H : Potential f a b) (hh : 0 < h)
    [IsFiniteMeasure (volume.restrict D)] (hi : U ⊆ D) (hv : AEMeasurable v volume) :
    action U f h v ≤ action D f h v := by
  have hv' := hv.comp_quasiMeasurePreserving
    (measurePreserving_add_right volume h).quasiMeasurePreserving
  have hm : AEMeasurable (rate f h v) volume :=
    (H.measurable.comp_aemeasurable (((hv'.sub hv).pow_const 2).div_const h)).div_const h
  have hint : IntegrableOn (rate f h v) D := by
    apply (integrable_const (μ := volume.restrict D) (b/h)).mono' hm.restrict.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (H.rate_pos hh v x)]
    exact div_le_div_of_nonneg_right (H.le (by positivity)) hh.le
  exact setIntegral_mono_set hint (Eventually.of_forall (H.rate_pos hh v))
    (Eventually.of_forall fun _ hx => hi hx)

theorem window (H : Potential f a b) [IsFiniteMeasure (volume.restrict D)] (hi : U ⊆ D)
    (ho : IsOpen U) (hd : U ⊆ Ioo A B) (hab : A < B)
    (hs : ∀ n, 0 < s n) (ht : Tendsto s atTop (𝓝 0))
    (hz : ∀ n, AEMeasurable (z n) volume)
    (hu : MemLp u 2 (volume.restrict D))
    (hv : Tendsto (fun n => eLpNorm (z n - u) 2 (volume.restrict D)) atTop (𝓝 0))
    (hM : 0 ≤ M) (hw : Uniform D f s z M) :
    ∃ R : Derivative U u, R.cost a b ≤ lowerLimit D f s z := by
  have hμ : volume.restrict U ≤ volume.restrict D := Measure.restrict_mono hi le_rfl
  have h₁ (n : ℕ) := H.monotone_domain (hs n) hi (hz n)
  have h₂ : Uniform U f s z M := fun n =>
    (add_le_add (ENNReal.ofReal_le_ofReal (h₁ n)) (eLpNorm_mono_measure _ hμ)).trans (hw n)
  have h₃ : Tendsto (fun n => eLpNorm (z n-u) 2 (volume.restrict U)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv (fun _ => bot_le)
      (fun _ => eLpNorm_mono_measure _ hμ)
  obtain ⟨⟨_,R,_⟩,_,hr⟩ := from_uniform H ho hd hab hs ht hz (hu.mono_measure hμ) h₃ hM h₂
  have hu' (n : ℕ) : action D f (s n) (z n) ≤ M :=
    (ENNReal.ofReal_le_ofReal_iff hM).mp ((le_add_of_nonneg_right bot_le).trans (hw n))
  have ht' := isCoboundedUnder_ge_of_le atTop hu'
  have h₀ : 0 ≤ lowerLimit D f s z :=
    le_liminf_of_le ht' (Eventually.of_forall fun n => integral_nonneg (H.rate_pos (hs n) (z n)))
  have hm : lowerLimit U f s z ≤ lowerLimit D f s z :=
    liminf_le_liminf (Eventually.of_forall h₁)
      ⟨0,eventually_map.mpr (Eventually.of_forall fun n => integral_nonneg (H.rate_pos (hs n) (z n)))⟩ ht'
  rw [R.griffith_eq ho] at hr
  exact ⟨R,(ENNReal.ofReal_le_ofReal_iff h₀).mp (hr.trans (ENNReal.ofReal_le_ofReal hm))⟩

#print axioms Potential.monotone_domain
#print axioms window
end NonLocalLib.Kernel.SliceLimit
