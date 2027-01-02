module

public import NonLocalLib.Kernel.AscendingNecessary
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import NonLocalLib.Kernel.JumpFormBasic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fatou on the full product measure after L² convergence
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.JumpForm

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {k : X × X → ℝ} {Ω : Set X} {u v : Space μ}

theorem closed_limit (Ω : Set X) (hm : Measurable k) (hk : ∀ z, 0 ≤ k z)
    {x : Space μ} {u : ℕ → Space μ} (hu : Tendsto u atTop (𝓝 x))
    {b : ℕ → ℝ} {B : ℝ} (hb : Tendsto b atTop (𝓝 B))
    (he : ∀ n, u n ∈ domain μ Ω k ∧ energy k (u n) ≤ b n) :
    x ∈ domain μ Ω k ∧ energy k x ≤ B := by
  have hp (z : Space μ) : 0 ≤ᵐ[μ.prod μ] integrand k z :=
    ae_of_all _ fun w => mul_nonneg (sq_nonneg _) (hk w)
  have hB : 0 ≤ B := ge_of_tendsto hb (.of_forall fun n =>
    (nonnegative hk (u n)).trans (he n).2)
  obtain ⟨s,hs,hseq⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  let F := fun n w => ENNReal.ofReal (integrand k (u (s n)) w)
  have hf (n : ℕ) : AEMeasurable (F n) (μ.prod μ) :=
    (he (s n)).1.2.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hc : (fun w => ENNReal.ofReal (integrand k x w)) =ᵐ[μ.prod μ]
      fun w => liminf (fun n => F n w) atTop := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hseq,
      Measure.quasiMeasurePreserving_snd.ae hseq] with w h₁ h₂
    exact (ENNReal.tendsto_ofReal (((h₁.sub h₂).pow 2).mul_const (k w))).liminf_eq.symm
  have hle (i : ℕ) : (∫⁻ w, F i w ∂μ.prod μ) ≤ ENNReal.ofReal (b (s i)) := by
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (he (s i)).1.2 (hp _)]
    exact ENNReal.ofReal_le_ofReal (he _).2
  have ht : (∫⁻ w, ENNReal.ofReal (integrand k x w) ∂μ.prod μ) ≤ ENNReal.ofReal B := by
    rw [lintegral_congr_ae hc]
    exact (lintegral_liminf_le' hf).trans ((liminf_le_liminf (.of_forall hle)).trans_eq
      (ENNReal.tendsto_ofReal (hb.comp hs.tendsto_atTop)).liminf_eq)
  have hi : Integrable (integrand k x) (μ.prod μ) := by
    have hg := (Lp.stronglyMeasurable x).measurable
    refine ⟨?_,(hasFiniteIntegral_iff_ofReal (hp x)).mpr (ht.trans_lt ENNReal.ofReal_lt_top)⟩
    exact ((((hg.comp measurable_fst).sub (hg.comp measurable_snd)).pow_const (2:ℕ)).mul hm).aestronglyMeasurable
  refine ⟨⟨?_,hi⟩,?_⟩
  · have h₀ : ∀ᵐ y ∂μ, ∀ i, y ∉ Ω → u i y = 0 := ae_all_iff.mpr fun i => (he i).1.1
    filter_upwards [hseq,h₀] with y hy hy₀ h
    exact tendsto_nhds_unique hy
      (tendsto_const_nhds.congr' (.of_forall fun i => (hy₀ (s i) h).symm))
  · rw [← ENNReal.ofReal_le_ofReal_iff hB,energy,ofReal_integral_eq_lintegral_ofReal hi (hp _)]
    exact ht

theorem lower (μ : Measure X) (Ω : Set X) (hm : Measurable k) (hk : ∀ z, 0 ≤ k z) :
    Ascending.Lower (domain μ Ω k) (energy k) :=
  fun _ _ _ hu _ _ hb he => (closed_limit Ω hm hk hu hb he).2

end NonLocalLib.Kernel.JumpForm
