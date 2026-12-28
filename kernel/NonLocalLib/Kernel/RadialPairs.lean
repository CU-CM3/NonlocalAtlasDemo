module

public import NonLocalLib.Kernel.RadialProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Finite-bandwidth pair integrals for every radial profile -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open MeasureTheory Filter Topology

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : X → X} {u : X → ℝ} {p : ℕ} {δ ε s : ℝ} {η : ℝ → ℝ}

def pair (η : ℝ → ℝ) (r : ℝ) (p : ℕ) (u : X → ℝ) (z : X × X) :=
  η (dist z.1 z.2 / r) * ‖u z.1-u z.2‖^p

def energy (η : ℝ → ℝ) (μ : Measure X) (d p : ℕ) (r : ℝ) (u : X → ℝ) :=
  (∫ z, pair η r p u z ∂μ.prod μ) / r^(d+p)

theorem Profile.integrable (h : Profile η) (he : 0 < ε) (hu : MemLp u p μ) :
    Integrable (pair η ε p u) (μ.prod μ) := by
  have hi := ((hu.comp_fst μ).sub (hu.comp_snd μ)).integrable_norm_pow'
  have hm : Measurable (fun z : X × X => η (dist z.1 z.2 / ε)) :=
    h.decreasing.measurable.comp ((measurable_fst.dist measurable_snd).div_const ε)
  refine (hi.const_mul (η 0)).mono' (hm.aestronglyMeasurable.mul
    hi.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  change ‖η (dist z.1 z.2 / ε) * ‖u z.1 - u z.2‖ ^ p‖ ≤ η 0 * ‖u z.1 - u z.2‖ ^ p
  rw [Real.norm_of_nonneg (mul_nonneg (h.nonneg _) (by positivity))]
  exact mul_le_mul_of_nonneg_right (h.decreasing (by positivity)) (by positivity)

theorem Profile.pull (h : Profile η) (he : 0 < ε)
    (ht : MeasurePreserving T μ ν) (hu : MemLp u p ν) :
    (∫ z, pair η ε p u z ∂ν.prod ν) =
      ∫ z, pair η ε p u (Prod.map T T z) ∂μ.prod μ := by
  have t := ht.prod ht
  rw [← t.map_eq, integral_map t.measurable.aemeasurable]
  rw [t.map_eq]
  exact (h.integrable he hu).aestronglyMeasurable

theorem Profile.pair_compare (h : Profile η) (he : 0 < ε)
    (ht : MeasurePreserving T μ ν) (hu : MemLp u p ν)
    (hs : 0 ≤ s) (hd : ∀ᵐ x ∂μ, dist x (T x) ≤ ε*s^2/2) :
    fraction η s * (∫ z, pair η (ε/(1+s)) p (u ∘ T) z ∂μ.prod μ) ≤
      (∫ z, pair η ε p u z ∂ν.prod ν) ∧
    fraction η s * (∫ z, pair η ε p u z ∂ν.prod ν) ≤
      (∫ z, pair η (ε*(1+s)) p (u ∘ T) z ∂μ.prod μ) := by
  have hf : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have hg : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
  have ht' := ht.prod ht
  have h₁ := (ht'.integrable_comp (h.integrable he hu).aestronglyMeasurable).mpr
    (h.integrable he hu)
  have h₂ := fun r hr => h.integrable (show 0 < r from hr) (hu.comp_measurePreserving ht)
  have h₃ : ∀ᵐ z ∂μ.prod μ,
      fraction η s * pair η (ε/(1+s)) p (u ∘ T) z ≤ pair η ε p u (Prod.map T T z) ∧
      fraction η s * pair η ε p u (Prod.map T T z) ≤ pair η (ε*(1+s)) p (u ∘ T) z := by
    filter_upwards [hf.quasiMeasurePreserving.ae hd,hg.quasiMeasurePreserving.ae hd] with z hx hy
    obtain ⟨a,b⟩ := Transport.geometry z.1 z.2 hx hy
    obtain ⟨l,r⟩ := h.both hs he
      (show 0 ≤ dist z.1 z.2 from dist_nonneg)
      (show 0 ≤ dist (T z.1) (T z.2) from dist_nonneg)
      (by linarith only [a]) (by linarith only [b])
    simp only [pair,Function.comp_apply,Prod.map_fst,Prod.map_snd,← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right l (by positivity),mul_le_mul_of_nonneg_right r (by positivity)⟩
  rw [h.pull he ht hu,← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono_ae ((h₂ _ (by positivity)).const_mul _) h₁ (h₃.mono fun _ e => e.1),
    integral_mono_ae (h₁.const_mul _) (h₂ _ (by positivity)) (h₃.mono fun _ e => e.2)⟩

#print axioms Profile.pair_compare
end NonLocalLib.Kernel.RadialGraph
