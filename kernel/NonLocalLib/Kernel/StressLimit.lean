module
public import NonLocalLib.Kernel.TimeTestFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak limit of physical bond forces from energy, displacements and a tangent
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U D : Set (Body d)} {q x ξ : Body d} {δ : ℕ → ℝ}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
  {w u : Body d → V} {z : ℕ → Body d → V}
variable {μ : Measure (Body d)} (P : Projection (Body d) V)
variable [IsFiniteMeasure μ] [IsFiniteMeasure (volume.restrict U)]
variable {G E : Pair d → ℝ} {W : ℕ → Pair d → ℝ}

/-- No convergence of microscopic strains or rate of decay of the displacement error
is assumed. The tangent is only tested on the fixed limiting displacement. -/
theorem stress_limit (H : Law f p a b)
    (hd : ∀ n, 0 < δ n) (hw : ∀ n, Measurable (z n))
    (he : Bound P μ f δ z C) (hr : ∀ᵐ ξ ∂μ, radius ξ ≤ 1)
    (hi : Integrable (fun ξ => (radius ξ)⁻¹) μ)
    (hw' : Measurable w) (ht : Tendsto δ atTop (𝓝 0))
    (hu : ∀ n, Integrable (fun x => ‖z n x - w x‖))
    (hl : Tendsto (fun n => ∫ x, ‖z n x-w x‖) atTop (𝓝 0))
    (hg : MemLp G 2 (μ.prod (volume.restrict U)))
    (hfix : ∀ l : ℕ → ℝ, (∀ n, 0 < l n) → Tendsto l atTop (𝓝 0) →
      Small (μ.prod (volume.restrict U)) (fun n y => chord P (l n) w y - G y))
    (hU : MeasurableSet U) (hT : TestFamily μ U W E M) :
    Tendsto (fun n => ∫ y, forceAt P p (δ n) (z n) y * W n y ∂μ.prod (volume.restrict U))
      atTop (𝓝 (2*a*(∫ y, G y * E y ∂μ.prod (volume.restrict U)))) := by
  obtain ⟨mseq,hm,hmt,hl1⟩ := chain_strong P H hd hw he hr hi hw' ht hu hl hg hfix
  let ν := μ.prod (volume.restrict U)
  have hle : ν ≤ μ.prod volume := Measure.prod_mono le_rfl Measure.restrict_le_self
  let A := (fun n => chainAverage (mseq n) (δ n) (forceAt P p (δ n) (z n)))
  have hiA (n) : Integrable (A n) ν :=
    ((quadratic_chain P H hd hw he (hm n) n).mem.mono_measure hle).integrable (by norm_num)
  have hp := averaged_pair hT.meas' hT.bound' hiA
    ((hg.const_mul (2*a)).integrable (by norm_num)) hl1
  have hh : (∫ y, E y * (2*a*G y) ∂ν) = 2*a*(∫ y, G y*E y ∂ν) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => by ring)
  rw [← hh]
  suffices h : Tendsto (fun n =>
      (∫ y, forceAt P p (δ n) (z n) y * W n y ∂ν) -
      (∫ y, E y * A n y ∂ν)) atTop (𝓝 0) by
    simpa only [ν,sub_add_cancel,zero_add] using h.add hp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero,Real.norm_eq_abs]
  refine zero_of_scaled (fun n => abs_nonneg _) (ν.real univ + 4*a*C) ?_
  intro η hη
  obtain ⟨r,hr',h⟩ := hT.localize η hη
  filter_upwards [hmt.eventually (gt_mem_nhds hr'),h] with n hn hv
  have hf := quadratic_force P H hd hw he n
  refine transport_error hU (hm n) (hd n) hη hf ?_ ?_ ?_
  · refine ((hf.mem.mono_measure hle).integrable (by norm_num)).mul_bdd
      (c := M) (hT.meas n).aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs] using hT.bound n
  · refine (hiA n).bdd_mul (c := M) hT.meas'.aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs] using hT.bound'
  filter_upwards [hv] with ξ hξ
  exact fun x t h₀ h₁ => hξ x t h₀ (h₁.trans hn.le)

#print axioms stress_limit

end NonLocalLib.Kernel.BondPassage
