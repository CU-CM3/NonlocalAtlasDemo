module

public import NonLocalLib.Application.E6LayerProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Densely sampling the vertical profiles without exceptional-set ambiguity
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Layer

open E5Harmonic Column Spectral Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {σ a b : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2} {p q : Height} {ξ : E}

theorem tensor_rep (hσ : σ ∈ Ioo (0:ℝ) 2) (P : Fiber) (f : tests E) :
    ⇑(amplify E P (fourierMap E hσ f)) =ᵐ[volume] fun ξ => weighted σ f.val ξ • P := by
  filter_upwards [amplify_rep P (fourierMap E hσ f),(weighted_mem hσ f).coeFn_toLp] with ξ h h'
  exact h.trans (congrArg (fun z : ℂ => z • P) h')

theorem align (hσ : σ ∈ Ioo (0:ℝ) 2) (H : Space E) (p : Height)
    (he : ∀ (q : Height) (g : tests E), ⟪H,mode hσ q g⟫ = 0) (f : tests E) :
    ⟪H,amplify E (column hσ p) (fourierMap E hσ f)⟫ = 0 := by
  rw [(inner_int H _ (tensor_rep hσ (column hσ p) f)).2]
  apply even_integral
  have h₁ : ∀ᵐ ξ, ∀ q : ℚ, evenPart (projection hσ H (dilation q p) f) ξ = 0 :=
    ae_all_iff.mpr fun q => localization hσ H _ f (he (dilation q p))
  filter_upwards [h₁,Measure.ae_ne volume (0:E)] with ξ hξ hz
  let r := E5Harmonic.rate ξ
  have hr : 0 < r := positive hz
  obtain ⟨a,ha⟩ := Height.choose r
  have ht : Tendsto (fun n => (a n:ℝ)) atTop (𝓝 r) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using Height.mesh_limit.const_add r)
      (fun n => (ha n).1.le) (fun n => (ha n).2.le)
  have h₂ (z : E) (he' : E5Harmonic.rate z = r) :
      Tendsto (fun n => projection hσ H (dilation (a n) p) f z) atTop
        (𝓝 (inner ℂ (H z) (weighted σ f.val z • column hσ p))) := by
    have hc := (Column.aligned hσ p hr).comp ht
    have hs : Tendsto (fun n => probe hσ (dilation (a n) p) f z) atTop
        (𝓝 (weighted σ f.val z • column hσ p)) := by
      change Tendsto (fun n => spectrum f z • voice hσ (dilation (a n) p) (E5Harmonic.rate z))
        atTop (𝓝 ((Real.sqrt ((E5Harmonic.rate z)^σ) • spectrum f z) • column hσ p))
      rw [he',smul_assoc,smul_comm]
      exact hc.const_smul (spectrum f z)
    exact tendsto_const_nhds.inner (𝕜 := ℂ) hs
  have hc := (h₂ ξ rfl).add (continuous_star.continuousAt.tendsto.comp
    (h₂ (-ξ) (by simp [E5Harmonic.rate,r])))
  exact tendsto_nhds_unique hc (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (hξ (a n)).symm))

#print axioms align

end Layer

end NonLocalLib.Application.E6Continue
