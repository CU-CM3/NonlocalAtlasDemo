module

public import NonLocalLib.Application.I4FifthReconstruction
public import NonLocalLib.Kernel.SobolevSeparation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Local L² loads and weak exterior tests

Equality of two loads on all smooth tests in an open region implies
equality there almost everywhere. Conversely a zero load on that
region represents the zero restricted distribution.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Application.I4.Exterior
open NonLocalLib.Kernel RadialDerivative FractionalObservation I3.Moment I3.Exterior Optimality

variable {n : ℕ} {s : ℝ}
local notation "X" => Space n
variable {U W : Set (Space n)}

open scoped ContDiff

def Pair (g : Data X) (φ : 𝓢(X,ℂ)) : ℂ := Lp.toTemperedDistribution g φ

theorem recover_load (ho : IsOpen U) {g k : Data X}
    (h : ∀ φ : 𝓢(X,ℂ), Test U φ → Pair g φ = Pair k φ) :
    ∀ᵐ x ∂volume, x ∈ U → g x = k x := by
  have hp : ∀ φ : 𝓢(X,ℂ), Test U φ → Pair (g - k) φ = 0 := by
    intro φ hφ
    change (Lp.toTemperedDistributionCLM ℂ volume 2 (g - k)) φ = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (h φ hφ)
  have hv : ∀ᵐ x ∂volume, x ∈ U → (g-k) x = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp (g-k)).locallyIntegrable (by norm_num)).locallyIntegrableOn U)
    intro f hf hc hs
    have ht : HasCompactSupport (Complex.ofRealCLM ∘ f) := hc.comp_left rfl
    have hC : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ f) := by fun_prop
    let φ := ht.toSchwartzMap hC
    have hφ : Test U φ := by
      refine ⟨ht,?_⟩
      apply Set.Subset.trans _ hs
      apply closure_mono
      intro x hx h₀
      apply hx
      change Complex.ofRealCLM (f x) = 0
      rw [h₀,map_zero]
    have ha := hp φ hφ
    rw [Pair,Lp.toTemperedDistribution_apply] at ha
    refine Eq.trans (integral_congr_ae ?_) ha
    filter_upwards with x
    change f x • (g-k) x = (f x : ℂ) • (g-k) x
    rw [Complex.coe_smul]
  filter_upwards [hv,Lp.coeFn_sub g k] with x hx he hu
  have hh := hx hu
  rw [he,Pi.sub_apply] at hh
  exact sub_eq_zero.mp hh

theorem silent {g : Data X} (h : ∀ᵐ x ∂volume, x ∈ U → g x = 0) :
    Off (Lp.toTemperedDistribution g) U := by
  intro φ hc ht
  rw [Lp.toTemperedDistribution_apply]
  apply integral_eq_zero_of_ae
  filter_upwards [h] with x hx
  by_cases he : φ x = 0
  · simp [he]
  simp [hx (ht (subset_tsupport _ he))]

#print axioms recover_load
#print axioms silent

end NonLocalLib.Application.I4.Exterior
