module

public import NonLocalLib.Application.F1EndpointCube
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Respect the a.e. equivalence class of a Sobolev function
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {X Y : E}
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
open Module
namespace Region
variable {D : Region E}

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem kernel_ae {v : E → ℝ} (h : f =ᵐ[D.μ] v) (s p : ℝ) :
    kernel s p f =ᵐ[D.pairs] kernel s p v := by
  have l := (Measure.quasiMeasurePreserving_fst (ν := D.μ)).ae h
  have r := (Measure.quasiMeasurePreserving_snd (μ := D.μ)).ae h
  unfold pairs
  filter_upwards [l,r] with x hl hr
  rw [kernel,kernel,raw,raw,hl,hr]

theorem representatives (g : Orders (finrank ℝ E) s p) (hf : Integrable f D.μ)
    (he : Integrable (kernel s p f) D.pairs) :
    Integrable (deviation (critical (finrank ℝ E) s p) (D.center f) f) D.μ ∧
    D.denom⁻¹ * (((finrank ℝ E:ℝ)-s*p)^(p-1)/(1-s)) *
      D.moment (critical (finrank ℝ E) s p) f ^ ratio (finrank ℝ E) s p ≤ D.energy s p f := by
  let v := hf.aestronglyMeasurable.mk f
  have h : f =ᵐ[D.μ] v := hf.aestronglyMeasurable.ae_eq_mk
  have hv := hf.congr h
  have k := kernel_ae h s p
  have e : D.FiniteEnergy s p v :=
    ⟨hf.aestronglyMeasurable.measurable_mk,he.congr k⟩
  have d (q) : deviation q (D.center f) f =ᵐ[D.μ] deviation q (D.center v) v := by
    have a : D.center f = D.center v := integral_congr_ae h
    filter_upwards [h] with x hx
    rw [deviation,deviation,a,hx]
  refine ⟨(mean g e hv).1.congr (d _).symm,?_⟩
  unfold moment energy
  rw [integral_congr_ae (d _),integral_congr_ae k]
  exact estimate g e hv

end Region

end NonLocalLib.Application.F1.Endpoint
