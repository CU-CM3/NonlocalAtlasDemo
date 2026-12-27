module

public import NonLocalLib.Application.N4MeshAdmissible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding a translated difference by contributions from the two endpoints
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open Module

variable {E : Type*} [NormedAddCommGroup E]
    {s p L A B h C R r t ε : ℝ} {u v f g : E → ℝ} {Ω K : Set E} {x y z a : E}


/-- Either the endpoint controls the whole difference, or it pays twice its own
square. In the latter case the opposite endpoint can be treated independently. -/
def Pays (u : E → ℝ) (P : E → E → ℝ) (z x : E) : Prop :=
  0 ≤ P z x ∧ ((u (z+x)-u x)^2 ≤ P z x ∨ 2*(u x)^2 ≤ P z x)

theorem endpoints {P : E → E → ℝ} (ha : Pays u P z x) (hb : Pays u P (-z) (z+x)) :
    (u (z+x)-u x)^2 ≤ P z x + P (-z) (z+x) := by
  rcases ha with ⟨h,a|a⟩
  · exact a.trans (le_add_of_nonneg_right hb.1)
  rcases hb with ⟨_,b|b⟩
  · rw [neg_add_cancel_left,sub_sq_comm] at b
    exact b.trans (le_add_of_nonneg_left h)
  linarith only [a,b,sq_nonneg (u (z+x)+u x)]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem pay_shift {P : E → E → ℝ} (hu : MemLp u 2 μ)
    (hp : ∀ z : E, ∀ᵐ x ∂μ, Pays u P z x)
    (hc : ∀ z : E, ‖z‖ ≤ 1 → Integrable (P z) μ ∧
      (∫ x, P z x ∂μ) ≤ C*‖z‖^p)
    (z : E) (hz : ‖z‖ ≤ 1) : shift μ u z ≤ (2*C)*‖z‖^p := by
  obtain ⟨h1,h2⟩ := hc z hz
  obtain ⟨h3,h4⟩ := hc (-z) (by rwa [norm_neg])
  have hm := measurePreserving_add_left μ z
  have hi : Integrable (fun x => P (-z) (z+x)) μ := hm.integrable_comp_of_integrable h3
  have h : shift μ u z ≤ ∫ x, P z x + P (-z) (z+x) ∂μ := by
    apply integral_mono_ae (shift_sq hu z) (h1.add hi)
    filter_upwards [hp z,hm.quasiMeasurePreserving.ae (hp (-z))] with x ha hb
    exact endpoints ha hb
  rw [integral_add h1 hi,integral_add_left_eq_self] at h
  rw [norm_neg] at h4
  linarith only [h,h2,h4]

end NonLocalLib.Application.N4.Conforming
