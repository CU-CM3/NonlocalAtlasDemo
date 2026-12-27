module

public import NonLocalLib.Application.C9RotationDirection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform strong bound at every positive even exponent
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Rotation
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

theorem even_est {m : ℕ} (hm : 2 ≤ m) (he : Even m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : X), d ≠ 0 → ∀ U : Field n,
      Integrable (trans n U : X → ℂ) → MemLp U m volume →
      Integrable (fun x => ‖hilbert d U x‖ ^ m) ∧
      (∫ x, ‖hilbert d U x‖ ^ m) ≤ C * ∫ x, ‖U x‖ ^ m := by
  obtain ⟨C,hC,h⟩ := even_bound he
  refine ⟨C,hC,?_⟩
  intro d hd U hi hu
  obtain ⟨h1,h2⟩ := (projected_pos d U).moment hd (projected_int d hi)
    (analyticPart d U) (projected_ae d U) hm
  have h3 : Integrable (fun x => (analyticPart d U x ^ m).re) := h1.re
  have h4 : (∫ x, (analyticPart d U x ^ m).re) = 0 :=
    (integral_re h1).trans (by rw [h2];rfl)
  have h5 := hu.integrable_norm_pow (by omega)
  have inequality : (fun x => ‖hilbert d U x‖ ^ m) ≤ᵐ[volume]
      (fun x => 2 * (analyticPart d U x ^ m).re + C * ‖U x‖ ^ m) := by
    filter_upwards [analytic_ae d U] with x hx
    have a := h (analyticPart d U x)
    simpa [hx] using a
  have r := h3.const_mul (2:ℝ)
  have l := h5.const_mul C
  have hh : Integrable (fun x => ‖hilbert d U x‖ ^ m) := by
    apply (r.add l).mono' ((Lp.stronglyMeasurable (hilbert d U)).norm.pow m).aestronglyMeasurable
    filter_upwards [inequality] with x hx
    simp only [Pi.pow_apply,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact hx
  refine ⟨hh,(integral_mono_ae hh (r.add l) inequality).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add r l,integral_const_mul,integral_const_mul,h4,mul_zero,zero_add]

#print axioms even_est

end NonLocalLib.Application.C9.Rotation
