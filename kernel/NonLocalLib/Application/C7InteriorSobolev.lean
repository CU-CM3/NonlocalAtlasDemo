module

public import NonLocalLib.Application.C7InteriorLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · The inhomogeneous Sobolev space and its homogeneous seminorm
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7.Interior
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open C9 C9.Dirichlet E6Continue.Spectral

variable {n : ℕ} {s b : ℝ}
local notation "X" => C9.Space n


def InSobolev (t : ℝ) (U : VectorField n) : Prop :=
  Integrable (fun ξ => (1+freqSq ξ)^t * density U ξ)

def seminorm (t : ℝ) (U : VectorField n) : ℝ := √(∫ ξ, energyDensity t U ξ)

theorem sobolev_of_energy {t : ℝ} (ht : 0 ≤ t) (U : VectorField n)
    (hi : Integrable (energyDensity t U)) : InSobolev t U := by
  have hm : Measurable (fun ξ : X => (1+freqSq ξ)^t) := by unfold freqSq; fun_prop
  refine (((density_int U).1.add hi).const_mul ((2:ℝ)^t)).mono_nonneg
    (hm.mul (density_meas U)).aestronglyMeasurable ?_ ?_
  · exact Eventually.of_forall fun ξ => mul_nonneg
      (Real.rpow_nonneg (by unfold freqSq; positivity) _) (density_nn _ _)
  filter_upwards with ξ
  dsimp only [Pi.add_apply,energyDensity]
  rw [order_sq,← one_add_mul,← mul_assoc]
  have hq : 0 ≤ freqSq ξ := sq_nonneg _
  apply mul_le_mul_of_nonneg_right _ (density_nn _ _)
  rcases le_total (freqSq ξ) 1 with he|he
  · exact (Real.rpow_le_rpow (by positivity) (show 1+freqSq ξ ≤ 2 by linarith) ht).trans
      (le_mul_of_one_le_right (by positivity) (by have := Real.rpow_nonneg hq t; linarith))
  exact (Real.rpow_le_rpow (by positivity) (show 1+freqSq ξ ≤ 2*freqSq ξ by linarith) ht).trans
    (by
      rw [Real.mul_rpow (by positivity) hq]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))

open scoped ContDiff

theorem regularity [NeZero n] {k η : C9.Space n → ℝ} {Ω : Set (C9.Space n)}
    (K : Law s b k) (hΩ : Bornology.IsBounded Ω) (hd : ContDiff ℝ ∞ η)
    (hk : HasCompactSupport η) (hs : tsupport η ⊆ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ f u : VectorField n, Solves Ω k f u →
      ∃ v : VectorField n, (∀ᵐ x : X, v x = η x • u x) ∧
        InSobolev (2*s) v ∧ Integrable (energyDensity (2*s) v) ∧
        seminorm (2*s) v ≤ C * ‖f‖ := by
  obtain ⟨A,h⟩ := of_smooth hd hk
  obtain ⟨D,hD,H⟩ := h.uniform K hΩ hs
  have hp := K.pos
  have hl := K.small
  have hc : 0 < coefficient X (2*s) := coefficient_pos ⟨by linarith,by linarith⟩
  refine ⟨coefficient X (2*s) * D,by positivity,fun f u hu => ?_⟩
  obtain ⟨hi,he⟩ := limit_bound hp hl (h.mul u) (H f u hu)
  refine ⟨h.mul u,h.mul_ae _,sobolev_of_energy (by positivity) _ hi,hi,?_⟩
  rw [seminorm,mul_assoc]
  exact (Real.sqrt_le_sqrt he).trans_eq (Real.sqrt_sq (by positivity))

end NonLocalLib.Application.C7.Interior
