module

public import NonLocalLib.Application.C9RotationDual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directional Hilbert transforms for every finite exponent above one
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

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


theorem skew {z : X → ℂ} (h : Symbol z) (he : ∀ ξ, conj (z ξ) = -z ξ)
    (U V : Field n) : (∫ x, act z U x * V x) = -(∫ x, U x * act z V x) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg,← embedded_pair,← embedded_pair,L2.inner_def,L2.inner_def,← integral_neg]
  apply integral_congr_ae
  filter_upwards [h.apply U,h.apply V] with ξ h1 h2
  rw [h1,h2,RCLike.inner_apply,RCLike.inner_apply,map_mul,he]
  ring

theorem Bounded.transpose (h : r.HolderConjugate a) (hC : 0 ≤ C) (hb : Bounded T a C)
    (he : ∀ U V : Field n, (∫ x, T U x * V x) = -(∫ x, U x * T V x)) :
    Bounded T r C := by
  intro U hu
  apply by_pairing h (mul_nonneg hC (size_nn r U))
  intro V hv
  rw [he,abs_neg]
  exact (pair_bound h hu (hb V hv).1).trans
    ((mul_le_mul_of_nonneg_left (hb V hv).2 (size_nn _ _)).trans_eq (by ring))

theorem hilbert_bound (n : ℕ) (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Space n, d ≠ 0 → Bounded (hilbert d) r C := by
  have hr' := one_pos.trans hr
  by_cases he : 2 ≤ r
  · obtain ⟨C,hC,h⟩ := hilbert_high n he
    exact ⟨C^r⁻¹,by positivity,fun d hd => (h d hd).bounded hr' hC.le⟩
  have hq := conj_ex hr
  have hp : 2 ≤ r/(r-1) := (le_div_iff₀ (by linarith : 0 < r-1)).mpr (by linarith)
  obtain ⟨C,hC,h⟩ := hilbert_high n hp
  refine ⟨C^(r/(r-1))⁻¹,by positivity,?_⟩
  intro d hd
  apply ((h d hd).bounded (exp_pos hq.symm) hC.le).transpose hq (by positivity)
  exact skew (sign_symbol d) (fun ξ => by simp [signM])

#print axioms hilbert_bound

end NonLocalLib.Application.C9.Rotation
