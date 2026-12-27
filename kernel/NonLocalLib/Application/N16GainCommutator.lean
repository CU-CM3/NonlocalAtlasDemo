module

public import NonLocalLib.Application.N16GainDouble
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Moving the cutoff between the solution and test function
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}

open scoped SchwartzMap ContDiff

variable {n : ℕ}
local notation "X" => C9.Space n
variable {x y z v ξ ζ : C9.Space n}


variable {U V F G : C9.Space n → ℂ} {Ω : Set (C9.Space n)}

variable {h g : C9.Space n → ℝ}
local notation "μ₂" => Measure.prod (volume : Measure (C9.Space n)) (volume : Measure (C9.Space n))

variable {κ : C9.Space n → ℂ}

theorem energy_sym (s : ℝ) (U V : X → ℂ) : energy s U V = energy s V U := by
  unfold energy
  exact integral_congr_ae (Eventually.of_forall fun x => congrArg (fun y => P s x * y) (pair_swap (U x) (V x)))

theorem energy_entry (hs : 0 < s) (hl : s < 1) (hk : Mask κ) (hu : Reg s U) (hv : Reg s V) :
    energy s (conv κ U) V = ∫ p, entry s κ U V p ∂μ₂ := by
  rw [integral_prod _ (entry_int hs hl hk hu hv)]
  apply integral_congr_ae
  filter_upwards [conv_int hk hu hs.le] with x h
  simp only [entry,pair,conv,integral_const_mul]
  rw [← integral_mul_const]
  exact congrArg (fun t => P s x * t) (integral_re (h.mul_const (conj (V x)))).symm

def error (s : ℝ) (κ U V : X → ℂ) (p : X × X) :=
  entry s κ U V p - entry s κ V U p.swap

theorem error_eq (hk : Mask κ) (s : ℝ) (U V : X → ℂ) (x y : X) :
    error s κ U V (x,y) = (P s x - P s y) * pair (κ (x-y)*U y) (V x) := by
  simp only [error,entry,Prod.swap_prod_mk]
  rw [sub_mul,pair_swap (κ (y-x)*V x),pair_comm,← hk.herm,neg_sub]

theorem error_integral (hs : 0 < s) (hl : s < 1) (hk : Mask κ) (hu : Reg s U) (hv : Reg s V) :
    Integrable (error s κ U V) μ₂ ∧
      (∫ p, error s κ U V p ∂μ₂) = energy s (conv κ U) V - energy s U (conv κ V) := by
  have hi := entry_int hs hl hk hu hv
  have hj : Integrable (fun p : X × X => entry s κ V U p.swap) μ₂ :=
    (entry_int hs hl hk hv hu).swap
  refine ⟨hi.sub hj,?_⟩
  unfold error
  rw [integral_sub hi hj,integral_prod_swap,energy_sym s U,
    energy_entry hs hl hk hu hv,energy_entry hs hl hk hv hu]

theorem error_bound (hs : 0 < s) (hl : s < 1) (ha : 0 < σ) (hb : σ < 1/2)
    (hk : Mask κ) (U V : X → ℂ) {δ : ℝ} (hd : 0 < δ) (p : X × X) :
    |error s κ U V p| ≤ δ⁻¹*right (major κ) (mass s U) p +
      δ*left (major κ) (mass (s-σ) V) p := by
  obtain ⟨x,y⟩ := p
  rw [error_eq hk,abs_mul]
  refine (mul_le_mul (symbol_difference hs hl ha hb x y) (pair_bound _ _)
    (abs_nonneg _) (by have := W_pos s y; have := W_pos (s-σ) x; positivity)).trans ?_
  rw [norm_mul]
  have hy := mul_le_mul_of_nonneg_left
    (young (u := W s y * ‖U y‖) (v := W (s-σ) x * ‖V x‖) hd) (major_nn κ (x-y))
  simp only [left,right,mass,major] at hy ⊢
  linarith only [hy]

end NonLocalLib.Application.N16.Gain
