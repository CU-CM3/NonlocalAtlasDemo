module

public import NonLocalLib.Application.H9ContinueErrorWaveSolve
public import NonLocalLib.Application.H9ContinueErrorRates
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# H9 · The continuous comparison solution and the norms on the right of the estimates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E} {a : ℝ}

open NonLocalLib.Application.H9Generating

variable {F G : ℂ → E} {u v : ℕ → E} {P : ℂ → E →L[ℂ] E}
  {B : ℕ → E →L[ℂ] E} {f : ℂ → ℂ} {w : ℕ → ℂ} {t : ℝ}

open MeasureTheory

variable {D : ℝ → E} {T ξ q : ℝ}

/-- Inverse Laplace representation with the last source derivative
convolved against the inverse transform of z⁻ᵐ(zᵅ−A)⁻¹. For (11),
m=k and b=0. For (28), m=k−1. -/
def mild (M : Submodule ℂ (E × E)) (m : ℕ) (α θ : ℝ)
    (v Av b Ab : E) (Y : ℕ → ℝ → E) (t : ℝ) :=
  v + (t:ℂ) • b +
    (exactPulse M 1 α θ t Av + exactPulse M 2 α θ t Ab +
      (∑ i ∈ range m, exactPulse M (i+1) α θ t (Y i 0)) +
      ∫ s in Ioo 0 t, exactPulse M m α θ (t-s) (Y m s))

def derivativeNorm (k r : ℕ) (α t : ℝ) (Y : ℕ → ℝ → E) :=
  ∑ i ∈ range r, t^(α+(i:ℝ)+1-k)*‖Y (i+1) 0‖

def differentiate (Y : ℕ → ℝ → E) (i : ℕ) := Y (i+1)

theorem mild_sub (M : Submodule ℂ (E × E)) (hk : 2 ≤ k) (α θ t : ℝ)
    (v Av : E) (Y : ℕ → ℝ → E) :
    mild M k α θ v Av 0 0 Y t - v =
    exactPulse M 1 α θ t (Av+Y 0 0) +
      (∑ i ∈ range (k-2), exactPulse M (i+2) α θ t (init Y i)) +
      exactResidual M k α θ (terminal Y k) (Y k) t := by
  have he : (∑ i ∈ range k, exactPulse M (i+1) α θ t (Y i 0)) =
      (∑ i ∈ range (k-2), exactPulse M (i+2) α θ t (init Y i)) +
      exactPulse M 1 α θ t (Y 0 0) + exactPulse M k α θ t (terminal Y k) := by
    conv_lhs => rw [show k = (k-1)+1 by omega,sum_range_succ]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    congr 1
    conv_lhs => rw [show k-1 = (k-2)+1 by omega,sum_range_succ']
    rfl
  rw [mild,he,smul_zero,map_zero,map_add,exactResidual]
  abel

theorem mild_wave (M : Submodule ℂ (E × E)) (hk : 2 ≤ k) (α θ t : ℝ)
    (v Av b Ab : E) (Y : ℕ → ℝ → E) :
    mild M (k-1) α θ v Av b Ab (differentiate Y) t - v - (t:ℂ) • b =
    exactPulse M 1 α θ t (Av+Y 1 0) + exactPulse M 2 α θ t Ab +
      (∑ i ∈ range (k-3), exactPulse M (i+2) α θ t (init Y (i+1))) +
      exactResidual M (k-1) α θ (waveTerminal Y k) (Y k) t := by
  have he : (∑ i ∈ range (k-1), exactPulse M (i+1) α θ t (differentiate Y i 0)) =
      (∑ i ∈ range (k-3), exactPulse M (i+2) α θ t (init Y (i+1))) +
      exactPulse M 1 α θ t (Y 1 0) + exactPulse M (k-1) α θ t (waveTerminal Y k) := by
    rcases hk.eq_or_lt with rfl|hk
    · simp [differentiate,waveTerminal]
    rw [waveTerminal,ite_eq_right (by omega),terminal]
    conv_lhs => rw [show k-1 = (k-2)+1 by omega,sum_range_succ]
    rw [show k-2+1 = k-1 by omega,show differentiate Y (k-2) = Y (k-1) by
      rw [differentiate,show k-2+1=k-1 by omega]]
    congr 1
    conv_lhs => rw [show k-2 = (k-3)+1 by omega,sum_range_succ']
    rfl
  rw [mild,he,map_add,exactResidual,show differentiate Y (k-1) = Y k by
    rw [differentiate,Nat.sub_add_cancel (by omega : 1 ≤ k)]]
  abel

omit [NormedSpace ℂ E] in
theorem norm_terminal_sub (hk : 2 ≤ k) (α t : ℝ) (Y : ℕ → ℝ → E) :
    derivativeNorm k (k-1) α t Y = derivativeNorm k (k-2) α t Y + t^(α-1)*‖terminal Y k‖ := by
  unfold derivativeNorm
  conv_lhs => arg 1; rw [show k-1 = k-2+1 by omega]
  rw [sum_range_succ,terminal,show k-2+1=k-1 by omega,Nat.cast_sub hk]
  push_cast
  rw [show α+((k:ℝ)-2)+1-k=α-1 by ring]

omit [NormedSpace ℂ E] in
theorem norm_terminal_wave (hk : 2 ≤ k) (α t : ℝ) (Y : ℕ → ℝ → E) :
    derivativeNorm k (k-2) α t (differentiate Y) =
      derivativeNorm k (k-3) α t (differentiate Y) + t^(α-2)*‖waveTerminal Y k‖ := by
  rcases hk.eq_or_lt with rfl|hk
  · simp [waveTerminal,derivativeNorm]
  unfold derivativeNorm
  conv_lhs => arg 1; rw [show k-2 = k-3+1 by omega]
  rw [sum_range_succ,waveTerminal,ite_eq_right (by omega),terminal,
    show differentiate Y (k-3+1) = Y (k-1) by rw [differentiate,show k-3+1+1=k-1 by omega],
    Nat.cast_sub (show 3 ≤ k by omega)]
  push_cast
  rw [show α+((k:ℝ)-3)+1-k=α-2 by ring]

#print axioms mild_wave

end NonLocalLib.Application.H9Continue
