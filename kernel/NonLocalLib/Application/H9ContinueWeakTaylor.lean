module

public import NonLocalLib.Application.H9ContinueWeakData
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Taylor expansion for integral derivatives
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

variable [CompleteSpace E] {Y : ℕ → ℝ → E}

theorem WeakTimeDerivatives.taylor (h : WeakTimeDerivatives Y k T)
    (hD : IntegrableOn (Y k) (Ioo 0 T)) (ht : t ∈ Icc 0 T) (hj : j < k) :
    Y 0 t = Y 0 0 + (∑ i ∈ range j, divided (i+1) t • init Y i) +
      taylorTail (Y (j+1)) (j+1) t := by
  induction j with
  | zero =>
    rw [sum_range_zero,add_zero,taylor_integral]
    simp only [divided,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_smul]
    exact h.primitive _ hj _ ht
  | succ j ih =>
    rw [ih (by omega),h.parts hD ht hj,sum_range_succ,init]
    simp only [init,add_assoc]

theorem WeakTimeDerivatives.sample (h : WeakTimeDerivatives Y k T)
    (hD : IntegrableOn (Y k) (Ioo 0 T)) (hk : 2 ≤ k) (ht : j*τ ∈ Icc 0 T) :
    samples (Y 0) τ j = Y 0 0 + taylorSample τ (k-2) (init Y) j +
      residual k (terminal Y k) (Y k) (j*τ) := by
  have ha : k-1+1 = k := by omega
  have he := h.taylor hD ht (show k-1 < k by omega)
  rw [ha,show k-1=k-2+1 by omega,sum_range_succ] at he
  rw [samples,taylor_at,residual,positivePower_at ht.1,terminal]
  rw [show k-1=k-2+1 by omega]
  simpa only [init,add_assoc] using he

theorem WeakTimeDerivatives.sub_data (h : WeakTimeDerivatives Y k T)
    (hD : IntegrableOn (Y k) (Ioo 0 T)) (hk : 2 ≤ k) (ht : j*τ ∈ Icc 0 T) :
    subRemainder τ (k-2) (init Y) (samples (Y 0) τ) j =
      residual k (terminal Y k) (Y k) (j*τ) := by
  rw [subRemainder,h.sample hD hk ht,show samples (Y 0) τ 0 = Y 0 0 by simp [samples]]
  abel

theorem WeakTimeDerivatives.wave_data (h : WeakTimeDerivatives Y k T)
    (hD : IntegrableOn (Y k) (Ioo 0 T)) (hk : 2 ≤ k) (ht : j*τ ∈ Icc 0 T)
    (h₀ : Y 0 0 = 0) :
    waveRemainder τ (k-2) (init Y) (samples (Y 0) τ) j =
      (if k = 2 then polynomialSample τ 1 (init Y 0) j else 0) +
      residual k (waveTerminal Y k) (Y k) (j*τ) := by
  rw [waveRemainder,h.sample hD hk ht,h₀,zero_add,add_sub_cancel_left,waveTerminal]
  rcases hk.eq_or_lt with rfl|h
  · rw [ite_eq_left rfl,ite_eq_left rfl,residual,residual,smul_zero,zero_add,
      polynomial_at,positivePower_at ht.1]
    rfl
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),zero_add]

#print axioms WeakTimeDerivatives.sample

end NonLocalLib.Application.H9Continue
