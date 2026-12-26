module

public import NonLocalLib.Application.H9ContinueErrorDerivative
public import NonLocalLib.Application.H9ContinueErrorJet
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# H9 · Actual samples of (8), (9) and (27), including BDF2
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

def init (Y : ℕ → ℝ → E) (i : ℕ) := Y (i+1) 0

def samples (f : ℝ → E) (τ : ℝ) (j : ℕ) := f (j*τ)

def terminal (Y : ℕ → ℝ → E) (k : ℕ) := Y (k-1) 0

def waveTerminal (Y : ℕ → ℝ → E) (k : ℕ) := if k = 2 then 0 else terminal Y k

theorem polynomial_at (i j : ℕ) (τ : ℝ) (x : E) :
    polynomialSample τ j x i = divided j (i*τ) • x := by
  rw [polynomialSample,divided,ofReal_mul,ofReal_natCast,mul_pow,smul_smul,
    div_mul_eq_mul_div,mul_comm ((τ:ℂ)^j)]

theorem taylor_at (τ : ℝ) (m j : ℕ) (D : ℕ → E) :
    taylorSample τ m D j = ∑ i ∈ range m, divided (i+1) (j*τ) • D i :=
  sum_congr rfl fun i _ => polynomial_at j (i+1) τ (D i)

theorem positivePower_at (ht : 0 ≤ t) :
    positivePower k t = divided (k-1) t := by
  rw [positivePower,ite_eq_left ht,divided]

variable [CompleteSpace E] {Y : ℕ → ℝ → E}

theorem TimeDerivatives.taylor (h : TimeDerivatives Y k T)
    (hD : IntegrableOn (Y k) (Ioo 0 T)) (ht : t ∈ Icc 0 T) (hj : j < k) :
    Y 0 t = Y 0 0 + (∑ i ∈ range j, divided (i+1) t • init Y i) +
      taylorTail (Y (j+1)) (j+1) t := by
  induction j with
  | zero =>
    have hd : ∀ s ∈ Ioo 0 t, HasDerivAt (Y 0) (Y 1 s) s :=
      fun s hs => h.deriv 0 hj s (Ioo_subset_Ioo le_rfl ht.2 hs)
    have he := derivative_integral ht.1 ((h.cont _ hj).mono (Icc_subset_Icc le_rfl ht.2))
      hd (h.integrable hD ht.2 hj)
    rw [sum_range_zero,add_zero,taylor_integral]
    simp only [divided,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_smul]
    rw [he]
    abel
  | succ j ih =>
    rw [ih (by omega),h.parts hD ht hj,sum_range_succ,init]
    simp only [init,add_assoc]

theorem TimeDerivatives.sample (h : TimeDerivatives Y k T)
    (hD : IntegrableOn (Y k) (Ioo 0 T)) (hk : 2 ≤ k) (ht : j*τ ∈ Icc 0 T) :
    samples (Y 0) τ j = Y 0 0 + taylorSample τ (k-2) (init Y) j +
      residual k (terminal Y k) (Y k) (j*τ) := by
  have ha : k-1+1 = k := by omega
  have he := h.taylor hD ht (show k-1 < k by omega)
  rw [ha,show k-1=k-2+1 by omega,sum_range_succ] at he
  rw [samples,taylor_at,residual,positivePower_at ht.1,terminal]
  rw [show k-1=k-2+1 by omega]
  simpa only [init,add_assoc] using he

theorem TimeDerivatives.sub_data (h : TimeDerivatives Y k T)
    (hD : IntegrableOn (Y k) (Ioo 0 T)) (hk : 2 ≤ k) (ht : j*τ ∈ Icc 0 T) :
    subRemainder τ (k-2) (init Y) (samples (Y 0) τ) j =
      residual k (terminal Y k) (Y k) (j*τ) := by
  rw [subRemainder,h.sample hD hk ht,show samples (Y 0) τ 0 = Y 0 0 by simp [samples]]
  abel

theorem TimeDerivatives.wave_data (h : TimeDerivatives Y k T)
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

#print axioms TimeDerivatives.sample

end NonLocalLib.Application.H9Continue
