module

public import NonLocalLib.Application.H9ContinueErrorJet
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Reassembling the corrected polynomial samples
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

theorem conv_eq (w : ℕ → ℂ) (he : ∀ i ≤ n, u i = v i) : conv w u n = conv w v n := by
  apply sum_congr rfl
  intro p hp
  have hh := (Finset.mem_antidiagonal.mp hp).symm
  rw [he p.2 (by omega)]

theorem conv_add (w : ℕ → ℂ) (u v : ℕ → E) (n : ℕ) :
    conv w (fun i => u i+v i) n = conv w u n + conv w v n := by
  simp [conv,smul_add,sum_add_distrib]

theorem conv_sum (w : ℕ → ℂ) (u : ℕ → ℕ → E) (m n : ℕ) :
    conv w (fun i => ∑ j ∈ range m, u j i) n = ∑ j ∈ range m, conv w (u j) n := by
  simp only [conv,Finset.smul_sum]
  rw [sum_comm]

theorem sub_sum (τ : ℝ) (k m : ℕ) (b : ℕ → ℕ → ℂ) (D : ℕ → E) (j : ℕ) :
    taylorSample τ m D j + startSample τ k m 1 b D j =
      ∑ i ∈ range m, subJet τ k (i+1) (b (i+1)) (D i) j := by
  simp only [taylorSample,startSample,subJet,polynomialSample,taylorScale,sum_add_distrib]

theorem wave_sum (τ : ℝ) (k m : ℕ) (b : ℕ → ℕ → ℂ) (D : ℕ → E) (j : ℕ) :
    conv (ordinary k τ) (taylorSample τ m D) j + startSample τ k m 0 b D j =
      ∑ i ∈ range m, waveJet τ k (i+1) (b (i+1)) (D i) j := by
  unfold waveJet startSample
  rw [sum_add_distrib,← conv_sum (ordinary k τ)
    (fun i => polynomialSample τ (i+1) (D i))]
  rfl

theorem wave_first_split (hk : 2 ≤ k) (τ : ℝ) (b : ℕ → ℕ → ℂ) (D : ℕ → E) (j : ℕ) :
    (∑ i ∈ range (k-2), waveJet τ k (i+1) (b (i+1)) (D i) j) +
      (if k = 2 then conv (ordinary k τ) (polynomialSample τ 1 (D 0)) j else 0) =
    waveJet τ k 1 (initialCorrection k b) (D 0) j +
      ∑ i ∈ range (k-3), waveJet τ k (i+2) (b (i+2)) (D (i+1)) j := by
  rcases hk.eq_or_lt with rfl|h
  · have h : start 2 0 j = 0 := by simp [start,startup,noInitial]
    simp [waveJet,initialCorrection,h]
  · rw [ite_eq_right (by omega),add_zero,show k-2=k-3+1 by omega,sum_range_succ',add_comm,
      initialCorrection,ite_eq_right (by omega)]

#print axioms wave_first_split

end NonLocalLib.Application.H9Continue
