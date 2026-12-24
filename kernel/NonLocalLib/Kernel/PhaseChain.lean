module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A lower bound on a chain crossing a phase ramp

For a lift of one complete turn, subdivisions shorter than half the ramp
have the following alternative. Either a short edge costs at least π², or
the integer label cannot change on any edge and the long edge costs 4π².
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real

namespace NonLocalLib.Kernel.PhaseChain

def domain : Set ℝ := Ioo (-1) 1

/-- A single turn over an interval of length δ, constant on either side. -/
def ramp (δ x : ℝ) : ℝ := (2 * π / δ) * min (max x 0) δ

def agrees (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Complex.exp ((f x : ℂ) * Complex.I) = Complex.exp ((ramp δ x : ℂ) * Complex.I)

/-- An almost-everywhere condition suffices. -/
def Lift (δ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ᵐ x : ℝ, x ∈ domain → agrees δ f x

/-- Square difference restricted to increments with both endpoints in the domain. -/
def cost (f : ℝ → ℝ) (h x : ℝ) : ℝ := by
  classical
  exact if x ∈ domain ∧ x + h ∈ domain then (f (x+h) - f x)^2 else 0

variable {δ h H x y : ℝ} {f : ℝ → ℝ}

theorem cost_nonneg (f : ℝ → ℝ) (h x : ℝ) : 0 ≤ cost f h x := by
  unfold cost
  split <;> positivity

theorem agrees.label (hx : agrees δ f x) :
    ∃ k : ℤ, f x - ramp δ x = (k:ℝ) * (2*π) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hx
  refine ⟨k, ?_⟩
  have hi := congrArg Complex.im hk
  simp at hi
  linarith

/-- The chosen ramp varies by at most π over a short edge. -/
theorem ramp_short (hδ : 0 < δ) (h0 : 0 ≤ h) (hh : 2*h ≤ δ) (x : ℝ) :
    |ramp δ (x+h) - ramp δ x| ≤ π := by
  have hb : |min (max (x+h) 0) δ - min (max x 0) δ| ≤ δ / 2 := by
    rw [abs_le]
    simp only [min_def, max_def]
    split_ifs <;> constructor <;> linarith
  rw [ramp, ramp, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * π / δ)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * π / δ)).trans_eq
    (by field_simp)

/-- Small lift increments conserve the label. -/
theorem same_label (hx : agrees δ f x) (hy : agrees δ f y)
    (hf : |f y - f x| < π) (hr : |ramp δ y - ramp δ x| ≤ π) :
    f y - ramp δ y = f x - ramp δ x := by
  obtain ⟨k, hk⟩ := hx.label
  obtain ⟨l, hl⟩ := hy.label
  by_cases h : l = k
  · rw [hl, hk, h]
  have h1 : (1:ℝ) ≤ |(l:ℝ) - (k:ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
  have h2 : 2*π ≤ |(f y - f x) - (ramp δ y - ramp δ x)| := by
    rw [show f y - f x - (ramp δ y - ramp δ x) = ((l:ℝ)-(k:ℝ)) * (2*π) by
      rw [sub_mul]; linarith, abs_mul, abs_of_pos (by positivity : 0 < 2*π)]
    exact le_mul_of_one_le_left (by positivity) h1
  linarith [h2.trans (abs_sub _ _)]

/-- Uniform pointwise estimate with no measurability or integrability of labels. -/
theorem crossing (hδ : 0 < δ) (hH : H ∈ Ioo (2*δ) 1)
    {N : ℕ} (hn : 0 < N) (hh : 2 * (H / N) ≤ δ) (hx : x ∈ Ioo (δ - H) 0)
    (hf : ∀ j : ℕ, j ≤ N → x + j * (H / N) ∈ domain → agrees δ f (x + j * (H / N))) :
    π^2 ≤ cost f H x + ∑ j ∈ Finset.range N, cost f (H / N) (x + j * (H / N)) := by
  let d := H / (N:ℝ)
  let y := fun j : ℕ => x + j * d
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  have hd : 0 < d := div_pos (by linarith [hH.1]) hN
  have he : y N = x + H := by unfold y d; field_simp
  have hstart : y 0 = x := by simp [y]
  have hstep (j : ℕ) : y (j+1) = y j + d := by simp [y, add_mul, add_assoc]
  have hI (j : ℕ) (hj : j ≤ N) : y j ∈ domain := by
    have ht : y j ≤ y N := add_le_add_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hd.le) _
    rw [he] at ht
    have hxj : x ≤ y j := le_add_of_nonneg_right (by positivity)
    exact ⟨by linarith [hx.1, hH.2], by linarith [hx.2, hH.2]⟩
  have hshort : ∀ j < N, 0 ≤ cost f d (y j) := fun _ _ => cost_nonneg _ _ _
  by_contra! hbad
  have hconst (j : ℕ) (hj : j ≤ N) : f (y j) - ramp δ (y j) = f x - ramp δ x := by
    induction j with
    | zero => rw [hstart]
    | succ j ih =>
      have hj' := Nat.lt_of_succ_le hj
      have hcost : cost f d (y j) < π^2 :=
        ((Finset.single_le_sum (f := fun i => cost f d (y i))
          (fun i hi => hshort i (Finset.mem_range.mp hi)) (Finset.mem_range.mpr hj')).trans
            (le_add_of_nonneg_left (cost_nonneg f H x))).trans_lt hbad
      have hsq : (f (y (j+1)) - f (y j))^2 < π^2 := by
        rw [cost, ite_eq_left ⟨hI j hj'.le, by rw [← hstep]; exact hI _ hj⟩, ← hstep] at hcost
        exact hcost
      have hdist : |f (y (j+1)) - f (y j)| < π := by
        exact lt_of_pow_lt_pow_left₀ 2 Real.pi_pos.le (by rw [sq_abs]; exact hsq)
      have hr : |ramp δ (y (j+1)) - ramp δ (y j)| ≤ π := by
        rw [hstep]; exact ramp_short hδ hd.le hh _
      exact (same_label (hf j hj'.le (hI j hj'.le)) (hf _ hj (hI _ hj)) hdist hr).trans
        (ih hj'.le)
  have hw := hconst N le_rfl
  rw [he, show ramp δ x = 0 by
    rw [ramp, max_eq_right hx.2.le, min_eq_left hδ.le, mul_zero],
    show ramp δ (x+H) = 2*π by
      rw [ramp, min_eq_right ((by linarith [hx.1] : δ ≤ x+H).trans (le_max_left _ _))]
      field_simp] at hw
  have hlong : cost f H x = (2*π)^2 := by
    have h1 : x ∈ domain := hstart ▸ hI 0 (Nat.zero_le N)
    have h2 : x+H ∈ domain := he ▸ hI N le_rfl
    rw [cost, ite_eq_left ⟨h1, h2⟩, show f (x+H) - f x = 2*π by linarith]
  have htotal : 0 ≤ ∑ j ∈ Finset.range N, cost f (H / N) (x + j * (H / N)) :=
    Finset.sum_nonneg (fun _ _ => cost_nonneg _ _ _)
  nlinarith [sq_nonneg π]

end NonLocalLib.Kernel.PhaseChain
