module

public import NonLocalLib.Kernel.ConservativeStep
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# T2 · Conservative updates on the full integer lattice

Du, Huang and LeFloch, arXiv:1611.08726v1, §§3.1–3.3, pp. 7–9.
https://arxiv.org/pdf/1611.08726v1

We use the exact version attached to the two Atlas claims. A finite positive
measure represents the one-sided kernel. The interval convention is (a,b].
For a density its endpoints have no effect. Index j represents offset j + 1,
and the final cell includes the partial interval up to δ.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.T2

open Set MeasureTheory NonLocalLib.Kernel.ConservativeStep

/-- Positive mesh spacing h, horizon δ and nonnegative time increment τ. -/
structure Grid where
  h : ℝ
  δ : ℝ
  τ : ℝ
  spacing : 0 < h
  horizon : 0 < δ
  time : 0 ≤ τ
  ω : Measure ℝ
  finite : IsFiniteMeasure ω
  unit : ω.real (Ioc 0 δ) = 1

namespace Grid

variable (m : Grid)

def count : ℕ := max ⌊m.δ / m.h⌋₊ 1

def cumulative (j : ℕ) : ℝ :=
  m.ω.real (Ioc 0 (if j < m.count then (j : ℝ) * m.h else m.δ))

def weight (j : ℕ) : ℝ :=
  (m.cumulative (j+1) - m.cumulative j) / (((j : ℝ) + 1) * m.h)

lemma count_pos : 0 < m.count := lt_of_lt_of_le (by decide : 0 < (1 : ℕ)) (le_max_right _ _)

lemma left_endpoint {j : ℕ} (hj : j < m.count) : (j : ℝ) * m.h ≤ m.δ := by
  rcases lt_max_iff.mp hj with h | h
  · exact (le_div_iff₀ m.spacing).mp
      ((Nat.cast_le.mpr h.le).trans (Nat.floor_le (div_nonneg m.horizon.le m.spacing.le)))
  · rw [Nat.lt_one_iff.mp h, Nat.cast_zero, zero_mul]
    exact m.horizon.le

lemma weight_nonneg (j : ℕ) (hj : j ∈ Finset.range m.count) : 0 ≤ m.weight j := by
  let : IsFiniteMeasure m.ω := m.finite
  have h := Finset.mem_range.mp hj
  apply div_nonneg _ (mul_pos (by positivity) m.spacing).le
  apply sub_nonneg.mpr
  unfold cumulative
  rw [ite_eq_left h]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  apply Ioc_subset_Ioc le_rfl
  split
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) m.spacing.le
  · exact m.left_endpoint h

def stencil : Stencil ℕ where
  active := Finset.range m.count
  offset := fun j => (j : ℤ) + 1
  coeff := fun j => m.τ * m.weight j
  nonneg := fun j hj => mul_nonneg m.time (m.weight_nonneg j hj)

lemma normalized :
    m.h * (∑ j ∈ Finset.range m.count, ((j : ℝ) + 1) * m.weight j) = 1 := by
  rw [Finset.mul_sum]
  calc
    _ = ∑ j ∈ Finset.range m.count, (m.cumulative (j+1) - m.cumulative j) := by
      apply Finset.sum_congr rfl
      intro j _
      have hh := m.spacing
      rw [weight]
      field_simp
    _ = _ := by
      rw [Finset.sum_range_sub]
      simp [cumulative, m.count_pos, m.unit]

/-- From normalization and positive integer offsets, the time step
restriction has no dependence on the number of active neighbors. -/
theorem cfl {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : m.τ / m.h * (A + B) ≤ 1) : m.stencil.cfl A B := by
  have hw : (∑ j ∈ Finset.range m.count, m.weight j) ≤ 1 / m.h := by
    rw [le_div_iff₀ m.spacing, mul_comm]
    refine le_trans ?_ m.normalized.le
    apply mul_le_mul_of_nonneg_left _ m.spacing.le
    apply Finset.sum_le_sum
    exact fun j hj => le_mul_of_one_le_left (m.weight_nonneg j hj) (by simp)
  have ht := mul_le_mul_of_nonneg_left hw m.time
  rw [mul_one_div, Finset.mul_sum] at ht
  exact (mul_le_mul_of_nonneg_right ht (add_nonneg ha hb)).trans hc

end Grid

open Grid

-- claim: T2-result-3@1
/-- For the integrated cell masses in (3.2)–(3.4), including the last
partial cell, the weighted first moment is exactly one. If δ < h, one
step reduces to a nearest-neighbor flux difference with coefficient τ/h.
The input is a nonnegative finite measure of unit mass on (0,δ] and a
uniform grid. No convergence of the updated states is asserted. -/
theorem reduction (m : Grid) (g : ℝ → ℝ → ℝ) (u : ℤ → ℝ) (i : ℤ) :
    m.h * (∑ j ∈ Finset.range m.count, ((j : ℝ) + 1) * m.weight j) = 1 ∧
    (m.δ < m.h → m.stencil.step g u i =
      u i - m.τ / m.h * (g (u i) (u (i+1)) - g (u (i-1)) (u i))) := by
  refine ⟨m.normalized, ?_⟩
  intro hsmall
  have hc : m.count = 1 := by
    rw [count, Nat.floor_eq_zero.mpr ((div_lt_one m.spacing).mpr hsmall)]
    rfl
  have hw : m.weight 0 = 1 / m.h := by
    simp [weight, cumulative, hc, m.unit]
  simp [Stencil.step, stencil, hc, hw, div_eq_mul_inv]

variable {a b A B : ℝ} {g : ℝ → ℝ → ℝ}

lemma secant {f : ℝ → ℝ} (hd : ∀ x ∈ Icc a b, ∃ p ∈ Icc 0 A, HasDerivAt f p x)
    (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    0 ≤ f y - f x ∧ f y - f x ≤ A * (y - x) := by
  rcases hxy.eq_or_lt with h | h
  · simp [h]
  have hc : ContinuousOn f (Icc x y) := by
    intro t ht
    obtain ⟨p, _, hp⟩ := hd t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
    exact hp.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Ioo x y) := by
    intro t ht
    obtain ⟨p, _, hp⟩ := hd t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩
    exact hp.differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, heq⟩ := exists_deriv_eq_slope f h hc hdiff
  obtain ⟨p, hp, he⟩ := hd t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩
  rw [he.deriv] at heq
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp heq]
  exact ⟨mul_nonneg hp.1 (sub_nonneg.mpr h.le), mul_le_mul_of_nonneg_right hp.2
    (sub_nonneg.mpr h.le)⟩

theorem fluxOfDerivatives
    (h1 : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∃ p ∈ Icc 0 A, HasDerivAt (fun t => g t y) p x)
    (h2 : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∃ p ∈ Icc (-B) 0, HasDerivAt (g x) p y) :
    Flux g a b A B := by
  constructor
  · intro x hx y hy hxy z hz
    exact secant (fun t ht => h1 t ht z hz) x hx y hy hxy
  · intro x hx y hy hxy z hz
    have hneg (t) (ht : t ∈ Icc a b) :
        ∃ p ∈ Icc 0 B, HasDerivAt (fun r => -g z r) p t := by
      obtain ⟨p, hp, hd⟩ := h2 z hz t ht
      exact ⟨-p, ⟨neg_nonneg.mpr hp.2, neg_le.mp hp.1⟩, hd.neg⟩
    simpa only [neg_sub_neg] using secant hneg x hx y hy hxy

-- claim: T2-result-4@1
/-- For (3.4) on all integer cells, separate bounds A and B on the two
signed flux derivatives and CFL condition (3.9) preserve the initial range
and prevent growth of total variation at every time level. The kernel enters
through unit nonnegative cell masses. We assume finite initial variation
and derivatives on the data interval. The proof uses ℓ¹ contraction of
differences, so the two states themselves need not be summable. It does
not address entropy convergence under mesh refinement. -/
theorem maximumAndVariation (m : Grid) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h1 : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∃ p ∈ Icc 0 A, HasDerivAt (fun t => g t y) p x)
    (h2 : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∃ p ∈ Icc (-B) 0, HasDerivAt (g x) p y)
    (hc : m.τ / m.h * (A + B) ≤ 1) (u : ℤ → ℝ) (hu : ∀ i, u i ∈ Icc a b)
    (htv : Summable (fun i => |u (i+1) - u i|)) (n : ℕ) :
    let U := (m.stencil.step g)^[n] u
    (∀ i, U i ∈ Icc a b) ∧ Summable (fun i => |U (i+1) - U i|) ∧
    (∑' i, |U (i+1) - U i|) ≤ ∑' i, |u (i+1) - u i| :=
  m.stencil.iterate (fluxOfDerivatives h1 h2) (m.cfl ha hb hc) hu htv n

#print axioms reduction
#print axioms maximumAndVariation

end NonLocalLib.Application.T2
