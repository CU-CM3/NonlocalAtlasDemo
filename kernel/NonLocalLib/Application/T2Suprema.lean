module

public import NonLocalLib.Application.T2ConservativeFlux

/-!
# T2 · Monotonicity under the two separate CFL suprema

Du, Huang and LeFloch, arXiv:1611.08726v1 (2016), (2.1)–(2.5),
(3.2)–(3.11) and Lemma 3.1(ii)–(iv), PDF pp. 4 and 8–9.
https://arxiv.org/pdf/1611.08726v1
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Quadrature
open Set MeasureTheory NonLocalLib.Kernel.ConservativeStep
open scoped ENNReal

def D₁ (g : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (fun t => g t y) x
def D₂ (g : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (g x) y

def magnitudes (D : ℝ → ℝ → ℝ) (a b : ℝ) :=
  {v : ℝ | ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, v = |D x y|}

def bound (D : ℝ → ℝ → ℝ) (a b : ℝ) := sSup (magnitudes D a b)

/-- The differentiability, sign and boundedness hypotheses of (2.3)–(2.5)
only on the square of relevant states. -/
structure Admissible (g : ℝ → ℝ → ℝ) (a b : ℝ) : Prop where
  first : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
    DifferentiableAt ℝ (fun t => g t y) x ∧ 0 ≤ D₁ g x y
  second : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
    DifferentiableAt ℝ (g x) y ∧ D₂ g x y ≤ 0
  boundedFirst : BddAbove (magnitudes (D₁ g) a b)
  boundedSecond : BddAbove (magnitudes (D₂ g) a b)

variable {g : ℝ → ℝ → ℝ} {a b : ℝ} {u v : ℤ → ℝ}

lemma magnitude_le {D : ℝ → ℝ → ℝ} (h : BddAbove (magnitudes D a b))
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |D x y| ≤ bound D a b := le_csSup h ⟨x,hx,y,hy,rfl⟩

lemma bound_nonneg {D : ℝ → ℝ → ℝ} (h : BddAbove (magnitudes D a b))
    (hab : a ≤ b) : 0 ≤ bound D a b :=
  (abs_nonneg _).trans (magnitude_le h (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab))

theorem Admissible.flux (H : Admissible g a b) :
    Flux g a b (bound (D₁ g) a b) (bound (D₂ g) a b) := by
  apply fluxOfDerivatives
  · intro x hx y hy
    obtain ⟨hd,hn⟩ := H.first x hx y hy
    exact ⟨D₁ g x y, ⟨hn,(le_abs_self _).trans (magnitude_le H.boundedFirst hx hy)⟩,
      hd.hasDerivAt⟩
  · intro x hx y hy
    obtain ⟨hd,hn⟩ := H.second x hx y hy
    exact ⟨D₂ g x y, ⟨(abs_le.mp (magnitude_le H.boundedSecond hx hy)).1,hn⟩,
      hd.hasDerivAt⟩

namespace Mesh
variable {m : Mesh}

/-- The two suprema are taken independently, as in (3.9). -/
def CFL (m : Mesh) (g : ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  m.τ / m.h * (bound (D₁ g) a b + bound (D₂ g) a b) ≤ 1

lemma CFL.stencil (hc : m.CFL g a b) (H : Admissible g a b) (hab : a ≤ b) :
    m.grid.stencil.cfl (bound (D₁ g) a b) (bound (D₂ g) a b) :=
  m.grid.cfl (bound_nonneg H.boundedFirst hab) (bound_nonneg H.boundedSecond hab) hc

/-- Monotonicity simultaneously in all arguments of the update (3.6). -/
theorem order (H : Admissible g a b) (hc : m.CFL g a b)
    (hu : ∀ i, u i ∈ Icc a b) (hv : ∀ i, v i ∈ Icc a b) (huv : u ≤ v) :
    m.forward g u ≤ m.forward g v := by
  rw [m.forward_eq]
  exact m.grid.stencil.order H.flux (hc.stencil H ((hu 0).1.trans (hu 0).2)) hu hv huv

lemma range_step (H : Admissible g a b) (hc : m.CFL g a b)
    (hu : ∀ i, u i ∈ Icc a b) : ∀ i, m.forward g u i ∈ Icc a b := by
  rw [m.forward_eq]
  exact m.grid.stencil.range H.flux (hc.stencil H ((hu 0).1.trans (hu 0).2)) hu

/-- Differentiate a pair flux along a single coordinate. Distinct sites
ensure that the two arguments never vary simultaneously. -/
def pairSlope (g : ℝ → ℝ → ℝ) (u : ℤ → ℝ) (j x y : ℤ) :=
  if x = j then D₁ g (u x) (u y)
  else if y = j then D₂ g (u x) (u y)
  else 0

lemma pair_derivative (H : Admissible g a b) (hu : ∀ i, u i ∈ Icc a b)
    (j x y : ℤ) (hne : x ≠ y) :
    HasDerivAt (fun z : ℝ => g (Function.update u j z x) (Function.update u j z y))
      (pairSlope g u j x y) (u j) := by
  by_cases hx : x = j
  · subst x
    simp only [pairSlope, ite_true, Function.update_self, Function.update_of_ne hne.symm]
    exact (H.first _ (hu _) _ (hu _)).1.hasDerivAt
  by_cases hy : y = j
  · subst y
    simp only [pairSlope, ite_eq_right hx, ite_true,
      Function.update_self, Function.update_of_ne hx]
    exact (H.second _ (hu _) _ (hu _)).1.hasDerivAt
  simp only [pairSlope, ite_eq_right hx, ite_eq_right hy,
    Function.update_of_ne hx, Function.update_of_ne hy]
  exact hasDerivAt_const _ _

def fluxSlope (g : ℝ → ℝ → ℝ) (u : ℤ → ℝ) (j i : ℤ) (k : ℕ) :=
  pairSlope g u j i (i + ((k:ℤ)+1)) - pairSlope g u j (i - ((k:ℤ)+1)) i

lemma slope_formula (m : Mesh) (H : Admissible g a b) (hu : ∀ i, u i ∈ Icc a b)
    (i j : ℤ) :
    HasDerivAt (fun z => m.forward g (Function.update u j z) i)
      ((if i = j then 1 else 0) - ∑ k ∈ m.grid.stencil.active,
        m.grid.stencil.coeff k * fluxSlope g u j i k) (u j) := by
  rw [m.forward_eq]
  unfold Stencil.step
  apply HasDerivAt.fun_sub
  · by_cases h : i = j
    · subst i
      simpa using hasDerivAt_id' (u j)
    · simp only [Function.update_of_ne h, ite_eq_right h]
      exact hasDerivAt_const _ _
  · apply HasDerivAt.fun_sum
    intro k _
    apply HasDerivAt.const_mul
    exact (pair_derivative H hu j i (i + ((k:ℤ)+1)) (by omega)).fun_sub
      (pair_derivative H hu j (i - ((k:ℤ)+1)) i (by omega))

lemma center_bound (H : Admissible g a b) (hu : ∀ i, u i ∈ Icc a b)
    (i : ℤ) (k : ℕ) :
    fluxSlope g u i i k ≤ bound (D₁ g) a b + bound (D₂ g) a b := by
  have hn : i - ((k:ℤ)+1) ≠ i := by omega
  unfold fluxSlope pairSlope
  rw [ite_eq_left rfl, ite_eq_right hn, ite_eq_left rfl, sub_eq_add_neg]
  exact add_le_add ((le_abs_self _).trans (magnitude_le H.boundedFirst (hu _) (hu _)))
    ((neg_le_abs _).trans (magnitude_le H.boundedSecond (hu _) (hu _)))

lemma off_center (H : Admissible g a b) (hu : ∀ i, u i ∈ Icc a b)
    {i j : ℤ} (hij : i ≠ j) (k : ℕ) : fluxSlope g u j i k ≤ 0 := by
  unfold fluxSlope pairSlope
  rw [ite_eq_right hij, ite_eq_right hij]
  apply sub_nonpos.mpr
  refine le_trans (b := 0) ?_ ?_
  · split
    · exact (H.second _ (hu _) _ (hu _)).2
    · exact le_rfl
  · split
    · exact (H.first _ (hu _) _ (hu _)).2
    · exact le_rfl

/-- Equation (3.8), including range endpoints, coincident extrema
and coordinates outside the finite stencil. -/
theorem partial_nonneg (H : Admissible g a b) (hc : m.CFL g a b)
    (hu : ∀ i, u i ∈ Icc a b) (i j : ℤ) :
    0 ≤ deriv (fun z => m.forward g (Function.update u j z) i) (u j) := by
  rw [(m.slope_formula H hu i j).deriv, sub_nonneg]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    have hm := hc.stencil H ((hu 0).1.trans (hu 0).2)
    unfold Stencil.cfl at hm
    rw [Finset.sum_mul] at hm
    exact (Finset.sum_le_sum (fun k hk =>
      mul_le_mul_of_nonneg_left (center_bound H hu i k) (m.grid.stencil.nonneg k hk))).trans hm
  · rw [ite_eq_right hij]
    exact Finset.sum_nonpos (fun k hk =>
      mul_nonpos_of_nonneg_of_nonpos (m.grid.stencil.nonneg k hk) (off_center H hu hij k))

#print axioms partial_nonneg

#print axioms order

end Mesh
end NonLocalLib.Application.T2.Quadrature
