module

public import NonLocalLib.Application.S15CartesianRadial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# S15 · Exactness of full Cartesian quadrature

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), 607–625.
https://doi.org/10.1093/imanum/dry011
This file uses the paired increments at the start of §3.2, p. 612.
The full support convention is the one needed for the interpolation
identity in the proof of Lemma 3.5 on p. 613.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Cartesian
open MeasureTheory Set NonLocalLib.Kernel NonLocalLib.Kernel.SymmetricMoments

variable {d N : ℕ} {h R : ℝ}

variable {ρ : ℝ → ℝ}

/-- A cardinal hat on the whole integer axis. -/
def integerHat (h : ℝ) (i : ℤ) (t : ℝ) : ℝ := max (1 - |t / h - i|) 0

lemma hat_cardinal (hh : 0 < h) (i j : Axis N) :
    hat h i (h * (j : ℤ)) = if i = j then 1 else 0 := by
  rw [hat, mul_div_cancel_left₀ _ hh.ne']
  by_cases hj : i = j
  · simp [hj]
  have hj' : (j : ℤ) ≠ (i : ℤ) := fun he => hj (Subtype.ext he.symm)
  have hm : 1 ≤ |(j : ℤ) - (i : ℤ)| := by
    have hp := abs_pos.mpr (sub_ne_zero.mpr hj')
    omega
  have hm' : (1 : ℝ) ≤ |((j : ℤ) : ℝ) - ((i : ℤ) : ℝ)| := by exact_mod_cast hm
  rw [max_eq_right (sub_nonpos.mpr hm'), ite_eq_right hj]

/-- The tensor hats have the required nodal data on every mesh point,
including the point omitted from the weighted quadrature. -/
lemma tensor_cardinal (hh : 0 < h) (p q : Box d N) :
    tensor h p (point h q) = if p = q then 1 else 0 := by
  simp only [tensor, point, hat_cardinal hh]
  by_cases he : p = q
  · simp [he]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp he
    rw [ite_eq_right he]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

lemma integerHat_support (hh : 0 < h) {t : ℝ} (ht : |t| < (N : ℝ) * h)
    {i : ℤ} (hi : integerHat h i t ≠ 0) :
    i ∈ Finset.Icc (-(N : ℤ)) N := by
  have hs : |t / h| < (N : ℝ) := by
    rw [abs_div, abs_of_pos hh]
    exact (div_lt_iff₀ hh).2 ht
  have hi' : |t / h - i| < 1 := by
    by_contra! he
    exact hi (max_eq_right (sub_nonpos.mpr he))
  have hl : -(N : ℤ) - 1 < i := by
    have he : -(N : ℝ) - 1 < i := by
      linarith [(abs_lt.mp hs).1, (abs_lt.mp hi').2]
    exact_mod_cast he
  have hu : i < (N : ℤ) + 1 := by
    have he : (i : ℝ) < (N : ℝ) + 1 := by
      linarith [(abs_lt.mp hs).2, (abs_lt.mp hi').1]
    exact_mod_cast he
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Any noncentral lattice hat which contributes anywhere in the ball has
a representative in the finite stencil, even if its center is outside. -/
theorem full_support (hh : 0 < h) (hR : 0 < R) (hN : R ≤ (N : ℝ) * h)
    (a : Fin d → ℤ) (ha : ∃ j, a j ≠ 0) (y : Fin d → ℝ)
    (hy : lengthSq y < R ^ 2) (ht : (∏ j, integerHat h (a j) (y j)) ≠ 0) :
    ∃ p : Stencil d N, (∀ j, (p.val j : ℤ) = a j) ∧
      ∀ z, basis h p z = ∏ j, integerHat h (a j) (z j) := by
  have hm (j : Fin d) : a j ∈ Finset.Icc (-(N : ℤ)) N := by
    have hj : |y j| < R := by nlinarith [sq_abs (y j), coord_sq_le y j]
    apply integerHat_support hh (hj.trans_le hN)
    exact fun he => ht (Finset.prod_eq_zero (Finset.mem_univ j) he)
  exact ⟨⟨fun j => ⟨a j, hm j⟩, ha⟩, fun _ => rfl, fun _ => rfl⟩

/-! ## Symmetries of the complete mesh and integrated coefficients -/

def opposite (i : Axis N) : Axis N := ⟨-(i : ℤ), by
  have h := Finset.mem_Icc.mp i.property
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

lemma opposite_twice (i : Axis N) : opposite (opposite i) = i :=
  Subtype.ext (neg_neg (i : ℤ))

def reflectNode (k : Fin d) (p : Stencil d N) : Stencil d N :=
  ⟨fun j => if j = k then opposite (p.val j) else p.val j, by
    obtain ⟨j, hj⟩ := p.property
    refine ⟨j, ?_⟩
    by_cases h : j = k
    · simp only [ite_eq_left h, opposite, ne_eq, neg_eq_zero]
      exact hj
    · simp only [ite_eq_right h]
      exact hj⟩

def exchangeNode (k l : Fin d) (p : Stencil d N) : Stencil d N :=
  ⟨fun j => p.val (Equiv.swap k l j), by
    obtain ⟨j, hj⟩ := p.property
    exact ⟨Equiv.swap k l j, by simpa only [Equiv.swap_apply_self] using hj⟩⟩

lemma reflectNode_inv (k : Fin d) :
    Function.Involutive (reflectNode (N := N) k) := by
  intro p
  apply Subtype.ext
  funext j
  by_cases hj : j = k <;> simp [reflectNode, hj, opposite_twice]

lemma exchangeNode_inv (k l : Fin d) :
    Function.Involutive (exchangeNode (N := N) k l) := by
  intro p
  apply Subtype.ext
  funext j
  simp [exchangeNode]

lemma offset_reflectNode (h : ℝ) (k : Fin d) (p : Stencil d N) :
    offset h (reflectNode k p) = flip k (offset h p) := by
  funext j
  by_cases hj : j = k <;> simp [flip_apply, offset, point, reflectNode, hj, opposite]

lemma offset_exchangeNode (h : ℝ) (k l : Fin d) (p : Stencil d N) :
    offset h (exchangeNode k l p) = exchange k l (offset h p) := by
  funext j
  rw [exchange_apply]
  rfl

lemma hat_opposite (h : ℝ) (i : Axis N) (t : ℝ) :
    hat h (opposite i) (-t) = hat h i t := by
  unfold hat
  change max (1 - |-t / h - ((-(i : ℤ) : ℤ) : ℝ)|) 0 = _
  rw [Int.cast_neg, neg_div, neg_sub_neg, abs_sub_comm]

lemma basis_reflectNode (h : ℝ) (k : Fin d) (p : Stencil d N) (y : Fin d → ℝ) :
    basis h (reflectNode k p) (flip k y) = basis h p y := by
  unfold basis tensor
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = k <;> simp [flip_apply, reflectNode, hj, hat_opposite]

lemma basis_exchangeNode (h : ℝ) (k l : Fin d) (p : Stencil d N) (y : Fin d → ℝ) :
    basis h (exchangeNode k l p) (exchange k l y) = basis h p y := by
  simp only [basis, tensor, exchangeNode, exchange_apply]
  exact Equiv.prod_comp (Equiv.swap k l) (fun j => hat h (p.val j) (y j))

lemma beta_reflectNode (hρ : AntitoneOn ρ (Ioo 0 R)) (h : ℝ) (k : Fin d)
    (p : Stencil d N) :
    beta (radial d R ρ) (basis h) (reflectNode k p) = beta (radial d R ρ) (basis h) p := by
  unfold beta
  rw [← integral_symmetry hρ (flip k) (flip_volume k) (lengthSq_flip k)
    (fun y => basis h (reflectNode k p) y * W y)]
  simp only [basis_reflectNode, W, lengthSq_flip, oneNorm_flip]

lemma beta_exchangeNode (hρ : AntitoneOn ρ (Ioo 0 R)) (h : ℝ) (k l : Fin d)
    (p : Stencil d N) :
    beta (radial d R ρ) (basis h) (exchangeNode k l p) = beta (radial d R ρ) (basis h) p := by
  unfold beta
  rw [← integral_symmetry hρ (exchange k l) (exchange_volume k l) (lengthSq_exchange k l)
    (fun y => basis h (exchangeNode k l p) y * W y)]
  simp only [basis_exchangeNode, W, lengthSq_exchange, oneNorm_exchange]

/-- Reflections and exchanges preserve the actual integrated weights. -/
theorem stencil_symmetry (hρ : AntitoneOn ρ (Ioo 0 R)) (h : ℝ) :
    AxisSymmetric (weights (radial d R ρ) (basis h) (offset (N := N) h)) (offset h) := by
  constructor
  · intro k
    refine ⟨Function.Involutive.toPerm _ (reflectNode_inv k), fun p => ?_⟩
    change weights _ _ _ (reflectNode k p) = _ ∧
      ∀ j, offset h (reflectNode k p) j = _
    constructor
    · rw [weights, weights, beta_reflectNode hρ, offset_reflectNode, lengthSq_flip, oneNorm_flip]
    · intro j
      rw [offset_reflectNode, flip_apply]
  · intro k l
    refine ⟨Function.Involutive.toPerm _ (exchangeNode_inv k l), fun p => ?_⟩
    change weights _ _ _ (exchangeNode k l p) = _ ∧
      offset h (exchangeNode k l p) k = _
    constructor
    · rw [weights, weights, beta_exchangeNode hρ, offset_exchangeNode,
        lengthSq_exchange, oneNorm_exchange]
    · rw [offset_exchangeNode, exchange_apply, Equiv.swap_apply_left]

/-! ## The operators of §3.2 -/

/-- A raw ball integral for (3.5), in displacement coordinates. -/
def coefficient (R h : ℝ) (ρ : ℝ → ℝ) (p : Stencil d N) : ℝ :=
  ∫ y in {y : Fin d → ℝ | lengthSq y < R ^ 2},
    ρ (Real.sqrt (lengthSq y)) * (basis h p y * W y)

def increment (u : (Fin d → ℝ) → ℝ) (x z : Fin d → ℝ) : ℝ :=
  u (x + z) + u (x - z) - 2 * u x

/-- The finite sum over the complete noncentral box. -/
def discrete (N : ℕ) (R h : ℝ) (ρ : ℝ → ℝ) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ p : Stencil d N, coefficient R h ρ p * oneNorm (offset h p) / lengthSq (offset h p) *
    increment u x (offset h p)

/-- The Euclidean ball integral with the positive diffusion sign. -/
def continuum (R : ℝ) (ρ : ℝ → ℝ) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∫ y in {y : Fin d → ℝ | lengthSq y < R ^ 2},
    ρ (Real.sqrt (lengthSq y)) * increment u x y

/-- Only the scalar second moment from p. 610 is supplied. -/
def Normalized (d : ℕ) (R : ℝ) (ρ : ℝ → ℝ) : Prop :=
  (∫ y in {y : Fin d → ℝ | lengthSq y < R ^ 2},
    ρ (Real.sqrt (lengthSq y)) * lengthSq y) = (d : ℝ)

lemma coefficient_eq (hR : 0 < R) (hρ : AntitoneOn ρ (Ioo 0 R))
    (hn : ∀ r ∈ Ioo 0 R, 0 ≤ ρ r) (h : ℝ) (p : Stencil d N) :
    coefficient R h ρ p = beta (radial d R ρ) (basis h) p := by
  symm
  exact integral_radial hR hρ hn (fun y => basis h p y * W y)
    (by simp [W, lengthSq])

lemma continuum_eq (hR : 0 < R) (hρ : AntitoneOn ρ (Ioo 0 R))
    (hn : ∀ r ∈ Ioo 0 R, 0 ≤ ρ r) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    continuum R ρ u x = ∫ y, increment u x y ∂radial d R ρ := by
  symm
  exact integral_radial hR hρ hn (increment u x)
    (by simp [increment, two_mul])

lemma discrete_eq (hR : 0 < R) (hρ : AntitoneOn ρ (Ioo 0 R))
    (hn : ∀ r ∈ Ioo 0 R, 0 ≤ ρ r) (N : ℕ) (h : ℝ)
    (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    discrete N R h ρ u x = Quadrature.eval Finset.univ
      (weights (radial d R ρ) (basis h) (offset (N := N) h))
      (fun p => increment u x (offset h p)) := by
  simp only [discrete, coefficient_eq hR hρ hn, Quadrature.eval, weights]

lemma normalized_moment (hR : 0 < R) (hρ : AntitoneOn ρ (Ioo 0 R))
    (hn : ∀ r ∈ Ioo 0 R, 0 ≤ ρ r) (hm : Normalized d R ρ) :
    IdentityMoment (radial d R ρ) := by
  apply identity_moment hρ
  exact (integral_radial hR hρ hn lengthSq (by simp [lengthSq])).trans hm

lemma lengthSq_integrable {μ : Measure (Fin d → ℝ)} (hμ : IdentityMoment μ) :
    Integrable lengthSq μ := by
  unfold lengthSq
  simp only [sq]
  exact integrable_finsetSum _ fun j _ => hμ.integrable j j

/-- For every box covering the horizon, the discrete and continuous
operators applied to the same quadratic agree. Wider boxes give the same
answer, so no relation between h and R is imposed. -/
theorem exact_on_box (hh : 0 < h) (hR : 0 < R) (hN : R ≤ (N : ℝ) * h)
    (hρ : AntitoneOn ρ (Ioo 0 R)) (hn : ∀ r ∈ Ioo 0 R, 0 ≤ ρ r)
    (hm : Normalized d R ρ) (M : Fin d → Fin d → ℝ) (x : Fin d → ℝ) :
    discrete N R h ρ (quadratic M) x = continuum R ρ (quadratic M) x := by
  have he := normalized_moment hR hρ hn hm
  have hi := lengthSq_integrable he
  have hφ := reproduce_ae hh hR hN (radial_support (d := d) hρ hR)
  rw [discrete_eq hR hρ hn, continuum_eq hR hρ hn]
  exact quadraticExactness he (fun p => (offset_pos hh p).1.ne')
    (basis_integrable hh hi hφ) hφ (stencil_symmetry hρ h) M x

lemma trace_value (hR : 0 < R) (hρ : AntitoneOn ρ (Ioo 0 R))
    (hn : ∀ r ∈ Ioo 0 R, 0 ≤ ρ r) (hm : Normalized d R ρ)
    (M : Fin d → Fin d → ℝ) (x : Fin d → ℝ) :
    continuum R ρ (quadratic M) x = 2 * ∑ j, M j j := by
  rw [continuum_eq hR hρ hn, Finset.mul_sum]
  simpa only [mul_one, increment] using continuumValue (normalized_moment hR hρ hn hm) M x

-- claim: S15-result-3@1
/-- Lemma 3.5, the equality recorded in the Atlas for the full stencil.
In every dimension, in particular d ≥ 2, we use actual tensor hats,
Euclidean ball integrals and a nonnegative nonincreasing radial profile
with scalar second moment d. For u(x) = xᵀMx the displayed symmetric
increments in §3.2 give twice the trace, correcting the factor in (3.9).
The box of radius ceil(R/h) retains every hat meeting the open ball. -/
theorem fullStencilExact (hh : 0 < h) (hR : 0 < R) (hρ : AntitoneOn ρ (Ioo 0 R))
    (hn : ∀ r ∈ Ioo 0 R, 0 ≤ ρ r) (hm : Normalized d R ρ)
    (M : Fin d → Fin d → ℝ) (x : Fin d → ℝ) :
    discrete ⌈R / h⌉₊ R h ρ (quadratic M) x = continuum R ρ (quadratic M) x ∧
    continuum R ρ (quadratic M) x = 2 * ∑ j, M j j := by
  have hN : R ≤ (⌈R / h⌉₊ : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  exact ⟨exact_on_box hh hR hN hρ hn hm M x, trace_value hR hρ hn hm M x⟩

#print axioms tensor_cardinal
#print axioms full_support
#print axioms stencil_symmetry
#print axioms exact_on_box
#print axioms fullStencilExact

end NonLocalLib.Application.S15.Cartesian
