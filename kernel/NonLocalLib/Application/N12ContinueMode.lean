module

public import NonLocalLib.Application.N12ContinueHorizon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N12 · From the two difference equations to the energy of a mode

Seleson, Du and Parks, SAND2016-7606J (25 July 2016), pp. 12–13, 18–21.
The centered rows below are the eight-neighbor equations (34)–(36)
in units of h times the dilatation and h² times the load. They are
evaluated on arbitrary lattice translates of one mode. No exchange of
an infinite Fourier sum with a quadrature or energy is used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N12.Lattice

open NonLocalLib.Application.N12Algebra Real
open scoped ComplexConjugate

abbrev Wave := ℤ → ℤ → ℂ

def flip (u : Wave) : Wave := fun i j => u j i

def dx (A B : ℝ) (u : Wave) : Wave := fun i j =>
  (A:ℂ) * (u (i+1) j - u (i-1) j)/2 +
  (B:ℂ) * (u (i+1) (j+1) - u (i-1) (j+1) +
    u (i+1) (j-1) - u (i-1) (j-1))/4

def xx (A B : ℝ) (u : Wave) : Wave := fun i j =>
  (A:ℂ) * (u (i+1) j - 2*u i j + u (i-1) j) +
  (B:ℂ) * (u (i+1) (j+1) + u (i-1) (j+1) +
    u (i+1) (j-1) + u (i-1) (j-1) - 4*u i j)/4

def xy (B : ℝ) (w : Wave) : Wave := fun i j =>
  (B:ℂ) * (w (i+1) (j+1) - w (i+1) (j-1) -
    w (i-1) (j+1) + w (i-1) (j-1))/4

def theta (A B : ℝ) (u w : Wave) : Wave := fun i j =>
  dx A B u i j + dx A B (flip w) j i

def rhs (A B K G : ℝ) (u w : Wave) : Wave := fun i j =>
  -(((K-2*G:ℝ) : ℂ) * dx A B (theta A B u w) i j +
    (4:ℂ)*G*(xx A B u i j + xy B w i j))

def mode (p q : ℝ) (v : ℂ) : Wave := fun i j =>
  v * turn ((i:ℝ)*p + (j:ℝ)*q)

theorem flipped (p q : ℝ) (v : ℂ) :
    flip (mode p q v) = mode q p v := by
  funext i j
  simp only [flip, mode, add_comm]

theorem shifts (p q : ℝ) (v : ℂ) (i j b c : ℤ) :
    mode p q v (i+b) (j+c) = mode p q v i j * turn ((b:ℝ)*p) * turn ((c:ℝ)*q) := by
  unfold mode
  rw [mul_assoc, mul_assoc, ← translated, ← translated]
  push_cast
  congr 2
  ring

theorem axis (p q : ℝ) (v : ℂ) (i j b : ℤ) :
    mode p q v (i+b) j = mode p q v i j * turn ((b:ℝ)*p) := by
  simpa [show turn 0 = 1 by simp [turn]] using shifts p q v i j b 0

theorem dx_mode (p q : ℝ) (v : ℂ) :
    dx (1/2) (1/2) (mode p q v) = mode p q (first p q * v) := by
  funext i j
  unfold dx
  simp only [sub_eq_add_neg, shifts]
  simp only [axis, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  unfold first mode
  push_cast
  ring

theorem xx_mode (p q : ℝ) (v : ℂ) :
    xx (1/2) (1/2) (mode p q v) = mode p q (second p q * v) := by
  funext i j
  unfold xx
  simp only [sub_eq_add_neg, shifts]
  simp only [axis, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  unfold second mode
  push_cast
  ring

theorem xy_mode (p q : ℝ) (v : ℂ) :
    xy (1/2) (mode p q v) = mode p q (mixed p q * v) := by
  funext i j
  unfold xy
  simp only [sub_eq_add_neg, shifts, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  unfold mixed mode
  push_cast
  ring

theorem theta_mode (p q : ℝ) (v w : ℂ) :
    theta (1/2) (1/2) (mode p q v) (mode p q w) =
      mode p q (first p q * v + first q p * w) := by
  funext i j
  rw [theta, flipped, dx_mode, dx_mode]
  unfold mode
  rw [add_comm ((j:ℝ)*q), add_mul]

theorem rhs_mode (p q K G : ℝ) (v w : ℂ) :
    rhs (1/2) (1/2) K G (mode p q v) (mode p q w) =
      mode p q (eight p q K G v w) := by
  funext i j
  rw [rhs, theta_mode, dx_mode, xx_mode, xy_mode]
  unfold mode eight
  ring

theorem rhs_split {h δ : ℝ} (hh : 0 < h) (hd : 0 < δ)
    (p q K G : ℝ) (v w : ℂ) {α L D : ℝ} (ha : α < 4)
    (hm : Horizon.conditions α δ h L D) :
    let A := 4*h^2/Horizon.moment α δ * Weights.influence α h * L
    let B := 4*h^2/Horizon.moment α δ * (2*Weights.influence α (√2*h)) * D
    rhs A B K G (mode p q v) (mode p q w) = mode p q (row p q K G v w) ∧
    rhs A B K G (flip (mode p q w)) (flip (mode p q v)) = mode q p (row q p K G w v) := by
  obtain ⟨rfl,rfl⟩ := (Horizon.conditions_iff hh hd ha L D).mp hm
  intro A B
  have hw := half_weights hh hd ha
  have e₁ : A = 1/2 := by unfold A Horizon.axial; rw [Horizon.computed ha hd]; exact hw.1
  have e₂ : B = 1/2 := by unfold B Horizon.diagonal; rw [Horizon.computed ha hd]; exact hw.2
  rw [e₁, e₂, flipped, flipped, rhs_mode, rhs_mode, from_stencil, from_stencil, split_row, split_row]
  exact ⟨rfl,rfl⟩

end NonLocalLib.Application.N12.Lattice
