module

public import NonLocalLib.Application.N12ContinueMode
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N12 · The two modal forms on arbitrary complex amplitudes
Seleson, Du and Parks, SAND2016-7606J (25 July 2016), §4.2.
The rows use the original lattice shifts. Stability here concerns each
individual mode on the periodic square.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N12.Lattice

open NonLocalLib.Application.N12Algebra Real
open scoped ComplexConjugate

def energy (p q K G h : ℝ) (v w : ℂ) :=
  (conj v * row p q K G v w + conj w * row q p K G w v) / (h:ℂ)^2

theorem split_energy (p q K G h : ℝ) (v w : ℂ) :
    energy p q K G h v w = ((hermitian p q K G v w / h^2 : ℝ) : ℂ) := by
  have e := work_eq p q K G h v w
  rw [work,split_row,split_row] at e
  exact e

/-- Apply (34)–(36) to every integer Fourier mode with weights (56)–(57).
Both load components split as in (70)–(72). The separate bulk and shear
Hermitian forms are nonnegative and their weighted sum divided by h²
is the real modal energy, including the zero mode. -/
theorem mode_stability {h δ α K G : ℝ} (hh : 0 < h) (hd : 0 < δ)
    (ha : α < 4) (hk : 0 ≤ K) (hg : 0 ≤ G) (k l : ℤ) (v w : ℂ) :
    let L := Horizon.axial α δ h
    let D := Horizon.diagonal α δ h
    let A := 4*h^2/Horizon.moment α δ * Weights.influence α h * L
    let B := 4*h^2/Horizon.moment α δ * (2*Weights.influence α (√2*h)) * D
    let p := (k:ℝ)*h
    let q := (l:ℝ)*h
    rhs A B K G (mode p q v) (mode p q w) = mode p q (row p q K G v w) ∧
    rhs A B K G (flip (mode p q w)) (flip (mode p q v)) = mode q p (row q p K G w v) ∧
    0 ≤ Mode.bulk p q v.re w.re + Mode.bulk p q v.im w.im ∧
    0 ≤ Mode.shear p q v.re w.re + Mode.shear p q v.im w.im ∧
    energy p q K G h v w = ((hermitian p q K G v w / h^2 : ℝ) : ℂ) ∧
    (energy p q K G h v w).im = 0 ∧ 0 ≤ (energy p q K G h v w).re := by
  intro L D A B p q
  have faces : Horizon.conditions α δ h L D := (Horizon.conditions_iff hh hd ha L D).mpr ⟨rfl,rfl⟩
  have split := rhs_split hh hd p q K G v w ha faces
  have pos := semidefinite p q v w
  refine ⟨split.1,split.2,pos.1,pos.2,split_energy p q K G h v w,?_⟩
  rw [split_energy,Complex.ofReal_im,Complex.ofReal_re]
  refine ⟨rfl,div_nonneg ?_ (sq_nonneg _)⟩
  exact add_nonneg (mul_nonneg hk pos.1) (mul_nonneg (by positivity) pos.2)

-- claim: N12-result-6@2
/-- Equations (34)–(36), (56)–(57) and (64)–(72). The two influences
and the analytical volume can be arbitrary positive values. For each
mode the specified weights give the two rows of the split symbol and
the two nonnegative Hermitian forms with the stated overall h⁻² scaling. -/
theorem matching_mode {h m a d K G : ℝ} (hh : 0 < h) (hm : 0 < m) (ha : 0 < a)
    (hd : 0 < d) (hk : 0 ≤ K) (hg : 0 ≤ G) (k l : ℤ) (v w : ℂ) :
    let L := m/(8*a*h^2)
    let D := m/(16*d*h^2)
    let A := 4*h^2/m * a * L
    let B := 4*h^2/m * (2*d) * D
    let p := (k:ℝ)*h
    let q := (l:ℝ)*h
    rhs A B K G (mode p q v) (mode p q w) = mode p q (row p q K G v w) ∧
    rhs A B K G (flip (mode p q w)) (flip (mode p q v)) = mode q p (row q p K G w v) ∧
    0 ≤ Mode.bulk p q v.re w.re + Mode.bulk p q v.im w.im ∧
    0 ≤ Mode.shear p q v.re w.re + Mode.shear p q v.im w.im ∧
    energy p q K G h v w = ((hermitian p q K G v w / h^2 : ℝ) : ℂ) ∧
    (energy p q K G h v w).im = 0 ∧ 0 ≤ (energy p q K G h v w).re := by
  intro L D A B p q
  have e₁ : A = 1/2 := by unfold A L; field_simp; ring
  have e₂ : B = 1/2 := by unfold B D; field_simp; ring
  rw [e₁, e₂, flipped, flipped, rhs_mode, rhs_mode, from_stencil, from_stencil, split_row, split_row]
  have pos := semidefinite p q v w
  refine ⟨rfl, rfl, pos.1, pos.2, split_energy p q K G h v w, ?_⟩
  rw [split_energy,Complex.ofReal_im,Complex.ofReal_re]
  refine ⟨rfl,div_nonneg ?_ (sq_nonneg _)⟩
  exact add_nonneg (mul_nonneg hk pos.1) (mul_nonneg (by positivity) pos.2)

#print axioms matching_mode
#print axioms mode_stability

end NonLocalLib.Application.N12.Lattice
