module

public import NonLocalLib.Application.M1GridMultiplier
import Mathlib.Tactic.Positivity

/-!
# M1 · The two-dimensional collocation symbols

Du, Ju, Li and Qiao (2018), §§3.1–3.3, Lemma 3.3, PDF pp. 6–8.
The kernel is sampled on the offset grid of §3.2. The assumptions concern
its values there, as required by the finite quadrature. The absolute
frequency in each direction uses the smaller circular representative,
including the even-grid Nyquist frequency without duplication.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.M1.Periodic
open NonLocalLib.Kernel.DoubleWell
open scoped ComplexConjugate Real

variable {M N : ℕ} [NeZero M] [NeZero N]

def waveNumber (k : ZMod M) : ℝ := (min k.val (M-k.val) : ℕ)

lemma waveNumber_neg (k : ZMod M) : waveNumber (-k) = waveNumber k := by
  by_cases hz : k = 0
  · simp [hz]
  let _ : NeZero k := ⟨hz⟩
  unfold waveNumber
  rw [ZMod.val_neg_of_ne_zero, Nat.sub_sub_self (ZMod.val_lt k).le, min_comm]

structure Grid (M N : ℕ) where
  X : ℝ
  Y : ℝ
  hx : 0 < X
  hy : 0 < Y
  J : Field M N
  nonnegative : ∀ i, 0 ≤ J i
  even : Function.Even J

namespace Grid
variable (m : Grid M N)

def area : ℝ := (2*m.X/M) * (2*m.Y/N)

lemma area_pos : 0 < m.area := by
  have hx := m.hx
  have hy := m.hy
  have hm : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  unfold area
  positivity

def square (k : Site M N) :=
  (π * waveNumber k.1 / m.X)^2 + (π * waveNumber k.2 / m.Y)^2

omit [NeZero M] [NeZero N] in
lemma square_nonneg (k : Site M N) : 0 ≤ m.square k :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma square_even : Function.Even m.square := by
  intro k
  simp [square,waveNumber_neg]

omit [NeZero M] [NeZero N] in
lemma square_zero : m.square 0 = 0 := by simp [square,waveNumber]

def laplacian : Field M N →ₗ[ℝ] Field M N :=
  multiplier (fun k => -m.square k) (fun k => congrArg Neg.neg (m.square_even k))

def eigenvalue (k : Site M N) := m.area * ((∑ i, m.J i) - (F m.J k).re)

lemma eigenvalue_formula (k : Site M N) :
    (m.eigenvalue k:ℂ) = (m.area:ℂ) * (F m.J 0 - F m.J k) := by
  have hr : ((F m.J k).re:ℂ) = F m.J k :=
    Complex.conj_eq_iff_re.mp ((F_neg m.J k).symm.trans (F_even m.even k))
  rw [eigenvalue,Complex.ofReal_mul,Complex.ofReal_sub,hr,F_zero]

lemma eigenvalue_nonneg (k : Site M N) : 0 ≤ m.eigenvalue k := by
  apply mul_nonneg m.area_pos.le
  rw [sub_nonneg, F_sum, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (m.nonnegative i)]

lemma eigenvalue_even : Function.Even m.eigenvalue := by
  intro k
  rw [eigenvalue, F_even m.even, eigenvalue]

lemma eigenvalue_zero : m.eigenvalue 0 = 0 := by simp [eigenvalue,F_zero]

def diffusion : Field M N →ₗ[ℝ] Field M N := multiplier m.eigenvalue m.eigenvalue_even

lemma F_diffusion (x : Field M N) (k : Site M N) :
    F (m.diffusion x) k = (m.eigenvalue k:ℂ) * F x k :=
  F_multiplier m.eigenvalue m.eigenvalue_even x k

lemma F_laplacian (x : Field M N) (k : Site M N) :
    F (m.laplacian x) k = ((-m.square k:ℝ):ℂ) * F x k :=
  F_multiplier (fun l => -m.square l) (fun l => congrArg Neg.neg (m.square_even l)) x k

lemma laplacian_negative (x : Field M N) : dot x (m.laplacian x) ≤ 0 :=
  dissipative (fun l => -m.square l) (fun l => congrArg Neg.neg (m.square_even l))
    (fun l => neg_nonpos.mpr (m.square_nonneg l)) x

lemma diffusion_symmetric (x y : Field M N) :
    dot (m.diffusion x) y = dot (m.diffusion y) x :=
  symmetric m.eigenvalue m.eigenvalue_even x y

lemma diffusion_positive (x : Field M N) : 0 ≤ dot (m.diffusion x) x :=
  positive m.eigenvalue m.eigenvalue_even m.eigenvalue_nonneg x

lemma diffusion_commutes (x : Field M N) :
    m.diffusion (m.laplacian x) = m.laplacian (m.diffusion x) :=
  commute m.eigenvalue (fun l => -m.square l) m.eigenvalue_even
    (fun l => congrArg Neg.neg (m.square_even l)) x

#print axioms eigenvalue_formula
#print axioms diffusion_positive
#print axioms laplacian_negative
#print axioms diffusion_commutes

end Grid
end NonLocalLib.Application.M1.Periodic
