module

public import NonLocalLib.Application.P19Spatial
public import NonLocalLib.Application.P19Translation
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace NonLocalLib.Application.P19.Steps

/-!
# P19 · Subdividing the axial energy

Concavity with f(0)=0 gives subadditivity. Thus one long axial energy
costs at most the sum of the costs on equal subintervals. Taking a
factorial subsequence makes each fixed reciprocal scale an exact
multiple of every sufficiently fine horizon.
-/

structure Law where
  f : ℝ → ℝ
  concave : ConcaveOn ℝ (Ici 0) f
  increasing : MonotoneOn f (Ici 0)
  zero : f 0 = 0
  pos : 0 < f 1

variable (p : Law)

theorem Law.nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ p.f x :=
  p.zero.symm.le.trans (p.increasing le_rfl h h)

theorem Law.ratio {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (h : x ≤ y) :
    x/y * p.f y ≤ p.f x := by
  have a := div_nonneg hx hy.le
  have b := sub_nonneg.mpr ((div_le_one hy).mpr h)
  have q := p.concave.2 (show y ∈ Ici 0 from hy.le) (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    a b (by ring)
  simpa only [smul_eq_mul,p.zero,mul_zero,add_zero,div_mul_cancel₀ _ hy.ne'] using q

theorem Law.subadd {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p.f (x+y) ≤ p.f x + p.f y := by
  rcases (add_nonneg hx hy).eq_or_lt with z|z
  · rw [← z,p.zero]
    exact add_nonneg (p.nonneg hx) (p.nonneg hy)
  refine le_trans ?_ (add_le_add (p.ratio hx z (le_add_of_nonneg_right hy))
    (p.ratio hy z (le_add_of_nonneg_left hx)))
  rw [← add_mul,← add_div,div_self z.ne',one_mul]

theorem Law.aggregate (q : ℕ → ℝ) (pos : ∀ i, 0 ≤ q i) (n : ℕ) :
    p.f (∑ i ∈ Finset.range n, q i) ≤ ∑ i ∈ Finset.range n, p.f (q i) := by
  induction n with
  | zero => simp [p.zero]
  | succ n h =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact (p.subadd (Finset.sum_nonneg (fun i _ => pos i)) (pos n)).trans (add_le_add h le_rfl)

theorem Law.chain (g : ℕ → ℝ) {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    p.f ((g n - g 0)^2 / (n*r)) ≤
      ∑ i ∈ Finset.range n, p.f ((g (i+1)-g i)^2/r) := by
  refine le_trans ?_ (p.aggregate (fun i => (g (i+1)-g i)^2/r)
    (fun _ => div_nonneg (sq_nonneg _) hr.le) n)
  apply p.increasing (div_nonneg (sq_nonneg _) (by positivity))
    (Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) hr.le))
  have j := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ)) (fun i => g (i+1)-g i)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
    Finset.sum_range_sub] at j
  have e : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Finset.sum_div,show (g n - g 0)^2 / (n*r) = (g n-g 0)^2 / n / r by field_simp]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ e).mpr (by rw [mul_comm]; exact j)) hr.le

def smoothScale (k : ℕ) : ℝ := ((k:ℝ)+1)⁻¹

def index (k : ℕ) : ℕ := (k+1).factorial

def step (k : ℕ) : ℝ := (index k : ℝ)⁻¹

theorem step_pos (k : ℕ) : 0 < step k := inv_pos.mpr (by
  exact_mod_cast Nat.factorial_pos (k+1))

theorem scale_pos (k : ℕ) : 0 < smoothScale k := by unfold smoothScale; positivity

theorem scale_le (k : ℕ) : smoothScale k ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem multiple {k n : ℕ} (e : k ≤ n) :
    ∃ m : ℕ, 0 < m ∧ smoothScale k = m * step n := by
  obtain ⟨m,h⟩ := Nat.dvd_factorial (Nat.succ_pos k) (Nat.succ_le_succ e)
  have j : 0 < m := Nat.pos_of_ne_zero fun hz => by
    rw [hz,mul_zero] at h
    exact (Nat.factorial_pos _).ne' h
  refine ⟨m,j,?_⟩
  rw [smoothScale,step,index,h,Nat.cast_mul,Nat.cast_succ]
  have c : (0 : ℝ) < m := by exact_mod_cast j
  field_simp

theorem scale_zero : Tendsto smoothScale atTop (𝓝 0) :=
  (tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop).inv_tendsto_atTop

theorem index_mono : StrictMono index := by
  apply strictMono_nat_of_lt_succ
  intro n
  change (n+1).factorial < (n+1+1).factorial
  rw [Nat.factorial_succ (n+1)]
  exact lt_mul_of_one_lt_left (Nat.factorial_pos _) (by omega)

theorem step_zero : Tendsto step atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.comp index_mono.tendsto_atTop).inv_tendsto_atTop

#print axioms Law.chain

end NonLocalLib.Application.P19.Steps
end
