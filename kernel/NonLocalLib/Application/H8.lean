module

public import NonLocalLib.Kernel.L1Formula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# H8: the maximum error on a graded mesh

Stynes, O'Riordan and Gracia (2017), §3, §4 and Theorem 5.3.
https://zaguan.unizar.es/record/61717/files/texto_completo.pdf
PDF SHA-256 e091c631bf33a97355c7fab0325396d4bcb99eab13826eafc352742c0b84620f.

A direct comparison argument replaces the recurrence for the complementary
weights. The operator below retains both p and c from (3.2a) in the error
equation. The last estimate on p. 1073 includes the factor T^α on both terms.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H8
open NonLocalLib.Kernel NonLocalLib.Kernel.MemoryStep NonLocalLib.Kernel.L1Formula Real

def grid (T r : ℝ) (N n : ℕ) := T * ((n : ℝ) / N) ^ r

variable {T r α h p C β : ℝ} {N n : ℕ}

theorem grid_zero (T : ℝ) (hr : 0 < r) (N : ℕ) : grid T r N 0 = 0 := by
  simp [grid, Real.zero_rpow hr.ne']

theorem grid_increasing (hT : 0 < T) (hr : 0 < r) (hN : 0 < N)
    (i j : ℕ) (hij : i < j) : grid T r N i < grid T r N j :=
  mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity)
    (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr hN)) hr) hT

/-- This is the scaling behind the power in (4.8). -/
theorem grade (hT : 0 < T) (hn : 0 < n) (hnN : n ≤ N) (hb : β ≤ r*α) :
    (grid T r N n) ^ α * (n : ℝ) ^ (-β) ≤ T ^ α * (N : ℝ) ^ (-β) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr (hn.trans_le hnN)
  have hd := div_pos hn' hN'
  have hd' := (div_le_one hN').mpr (Nat.cast_le.mpr hnN)
  rw [grid, Real.mul_rpow hT.le (Real.rpow_nonneg hd.le _), ← Real.rpow_mul hd.le]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd' hb)
      (Real.rpow_nonneg hT.le _)) (Real.rpow_nonneg hn'.le _)) ?_
  rw [Real.div_rpow hn'.le hN'.le, Real.rpow_neg hn'.le, Real.rpow_neg hN'.le]
  have hp := Real.rpow_pos_of_pos hn' β
  have hp' := Real.rpow_pos_of_pos hN' β
  field_simp
  exact le_rfl

variable {X : Type*}

/-- At every interior node the maps l and d select its left and right
neighbors. The diffusion coefficient is p. -/
def lineOp (A : ℕ → ℕ → ℝ) (p h : ℝ) (l d : X → X) (c : X → ℝ)
    (u : ℕ → X → ℝ) (n : ℕ) (x : X) : ℝ :=
  difference (A n) (fun k => u k x) n -
    p / h^2 * (u n (l x) - 2*u n x + u n (d x)) + c x * u n x

theorem lineOp_sub (A : ℕ → ℕ → ℝ) (p h : ℝ) (l d : X → X) (c : X → ℝ)
    (u v : ℕ → X → ℝ) (n : ℕ) (x : X) :
    lineOp A p h l d c (fun k j => u k j - v k j) n x =
      lineOp A p h l d c u n x - lineOp A p h l d c v n x := by
  have he : difference (A n) (fun k => u k x - v k x) n =
      difference (A n) (fun k => u k x) n - difference (A n) (fun k => v k x) n := by
    rw [difference, difference, difference, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [lineOp, lineOp, lineOp, he]
  ring

variable [Fintype X]

/-- The transfer step is valid for any increasing grid and any source.
The numerical and exact data are assumed to coincide initially and on the boundary. -/
theorem transfer {t : ℕ → ℝ} {E : ℝ} {l d : X → X} {s : Set X} {c : X → ℝ}
    {u v f : ℕ → X → ℝ} (ha : 0 < α) (ha' : α < 1) (ht0 : t 0 = 0)
    (ht : ∀ i j, i < j → j ≤ N → t i < t j) (hp : 0 < p) (hc : ∀ x, 0 ≤ c x)
    (hE : 0 ≤ E) (h0 : ∀ x, u 0 x = v 0 x)
    (hb : ∀ n ≤ N, ∀ x ∉ s, u n x = v n x)
    (hv : ∀ n, 0 < n → n ≤ N → ∀ x ∈ s, lineOp (weight α t) p h l d c v n x = f n x)
    (hu : ∀ n, 0 < n → n ≤ N → ∀ x ∈ s,
      (t n)^α * |lineOp (weight α t) p h l d c u n x - f n x| ≤ E) :
    ∀ n ≤ N, ∀ x, |u n x - v n x| ≤ gain α * E := by
  classical
  let w := fun (_ : ℕ) (i j : X) =>
    (if l i = j then p / h^2 else 0) + (if d i = j then p / h^2 else 0)
  have hw : ∀ n i j, 0 ≤ w n i j := by
    intro n i j
    unfold w
    split_ifs <;> positivity
  have hid (z : ℕ → X → ℝ) (n) (x) :
      MemoryStep.residual (weight α t) w (fun _ => c) z n x = lineOp (weight α t) p h l d c z n x := by
    simp [MemoryStep.residual, lineOp, FiniteDiffusion.diffusion, w, add_mul, ite_mul, Finset.sum_add_distrib]
    ring
  have hbnd := L1Formula.bound (s := s) (u := fun k x => u k x - v k x)
    (c := fun _ => c) ha ha' ht0 ht hw (fun _ => hc) (le_refl (0 : ℝ)) hE
    (fun x => by simp [h0 x]) (fun n hn x hx => by simp [hb n hn x hx])
    (fun n hn hN x hx => by
      rw [hid, lineOp_sub, hv n hn hN x hx]
      exact hu n hn hN x hx)
  simpa only [zero_add] using hbnd

-- claim: H8-t5-3@2
/-- Maximum error of the graded L1 scheme (3.2), conditional on the combined
local consistency estimate from (5.2) and Lemma 5.2, matching initial and
boundary data, and the discrete equations. This proves the uniform transfer
to (5.15) including the minimum of the two exponents, with an explicit
constant for fixed T. It does not derive consistency from (2.9), construct
the PDE solution or establish existence of the discrete solution. -/
theorem graded_error {l d : X → X} {s : Set X} {c : X → ℝ} {u v f : ℕ → X → ℝ}
    (ha : 0 < α) (ha' : α < 1) (hT : 0 < T) (hr : 1 ≤ r) (hN : 0 < N)
    (hp : 0 < p) (hh : 0 < h) (hc : ∀ x, 0 ≤ c x) (hC : 0 ≤ C)
    (h0 : ∀ x, u 0 x = v 0 x) (hb : ∀ n ≤ N, ∀ x ∉ s, u n x = v n x)
    (hv : ∀ n, 0 < n → n ≤ N → ∀ x ∈ s,
      lineOp (weight α (grid T r N)) p h l d c v n x = f n x)
    (hu : ∀ n, 0 < n → n ≤ N → ∀ x ∈ s,
      |lineOp (weight α (grid T r N)) p h l d c u n x - f n x| ≤
        C * (h^2 + (n : ℝ) ^ (-min (2-α) (r*α)))) :
    ∀ n ≤ N, ∀ x, |u n x - v n x| ≤
      gain α * (C * (T^α * h^2 + T^α * (N : ℝ) ^ (-min (2-α) (r*α)))) := by
  have hr' := zero_lt_one.trans_le hr
  apply transfer ha ha' (grid_zero T hr' N) (fun i j hij _ => grid_increasing hT hr' hN i j hij)
    hp hc (by positivity) h0 hb hv
  intro n hn hnN x hx
  have hn' : 0 ≤ (grid T r N n) ^ α := Real.rpow_nonneg (by unfold grid; positivity) _
  have ht := grade (r := r) (α := α) (β := 0) hT hn hnN (mul_nonneg hr'.le ha.le)
  simp only [neg_zero, Real.rpow_zero, mul_one] at ht
  refine (mul_le_mul_of_nonneg_left (hu n hn hnN x hx) hn').trans ?_
  rw [mul_left_comm, mul_add (grid T r N n ^ α)]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right ht (sq_nonneg h))
    (grade hT hn hnN (min_le_right _ _))) hC

#print axioms graded_error

end NonLocalLib.Application.H8
