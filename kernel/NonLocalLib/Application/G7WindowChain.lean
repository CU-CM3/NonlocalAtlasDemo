module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7PathEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · Propagation of the square root energy estimate along the grid
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

open Window

variable {n : ℕ} (z : Fin n → UnitAddCircle) {h : ℝ} {u : Vert n → ℝ}

def mean (h : ℝ) (u : Vert n → ℝ) (i : ℕ) := avg (window z h i) (free u)

theorem paid_sq (hn : 0 < n) (hh : 0 < h) (hp : populated z h)
    {i j : ℕ} (hi : i < count h) (hj : j < count h) :
    16*n ≤ ((window z h i).card:ℝ)*(window z h j).card * cost n h^2 := by
  have hb (l : ℕ) (hl : l < count h) :
      8*√n ≤ (window z h l).card * cost n h := by
    rw [← cost_paid hn hh]
    exact mul_le_mul_of_nonneg_right (hp l hl) (cost_pos hn hh).le
  have hu := mul_le_mul (hb i hi) (hb j hj) (by positivity)
    (by have := cost_pos hn hh; positivity)
  have hv : 16*n ≤ (8*√n)*(8*√n) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
  exact hv.trans (hu.trans (le_of_eq (by ring)))

theorem step (hn : 0 < n) (hh : 0 < h) (ht : h ≤ 1) (hp : populated z h)
    (hu : equation z h u) {i : ℕ} (hi : i+1 < count h) :
    |mean z h u (i+1) - mean z h u i| ≤ cost n h := by
  have hl := Nat.lt_of_succ_lt hi
  have h1 := nonempty z hn hh hp hi
  have h2 := nonempty z hn hh hp hl
  have hb := sub_energy (conduct z h) (positive z hh) h1 h2
    (fun _ hj _ hk => near_step z hh ht i hj hk) (free u)
  have hc := hb.trans ((linear_energy z hh (joins z hn hh ht hp) hu).trans
    (paid_sq z hn hh hp hi hl))
  have hsq := (mul_le_mul_iff_right₀ (by
    have := Finset.card_pos.mpr h1
    have := Finset.card_pos.mpr h2
    positivity : 0 < ((window z h (i+1)).card:ℝ) * (window z h i).card)).mp hc
  exact (sq_le_sq₀ (abs_nonneg _) (cost_pos hn hh).le).mp (by rw [sq_abs]; exact hsq)

theorem chain_bound (hn : 0 < n) (hh : 0 < h) (ht : h ≤ 1) (hp : populated z h)
    (hu : equation z h u) (i : ℕ) (hi : i < count h) :
    |mean z h u i - mean z h u 0| ≤ i*cost n h := by
  induction i with
  | zero => simp
  | succ i ih =>
    refine (abs_sub_le _ (mean z h u i) _).trans ?_
    push_cast
    linarith [step z hn hh ht hp hu hi,ih (Nat.lt_of_succ_lt hi)]

end NonLocalLib.Application.G7.Endpoint
