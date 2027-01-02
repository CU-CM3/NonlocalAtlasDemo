module

public import NonLocalLib.Application.G7ProfileGraph
public import Mathlib.Analysis.Fourier.AddCircle
public import NonLocalLib.Application.G7Chain
public import NonLocalLib.Kernel.WindowEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · An energy bound linear in the number of samples
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Endpoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Application.G7.Calder Real

open Window

variable {n : ℕ} (z : Fin n → UnitAddCircle) {h : ℝ} {u : Vert n → ℝ}

def conduct (h : ℝ) (i j : Fin n) := link h (z i) (z j)

theorem positive (hh : 0 < h) (i j : Fin n) : 0 ≤ conduct z h i j :=
  (link_bounds hh _ _).1

theorem symmetric (h : ℝ) (i j : Fin n) : conduct z h i j = conduct z h j i :=
  link_symm h _ _

theorem load_bound (hh : 0 < h) (hc : anchored z h) (hu : equation z h u)
    (i : Fin n) : out (conduct z h) (free u) i ∈ Icc (-8:ℝ) 8 := by
  obtain ⟨ha,hb⟩ := (binary z hh hc).2 u hu (.inr i)
  change 0 ≤ free u i at ha
  change free u i ≤ 1 at hb
  unfold out conduct
  rw [balance z hh hu i]
  obtain ⟨h1,h2⟩ := link_bounds hh (loc false) (z i)
  obtain ⟨h3,h4⟩ := link_bounds hh (loc true) (z i)
  constructor
  · linarith [mul_nonneg h3 (sub_nonneg.mpr hb),
      mul_le_mul_of_nonneg_left hb h1]
  linarith [mul_nonneg h1 ha,mul_nonneg h3 ha]

theorem linear_energy (hh : 0 < h) (hc : anchored z h) (hu : equation z h u) :
    (∑ i, ∑ j, conduct z h i j*(free u i-free u j)^2) ≤ 16*n := by
  refine (budget _ _ (symmetric z h) (fun i => (binary z hh hc).2 u hu (.inr i))
    (by norm_num : (0:ℝ) ≤ 8) (fun i => (load_bound z hh hc hu i).2)).trans ?_
  rw [Fintype.card_fin]
  exact le_of_eq (by ring)

def cost (n : ℕ) (h : ℝ) : ℝ := 64/(√n*h)

theorem cost_pos (hn : 0 < n) (hh : 0 < h) : 0 < cost n h := by
  unfold cost
  positivity

theorem cost_paid (hn : 0 < n) (hh : 0 < h) :
    (n:ℝ)*h/8 * cost n h = 8*√n := by
  have hn' : 0 < (n:ℝ) := by positivity
  unfold cost
  field_simp
  nlinarith [Real.sq_sqrt hn'.le]

theorem card_paid (hn : 0 < n) (hh : 0 < h) (hp : populated z h)
    {i : ℕ} (hi : i < count h) :
    8 ≤ ((window z h i).card:ℝ) * cost n h := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hp i hi) (cost_pos hn hh).le)
  rw [cost_paid hn hh]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith [Real.sqrt_le_sqrt hn',Real.sqrt_one]

end NonLocalLib.Application.G7.Endpoint
