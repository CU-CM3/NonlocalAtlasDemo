module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8RimTest
public import NonLocalLib.Application.G8RimEdge
public import NonLocalLib.Application.G8RimSampling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · The graph term at a rightmost point has size at least c/h
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Rim

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {n : ℕ} {h : ℝ} {x y : Plane}

def edge (n : ℕ) (h : ℝ) (x y : Plane) :=
  Barrier.coeffAt n 2 η h γ x y * (line y-line x)

theorem nonnegative (hh : 0 < h) (he : y 0 ≤ x 0) : 0 ≤ edge n h x y := by
  have hg : 0 < γ x+γ y := by linarith [lower x,lower y]
  have hk := (cutoff.bound (dist y x/h) (div_nonneg dist_nonneg hh.le)).1
  exact mul_nonneg (div_nonneg (mul_nonneg hg.le hk) (by positivity)) (sub_nonneg.mpr (neg_le_neg he))

theorem contribution (hn : 0 < n) (hh : 0 < h) (hx : dist x axis ≤ h/8) (hy : y ∈ inward h) :
    1/(4*n*h^3) ≤ edge n h x y := by
  obtain ⟨hd,he⟩ := positive_step hh hx hy
  unfold edge Barrier.coeffAt line η
  rw [ite_eq_left ((div_le_one hh).mpr hd),mul_one]
  have hg : 2 ≤ γ x+γ y := by linarith [lower x,lower y]
  have hp := mul_le_mul hg (show h/4 ≤ -y 0- -x 0 by linarith) (by positivity) (by linarith)
  norm_num
  field_simp
  linarith

theorem row_sum (hn : 0 < n) (hh : 0 < h) {z : Fin n → Plane} (hz : Enough h z)
    (hi : ∀ j, z j 0 ≤ x 0) (hx : dist x axis ≤ h/8) :
    1/(512*h) ≤ Debias.graph z η h γ line x := by
  let A := hits z (inward h)
  have hu : ∑ _j ∈ A, 1/(4*n*h^3) ≤ ∑ j, edge n h x (z j) := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun j _ _ => nonnegative hh (hi j)))
    exact Finset.sum_le_sum fun j hj => contribution hn hh hx (Finset.mem_filter.mp hj).2
  rw [Finset.sum_const,nsmul_eq_mul] at hu
  refine le_trans ?_ hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hz.2 (by positivity : 0 ≤ 1/(4*n*h^3)))
  exact le_of_eq (by field_simp; norm_num)

end NonLocalLib.Application.G8.Rim
