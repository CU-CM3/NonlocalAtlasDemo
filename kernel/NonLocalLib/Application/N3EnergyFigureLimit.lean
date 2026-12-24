module

public import NonLocalLib.Application.N3EnergyFigurePeak
public import NonLocalLib.Application.N3EnergyFigureError
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · A uniform limit different from the prescribed local profile

Tao, Tian and Du, Figure 1, §5.4, p. 296. The result is
about the r = 1 piecewise constant Galerkin balances with
the first cell pinned to zero as inferred from the figure.
The prescribed target is not the limit, even after adding
an arbitrary constant. This theorem does not validate a
particular implementation or recover the authors' code.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N3.Figure

open MeasureTheory Set Filter Topology Function
open NonLocalLib.Kernel NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.ReflectedLoad
open scoped Classical

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J

variable {N : ℕ} {h x : ℝ} {U : ℕ → ℝ}

def index (N : ℕ) (h x : ℝ) := min ⌊x/h⌋₊ (N-1)

def plot (N : ℕ) (h : ℝ) (U : ℕ → ℝ) (x : ℝ) := U (index N h x)

theorem index_spec (m : Mesh N h) (hx : x ∈ Icc (0:ℝ) 1) :
    index N h x < N ∧
    x ∈ Icc (wall h (index N h x)) (wall h (index N h x+1)) := by
  have nh : 0 < N := Nat.pos_of_ne_zero (by
    intro e
    have t := m.span
    simp [e] at t)
  have r : index N h x ≤ N-1 := min_le_right _ _
  have l : index N h x ≤ ⌊x/h⌋₊ := min_le_left _ _
  refine ⟨by omega,?_,?_⟩
  · exact (wall_mono m l).trans ((le_div_iff₀ m.pos).mp
      (Nat.floor_le (div_nonneg hx.1 m.pos.le)))
  unfold index
  rcases le_total ⌊x/h⌋₊ (N-1) with le|ge
  · rw [min_eq_left le,wall,Nat.cast_add,Nat.cast_one]
    exact ((div_lt_iff₀ m.pos).mp (Nat.lt_floor_add_one (x/h))).le
  rw [min_eq_right ge,Nat.sub_add_cancel nh,wall_end m]
  exact hx.2

theorem plot_bound (m : Mesh N h) (b : Balance N h U) (start : U 0 = 0)
    (hx : x ∈ Icc (0:ℝ) 1) : |plot N h U x - 2/3*target x| ≤ 2*h := by
  obtain ⟨i,hx⟩ := index_spec m hx
  exact cell_bound m b start i hx

theorem profile_limit {N : ℕ → ℕ} {h : ℕ → ℝ} {U : ℕ → ℕ → ℝ}
    (mesh : ∀ n, Mesh (N n) (h n)) (lim : Tendsto h atTop (𝓝 0))
    (balance : ∀ n, Balance (N n) (h n) (U n)) (start : ∀ n, U n 0 = 0) :
    TendstoUniformlyOn (fun n => plot (N n) (h n) (U n))
      (fun x => 2/3*target x) atTop (Icc (0:ℝ) 1) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [lim.eventually (gt_mem_nhds (show 0 < ε/2 from by positivity))] with n hn
  intro x hx
  rw [Real.dist_eq,abs_sub_comm]
  exact (plot_bound (mesh n) (balance n) (start n) hx).trans_lt (by linarith only [hn])

theorem different_even_up_to_constant :
    ¬ ∃ c : ℝ, EqOn (fun x => 2/3*target x + c) target (Icc (0:ℝ) 1) := by
  rintro ⟨c,h⟩
  have a := h (show (0:ℝ) ∈ Icc 0 1 by norm_num)
  have b := h (show (1/2:ℝ) ∈ Icc 0 1 by norm_num)
  norm_num [target] at a b
  linarith

theorem center_gap : target (1/2) = 1/16 ∧ 2/3*target (1/2) = 1/24 := by
  norm_num [target]

#print axioms profile_limit
#print axioms different_even_up_to_constant

end NonLocalLib.Application.N3.Figure
