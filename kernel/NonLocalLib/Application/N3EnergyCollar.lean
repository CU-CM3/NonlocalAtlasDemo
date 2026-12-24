module

public import NonLocalLib.Application.N3EnergyComplete
public import NonLocalLib.Kernel.BondInverse
public import NonLocalLib.Kernel.BondLimit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Coercivity from the right volume constraint

For the mixed problem on pp. 289–292 of Tao, Tian and Du
(2017), the right collar controls the full mass via the
long-bond comparison on a convex interval. This estimate is
for existence at each fixed horizon. The approximation error
in the convergence theorem uses a separate, uniform bound.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

open NonLocalLib.Kernel.BondGraph

variable {δ : ℝ} {k v : ℝ → ℝ}

theorem collar_lower (hd : δ ∈ Ioc (0:ℝ) 1) (hv : Square v)
    (zero : ∀ x ∉ L, v x = 0) (x : ℝ) :
    δ * v x ^ 2 ≤ BondScale.oscillation (body δ) v 2 x := by
  by_cases hx : x ∈ L
  · have sub : Icc (1:ℝ) (1+δ) ⊆ body δ := Icc_subset_Icc zero_le_one le_rfl
    have near : Icc (1:ℝ) (1+δ) ⊆ Metric.closedBall x 2 := by
      intro y hy
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith only [hy.1, hx.2],by linarith only [hy.2, hx.1, hd.2]⟩
    apply le_trans _ (cell hv (body_meas _) measurableSet_Icc (left_subset hd.1 hx) sub near)
    have eq : (∫ y in Icc (1:ℝ) (1+δ), (v y-v x)^2) =
        ∫ _ in Icc (1:ℝ) (1+δ), v x^2 := by
      refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
      rw [zero y (fun h => (not_lt.mpr hy.1) h.2),zero_sub,neg_sq]
    rw [eq,setIntegral_const,Real.volume_real_Icc_of_le (le_add_of_nonneg_right hd.1.le),
      smul_eq_mul,add_sub_cancel_left]
  · rw [zero x hx,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact oscillation_nonneg _ _ _ _

theorem collar_poincare (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (hd : δ ∈ Ioc (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ Poincare (body δ) L False k δ C := by
  obtain ⟨a,c,core⟩ := core_of_profile p mono
  have size := ((mul_le_of_le_one_right core.radius.le hd.2).trans core.unit).trans
    one_le_two
  have ha := core.radius
  have hc := core.lower
  have hδ := hd.1
  refine ⟨(2 * 2 / a) ^ (finrank ℝ ℝ + 2) / c / δ,by positivity,fun u hu => ?_⟩
  rw [← energy_eq_form (body_meas _) hu.square core p.measurable hd.1 hu.finite]
  exact poincare core hd.1 size hu.square (body_meas _) (convex_Icc _ _) hu.finite hd.1
    (collar_lower hd hu.square hu.outside)

theorem zero_test_iff :
    ZeroTest δ k v ↔ Admissible (body δ) L False k δ v :=
  ⟨fun h => ⟨h.square,h.zero,False.elim,h.finite⟩,
    fun h => ⟨⟨h.square,h.finite⟩,h.outside⟩⟩

#print axioms collar_poincare

end NonLocalLib.Application.N3.Mixed
