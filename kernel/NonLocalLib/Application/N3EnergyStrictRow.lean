module

public import NonLocalLib.Application.N3EnergyCriteria
public import NonLocalLib.Application.N3EnergyInternal
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Strict pointwise rows for each error sign

Tao, Tian and Du (2017), (24)–(31). The load, the local
solution and the barrier are paired in displacements first,
then integrated. Thus no principal value convention enters
the comparison for kernels with a finite first moment.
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

variable {δ x A a σ : ℝ} {k z v u du f g : ℝ → ℝ}

theorem BodyRegular.rows {q : ℝ → ℝ≥0} (h : BodyRegular δ z)
    (p : Radial q δ) (hd : 0 < δ) (hi : MomentOne q) : FiniteRows δ q z := by
  intro x hx
  have hxb := left_subset hd (Ioo_subset_Ico_self hx)
  have e : spatial δ q (restrictBody δ z) x = spatial δ q z x := by
    funext y
    by_cases hy : y ∈ body δ
    · rw [spatial,spatial,indicator_of_mem (show y ∈ Icc 0 (1+δ) from hy),indicator_of_mem (show y ∈ Icc 0 (1+δ) from hy),
        restrict_val _ hy,restrict_val _ hxb]
    · rw [spatial,spatial,indicator_of_notMem (show y ∉ Icc 0 (1+δ) from hy),indicator_of_notMem (show y ∉ Icc 0 (1+δ) from hy)]
  obtain ⟨M,hM,lip⟩ := h.lip
  rw [← e]
  apply spatial_integrable p hi hM h.square.measurable
  intro y hy
  rw [restrict_val _ hxb,restrict_val _ hy,abs_sub_comm (z x)]
  exact lip x hxb y hy

theorem comparison_row_gap (p : Profile ℝ k) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hi : MomentOne (kernel k δ)) (hA : 0 ≤ A)
    (r : FluxData A a u du f g) (hσ : |σ| = 1) (hx : x ∈ J) :
    σ * load δ (kernel k δ) a f x +
      action δ (kernel k δ) (comparison σ (amplitude A δ) u) x ≤ -(δ^2) := by
  have q := kernel_radial p hd.1
  let z := comparison σ (amplitude A δ) u
  have reg := comparison_regular r hd.2 σ (amplitude A δ)
  have cont : ContinuousOn f (body δ) :=
    fun y hy => (r.load y (body_subset hd.2 hy)).continuousAt.continuousWithinAt
  have m : Measurable (restrictBody δ f) :=
    cont.measurable_piecewise continuous_zero.continuousOn (body_meas δ)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  have bound (y : ℝ) : |restrictBody δ f y| ≤ max B 0 := by
    by_cases hy : y ∈ body δ
    · rw [restrict_val _ hy,← Real.norm_eq_abs]
      exact (hB y hy).trans (le_max_left _ _)
    rw [restrictBody,indicator_of_notMem hy,abs_zero]
    exact le_max_right _ _
  obtain ⟨i,b⟩ := load_integral (a := a) q hd.1 hx (Or.inr hi) m bound
  obtain ⟨j,e⟩ := spatial_jump q hx (reg.rows q hd.1 hi x hx)
  let R := increments (kernel k δ)
  have le : (∫ s, σ*forcing a (restrictBody δ f) x s + HalfRow.jump z x s ∂R) ≤
      ∫ s, -(δ^2)*s^2 ∂R := by
    apply integral_mono_ae ((i.const_mul σ).add j) (q.horizon.finite.const_mul _)
    filter_upwards [q.horizon.range] with s hs
    exact comparison_gap hd hA r hσ hx hs
  unfold R z at le
  rw [integral_add (i.const_mul σ) j,integral_const_mul,integral_const_mul,
    q.horizon.unit,mul_one,b,load_restrict δ _ f a (left_subset hd.1 (Ioo_subset_Ico_self hx)),e] at le
  exact le

#print axioms comparison_row_gap

end NonLocalLib.Application.N3.Mixed
