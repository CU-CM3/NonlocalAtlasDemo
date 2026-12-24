module

public import NonLocalLib.Application.N3EnergyLoadCont
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · The actual corrected loads are bounded

The homogeneous correction is controlled by the second
moment. For nonzero slope the first moment is needed only
for the additional term (31). The bound obtained here can
depend on δ and is used only for interior regularity.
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

variable {q : ℝ → ℝ≥0} {f : ℝ → ℝ} {a δ : ℝ}

theorem load_bounded (p : Radial q δ) (hd : 0 < δ)
    (first : a = 0 ∨ MomentOne q) (cont : ContinuousOn f (body δ)) :
    ∃ C : ℝ, ∀ x ∈ J, |load δ q a f x| ≤ C := by
  have m : Measurable (restrictBody δ f) :=
    cont.measurable_piecewise continuous_zero.continuousOn (body_meas δ)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  have bound (y : ℝ) : |restrictBody δ f y| ≤ max B 0 := by
    by_cases hy : y ∈ body δ
    · rw [restrict_val _ hy,← Real.norm_eq_abs]
      exact (hB y hy).trans (le_max_left _ _)
    rw [restrictBody,indicator_of_notMem hy,abs_zero]
    exact le_max_right _ _
  refine ⟨∫ s, 2*max B 0*s^2 + |a| * s ∂increments q,fun x hx => ?_⟩
  have e := (load_integral p hd hx first m bound).2
  rw [load_restrict _ _ _ _ (left_subset hd (Ioo_subset_Ico_self hx))] at e
  rw [← e,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (forcing_integrable p first (max B 0))
  filter_upwards [p.horizon.range] with s hs
  rw [Real.norm_eq_abs]
  exact forcing_bound a bound hx.1.le hs.1

#print axioms load_bounded

end NonLocalLib.Application.N3.Mixed
