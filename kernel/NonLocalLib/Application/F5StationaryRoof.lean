module

public import NonLocalLib.Application.F5StationaryRamp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# F5, a smooth cutoff with prescribed slope near zero
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def roof (t : ℝ) := (1-t)*Real.smoothTransition (2-2*t)

def roofSlope (t : ℝ) := -deriv roof t

theorem roof_smooth : ContDiff ℝ 2 roof := by
  exact (contDiff_const.sub contDiff_id).mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id)))

theorem roofSlope_smooth : ContDiff ℝ 1 roofSlope :=
  (ContDiff.deriv' (n := 1) roof_smooth).neg

theorem roof_deriv (t : ℝ) : HasDerivAt roof (-roofSlope t) t := by
  rw [roofSlope,neg_neg]
  exact (roof_smooth.differentiable (by norm_num) t).hasDerivAt

theorem roof_outer (ht : 1 ≤ t) : roof t = 0 := by
  rw [roof,Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]

theorem roof_nn (t : ℝ) : 0 ≤ roof t := by
  rcases le_total 1 t with h|h
  · exact (roof_outer h).ge
  exact mul_nonneg (sub_nonneg.mpr h) (Real.smoothTransition.nonneg _)

theorem roofSlope_outer (ht : 1 ≤ t) : roofSlope t = 0 := by
  have h : IsLocalMin roof t :=
    Eventually.of_forall fun z => (roof_outer ht).trans_le (roof_nn z)
  rw [roofSlope,h.deriv_eq_zero,neg_zero]

theorem roofSlope_inner (ht : t < 1/2) : roofSlope t = 1 := by
  have hh : roof =ᶠ[𝓝 t] (fun z => 1-z) := by
    filter_upwards [gt_mem_nhds ht] with z hz
    change z < 1/2 at hz
    rw [roof,Real.smoothTransition.one_of_one_le (by linarith),mul_one]
  rw [roofSlope,hh.deriv_eq,((hasDerivAt_id' t).const_sub 1).deriv]
  norm_num

theorem roofSlope_nn (t : ℝ) : 0 ≤ roofSlope t := by
  rcases le_total 1 t with h|h
  · exact (roofSlope_outer h).ge
  have hh : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hd := (hh.differentiable one_ne_zero (2-2*t)).hasDerivAt
  have ht := hasDerivAt_id' t
  have hc := hd.comp t ((ht.const_mul 2).const_sub 2)
  have he := ((ht.const_sub 1).mul hc).deriv
  change deriv roof t = _ at he
  rw [roofSlope,he]
  dsimp
  linarith [mul_nonneg (sub_nonneg.mpr h)
    (Real.smoothTransition.monotone.deriv_nonneg (x := 2-2*t)),Real.smoothTransition.nonneg (2-2*t)]

theorem roofSlope_bound : ∃ M > (0:ℝ), ∀ t : ℝ, 0 ≤ t → roofSlope t ≤ M := by
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    roofSlope_smooth.continuous.continuousOn
  refine ⟨max L 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro t ht
  rcases le_total 1 t with h|h
  · rw [roofSlope_outer h]
    exact zero_le_one.trans (le_max_right _ _)
  exact (le_abs_self _).trans ((hL t ⟨ht,h⟩).trans (le_max_left _ _))

#print axioms roofSlope_nn

end NonLocalLib.Application.F5.ClassicalArea
