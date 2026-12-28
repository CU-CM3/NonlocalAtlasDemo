module

public import NonLocalLib.Kernel.SliceRestriction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Truncating weak derivative representatives to their actual domains -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable (R S : Derivative D u)

def Derivative.cut (hD : MeasurableSet D) : ScalarField :=
  ((Lp.memLp R.g).indicator hD.nullMeasurableSet).toLp (D.indicator R.g)

theorem Derivative.cut_ae (hD : MeasurableSet D) :
    (R.cut hD : ℝ → ℝ) =ᵐ[volume] D.indicator R.g :=
  ((Lp.memLp R.g).indicator hD.nullMeasurableSet).coeFn_toLp

theorem Derivative.cut_square (hD : MeasurableSet D) :
    ‖R.cut hD‖^2 = ∫ x in D, R.g x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_indicator hD]
  apply integral_congr_ae
  filter_upwards [R.cut_ae hD] with x hx
  rw [Real.inner_apply,hx]
  by_cases hy : x ∈ D <;> simp [hy,sq]

theorem Derivative.cut_pair (hD : MeasurableSet D) {U : Set ℝ} (q : Test U)
    (h : tsupport q.φ ⊆ D) :
    -(∫ x in U, u x*q.d x) = ⟪R.cut hD,q.field⟫ + ∑ t ∈ R.J, R.c t * q.φ t := by
  have he : ⟪R.cut hD,q.field⟫ = ∫ t in D, R.g t * q.φ t := by
    rw [inner_on,q.local_value q.inside,← integral_indicator hD]
    apply integral_congr_ae
    filter_upwards [R.cut_ae hD] with x hx
    rw [hx]
    by_cases hy : x ∈ D <;> simp [hy]
  rw [he,q.local q.inside,← q.local h]
  exact R.weak (q.place h)

theorem Derivative.bounds (hD : MeasurableSet D) (ha : 0 < a) (hb : 0 < b)
    {L : ℝ} (hh : R.cost a b ≤ L) : ‖R.cut hD‖ ≤ Real.sqrt (L/a) ∧
      (R.J.card:ℝ) ≤ L/b := by
  unfold cost at hh
  rw [← R.cut_square hD] at hh
  exact ⟨Real.le_sqrt_of_sq_le ((le_div_iff₀' ha).mpr
    (le_trans (le_add_of_nonneg_right (by positivity)) hh)),
    (le_div_iff₀' hb).mpr ((le_add_of_nonneg_left (by positivity)).trans hh)⟩

#print axioms Derivative.cut_square
#print axioms Derivative.cut_pair
#print axioms Derivative.bounds
end NonLocalLib.Kernel.SliceLimit
