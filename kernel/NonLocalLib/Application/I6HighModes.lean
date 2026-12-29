module
public import NonLocalLib.Application.I6NoEnergy
public import NonLocalLib.Application.I6ClosedCriterion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · High frequencies detect any failure of strong solvability
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
namespace Form

variable (D : Form T B A) [CompleteSpace F]
variable {z : Lp ℝ 2 (baseVol T)}

omit [CompleteSpace F] in
theorem bounded_spectrum {R : ℝ} (hp : 0 ≤ R)
    (ht : ∀ i, R < B.e i → ⟪B.basis i,z⟫ = 0) :
    B.sob 1 z (Real.sqrt R * ‖z‖) := by
  refine ⟨by positivity,fun S => ?_⟩
  rw [mul_pow,Real.sq_sqrt hp]
  have hn : (∑ i ∈ S, ⟪B.basis i,z⟫^2) ≤ ‖z‖^2 := by
    simpa only [Real.rpow_zero,one_mul] using (B.at_zero z).2 S
  apply le_trans _ (mul_le_mul_of_nonneg_left hn hp)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Real.rpow_one]
  rcases le_or_gt (B.e i) R with h|h
  · exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  rw [ht i h]
  simp

/-- It suffices that all modes above some threshold belong to the
strong domain. The threshold need not be a spectral value. -/
theorem high_tests (ha : 1 ≤ A) (hm : D.regularMatrix) {R : ℝ}
    (hr : ∀ i, R < B.e i → B.mode i ∈ D.strong) : D.completeTests := by
  apply D.annihilator_criterion.mpr
  intro z hz
  have he := bounded_spectrum (B := B) (z := z) (le_max_right R (0:ℝ)) fun i hi =>
    D.on_modes hz i (hr i ((le_max_left R 0).trans_lt hi))
  exact D.no_energy ha hm hz he.realize

-- claim: I6-t5-3@1
/-- Under (3.3) and the original Lipschitz matrix assumptions, if
one weak solution fails to have a second-order representative, then
for every eigenvalue cutoff some higher mode also fails. This is a
statement about regularity, with no assertion about a particular mesh. -/
theorem missing_above (ha : 1 ≤ A) (hm : D.regularMatrix) (he : Elliptic D)
    {x : Lp ℝ 2 (baseVol T)} (hx : B.inc.adjoint x ∉ D.strong) (R : ℝ) :
    ∃ i, R < B.e i ∧ B.mode i ∉ D.strong := by
  by_contra! hn
  exact hx (D.complete_range he (D.dual.mp (D.high_tests ha hm hn)) x)

theorem cutoff_iff (ha : 1 ≤ A) (hm : D.regularMatrix) (he : Elliptic D) (R : ℝ) :
    (∀ i, R < B.e i → B.mode i ∈ D.strong) ↔ ∀ x, B.inc.adjoint x ∈ D.strong := by
  constructor
  · exact fun hi => D.complete_range he (D.dual.mp (D.high_tests ha hm hi))
  intro h i _
  exact (D.no_missing_modes he).mp ((D.regular_iff ha).mp h).2 i

#print axioms bounded_spectrum
#print axioms high_tests
#print axioms missing_above
#print axioms cutoff_iff

end Form

end NonLocalLib.Application.I6.Graded.Fifth
