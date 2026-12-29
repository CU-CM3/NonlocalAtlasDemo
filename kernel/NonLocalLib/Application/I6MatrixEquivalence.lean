module
public import NonLocalLib.Application.I6PairedShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · A two-way regularity test with anisotropy and general reaction on a bounded base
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

variable (D : Form T B A) [CompleteSpace F] [NeZero d]

theorem lap_regular_of_all {m : ℝ} (hm : 0 ≤ m) (ha : 1 ≤ A)
    (h : ∀ g, g ∈ D.lapLoads m) : lapRegular T := by
  apply D.lap_test.mpr
  rintro v ⟨x,hx⟩
  obtain ⟨w,hw,hg⟩ := h (x + m • B.inc v)
  have hv : D.poisson (x + m • B.inc v - m • B.inc v) v := by rwa [add_sub_cancel_right]
  exact (D.weak_shift ha hm _).unique hg hv ▸ hw

-- claim: I6-t5-3@1
/-- Under (3.3) and the extra quantitative deviation bound, full
regularity for a Lipschitz matrix is equivalent to the qualitative
Dirichlet Laplacian property of the underlying domain. A comparison
estimate for the Laplacian is not an assumption. -/
theorem matrix_regular_iff (ha : 1 ≤ A) (hm : D.regularMatrix) (he : Elliptic D)
    (hc : D.controlledDeviation) :
    (∀ x, B.inc.adjoint x ∈ D.strong) ↔ lapRegular T := by
  constructor
  · intro h
    obtain ⟨M⟩ := D.entries hm
    obtain ⟨c,δ,hc,hδ,hd,hs⟩ := hc
    let ε := (1 - (d:ℝ)^2*δ*Real.sqrt A)/3
    have hε : 0 < ε := div_pos (sub_pos.mpr hs) (by norm_num)
    have hb : (d:ℝ)^2*δ*Real.sqrt A + 2*ε < 1 := by unfold ε; linarith only [hs]
    obtain ⟨m,hm,hg,hr⟩ := choose_mass A ((d:ℝ)^2*M.l) hc hε
    have hn := (zero_le_one.trans ha).trans hm
    exact D.lap_regular_of_all hn ha
      (M.reverse_shift ha he hd hδ hc (mul_nonneg hc.le hn) hε hb hg hr h)
  exact fun hl => D.complete_range he
    (D.dual.mp (D.comparison_tests ha hm he hc (D.all_shifted ha hl)))

theorem high_iff_lap (ha : 1 ≤ A) (hm : D.regularMatrix) (he : Elliptic D)
    (hc : D.controlledDeviation) (r : ℝ) :
    (∀ i, r < B.e i → B.mode i ∈ D.strong) ↔ lapRegular T :=
  (D.cutoff_iff ha hm he r).trans (D.matrix_regular_iff ha hm he hc)

#print axioms lap_regular_of_all
#print axioms matrix_regular_iff
#print axioms high_iff_lap

end Form

end NonLocalLib.Application.I6.Graded.Fifth
