module

public import NonLocalLib.Application.I6FifthSummation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The P₀ control functions on the horizontal grid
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

/-- Direct assembly of a control array by zero extension on each cell. -/
def cellScalar (T : Board d h C N ι σ) (i : ι) (c : ℝ) :=
  ((memLp_const (μ:=baseVol T) (p:=2) c).indicator
    (compact_piece T i).measurableSet.nullMeasurableSet).toLp _

def step (T : Board d h C N ι σ) (a : ι → ℝ) := ∑ i, cellScalar T i (a i)

theorem step_ae (T : Board d h C N ι σ) (a : ι → ℝ) :
    ∀ᵐ x ∂baseVol T, step T a x = ∑ i, (piece T i).indicator (fun _ => a i) x := by
  have hs (i : ι) : ⇑(cellScalar T i (a i)) =ᵐ[baseVol T]
      (piece T i).indicator (fun _ => a i) :=
    ((memLp_const (μ:=baseVol T) (p:=2) (a i)).indicator
      (compact_piece T i).measurableSet.nullMeasurableSet).coeFn_toLp
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => cellScalar T i (a i)),
    ae_all_iff.mpr hs] with x hx h
  exact hx.trans (by rw [Finset.sum_apply]; exact Finset.sum_congr rfl (fun i _ => h i))

namespace Physical
variable (P : Physical T A ρ)
include P

theorem step_piece (a : ι → ℝ) (i : ι) :
    ∀ᵐ x ∂(baseVol T).restrict (piece T i), step T a x = a i := by
  apply (ae_restrict_iff' (compact_piece T i).measurableSet).mpr
  filter_upwards [step_ae T a,P.partition.unique] with x he hu
  intro hi
  rw [he,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),indicator_of_mem hi]
  intro j _ hji
  exact indicator_of_notMem (fun hj => hji (hu j i hj hi)) _

theorem step_mem (a : ι → ℝ) : step T a ∈ Cylinder.controlSpace (baseVol T) (piece T) :=
  fun i => ⟨a i,P.step_piece a i⟩

theorem step_onto (u : Lp ℝ 2 (baseVol T)) (hu : u ∈ Cylinder.controlSpace (baseVol T) (piece T)) :
    ∃ a, step T a = u := by
  change ∀ i, ∃ r : ℝ, ∀ᵐ x ∂(baseVol T).restrict (piece T i), u x = r at hu
  choose a ha using hu
  have hp (i : ι) : ∀ᵐ x ∂baseVol T, x ∈ piece T i → step T a x = u x := by
    apply (ae_restrict_iff' (compact_piece T i).measurableSet).mp
    filter_upwards [P.step_piece a i,ha i] with x he hx
    exact he.trans hx.symm
  refine ⟨a,Lp.ext ?_⟩
  filter_upwards [ae_all_iff.mpr hp,P.partition.cover] with x hx h
  obtain ⟨i,hi⟩ := h
  exact hx i hi

theorem step_error (f : Field d) (a : ι → ℝ) :
    ‖readField T f.cont - step T a‖^2 ≤ A * ρ * T.totalMean a f := by
  rw [← one_mul (‖_‖^2)]
  refine P.sum_sq _ _ (fun i x => ‖(T.K i).u f x - a i‖^2)
    (fun i => (((T.K i).cont_u f).sub continuous_const).norm.pow 2)
    (fun _ _ => sq_nonneg _) ?_
  intro i
  rw [← baseVol_piece]
  filter_upwards [P.step_piece a i,ae_restrict_mem (compact_piece T i).measurableSet,
    (Lp.coeFn_sub (readField T f.cont) (step T a)).filter_mono (ae_mono Measure.restrict_le_self),
    (read_ae T f.cont).filter_mono (ae_mono Measure.restrict_le_self)] with x he hx hs hr
  rw [hs,Pi.sub_apply,he,hr,Chart.u,P.local_id i hx,one_mul]
  exact le_rfl

#print axioms step_onto
#print axioms step_error

end Physical

end NonLocalLib.Application.I6.Graded.Fifth
