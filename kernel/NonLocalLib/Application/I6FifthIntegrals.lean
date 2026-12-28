module

public import NonLocalLib.Application.I6FifthPhysical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing between physical L² integrals and per-cell averages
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

variable {G : Type*} [NormedAddCommGroup G]

/-- Restriction of a continuous scalar or gradient to the base. -/
theorem mem_base (T : Board d h C N ι σ) {f : Plane d → G} (hf : Continuous f) :
    MemLp f 2 (baseVol T) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    ((hf.norm.pow 2).continuousOn.integrableOn_compact (compact_body T))

def readField (T : Board d h C N ι σ) {f : Plane d → G} (hf : Continuous f) :=
  (mem_base T hf).toLp f

theorem read_ae (T : Board d h C N ι σ) {f : Plane d → G} (hf : Continuous f) :
    ⇑(readField T hf) =ᵐ[baseVol T] f := (mem_base T hf).coeFn_toLp

theorem on_piece {p : Plane d → Prop} (hp : ∀ᵐ x ∂baseVol T, p x) (i : ι) :
    ∀ᵐ x ∂volume.restrict (piece T i), p x :=
  (baseVol_piece T i) ▸ (hp.filter_mono
    (ae_mono (Measure.restrict_le_self (s := piece T i))))

theorem norm_sq_int [InnerProductSpace ℝ G] (z : Lp G 2 (baseVol T)) :
    ‖z‖^2 = ∫ x, ‖z x‖^2 ∂baseVol T := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

theorem read_sq [InnerProductSpace ℝ G] (T : Board d h C N ι σ)
    {f : Plane d → G} (hf : Continuous f) :
    ‖readField T hf‖^2 = ∫ x in body T, ‖f x‖^2 := by
  rw [norm_sq_int]
  apply integral_congr_ae
  filter_upwards [read_ae T hf] with x hx
  rw [hx]

theorem average_recover (T : Board d h C N ι σ) (i : ι) (f : Plane d → ℝ) :
    volume.real (piece T i) * (T.K i).R.avg f = ∫ x in piece T i, f x := by
  rw [piece,Region.avg,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (T.K i).R.pos.ne',one_mul]

namespace Physical
variable (P : Physical T A ρ)

include P in
theorem split {f : Plane d → ℝ} (hf : Integrable f (baseVol T)) :
    (∫ x, f x ∂baseVol T) = ∑ i, ∫ x in piece T i, f x := by
  rw [baseVol,body,integral_iUnion_ae
    (fun i => (compact_piece T i).measurableSet.nullMeasurableSet) P.pairs hf,tsum_fintype]

include P in
theorem lower_sum {f : Plane d → ℝ} (hf : Continuous f) (nn : ∀ x, 0 ≤ f x) :
    ρ * (∑ i, (T.K i).R.avg (f ∘ (T.K i).loc)) ≤ A * ∫ x in body T, f x := by
  have hi : Integrable f (baseVol T) := hf.continuousOn.integrableOn_compact (compact_body T)
  change _ ≤ A * ∫ x, f x ∂baseVol T
  rw [P.split hi,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he : (∫ x in piece T i, f x) = ∫ x in piece T i, (f ∘ (T.K i).loc) x := by
    apply setIntegral_congr_fun (compact_piece T i).measurableSet
    intro x hx
    rw [Function.comp_apply,P.local_id i hx]
    rfl
  rw [he,← average_recover,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (P.lower i) ((T.K i).R.avg_nonneg (fun _ => nn _))

#print axioms lower_sum

end Physical

end NonLocalLib.Application.I6.Graded.Fifth
