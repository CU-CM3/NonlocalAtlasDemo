module

public import NonLocalLib.Application.I6FifthCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cutting off smooth inputs at the boundary of the form domain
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
variable {τ : Measure (Plane d)}
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable {L δ : ℝ} (O : Ordinary T τ G)

namespace Ordinary
variable (D : Form T B A)

theorem smooth_penalty (hd : 0 < δ) (f : Field d) :
    δ^2 * (‖readField T f.cgrad‖^2 + ‖readField T f.cont‖^2) ≤
      O.penalty δ (O.smooth (First.lift f)) := by
  rw [penalty,O.norm_sq,O.value_smooth,O.grad_smooth,add_comm (‖readField T f.cgrad‖^2)]
  exact le_add_of_nonneg_left (mul_nonneg hd.le (sq_nonneg _))

theorem cut_cost (R : Collar T τ L δ) (hL : 1 ≤ L) (hd : 0 < δ) (f : Field d) :
    δ^2 * (‖readField T (product R.cut f).cgrad‖^2 +
      ‖readField T (product R.cut f).cont‖^2) ≤
      (3+4*L^4) * O.penalty δ (O.smooth (First.lift f)) := by
  have hg := R.read_cost f
  have he := mul_le_mul_of_nonneg_left (R.read_size f) (sq_nonneg δ)
  have hm := O.weighted R hL hd f
  have hi := O.smooth_penalty hd f
  nlinarith only [hg,he,hm,hi,mul_nonneg (sq_nonneg δ) (sq_nonneg ‖readField T f.cont‖),
    O.penalty_nonneg hd (O.smooth (First.lift f))]

include D in
theorem smooth_inside (R : Collar T τ L δ) (hL : 1 ≤ L) (hd : 0 < δ) (ha : 1 ≤ A)
    (f : Field d) :
    ∃ v : F, ‖O.val (O.smooth (First.lift f)) - B.inc v‖^2 ≤
      2*L^4 * O.penalty δ (O.smooth (First.lift f)) ∧
      δ^2 * ‖v‖^2 ≤ A * (3+4*L^4) * O.penalty δ (O.smooth (First.lift f)) := by
  have hz : smoothPair T (product R.cut f) ∈ zeroSpace T :=
    subset_closure ⟨product R.cut f,(product_support _ _).trans R.interior_cut,rfl⟩
  rw [← D.domain] at hz
  obtain ⟨v,hv⟩ := hz
  have h₀ : B.inc v = readField T (product R.cut f).cont := congrArg Prod.fst hv
  have h₁ : D.grad v = readField T (product R.cut f).cgrad := congrArg Prod.snd hv
  refine ⟨v,?_,?_⟩
  · rw [O.value_smooth,h₀]
    exact (R.read_error f).trans (O.weighted R hL hd f)
  apply (mul_le_mul_of_nonneg_left (D.energy_cost ha v) (sq_nonneg δ)).trans
  rw [h₀,h₁,mul_left_comm,mul_assoc A]
  exact mul_le_mul_of_nonneg_left (O.cut_cost R hL hd f) (zero_le_one.trans ha)

theorem small_test {w : G} (hw : w ≠ 0) (hd : 0 < δ) :
    ∃ f : Field d, ‖O.val w - O.val (O.smooth (First.lift f))‖^2 ≤ O.penalty δ w ∧
      O.penalty δ (O.smooth (First.lift f)) ≤ 2 * O.penalty δ w := by
  have hp : 0 < O.penalty δ w := add_pos_of_nonneg_of_pos
    (mul_nonneg hd.le (sq_nonneg _)) (mul_pos (sq_pos_of_pos hd) (sq_pos_of_pos (norm_pos_iff.mpr hw)))
  have h₁ : ∀ᶠ v in 𝓝 w, ‖O.val w - O.val v‖^2 < O.penalty δ w := by
    have hc : Continuous (fun v => ‖O.val w - O.val v‖^2) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hp))
  have h₂ : ∀ᶠ v in 𝓝 w, O.penalty δ v < 2*O.penalty δ w := by
    have hc : Continuous (O.penalty δ) := by unfold penalty; fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by linarith))
  obtain ⟨_,⟨h₁,h₂⟩,f,rfl⟩ := mem_closure_iff_nhds.mp (O.dense₂ w) _ (h₁.and h₂)
  exact ⟨f,h₁.le,h₂.le⟩

#print axioms smooth_inside
#print axioms small_test

end Ordinary

end NonLocalLib.Application.I6.Graded.Fifth
