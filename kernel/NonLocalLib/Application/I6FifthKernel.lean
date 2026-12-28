module

public import NonLocalLib.Application.I6FifthPenalty
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary cutoffs in H¹ and identification of the zero trace kernel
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

def cutFactor (L A : ℝ) := 2 * A * (3+4*L^4)

theorem cutFactor_pos (L : ℝ) (ha : 1 ≤ A) : 0 < cutFactor L A := by
  have hp : 0 < A := zero_lt_one.trans_le ha
  unfold cutFactor
  positivity

namespace Ordinary
variable (D : Form T B A)

include D in
theorem inside (R : Collar T τ L δ) (hL : 1 ≤ L) (hd : 0 < δ) (ha : 1 ≤ A) (w : G) :
    ∃ v : F, ‖O.val w - B.inc v‖^2 ≤ cutFactor L A * O.penalty δ w ∧
      δ^2 * ‖v‖^2 ≤ cutFactor L A * O.penalty δ w := by
  have hp := (cutFactor_pos L ha).le
  have hq := O.penalty_nonneg hd w
  by_cases hw : w = 0
  · refine ⟨0,?_,?_⟩ <;> simp [hw,penalty]
  obtain ⟨f,hf,hg⟩ := O.small_test hw hd
  obtain ⟨v,hv,hb⟩ := O.smooth_inside D R hL hd ha f
  refine ⟨v,?_,?_⟩
  · let u := O.val (O.smooth (First.lift f))
    have he := dist_triangle (O.val w) u (B.inc v)
    simp only [dist_eq_norm] at he
    have h₀ := pow_le_pow_left₀ (norm_nonneg _) he 2
    have ht := sq_nonneg (‖O.val w - u‖ - ‖u - B.inc v‖)
    have hk := hv.trans (mul_le_mul_of_nonneg_left hg (by positivity))
    change ‖u - B.inc v‖^2 ≤ _ at hk
    change ‖O.val w - u‖^2 ≤ _ at hf
    have hm : 2 * (1 + 4*L^4) ≤ cutFactor L A := by
      unfold cutFactor
      nlinarith only [ha,mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ L^4 by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_right hm hq)
    nlinarith only [h₀,ht,hf,hk]
  have hA : 0 ≤ A := zero_le_one.trans ha
  apply hb.trans
  exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (by unfold cutFactor; ring)

variable [CompleteSpace F]

include D in
theorem kernel_exists (hl : collars T τ L) (ha : 1 ≤ A) {w : G} (hz : O.trace w = 0) :
    ∃ v : F, B.inc v = O.val w := by
  let δ (n : ℕ) := (1/2:ℝ)^n
  have hp (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hd : Tendsto δ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hc (n : ℕ) : Nonempty (Collar T τ L (δ n)) := hl.2 _
    ⟨hp n,pow_le_one₀ (by norm_num) (by norm_num)⟩
  choose v hv hb using fun n => O.inside D (hc n).some hl.1 (hp n) ha w
  simp only [penalty,hz,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at hv hb
  have h₁ (n : ℕ) : ‖v n‖^2 ≤ cutFactor L A * ‖w‖^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (hp n))
    rw [mul_left_comm]
    exact hb n
  have h₂ : Tendsto (fun n => B.inc (v n)) atTop (𝓝 (O.val w)) := by
    have he : Tendsto (fun n => ‖O.val w - B.inc (v n)‖^2) atTop (𝓝 0) := by
      apply squeeze_zero (fun n => sq_nonneg _) hv
      simpa using ((hd.pow 2).mul_const (‖w‖^2)).const_mul (cutFactor L A)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _),norm_sub_rev (O.val w)] using he.sqrt
  obtain ⟨u,hu,_⟩ := realize_pair B.inc B.inc h₁ tendsto_const_nhds h₂ h₂ (lt_add_one _)
  exact ⟨u,hu⟩

variable [CompleteSpace G]

-- claim: I6-t5-10@1
/-- A zero-trace element has a preimage in the form domain with explicit norm control. -/
theorem kernel (hl : collars T τ L) (ha : 1 ≤ A) (w : G) (hz : O.trace w = 0) :
    ∃ v : F, O.form D v = w ∧ ‖v‖^2 ≤ (‖B.inc‖^2+A) * ‖w‖^2 := by
  obtain ⟨v,hv⟩ := O.kernel_exists D hl ha hz
  have he := O.injective ((O.image D v).trans hv)
  refine ⟨v,he,?_⟩
  rw [← he,O.norm_sq,O.image,O.grad_form,add_comm (‖B.inc v‖^2)]
  exact (D.energy_cost ha v).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (sq_nonneg _)) (by positivity))

#print axioms inside
#print axioms kernel

end Ordinary

end NonLocalLib.Application.I6.Graded.Fifth
