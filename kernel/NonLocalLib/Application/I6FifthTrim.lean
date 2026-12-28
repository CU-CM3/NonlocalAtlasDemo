module

public import NonLocalLib.Application.I6FifthInteriorCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compactly supported approximations controlled by a positive factor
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
variable (p f : Field d) (hp : ∀ x ∈ frontier (body T), p.u x = 0)

def trim (n : ℕ) := product (extend (cutoff n p) (cutoff_flat hp _)) f

theorem trim_support (n : ℕ) : tsupport (trim p f hp n).u ⊆ interior (body T) :=
  (product_support _ _).trans (extend_support _ _)

theorem trim_value (n : ℕ) {x : Plane d} (hx : x ∈ body T) :
    (trim p f hp n).u x = χ (rampArg n p x) * f.u x := by
  change ((body T).indicator (cutoff n p).u x) * f.u x = _
  rw [indicator_of_mem hx]
  rfl

theorem trim_grad (n : ℕ) {x : Plane d} (hx : x ∈ body T) :
    (trim p f hp n).grad x = χ (rampArg n p x) • f.grad x +
      f.u x • (deriv χ (rampArg n p x) • ((n:ℝ) • p.grad x)) := by
  change ((body T).indicator (cutoff n p).u x) • f.grad x +
    f.u x • ((body T).indicator (cutoff n p).grad x) = _
  rw [indicator_of_mem hx,indicator_of_mem hx]
  rfl

theorem trim_agrees {x : Plane d} (hx : x ∈ body T) (hpos : 0 < p.u x) :
    ∀ᶠ n in atTop, (trim p f hp n).u x = f.u x ∧ (trim p f hp n).grad x = f.grad x := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually (eventually_gt_atTop (2/p.u x))] with n hn
  have ht : 1 < rampArg n p x := by
    unfold rampArg
    linarith only [(div_lt_iff₀ hpos).mp hn]
  obtain ⟨he,h₀⟩ := cutoff_one ht
  rw [trim_value p f hp n hx,trim_grad p f hp n hx,he,h₀]
  simp

theorem trim_size (n : ℕ) {x : Plane d} (hx : x ∈ body T) :
    ‖(trim p f hp n).u x‖ ≤ ‖f.u x‖ := by
  rw [trim_value p f hp n hx,norm_mul,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

theorem trim_grad_size {K M : ℝ} (hK : 0 ≤ K) (hM : ∀ t, ‖deriv χ t‖ * |t+1| ≤ M)
    (n : ℕ) {x : Plane d} (hx : x ∈ body T) (hf : ‖f.u x‖ ≤ K * |p.u x|) :
    ‖(trim p f hp n).grad x‖ ≤ ‖f.grad x‖ + K*M*‖p.grad x‖ := by
  rw [trim_grad p f hp n hx]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_smul_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  rw [norm_smul,norm_smul,norm_smul]
  apply (mul_le_mul_of_nonneg_right hf (by positivity)).trans
  have he := hM (rampArg n p x)
  rw [rampArg,sub_add_cancel,abs_mul] at he
  rw [Real.norm_eq_abs (n:ℝ)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hK) (norm_nonneg _))
  exact le_of_eq (by unfold rampArg; ring)

#print axioms trim_grad_size


end NonLocalLib.Application.I6.Graded.Fifth
