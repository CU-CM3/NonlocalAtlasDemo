module

public import NonLocalLib.Application.N11Stiffness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 · Collect geometric estimates with uniform shape constants

For each free node there is a local radius, an incident simplex of
comparable volume, and a hat supported in an area of controlled size.
The two alternatives for the extension allow an exterior jump only
when the fractional order is below one half.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical

open MeasureTheory Real Filter Finset
open scoped Classical

variable {d : ℕ} {ι : Type*} [Fintype ι]
  {t b A L hmin h : ℝ} {φ : ι → Space d → ℝ}

structure Mesh (φ : ι → Space d → ℝ) (t b A L hmin h : ℝ) where
  patch : Patch ι d
  radius : ι → ℝ
  hat : ∀ i, Hat (φ i) (radius i) A
  pos : 0 < b
  first : 0 < hmin
  largest : ∀ i, radius i ≤ h
  localVolume : ∀ i, b*(radius i)^d ≤ volume.real (patch.cells i)
  minVolume : ∀ i, b*hmin^d ≤ volume.real (patch.cells i)
  overlaps : ∀ᵐ x ∂volume, (active φ x).card ≤ d+1
  affine : ∀ a, patch.values (field φ a) a
  extension : ∀ i, (t < 1 ∧ Nonempty (Split (φ i) (radius i))) ∨ Slope (φ i) (radius i) L

def capCost (d : ℕ) (t A L : ℝ) :=
  1 + |localConstant d 1 t A L| + |localConstant d 2 t A L|

theorem cap_pos (d : ℕ) (t A L : ℝ) : 0 < capCost d t A L := by
  unfold capCost
  positivity

namespace Mesh
variable (m : Mesh φ t b A L hmin h)

include m in
theorem field_integrable {p : ℝ} (hp : 0 < p) (a : ι → ℝ) :
    Integrable (fun x => |field φ a x|^p) volume := by
  let S (x : Space d) := ∑ i, (m.hat i).cover x
  let B := ∑ i, |a i|
  have hi : Integrable S volume :=
    integrable_finsetSum _ fun i _ => (m.hat i).cover_integrable
  have hm : Measurable (field φ a) :=
    measurable_sum _ fun i _ => measurable_const.mul (m.hat i).measurable
  refine (hi.const_mul (B^p)).mono_nonneg (show Measurable (fun x => |field φ a x|^p) by fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards with x
  change |field φ a x|^p ≤ B^p * S x
  by_cases hx : ∃ i, x ∈ (m.hat i).region
  · obtain ⟨i,hi⟩ := hx
    have hs : 1 ≤ S x := by
      have hh : (m.hat i).cover x = 1 := Set.indicator_of_mem hi _
      exact hh.symm.trans_le (single_le_sum (f:=fun j => (m.hat j).cover x)
        (fun j _ => (m.hat j).cover_nn x) (mem_univ i))
    have hB : |field φ a x| ≤ B := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ((m.hat j).bound x)
    exact (rpow_le_rpow (abs_nonneg _) hB hp.le).trans
      (le_mul_of_one_le_right (rpow_nonneg ((abs_nonneg _).trans hB) _) hs)
  push Not at hx
  have he (i) := (m.hat i).zero x (hx i)
  simp only [field,he,mul_zero,sum_const_zero,abs_zero,zero_rpow hp.ne']
  exact mul_nonneg (rpow_nonneg (sum_nonneg fun _ _ => abs_nonneg _) _)
    (sum_nonneg fun j _ => (m.hat j).cover_nn _)

variable [NeZero d]

theorem diagonal (ht : 0 < t) (h2 : t < 2) (i : ι) :
    Integrable (loss t (φ i)) (volume.prod volume) ∧
    energy t (φ i) ≤ capCost d t A L * (m.radius i)^((d:ℝ)-t) := by
  have hp := (m.hat i).radius
  rcases m.extension i with ⟨h1,⟨s⟩⟩|hL
  · have hv := (m.hat i).linear ht h1 s L
    exact ⟨hv.1,hv.2.trans (mul_le_mul_of_nonneg_right
      (by unfold capCost; linarith [le_abs_self (localConstant d 1 t A L),
        abs_nonneg (localConstant d 2 t A L)]) (by positivity))⟩
  have hv := (m.hat i).quadratic ht h2 hL
  exact ⟨hv.1,hv.2.trans (mul_le_mul_of_nonneg_right
    (by unfold capCost; linarith [le_abs_self (localConstant d 2 t A L),
      abs_nonneg (localConstant d 1 t A L)]) (by positivity))⟩

include m in
theorem upper (ht : 0 < t) (h2 : t < 2) (a : ι → ℝ) :
    Integrable (loss t (field φ a)) (volume.prod volume) ∧
    energy t (field φ a) ≤ 2*((d:ℝ)+1) * ∑ i, (a i)^2 * energy t (φ i) :=
  diagonal_upper a (fun i => (m.hat i).measurable) (fun i => (m.diagonal ht h2 i).1) m.overlaps

theorem lower (ht : 0 < t) (hsub : t < d) (h2 : t < 2) (a : ι → ℝ) :
    (∑ i, m.patch.weight t i * (a i)^2) ≤
      (Fintype.card ι:ℝ)^(t/d) * (meshCost d t * energy t (field φ a)) :=
  m.patch.weighted ht hsub (m.affine a)
    (m.field_integrable (power_info ht hsub).2.1 a) (m.upper ht h2 a).1

include m in
theorem lower_unweighted (ht : 0 < t) (hsub : t < d) (h2 : t < 2) (a : Coeff ι) :
    b^(1-t/d)*hmin^((d:ℝ)-t)*‖a‖^2 ≤
      (Fintype.card ι:ℝ)^(t/d) * (meshCost d t * energy t (field φ a)) := by
  rw [euclidean_sq]
  exact m.patch.unscaled ht hsub (m.affine a)
    (m.field_integrable (power_info ht hsub).2.1 a) (m.upper ht h2 a).1
    m.first.le m.pos.le m.minVolume

#print axioms field_integrable
#print axioms lower
#print axioms upper
end Mesh
end NonLocalLib.Application.N11.Critical
