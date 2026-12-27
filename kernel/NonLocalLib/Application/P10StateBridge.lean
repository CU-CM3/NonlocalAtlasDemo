module

public import NonLocalLib.Application.P10FurtherUnprepared
public import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong consistency on oscillating test spaces
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {V U Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]


/-- Sampling the regular space into the physical space. The limiting norm
is the product-space norm, not the (larger) regular norm. -/
structure Bridge (U V Z : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  sample : ℕ → U →L[ℝ] V
  contract : ∀ n, ‖sample n‖ ≤ 1
  embed : U →L[ℝ] Z
  dense : DenseRange embed
  limit : ∀ u, Tendsto (fun n => ‖sample n u‖) atTop (𝓝 ‖embed u‖)

variable (R : Bridge U V Z)

theorem Bridge.le (n : ℕ) (u : U) : ‖R.sample n u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using (R.sample n).le_of_opNorm_le (R.contract n) u

/-- One scalar entry of the force matrix. -/
structure Consistent where
  micro : ℕ → V →L[ℝ] V
  regular : U →L[ℝ] U
  uniform : ∃ c : ℝ, ∀ n, ‖micro n‖ ≤ c
  strong : ∀ u, Tendsto (fun n => micro n (R.sample n u) - R.sample n (regular u))
    atTop (𝓝 0)

namespace Consistent
variable {R} (A : Consistent R)

theorem strong_norm (u : U) :
    Tendsto (fun n => ‖A.micro n (R.sample n u) - R.sample n (A.regular u)‖)
      atTop (𝓝 0) := by
  simpa only [norm_zero] using (A.strong u).norm

theorem propagate {v : ℕ → V} {u : U}
    (h : Tendsto (fun n => v n - R.sample n u) atTop (𝓝 0)) :
    Tendsto (fun n => A.micro n (v n) - R.sample n (A.regular u)) atTop (𝓝 0) := by
  obtain ⟨c,hc⟩ := A.uniform
  have ht : Tendsto (fun n => A.micro n (v n - R.sample n u)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => (A.micro n).le_of_opNorm_le (hc n) _)
    simpa only [norm_zero,mul_zero] using h.norm.const_mul c
  simpa only [map_sub,sub_add_sub_cancel,zero_add] using ht.add (A.strong u)

theorem bound {c : ℝ} (h : ∀ n, ‖A.micro n‖ ≤ c) (u : U) :
    ‖R.embed (A.regular u)‖ ≤ c * ‖R.embed u‖ := by
  have ht := ((R.limit u).const_mul c).add (A.strong_norm u)
  rw [add_zero] at ht
  apply le_of_tendsto_of_tendsto' (R.limit (A.regular u)) ht
  intro n
  have hl := norm_sub_le (A.micro n (R.sample n u))
    (A.micro n (R.sample n u) - R.sample n (A.regular u))
  rw [sub_sub_cancel] at hl
  exact hl.trans (add_le_add ((A.micro n).le_of_opNorm_le (h n) _) le_rfl)

variable [CompleteSpace Z]

/-- Unique continuous extension from regular data to the whole product space. -/
def effective : Z →L[ℝ] Z :=
  (R.embed.comp A.regular).toLinearMap.extendOfNorm R.embed.toLinearMap

theorem compatible (u : U) : A.effective (R.embed u) = R.embed (A.regular u) := by
  obtain ⟨c,hc⟩ := A.uniform
  unfold effective
  exact LinearMap.extendOfNorm_eq (f := (R.embed.comp A.regular).toLinearMap)
    (e := R.embed.toLinearMap) R.dense ⟨c,A.bound hc⟩ u

theorem effective_unique (F : Z →L[ℝ] Z) (h : ∀ u, F (R.embed u) = R.embed (A.regular u)) :
    F = A.effective := by
  ext z
  apply R.dense.induction_on z (p := fun x => F x = A.effective x)
  · exact isClosed_eq F.continuous A.effective.continuous
  · exact fun u => (h u).trans (A.compatible u).symm

end Consistent

end NonLocalLib.Application.P10.Periodic.State
