module

public import NonLocalLib.Application.E6LocalOrderLevel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Remove mollification using a nonnegative majorant with fixed mass
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v u g f : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable {η : E → ℝ} {β : ContDiffBump (0:E)}

theorem transfer_nonpositive (hv : Measurable v) (hi : Integrable v)
    (hV : ∀ n, Measurable (V n)) (hb : ∀ n x, |V n x| ≤ B)
    (hw : Measurable w) (hw' : ∀ᵐ x, |w x| ≤ B)
    (ht : ∀ᵐ x, Tendsto (fun n => V n x) atTop (𝓝 (w x)))
    (hh : ∀ n, (∫ x, blend (kernelAt E n) v x * V n x) ≤ 0) :
    (∫ x, v x * w x) ≤ 0 := by
  let A := fun (n : ℕ) => blend (kernelAt E n) v
  let R := fun (n : ℕ) => blend (kernelAt E n) (fun y => |v y|)
  let F := fun n x => A n x * V n x + R n x * B
  let W := fun x => v x * w x + |v x| * B
  have h₁ (n : ℕ) : Integrable (fun x => A n x * V n x) :=
    (total_k hv hi n).1.mul_bdd (hV n).aestronglyMeasurable (c:=B) (Eventually.of_forall (hb n))
  have h₂ (n : ℕ) : Integrable (fun x => R n x * B) :=
    (total_k hv.norm hi.abs n).1.mul_const _
  have hn (n : ℕ) (x : E) : 0 ≤ F n x := by
    have he : |A n x| ≤ R n x := blend_abs _ _
    have h₃ : |A n x * V n x| ≤ R n x * B := by
      rw [abs_mul]
      exact mul_le_mul he (hb n x) (abs_nonneg _) ((abs_nonneg _).trans he)
    exact neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans h₃)
  have h₄ (n : ℕ) : (∫ x, F n x) ≤ (∫ x, |v x|) * B := by
    unfold F
    rw [integral_add (h₁ n) (h₂ n),integral_mul_const,show (∫ x, R n x) = ∫ x, |v x| from
      (total_k hv.norm hi.abs n).2]
    exact add_le_of_nonpos_left (hh n)
  have hc : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (W x)) := by
    filter_upwards [blend_ae hi.locallyIntegrable,blend_ae hi.abs.locallyIntegrable,ht]
      with x hx hy hz
    exact (hx.mul hz).add (hy.mul_const B)
  have h := (bounded_ae (fun n => (h₁ n).add (h₂ n)) hn h₄ tendsto_const_nhds
    (g := W) ((hv.mul hw).add (hv.norm.mul measurable_const)) hc).2
  unfold W at h
  rw [integral_add (hi.mul_bdd hw.aestronglyMeasurable (c := B) hw')
    (hi.abs.mul_const B),integral_mul_const] at h
  exact nonpos_of_add_le_left h

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
