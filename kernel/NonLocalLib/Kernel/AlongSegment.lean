module
public import NonLocalLib.Kernel.PulseVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling an increment from its directional derivative on one segment
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {s t K M R L : ℝ} {f g : E → ℝ} {y z p : E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem segment_control (hf : Differentiable ℝ f)
    (h : ∀ t ∈ Icc (0:ℝ) 1, |fderiv ℝ f (x + t • p) p| ≤ K) :
    |f (x+p) - f x| ≤ K := by
  let F := fun t : ℝ => x + t • p
  have hF (t) : HasDerivAt F p t := by
    simpa [F] using (((hasDerivAt_id' t).smul_const p).const_add x)
  have hd := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=f ∘ F) (f':=fun t => fderiv ℝ f (F t) p)
    (fun t _ => ((hf (F t)).hasFDerivAt.comp_hasDerivAt t (hF t)).hasDerivWithinAt)
    (C:=K) (fun t ht => by rw [Real.norm_eq_abs]; exact h t ht)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [F,Real.norm_eq_abs] using hd

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem segment_error (hf : Differentiable ℝ f)
    (h : ∀ t ∈ Icc (0:ℝ) 1, |fderiv ℝ f (x + t • p) p - fderiv ℝ f x p| ≤ K) :
    |f (x+p) - f x - fderiv ℝ f x p| ≤ K := by
  let A := fderiv ℝ f x
  have hd := segment_control (x:=x) (p:=p) (K:=K) (hf.sub A.differentiable)
    (by
      intro t ht
      rw [fderiv_sub (hf _) (A.differentiable _),A.fderiv]
      exact h t ht)
  simp only [Pi.sub_apply,map_add] at hd
  rw [show f (x+p)-f x-fderiv ℝ f x p = f (x+p)-(A x+A p)-(f x-A x) by unfold A; ring]
  exact hd

#print axioms segment_control
#print axioms segment_error

end NonLocalLib.Kernel.Slicing
