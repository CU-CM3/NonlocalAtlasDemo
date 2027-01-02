module

public import NonLocalLib.Kernel.ProfileProjection
public import NonLocalLib.Kernel.SquareLoad
public import NonLocalLib.Kernel.DominatedSlope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Strong solution for a bounded measurable loss
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ProfileFlow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Semigroup Jump.Square Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {k : Jump.Rate X} {d : X → ℝ} {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

structure Loss (μ : Measure X) (d : X → ℝ) : Prop where
  measurable : AEMeasurable d μ
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂μ, |d x| ≤ M

omit [IsFiniteMeasure μ] in
theorem Loss.scalar (h : Loss μ d) (y : Lp ℝ 2 μ) :
    ∃ u v : ℝ → Lp ℝ 2 μ, (∀ s, HasDerivAt u (v s) s) ∧
      u 0 = y ∧ ∀ s, ∀ᵐ x ∂μ,
        u s x = exp (-d x*s)*y x ∧ v s x = -d x*u s x := by
  obtain ⟨M,hM,hb⟩ := h.bound
  let f := fun s x => exp (-d x*s)*y x
  let g := fun s x => -d x*f s x
  have hd : AEStronglyMeasurable d μ := h.measurable.aestronglyMeasurable
  have he (s b : ℝ) (hs : |s| ≤ b) (x : X) (hx : |d x| ≤ M) :
      ‖f s x‖ ≤ exp (M*b)*‖y x‖ := by
    unfold f
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply exp_le_exp.mpr
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_neg]
    exact mul_le_mul hx hs (abs_nonneg _) hM
  have hg (s b : ℝ) (hs : |s| ≤ b) (x : X) (hx : |d x| ≤ M) :
      ‖g s x‖ ≤ (M * exp (M*b))*‖y x‖ := by
    unfold g
    rw [norm_mul,norm_neg,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul hx (he s b hs x hx) (norm_nonneg _) hM
  have hf (s) : MemLp (f s) 2 μ := by
    apply ((Lp.memLp y).norm.const_mul (exp (M*|s|))).mono'
    · exact ((Real.continuous_exp.comp_aestronglyMeasurable
        (hd.neg.mul_const s)).mul (Lp.aestronglyMeasurable y))
    exact hb.mono (fun x hx => he s |s| le_rfl x hx)
  have hi (s) : MemLp (g s) 2 μ := by
    apply ((Lp.memLp y).norm.const_mul (M * exp (M*|s|))).mono'
    · exact hd.neg.mul (hf s).aestronglyMeasurable
    exact hb.mono (fun x hx => hg s |s| le_rfl x hx)
  let u := fun s => (hf s).toLp _
  let v := fun s => (hi s).toLp _
  refine ⟨u,v,?_,?_,?_⟩
  · intro s
    let b := |s| + 1
    apply DominatedSlope.strong (u:=f) (v:=g) (convex_Ioo (-b) b)
      (Ioo_mem_nhds (by unfold b; linarith [neg_le_abs s]) (by unfold b; linarith [le_abs_self s]))
      (fun r _ => (hf r).coeFn_toLp) (hi s).coeFn_toLp
      ((Lp.memLp y).norm.const_mul (M*exp (M*b)))
    filter_upwards [hb] with x hx
    intro r hr
    refine ⟨?_,hg r b (abs_lt.mpr hr).le x hx⟩
    simpa only [f,g,mul_one,mul_assoc,mul_comm (exp _) (-d x)] using
      (((hasDerivAt_id' r).const_mul (-d x)).exp.mul_const (y x))
  · apply Lp.ext
    filter_upwards [(hf 0).coeFn_toLp] with x hx
    simp [u,f]
  intro s
  filter_upwards [(hf s).coeFn_toLp,(hi s).coeFn_toLp] with x hx hy
  exact ⟨hx,by unfold u v; rw [hy,hx]⟩

end NonLocalLib.Kernel.ProfileFlow
