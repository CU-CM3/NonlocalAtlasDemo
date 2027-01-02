module

public import NonLocalLib.Kernel.RayleighFlow
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import NonLocalLib.Kernel.ProfileShift
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The null space at a variational bound
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ProfileFlow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Semigroup Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : E →L[ℝ] E} {u v : ℝ → E}

open RayleighFlow

theorem negative_null (hs : Symmetric D) (hn : ∀ y, ⟪y,D y⟫ ≤ 0) {x : E}
    (hx : 0 ≤ ⟪x,D x⟫) : D x = 0 := by
  apply ext_inner_right ℝ
  intro y
  let f := fun s : ℝ => x + s • y
  have hd : HasDerivAt f y 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x)
  have hm : IsLocalMax (fun s => ⟪f s,D (f s)⟫) 0 := by
    refine Eventually.of_forall fun s => ?_
    change ⟪f s,D (f s)⟫ ≤ ⟪f 0,D (f 0)⟫
    rw [show f 0 = x by simp [f]]
    exact (hn _).trans hx
  have ha := hm.hasDerivAt_eq_zero (hd.inner ℝ (D.hasFDerivAt.comp_hasDerivAt _ hd))
  rw [show f 0 = x by simp [f],← hs,real_inner_comm y] at ha
  rw [inner_zero_left,real_inner_comm]
  linarith

theorem near_bottom (D : E →L[ℝ] E) (hx : ∃ x : E, x ≠ 0) :
    ∃ u : ℕ → E, (∀ n, ‖u n‖ = 1) ∧
      Tendsto (fun n => ⟪u n,shift D 1 (u n)⟫) atTop (𝓝 (1-bottom D (fun _ => True))) := by
  obtain ⟨x,hx⟩ := hx
  have hn : (ratios D (fun _ => True)).Nonempty := ⟨_,x,trivial,hx,rfl⟩
  obtain ⟨r,_,ht,hr⟩ := exists_seq_tendsto_sInf hn (lower D _)
  choose z _ hz he using (show ∀ n, ∃ y, True ∧ y ≠ 0 ∧
    r n = -⟪y,D y⟫ / ‖y‖^2 from hr)
  let u n := ‖z n‖⁻¹ • z n
  have hu (n) : ‖u n‖ = 1 := by
    unfold u
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hz n))]
  refine ⟨u,hu,(ht.const_sub 1).congr fun n => ?_⟩
  change 1 - r n = ⟪u n,D (u n) + (1:ℝ) • u n⟫
  rw [he,one_smul,inner_add_right,real_inner_self_eq_norm_sq,hu]
  unfold u
  rw [map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

end NonLocalLib.Kernel.ProfileFlow
