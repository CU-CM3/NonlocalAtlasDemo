module

public import NonLocalLib.Application.G8Radial
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum principle and two-sided comparison on a closed annulus

For the local argument between (44) and (45) in
Calder and Slepčev, arXiv:1810.04351v2, PDF p. 13.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open Real Module Filter Metric Topology
open scoped Gradient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {x y : E} {ρ : E → ℝ}

open Set

variable {u W : E → ℝ} {F : E → E}

/-- This form of the flux identity avoids differentiating the weight
at an extremum. Only its sign and the derivative of the flux matter. -/
def Represents (W u : E → ℝ) (F : E → E) (x : E) : Prop :=
  0 < W x ∧ DifferentiableAt ℝ u x ∧ ∀ v, inner ℝ v (F x) = W x * fderiv ℝ u x v

omit [FiniteDimensional ℝ E] in
theorem diag_nonpos (hm : IsLocalMax u x)
    (hr : ∀ᶠ z in 𝓝 x, Represents W u F z)
    (hd : DifferentiableAt ℝ F x) (v : E) :
    inner ℝ v (fderiv ℝ F x v) ≤ 0 := by
  by_contra! hpos
  let line : ℝ → E := fun t => x + t • v
  have hl (t : ℝ) : HasDerivAt line v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have h₀ : line 0 = x := by simp [line]
  have he : inner ℝ v (F x) = 0 := by
    rw [hr.self_of_nhds.2.2 v, hm.fderiv_eq_zero]
    simp
  have hline : Tendsto line (𝓝 0) (𝓝 x) :=
    h₀ ▸ (hl 0).continuousAt.tendsto
  have hf : HasDerivAt (fun t => inner ℝ v (F (line t)))
      (inner ℝ v (fderiv ℝ F x v)) 0 := by
    have hd' : HasFDerivAt F (fderiv ℝ F x) (line 0) := h₀.symm ▸ hd.hasFDerivAt
    simpa only [Function.comp_def, inner_zero_left, add_zero] using
      (hasDerivAt_const (0:ℝ) v).inner ℝ (hd'.comp_hasDerivAt 0 (hl 0))
  have hdir : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < inner ℝ v (F (line t)) := by
    filter_upwards [hf.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos),
      self_mem_nhdsWithin] with t ht htp
    simp only [zero_add,h₀,he,sub_zero,smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (inv_nonneg.mpr (le_of_lt htp))
  have hr' : ∀ᶠ t in 𝓝[>] (0:ℝ), Represents W u F (line t) ∧ u (line t) ≤ u x :=
    (hline.eventually (hr.and hm)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr0,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hdir.and hr')
  change 0 < r at hr0
  have hder (t : ℝ) (ht : t ∈ Icc (0:ℝ) r) :
      HasDerivAt (u ∘ line) (fderiv ℝ u (line t) v) t := by
    have hu : DifferentiableAt ℝ u (line t) := by
      rcases eq_or_lt_of_le ht.1 with rfl|ht'
      · rw [h₀]
        exact hr.self_of_nhds.2.1
      · exact (hsub ⟨ht',ht.2⟩).2.1.2.1
    exact hu.hasFDerivAt.comp_hasDerivAt t (hl t)
  have hmono : StrictMonoOn (u ∘ line) (Icc 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    rw [(hder t ⟨ht.1.le,ht.2.le⟩).deriv]
    obtain ⟨hs,⟨hp,_,heq⟩,_⟩ := hsub ⟨ht.1,ht.2.le⟩
    rw [heq] at hs
    exact pos_of_mul_pos_right hs hp.le
  have hlt := hmono (left_mem_Icc.mpr hr0.le) (right_mem_Icc.mpr hr0.le) hr0
  simp only [Function.comp_apply,h₀] at hlt
  exact (not_le.mpr hlt) (hsub (right_mem_Ioc.mpr hr0)).2.2

theorem max_div (hm : IsLocalMax u x) (hr : ∀ᶠ z in 𝓝 x, Represents W u F z) :
    div F x ≤ 0 := by
  by_cases hd : DifferentiableAt ℝ F x
  · rw [div, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
    exact Finset.sum_nonpos fun _ _ => diag_nonpos hm hr hd _
  · simp [div, fderiv_zero_of_not_differentiableAt hd]

omit [FiniteDimensional ℝ E] in
theorem Represents.affine {V : E → E} {w : E → ℝ}
    (hu : Represents W u F x) (hw : Represents W w V x) (s C g : ℝ) :
    Represents W (fun z => s * (u z - g) - C * w z) (s • F - C • V) x := by
  have hd := ((hu.2.1.hasFDerivAt.sub_const g).const_mul s).sub
    (hw.2.1.hasFDerivAt.const_mul C)
  refine ⟨hu.1, hd.differentiableAt, fun v => ?_⟩
  change inner ℝ v (s • F x - C • V x) =
    _ * (fderiv ℝ ((fun z => s * (u z - g)) - (fun z => C * w z)) x) v
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    hu.2.2 v, hw.2.2 v, hd.fderiv]
  change _ = _ * (s * fderiv ℝ u x v - C * fderiv ℝ w x v)
  ring

omit [FiniteDimensional ℝ E] in
theorem strict_div {V : E → E} (hF : DifferentiableAt ℝ F x)
    (h0 : div F x = 0) (hn : div V x < 0) (s : ℝ) {C : ℝ} (hC : 0 < C) :
    0 < div (s • F - C • V) x := by
  have hV : DifferentiableAt ℝ V x := by
    by_contra h
    simp [div, fderiv_zero_of_not_differentiableAt h] at hn
  have hd := (hF.hasFDerivAt.const_smul s).sub (hV.hasFDerivAt.const_smul C)
  rw [div,hd.fderiv]
  change 0 < LinearMap.trace ℝ E (s • (fderiv ℝ F x).toLinearMap -
    C • (fderiv ℝ V x).toLinearMap)
  rw [map_sub,map_smul,map_smul]
  change 0 < s * div F x - C * div V x
  rw [h0, mul_zero, zero_sub]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg hC hn)

def annulus (y : E) (ε R : ℝ) := {z : E | ε ≤ ‖z-y‖ ∧ ‖z-y‖ ≤ R}

theorem annulus_max {ε R : ℝ} (hc : ContinuousOn u (annulus y ε R))
    (hin : ∀ z, ‖z-y‖ = ε → u z ≤ 0)
    (hout : ∀ z, ‖z-y‖ = R → u z ≤ 0)
    (hd : ∀ z, ε < ‖z-y‖ → ‖z-y‖ < R → Represents W u F z ∧ 0 < div F z)
    (hx : x ∈ annulus y ε R) : u x ≤ 0 := by
  have hnorm : Continuous (fun z : E => ‖z-y‖) := (continuous_id.sub continuous_const).norm
  have hk : IsCompact (annulus y ε R) := by
    refine (isCompact_closedBall y R).of_isClosed_subset
      ((isClosed_le continuous_const hnorm).inter (isClosed_le hnorm continuous_const)) ?_
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact hz.2
  obtain ⟨z,hz,hmax⟩ := hk.exists_isMaxOn ⟨x,hx⟩ hc
  refine (hmax hx).trans ?_
  rcases eq_or_lt_of_le hz.1 with hi|hi
  · exact hin z hi.symm
  rcases eq_or_lt_of_le hz.2 with ho|ho
  · exact hout z ho
  have hj : ∀ᶠ t in 𝓝 z, ε < ‖t-y‖ ∧ ‖t-y‖ < R :=
    (hnorm.continuousAt.eventually (lt_mem_nhds hi)).and
      (hnorm.continuousAt.eventually (gt_mem_nhds ho))
  have hm := hmax.isLocalMax (hj.mono fun _ h => ⟨h.1.le,h.2.le⟩)
  have he := max_div hm (W := W) (F := F) (hj.mono fun _ h => (hd _ h.1 h.2).1)
  exact False.elim (not_le.mpr (hd z hi ho).2 he)

theorem comparison {V : E → E} {w : E → ℝ} {ε R g C : ℝ}
    (hc : ContinuousOn u (annulus y ε R)) (hw : ContinuousOn w (annulus y ε R))
    (hC : 0 < C)
    (hin : ∀ z, ‖z-y‖ = ε → |u z - g| ≤ C * w z)
    (hout : ∀ z, ‖z-y‖ = R → |u z - g| ≤ C * w z)
    (hd : ∀ z, ε < ‖z-y‖ → ‖z-y‖ < R →
      Represents W u F z ∧ DifferentiableAt ℝ F z ∧ div F z = 0 ∧
      Represents W w V z ∧ div V z < 0)
    (hx : x ∈ annulus y ε R) : |u x - g| ≤ C * w x := by
  have hb (s : ℝ) (hs : ∀ t : ℝ, s * t ≤ |t|) : s * (u x - g) ≤ C * w x := by
    apply sub_nonpos.mp
    refine annulus_max (W := W) (F := s • F - C • V) (u := fun z => s * (u z - g) - C * w z)
      ((continuousOn_const.mul (hc.sub continuousOn_const)).sub (continuousOn_const.mul hw))
      (fun z hz => sub_nonpos.mpr ((hs _).trans (hin z hz)))
      (fun z hz => sub_nonpos.mpr ((hs _).trans (hout z hz))) ?_ hx
    intro z hi ho
    obtain ⟨hu,hF,he,hv,hn⟩ := hd z hi ho
    exact ⟨hu.affine hv s C g,strict_div hF he hn s hC⟩
  apply abs_le.mpr
  constructor
  · have h := hb (-1) (fun t => by rw [neg_one_mul]; exact neg_le_abs _)
    linarith
  · simpa only [one_mul] using hb 1 (fun t => by rw [one_mul]; exact le_abs_self _)

end NonLocalLib.Application.G8.Barrier
