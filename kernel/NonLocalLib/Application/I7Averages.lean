module

public import NonLocalLib.Application.I7Galerkin
public import Mathlib.MeasureTheory.Integral.Prod
public import NonLocalLib.Kernel.CellBox
public import NonLocalLib.Kernel.ProjectedControl
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open Set MeasureTheory NonLocalLib.Kernel.Optimality
open scoped RealInnerProductSpace InnerProductSpace

namespace NonLocalLib.Application.I7.Approximation

/-!
# I7 · Estimates for the cell approximation of the continuous adjoint

Below order one use a weighted Slobodeckij integral. For the endpoint
we give a separate pointwise Sobolev-gradient criterion. No regularity
of the unknown discrete minima is required in either calculation.
-/

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {A : ι → Set X} [Countable ι]
    {W : Submodule ℝ (Lp ℝ 2 μ)} [W.HasOrthogonalProjection]
    (cells : Cells μ A W) (p : Lp ℝ 2 μ)

include cells

omit [Countable ι] in
theorem meanDeviation (i : ι) :
    ∀ᵐ x ∂μ.restrict (A i), ∀ a : ℝ,
      (∫ y in A i, (a - p y) ∂μ) = μ.real (A i) * (a - W.starProjection p x) := by
  obtain ⟨m,hm⟩ := cells.step _ (W.starProjection_apply_mem p) i
  have e := cells.mean p i
  rw [integral_congr_ae hm,setIntegral_const,smul_eq_mul] at e
  have hi := ((Lp.memLp p).integrable (by norm_num)).integrableOn (s := A i)
  filter_upwards [hm] with x hx a
  rw [integral_sub (integrable_const _) hi,setIntegral_const,smul_eq_mul,← e,hx,mul_sub]

omit [Countable ι] in
theorem meanValue (i : ι) :
    ∀ᵐ x ∂μ.restrict (A i), (∫ y in A i, p y ∂μ) = μ.real (A i) * W.starProjection p x := by
  filter_upwards [meanDeviation cells p i] with x hx
  simpa [integral_neg] using hx 0

theorem gradient {B : ℝ} (hB : 0 ≤ B) (q : Lp ℝ 2 μ)
    (h : ∀ i, ∀ᵐ x ∂μ.restrict (A i), ∀ᵐ y ∂μ.restrict (A i),
      |p x-p y| ≤ B*(q x + q y)) : defect W p ≤ 2*B*‖q‖ := by
  have i (a : ι) : ∀ᵐ x ∂μ, x ∈ A a →
      |p x-W.starProjection p x| ≤ B*(q x + W.starProjection q x) := by
    apply (ae_restrict_iff' (cells.measurable a)).mp
    filter_upwards [meanDeviation cells p a,meanValue cells q a,h a] with x hp hq hx
    have j := ((Lp.memLp q).integrable (by norm_num)).integrableOn (s := A a)
    have k := norm_integral_le_of_norm_le
      (((integrable_const (q x)).add j).const_mul B)
      (f := fun y => p x-p y) (hx.mono fun y hy => by simpa only [Real.norm_eq_abs,Pi.add_apply] using hy)
    simp only [Pi.add_apply] at k
    rw [hp,Real.norm_eq_abs,abs_mul,abs_of_pos (cells.positive a),
      integral_const_mul,integral_add (integrable_const _) j,setIntegral_const,
      smul_eq_mul,hq,← mul_add,mul_left_comm B] at k
    exact le_of_mul_le_mul_left k (cells.positive a)
  have e : ‖p-W.starProjection p‖ ≤ ‖B • (q+W.starProjection q)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [cells.cover,ae_all_iff.mpr i,Lp.coeFn_sub p (W.starProjection p),
      Lp.coeFn_smul B (q+W.starProjection q),Lp.coeFn_add q (W.starProjection q)]
      with x hx hx' hl hr hq
    obtain ⟨a,ha⟩ := hx
    rw [hl,hr,Pi.sub_apply,Pi.smul_apply,hq,Pi.add_apply,smul_eq_mul]
    exact (hx' a ha).trans (le_abs_self _)
  rw [norm_smul_of_nonneg hB] at e
  exact e.trans ((mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add le_rfl (W.norm_starProjection_apply_le _))) hB).trans_eq (by ring))

theorem pairEnergy (e : X × X → ℝ) (i : Integrable e (μ.prod μ)) (pos : ∀ z, 0 ≤ e z)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a, ∀ x ∈ A a, ∀ y ∈ A a,
      (p x-p y)^2 ≤ μ.real (A a) * B^2 * e (x,y)) :
    defect W p ≤ B * Real.sqrt (∫ z, e z ∂μ.prod μ) := by
  have localBound (a : ι) : ∀ᵐ x ∂μ, x ∈ A a →
      (p x-W.starProjection p x)^2 ≤ B^2 * ∫ y, e (x,y) ∂μ := by
    apply (ae_restrict_iff' (cells.measurable a)).mp
    filter_upwards [meanDeviation cells p a,ae_restrict_mem (cells.measurable a),
      ae_restrict_of_ae i.prod_right_ae] with x hp hx hi
    let c := p x - W.starProjection p x
    have k := ((Lp.memLp p).integrable (by norm_num)).integrableOn (s := A a)
    have diff : Integrable (fun y => p x-p y) (μ.restrict (A a)) := (integrable_const (p x)).sub k
    have u := (diff.const_mul (2*c)).sub (integrable_const (c^2))
    have v := integral_mono_ae u ((hi.integrableOn (s := A a)).const_mul (μ.real (A a) * B^2))
      (by
        filter_upwards [ae_restrict_mem (cells.measurable a)] with y hy
        change 2*c*(p x-p y)-c^2 ≤ μ.real (A a) * B^2 * e (x,y)
        linarith only [sq_nonneg (p x - p y - c),h a x hx y hy])
    simp only [Pi.sub_apply] at v
    rw [integral_sub (diff.const_mul (2*c))
      (integrable_const (c^2)),integral_const_mul,hp,setIntegral_const,smul_eq_mul,
      integral_const_mul] at v
    have l := mul_le_mul_of_nonneg_left (setIntegral_le_integral (s := A a) hi
      (Filter.Eventually.of_forall fun y => pos (x,y))) (show 0 ≤ μ.real (A a) * B^2 by positivity)
    apply le_of_mul_le_mul_left _ (cells.positive a)
    unfold c at v
    linarith only [v,l]
  let v := p - W.starProjection p
  have j := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  apply (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (integral_nonneg pos),integral_prod _ i,← integral_const_mul,
    ← real_inner_self_eq_norm_sq v,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]
  apply integral_mono_ae j (i.integral_prod_left.const_mul _)
  filter_upwards [cells.cover,ae_all_iff.mpr localBound,Lp.coeFn_sub p (W.starProjection p)]
    with x hx hh he
  obtain ⟨a,ha⟩ := hx
  unfold v
  rw [he,Pi.sub_apply,Real.norm_eq_abs,sq_abs]
  exact hh a ha

#print axioms gradient
#print axioms pairEnergy

end NonLocalLib.Application.I7.Approximation
end
