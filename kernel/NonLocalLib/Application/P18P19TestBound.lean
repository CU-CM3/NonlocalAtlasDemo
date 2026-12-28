module

public import NonLocalLib.Application.P18P19BondFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A direction-by-direction bound from the stored bond energy

A test with bounded quadratic strain suffices even if the solution has no
such bound. The estimate only uses the monotone constitutive derivative.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18P19.BondFlow
open Set MeasureTheory
open scoped RealInnerProductSpace

structure ConcaveLaw (p : Profile) : Prop where
  under : ∀ r, p.value r ≤ p.M * r ^ 2
  tested : ∀ r s, |p.d r * s| ≤ p.value r + p.M * s ^ 2

theorem concaveLaw (f f' : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M) (h0 : f 0 = 0)
    (hp : ∀ x ≥ 0, 0 ≤ f x) (hd : ∀ x ≥ 0, HasDerivAt f (f' x) x)
    (hm : Measurable f') (bound : ∀ x ≥ 0, |f' x| ≤ M)
    (mono : AntitoneOn f' (Ici 0)) (pos : ∀ x ≥ 0, 0 ≤ f' x) :
    ConcaveLaw (Profile.ofSquare f f' M hM h0 hp hd hm bound) := by
  have side (x : ℝ) (hx : 0 ≤ x) : f' x * x ≤ f x ∧ f x ≤ M*x := by
    rcases hx.eq_or_lt with he|he
    · simp [← he,h0]
    have c : ContinuousOn f (Icc 0 x) := fun r hr => (hd r hr.1).continuousAt.continuousWithinAt
    obtain ⟨r,hr,eq⟩ := exists_hasDerivAt_eq_slope f f' he c (fun r hr => hd r hr.1.le)
    rw [h0,sub_zero,sub_zero,eq_div_iff he.ne'] at eq
    rw [← eq]
    exact ⟨mul_le_mul_of_nonneg_right (mono hr.1.le hx hr.2.le) hx,
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (bound r hr.1.le)) hx⟩
  constructor
  · intro r
    exact (side _ (sq_nonneg r)).2.trans
      (mul_le_mul_of_nonneg_right (show M ≤ 2*M by linarith) (sq_nonneg _))
  · intro r s
    change |f' (r^2) * (2*r) * s| ≤ f (r^2) + 2*M*s^2
    have nn := pos _ (sq_nonneg r)
    have A := (side _ (sq_nonneg r)).1
    have B := mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (bound _ (sq_nonneg r))) (sq_nonneg s)
    apply abs_le.mpr
    constructor
    · linarith only [A,B,mul_nonneg nn (sq_nonneg (r+s)),mul_nonneg hM (sq_nonneg s)]
    · linarith only [A,B,mul_nonneg nn (sq_nonneg (r-s)),mul_nonneg hM (sq_nonneg s)]

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace X] {μ : Measure X} {p : Profile}

theorem ConcaveLaw.force (l : ConcaveLaw p) (D : H →L[ℝ] Lp ℝ 2 μ) (u v : H) :
    |⟪p.gradient D u,v⟫| ≤ p.energy D u + p.M * ‖D v‖ ^ 2 := by
  have c : Continuous p.value := continuous_iff_continuousAt.mpr fun r => (p.derivative r).continuousAt
  have f : Integrable (fun x => p.value (D u x)) μ := by
    refine ((Lp.memLp (D u)).integrable_sq.const_mul p.M).mono'
      (c.measurable.comp (Lp.stronglyMeasurable (D u)).measurable).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (p.nonneg _)]
    exact l.under _
  have h : ‖D v‖ ^ 2 = ∫ x, (D v x)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [Real.inner_apply,sq]
  rw [p.pairing, Profile.energy, h, ← integral_const_mul,
    ← integral_add f ((Lp.memLp (D v)).integrable_sq.const_mul p.M)]
  apply abs_integral_le_integral_abs.trans
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (f.add ((Lp.memLp (D v)).integrable_sq.const_mul p.M)) (Filter.Eventually.of_forall fun _ =>
      l.tested _ _)
#print axioms concaveLaw
#print axioms ConcaveLaw.force
end NonLocalLib.Application.P18P19.BondFlow
