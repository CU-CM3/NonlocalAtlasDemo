module

public import NonLocalLib.Application.P3Duhamel
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.P3.Spectral
open NonLocalLib.Kernel.SecondOrder

/-!
# P3 · Solution space in spectral coordinates

The measure includes angular frequencies, polarizations and the two
real components. The energy metric is given directly by its squared
integral. The displacement kernel is the sinc formula also at zero.
-/

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {T t : ℝ}

structure Data (ν : Measure Y) (a g h : Y → ℝ) (b : Y → ℝ → ℝ) (T : ℝ) : Prop where
  positive : 0 < T
  root : Measurable a
  displacement : Measurable g
  velocity : Measurable h
  force : Measurable (Function.uncurry b)
  energy : Integrable (fun r => W (a r) (g r) (h r)) ν
  external : Integrable (fun r => squaredLoad (b r) T) ν
  slices : ∀ᵐ r ∂ν, IntervalIntegrable (b r) volume 0 T ∧
      IntervalIntegrable (fun s => ‖b r s‖^2) volume 0 T

def Regular (ν : Measure Y) (a : Y → ℝ) (T : ℝ) (u v : Y → ℝ → ℝ) :=
  (∀ t ∈ Icc 0 T, Integrable (fun r => W (a r) (u r t) (v r t)) ν) ∧
  Integrable (fun r => ∫ s in (0:ℝ)..T, (v r s)^2) ν ∧
  ∀ t ∈ Icc 0 T, ∀ s : ℕ → ℝ, (∀ n, s n ∈ Icc 0 T) → Tendsto s atTop (𝓝 t) →
    Tendsto (fun n => ∫ r, W (a r) (u r (s n) - u r t) (v r (s n) - v r t) ∂ν)
      atTop (𝓝 0)

def position (a g h : Y → ℝ) (b : Y → ℝ → ℝ) (r : Y) := X (a r) (g r) (h r) (b r)
def velocity (a g h : Y → ℝ) (b : Y → ℝ → ℝ) (r : Y) := V (a r) (g r) (h r) (b r)

variable {a g h : Y → ℝ} {b : Y → ℝ → ℝ}

private theorem kernel_meas (F : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry F))
    (ha : Measurable a) (hb : Measurable (Function.uncurry b)) :
    Measurable (fun p : Y × ℝ =>
      ∫ s in (0:ℝ)..max 0 p.2, F (a p.1) (max 0 p.2-s) * b p.1 s) := by
  let f := fun q : (Y × ℝ) × ℝ =>
    F (a q.1.1) (max 0 q.1.2-q.2) * b q.1.1 q.2
  have h : Measurable f := by
    exact (hf.measurable.comp (show Measurable
      (fun q : (Y × ℝ) × ℝ => (a q.1.1,max 0 q.1.2-q.2)) by fun_prop)).mul
      (hb.comp (show Measurable (fun q : (Y × ℝ) × ℝ => (q.1.1,q.2)) by fun_prop))
  let A := {q : (Y × ℝ) × ℝ | 0 < q.2 ∧ q.2 ≤ max 0 q.1.2}
  have hm : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_const.max (measurable_snd.comp measurable_fst)))
  have H := (h.indicator hm).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ))
  convert H.measurable using 1
  funext p
  rw [intervalIntegral.integral_of_le (le_max_left _ _),← integral_indicator measurableSet_Ioc]
  rfl

theorem fields (d : Data ν a g h b T) :
    Measurable (fun p : Y × ℝ => position a g h b p.1 (max 0 p.2)) ∧
    Measurable (fun p : Y × ℝ => velocity a g h b p.1 (max 0 p.2)) := by
  have hc : Continuous (Function.uncurry C) :=
    continuous_cos.comp (continuous_fst.mul continuous_snd)
  have hs : Continuous (Function.uncurry S) :=
    continuous_snd.mul (continuous_sinc.comp (continuous_fst.mul continuous_snd))
  have hd : Continuous (Function.uncurry D) :=
    continuous_fst.neg.mul (continuous_sin.comp (continuous_fst.mul continuous_snd))
  have m : Measurable (fun p : Y × ℝ => (a p.1,max 0 p.2)) :=
    (d.root.comp measurable_fst).prodMk (measurable_const.max measurable_snd)
  have g' := d.displacement.comp (show Measurable (@Prod.fst Y ℝ) from measurable_fst)
  have h' := d.velocity.comp (show Measurable (@Prod.fst Y ℝ) from measurable_fst)
  exact ⟨(((hc.measurable.comp m).mul g').add ((hs.measurable.comp m).mul h')).add
      (kernel_meas S hs d.root d.force),
    (((hd.measurable.comp m).mul g').add ((hc.measurable.comp m).mul h')).add
      (kernel_meas C hc d.root d.force)⟩

private theorem regular (d : Data ν a g h b T) :
    Regular ν a T (position a g h b) (velocity a g h b) := by
  let u := position a g h b
  let v := velocity a g h b
  let J := fun r => (W (a r) (g r) (h r) + squaredLoad (b r) T) * exp (2*T)
  have hi : Integrable J ν := (d.energy.add d.external).mul_const _
  obtain ⟨mu,mv⟩ := fields d
  have meas (s : ℝ) (hs : s ∈ Icc 0 T) :
      Measurable (fun r => u r s) ∧ Measurable (fun r => v r s) := by
    have p : Measurable (fun r : Y => (r,s)) := measurable_id'.prodMk measurable_const
    simpa only [Function.comp_def,max_eq_right hs.1,u,v] using And.intro (mu.comp p) (mv.comp p)
  have ub : ∀ᵐ r ∂ν, ∀ s ∈ Icc 0 T, W (a r) (u r s) (v r s) ≤ J r := by
    filter_upwards [d.slices] with r hr
    exact fun s hs => bound _ _ _ d.positive hr.1 hr.2 hs
  refine ⟨?_,?_,?_⟩
  · intro s hs
    have h' : Measurable (fun r => W (a r) (u r s) (v r s)) :=
      (((measurable_const.add (d.root.pow_const 2)).mul ((meas s hs).1.pow_const 2))).add
        ((meas s hs).2.pow_const 2)
    apply hi.mono' h'.aestronglyMeasurable
    filter_upwards [ub] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold W; positivity)]
    exact hr s hs
  · have h' : Measurable (fun r => ∫ s in (0:ℝ)..T, v r s ^ 2) := by
      have h' := (mv.pow_const 2).stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioc 0 T))
      convert h'.measurable using 1
      funext r
      rw [intervalIntegral.integral_of_le d.positive.le]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      dsimp only [v]
      rw [max_eq_right hs.1.le]
    apply (hi.const_mul T).mono' h'.aestronglyMeasurable
    filter_upwards [ub,d.slices] with r hr hi'
    have c : ContinuousOn (v r) (uIcc 0 T) := by
      rw [uIcc_of_le d.positive.le]
      exact (solve _ _ _ d.positive hi'.1).continuous_velocity d.positive.le hi'.1
    rw [Real.norm_eq_abs,abs_of_nonneg (intervalIntegral.integral_nonneg d.positive.le
      (fun _ _ => sq_nonneg _))]
    have q (s : ℝ) (hs : s ∈ Icc 0 T) : v r s ^ 2 ≤ J r :=
      (le_add_of_nonneg_left (by positivity :
        0 ≤ (1 + (a r)^2) * (u r s)^2)).trans (hr s hs)
    refine (intervalIntegral.integral_mono_on d.positive.le
      (c.pow 2).intervalIntegrable intervalIntegrable_const q).trans_eq ?_
    simp
  intro t ht s hs hl
  rw [← integral_zero Y ℝ (μ := ν)]
  refine tendsto_integral_of_dominated_convergence _ ?_ (hi.const_mul 4) ?_ ?_
  · intro n
    have h₁ := ((meas _ (hs n)).1.sub (meas _ ht).1).pow_const 2
    have h₂ := ((meas _ (hs n)).2.sub (meas _ ht).2).pow_const 2
    exact (((measurable_const.add (d.root.pow_const 2)).mul h₁).add h₂).aestronglyMeasurable
  · intro n
    filter_upwards [ub] with r hr
    change ‖W (a r) (u r (s n) - u r t) (v r (s n) - v r t)‖ ≤ 4 * J r
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold W; positivity)]
    have e := hr _ (hs n)
    have f := hr _ ht
    unfold W at e f ⊢
    linarith only [e,f,mul_nonneg (show 0 ≤ 1+(a r)^2 by positivity)
      (sq_nonneg (u r (s n)+u r t)),sq_nonneg (v r (s n)+v r t)]
  filter_upwards [d.slices] with r hr
  have h' := solve (a r) (g r) (h r) d.positive hr.1
  have l := tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall hs⟩
  have p := (h'.continuous_position t ht).tendsto.comp l
  have q := (h'.continuous_velocity d.positive.le hr.1 t ht).tendsto.comp l
  simpa only [W,position,velocity,Function.comp_def,sub_self,zero_pow (by decide : 2 ≠ 0),
    mul_zero,add_zero] using
      (((p.sub_const (X (a r) (g r) (h r) (b r) t)).pow 2).const_mul (1+(a r)^2)).add ((q.sub_const (V (a r) (g r) (h r) (b r) t)).pow 2)

-- claim: P3-t2-22@1
/-- Theorem 2.22 in the spectral coordinates (2.35)–(2.40). Frequency
includes the polarization and the real/imaginary coordinates, and a is
the square root of the nonnegative symbol eigenvalue. The functions
X and V include both initial-data contributions and the Duhamel
integrals. Their energy-norm continuity and the L²-in-time velocity
are conclusions. Solutions are identified up to common null sets. -/
theorem propagation (d : Data ν a g h b T) :
    (∀ᵐ r ∂ν, Mild (mul (-(a r)^2)) (b r) (g r) (h r) T
      (position a g h b r) (velocity a g h b r)) ∧
    (∀ u v : Y → ℝ → ℝ, (∀ᵐ r ∂ν, Mild (mul (-(a r)^2)) (b r) (g r) (h r) T
      (u r) (v r)) → ∀ᵐ r ∂ν, EqOn (u r) (position a g h b r) (Icc 0 T) ∧
          EqOn (v r) (velocity a g h b r) (Icc 0 T)) ∧
    Regular ν a T (position a g h b) (velocity a g h b) := by
  refine ⟨?_,?_,regular d⟩
  · filter_upwards [d.slices] with r hr
    exact solve _ _ _ d.positive hr.1
  intro u v hu
  filter_upwards [d.slices,hu] with r hr hm
  exact hm.unique (solve _ _ _ d.positive hr.1) d.positive.le hr.1

#print axioms propagation

end NonLocalLib.Application.P3.Spectral
end
