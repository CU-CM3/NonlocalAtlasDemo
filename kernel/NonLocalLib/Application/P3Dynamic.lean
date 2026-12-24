module

public import NonLocalLib.Application.P3Radial
public import NonLocalLib.Application.P3Energy
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.P3.Moment
namespace Wave
open NonLocalLib.Kernel.SecondOrder

/-!
# P3 · Convergence to the Navier wave equation

We stay in angular-frequency coordinates (2.35). First compare
solutions frequency by frequency. This cancels the force, leaving
a continuous load. A separate energy bound for the two solutions
gives an integrable majorant that does not require extra derivatives.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ T : ℝ} {K : ℕ → Radial E}

def pd (L : Radial E) (ξ : E) := -(L.matrix ξ).toContinuousLinearMap

def navier (μ : ℝ) (ξ : E) := -(elastic μ ξ).toContinuousLinearMap

theorem pd_symm (L : Radial E) (ξ v w : E) :
    ⟪pd L ξ v,w⟫ = ⟪v,pd L ξ w⟫ := by
  change ⟪-(∫ z, L.term ξ v z),w⟫ = ⟪v,-(∫ z, L.term ξ w z)⟫
  rw [inner_neg_left,inner_neg_right,real_inner_comm w _,
    ← integral_inner (L.integrable ξ v),← integral_inner (L.integrable ξ w)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [Radial.term,real_inner_smul_right]
  ring

theorem pd_diss (L : Radial E) (ξ v : E) : ⟪pd L ξ v,v⟫ ≤ 0 := by
  change ⟪-L.matrix ξ v,v⟫ ≤ 0
  rw [inner_neg_left]
  exact neg_nonpos_of_nonneg (L.semidefinite ξ v)

omit [MeasurableSpace E] [BorelSpace E] in
theorem local_symm (μ : ℝ) (ξ v w : E) :
    ⟪navier μ ξ v,w⟫ = ⟪v,navier μ ξ w⟫ := by
  change ⟪-(μ • (‖ξ‖^2 • v + (2 * ⟪ξ,v⟫) • ξ)),w⟫ =
    ⟪v,-(μ • (‖ξ‖^2 • w + (2 * ⟪ξ,w⟫) • ξ))⟫
  simp only [inner_neg_left,inner_neg_right,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,inner_add_right,real_inner_comm v ξ]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem coercive (hm : 0 < μ) (ξ v : E) :
    μ * ‖ξ‖^2 * ‖v‖^2 ≤ -⟪navier μ ξ v,v⟫ := by
  change _ ≤ -⟪-(μ • (‖ξ‖^2 • v + (2 * ⟪ξ,v⟫) • ξ)),v⟫
  rw [inner_neg_left,neg_neg,real_inner_smul_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq]
  nlinarith only [mul_nonneg hm.le (sq_nonneg ⟪ξ,v⟫)]

omit [MeasurableSpace E] [BorelSpace E] in
theorem local_diss (hm : 0 < μ) (ξ v : E) : ⟪navier μ ξ v,v⟫ ≤ 0 := by
  exact neg_nonneg.mp ((by positivity : 0 ≤ μ * ‖ξ‖^2 * ‖v‖^2).trans (coercive hm ξ v))

variable {D : ℝ}

theorem matrixBound (L : Radial E) (hD : L.τ ≤ D) (ξ v : E) :
    ‖pd L ξ v‖ ≤ D * (‖ξ‖^2 / 2 * ‖v‖) := by
  change ‖-L.matrix ξ v‖ ≤ _
  rw [norm_neg]
  exact (L.upperBound ξ v).trans (mul_le_mul_of_nonneg_right hD (by positivity))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pairBound {A : E →L[ℝ] E} {ξ : E}
    (h : ∀ v, ‖A v‖ ≤ D * (‖ξ‖^2 / 2 * ‖v‖)) (x : E) :
    -⟪A x,x⟫ ≤ D/2 * ‖ξ‖^2 * ‖x‖^2 := by
  rw [← inner_neg_left]
  refine (real_inner_le_norm _ _).trans ?_
  rw [norm_neg]
  refine (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)).trans_eq ?_
  ring

theorem compare (hm : 0 < μ) (L : Radial E) (hD : L.τ ≤ D) (ξ z w : E) :
    waveEnergy (pd L ξ) z w ≤ (1+D/(2*μ))*waveEnergy (navier μ ξ) z w := by
  have a := pairBound (matrixBound L hD ξ) z
  have b : μ * ‖ξ‖^2 * ‖z‖^2 ≤ waveEnergy (navier μ ξ) z w := by
    unfold waveEnergy
    linarith only [coercive hm ξ z,sq_nonneg ‖z‖,sq_nonneg ‖w‖]
  have d : 0 < D := (show 0 < L.τ from L.positive).trans_le hD
  have eq : D/2 * ‖ξ‖^2 * ‖z‖^2 = D/(2*μ) * (μ * ‖ξ‖^2 * ‖z‖^2) := by field_simp
  rw [eq] at a
  unfold waveEnergy
  have e := a.trans (mul_le_mul_of_nonneg_left b (by positivity))
  unfold waveEnergy at e
  linarith only [e,local_diss hm ξ z]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem initial {A : E →L[ℝ] E}
    {ξ : E} (h : ∀ v, ‖A v‖ ≤ D * (‖ξ‖^2 / 2 * ‖v‖)) (x y : E) (L : ℝ) :
    waveEnergy A x y + L ≤ (1 + D/2*‖ξ‖^2)*‖x‖^2 + ‖y‖^2 + L := by
  unfold waveEnergy
  linarith only [pairBound h x]

variable [Nontrivial E]

theorem localBound
    (hδ : Tendsto (fun n => (K n).δ) atTop (𝓝 0))
    (hτ : Tendsto (fun n => (K n).τ) atTop
      (𝓝 (2 * (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ)+2) * μ)))
    (hD : ∀ n, (K n).τ ≤ D) (ξ v : E) :
    ‖navier μ ξ v‖ ≤ D * (‖ξ‖^2 / 2 * ‖v‖) := by
  change ‖-elastic μ ξ v‖ ≤ _
  exact le_of_tendsto (Radial.pointwise hδ hτ ξ v).neg.norm
    (Eventually.of_forall fun n => matrixBound _ (hD n) ξ v)

private theorem timeLimit
    (hδ : Tendsto (fun n => (K n).δ) atTop (𝓝 0))
    (hτ : Tendsto (fun n => (K n).τ) atTop
      (𝓝 (2 * (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ)+2) * μ)))
    (hD : ∀ n, (K n).τ ≤ D) (ξ : E) (hT : 0 < T) {z : ℝ → E}
    (hz : ContinuousOn z (Icc 0 T)) :
    Tendsto (fun n => squaredLoad (fun s => pd (K n) ξ (z s) - navier μ ξ (z s)) T)
      atTop (𝓝 0) := by
  let W := fun s => (D * (‖ξ‖^2/2*‖z s‖) + ‖navier μ ξ (z s)‖)^2
  have hW : ContinuousOn W (Icc 0 T) :=
    ((continuousOn_const.mul (continuousOn_const.mul hz.norm)).add
      (((navier μ ξ).continuous.comp_continuousOn hz).norm)).pow 2
  let F := fun (n : ℕ) s => ‖pd (K n) ξ (z s) - navier μ ξ (z s)‖^2
  have hc (n : ℕ) : ContinuousOn (F n) (Icc 0 T) :=
    (((pd (K n) ξ).continuous.comp_continuousOn hz).sub
      ((navier μ ξ).continuous.comp_continuousOn hz)).norm.pow 2
  have l : Tendsto (fun n => ∫ s in Ioc 0 T, F n s) atTop
      (𝓝 (∫ _s in Ioc 0 T, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence W
    · exact fun n => ((hc n).integrableOn_Icc.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
    · exact hW.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · intro n
      filter_upwards with s
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (matrixBound (K n) (hD n) ξ (z s)) le_rfl)) 2
    filter_upwards with s
    have p := (Radial.pointwise hδ hτ ξ (z s)).neg
    have q := (p.sub (tendsto_const_nhds (x := -elastic μ ξ (z s)))).norm.pow 2
    simp only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at q
    exact q
  simpa only [squaredLoad,primitive,intervalIntegral.integral_of_le hT.le,integral_zero,F] using l

private theorem pointwise
    (hδ : Tendsto (fun n => (K n).δ) atTop (𝓝 0))
    (hτ : Tendsto (fun n => (K n).τ) atTop
      (𝓝 (2 * (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ)+2) * μ)))
    (hD : ∀ n, (K n).τ ≤ D) {ξ x y : E} (hT : 0 < T)
    {b z w : ℝ → E} {u v : ℕ → ℝ → E}
    (hb : IntervalIntegrable b volume 0 T)
    (hu : ∀ n, Mild (pd (K n) ξ) b x y T (u n) (v n))
    (hz : Mild (navier μ ξ) b x y T z w) :
    Tendsto (fun n => ∫ s in (0:ℝ)..T,
      waveEnergy (pd (K n) ξ) (u n s - z s) (v n s - w s)) atTop (𝓝 0) := by
  let f := fun (n : ℕ) s => pd (K n) ξ (z s) - navier μ ξ (z s)
  have l := timeLimit hδ hτ hD ξ hT hz.continuous_position
  have bnd (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) :
      waveEnergy (pd (K n) ξ) (u n s - z s) (v n s - w s) ≤
        squaredLoad (f n) T * Real.exp (2*T) := by
    have hf : ContinuousOn (f n) (Icc 0 T) :=
      ((pd (K n) ξ).continuous.comp_continuousOn hz.continuous_position).sub
        ((navier μ ξ).continuous.comp_continuousOn hz.continuous_position)
    rw [← uIcc_of_le hT.le] at hf
    have a := estimate (difference (hu n) hz hb) hT (pd_symm _ _) (pd_diss _ _)
      hf.intervalIntegrable (hf.norm.pow 2).intervalIntegrable hs
    have e : waveEnergy (pd (K n) ξ) 0 0 = 0 := by simp [waveEnergy]
    rw [e,zero_add] at a
    exact a
  have p n := time_bound (hu n) hz hT.le hb (pd_diss _ _) (bnd n)
  refine squeeze_zero (fun n => (p n).1) (fun n => (p n).2) ?_
  simpa using (l.mul_const (Real.exp (2*T))).const_mul T

private theorem dominate
    (hδ : Tendsto (fun n => (K n).δ) atTop (𝓝 0))
    (hτ : Tendsto (fun n => (K n).τ) atTop
      (𝓝 (2 * (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ)+2) * μ)))
    (hD : ∀ n, (K n).τ ≤ D) (hm : 0 < μ) {ξ x y : E} (hT : 0 < T)
    {b z w u v : ℝ → E} (n : ℕ)
    (hb : IntervalIntegrable b volume 0 T)
    (hb₂ : IntervalIntegrable (fun s => ‖b s‖^2) volume 0 T)
    (hu : Mild (pd (K n) ξ) b x y T u v)
    (hz : Mild (navier μ ξ) b x y T z w) :
    ‖(∫ s in (0:ℝ)..T, waveEnergy (pd (K n) ξ) (u s - z s) (v s - w s))‖ ≤
      (T * 2 * (2+D/(2*μ)) * Real.exp (2*T)) *
      ((1 + D/2*‖ξ‖^2)*‖x‖^2 + ‖y‖^2 + squaredLoad b T) := by
  have d : 0 < D := (show 0 < (K n).τ from (K n).positive).trans_le (hD n)
  let W := ((1 + D/2*‖ξ‖^2)*‖x‖^2 + ‖y‖^2 + squaredLoad b T) * Real.exp (2*T)
  have a (s : ℝ) (hs : s ∈ Icc 0 T) : waveEnergy (pd (K n) ξ) (u s) (v s) ≤ W :=
    (estimate hu hT (pd_symm _ _) (pd_diss _ _) hb hb₂ hs).trans (mul_le_mul_of_nonneg_right
      (initial (matrixBound (K n) (hD n) ξ) _ _ _) (Real.exp_pos _).le)
  have c (s : ℝ) (hs : s ∈ Icc 0 T) : waveEnergy (navier μ ξ) (z s) (w s) ≤ W :=
    (estimate hz hT (local_symm _ _) (local_diss hm _) hb hb₂ hs).trans
      (mul_le_mul_of_nonneg_right (initial (localBound hδ hτ hD ξ) _ _ _) (Real.exp_pos _).le)
  have l := time_bound hu hz hT.le hb (pd_diss _ _) fun s hs =>
    (wave_sub (pd_diss _ _) _ _ _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (a s hs) ((compare hm (K n) (hD n) ξ _ _).trans
        (mul_le_mul_of_nonneg_left (c s hs) (by positivity)))) (by norm_num))
  rw [Real.norm_eq_abs,abs_of_nonneg l.1]
  refine l.2.trans_eq ?_
  unfold W
  ring

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

omit [Nontrivial E] in
private theorem energy_meas {ξ : X → E} {u v : X → ℝ → E} (L : Radial E)
    (hξ : Measurable ξ) (hT : 0 < T)
    (hu : Measurable (Function.uncurry u)) (hv : Measurable (Function.uncurry v)) :
    AEStronglyMeasurable
      (fun r => ∫ s in (0:ℝ)..T, waveEnergy (pd L (ξ r)) (u r s) (v r s)) ν := by
  have hm := (L.matrix_meas (hξ.comp (show Measurable (@Prod.fst X ℝ) from measurable_fst)) hu).neg
  have he : Measurable (fun p : X × ℝ =>
      waveEnergy (pd L (ξ p.1)) (u p.1 p.2) (v p.1 p.2)) :=
    ((hu.norm.pow_const 2).add (hv.norm.pow_const 2)).sub (hm.inner hu)
  simp_rw [intervalIntegral.integral_of_le hT.le]
  exact he.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

-- claim: P3-t2-25@1
/-- Theorem 2.25, pp. 232–233. The two solutions are given by their
measurable Fourier representatives solving the respective frequency
equations with common data. The first two integrals on the data are
exactly the inhomogeneous H¹ requirement on displacement. Frequency
variables may be duplicated for the real and imaginary coordinates.
The integrated error includes the varying multiplier norm and the
time derivative norm simultaneously. -/
theorem dynamic (hT : 0 < T) (hm : 0 < μ)
    (hδ : Tendsto (fun n => (K n).δ) atTop (𝓝 0))
    (hτ : Tendsto (fun n => (K n).τ) atTop
      (𝓝 (2 * (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ)+2) * μ)))
    {ξ x y : X → E} {b z w : X → ℝ → E} {u v : ℕ → X → ℝ → E}
    (hξ : Measurable ξ)
    (hx : Integrable (fun r => ‖x r‖^2) ν)
    (hx' : Integrable (fun r => ‖ξ r‖^2 * ‖x r‖^2) ν)
    (hy : Integrable (fun r => ‖y r‖^2) ν)
    (hb : Integrable (fun r => squaredLoad (b r) T) ν)
    (hi : ∀ᵐ r ∂ν, IntervalIntegrable (b r) volume 0 T ∧
      IntervalIntegrable (fun s => ‖b r s‖^2) volume 0 T)
    (mu : ∀ n, Measurable (Function.uncurry (u n)))
    (mv : ∀ n, Measurable (Function.uncurry (v n)))
    (mz : Measurable (Function.uncurry z)) (mw : Measurable (Function.uncurry w))
    (hu : ∀ n, ∀ᵐ r ∂ν, Mild (pd (K n) (ξ r)) (b r) (x r) (y r) T (u n r) (v n r))
    (hz : ∀ᵐ r ∂ν, Mild (navier μ (ξ r)) (b r) (x r) (y r) T (z r) (w r)) :
    Tendsto (fun n => ∫ r, (∫ s in (0:ℝ)..T,
      waveEnergy (pd (K n) (ξ r)) (u n r s - z r s) (v n r s - w r s)) ∂ν) atTop (𝓝 0) := by
  obtain ⟨D,hD⟩ := hτ.bddAbove_range
  have bd (n : ℕ) : (K n).τ ≤ D := hD (mem_range_self n)
  let F := fun n r => ∫ s in (0:ℝ)..T,
    waveEnergy (pd (K n) (ξ r)) (u n r s - z r s) (v n r s - w r s)
  let W := fun r => (T * 2 * (2+D/(2*μ)) * Real.exp (2*T)) *
    ((1 + D/2*‖ξ r‖^2)*‖x r‖^2 + ‖y r‖^2 + squaredLoad (b r) T)
  have int : Integrable W ν := by
    unfold W
    simp_rw [add_mul (1:ℝ),one_mul,mul_assoc (D/2)]
    exact (((hx.add (hx'.const_mul (D/2))).add hy).add hb).const_mul _
  have meas (n : ℕ) : AEStronglyMeasurable (F n) ν :=
    energy_meas (u := fun r s => u n r s - z r s) (v := fun r s => v n r s - w r s)
      (K n) hξ hT ((mu n).sub mz) ((mv n).sub mw)
  have dom (n : ℕ) : ∀ᵐ r ∂ν, ‖F n r‖ ≤ W r := by
    filter_upwards [hi,hu n,hz] with r hr ha hc
    exact dominate hδ hτ bd hm hT n hr.1 hr.2 ha hc
  have lim : ∀ᵐ r ∂ν, Tendsto (fun n => F n r) atTop (𝓝 ((fun _ => (0:ℝ)) r)) := by
    filter_upwards [hi,ae_all_iff.mpr hu,hz] with r hr ha hc
    exact pointwise hδ hτ bd hT hr.1 ha hc
  have l := tendsto_integral_of_dominated_convergence W meas int dom lim
  rw [integral_zero] at l
  exact l

#print axioms dynamic

end Wave

end NonLocalLib.Application.P3.Moment
end
