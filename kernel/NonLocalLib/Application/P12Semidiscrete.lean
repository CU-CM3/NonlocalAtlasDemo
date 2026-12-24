module

public import NonLocalLib.Application.P12BondLaw
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.P12.Cohesion

/-!
# P12 · Energy of the sampled semidiscrete equation

Use the bounded cohesive force at each center and a Lipschitz bound
for the full pair energy in the L² norm. This gives (58) directly and
does not require differentiating the energy of a discontinuous field.
-/

namespace Law

variable {d : ℕ} {D : Set (Space d)}
    (k : Law d)

def extended (u : Field D) := D.indicator (⇑u)

theorem extendedMeas (hD : MeasurableSet D) (u : Field D) : Measurable (extended u) :=
  (Lp.stronglyMeasurable u).measurable.indicator hD

def stored (u : Field D) (q : Space d × Space d) :=
  k.product q.1 q.2 * k.φ (k.ext (extended u) q.1 q.2)

def potential (u : Field D) :=
  k.ε⁻¹ * ∫ q, k.stored u q ∂(volume.restrict D).prod k.μ

def mechanical (u v : Field D) := ‖v‖^2 / 2 + k.potential u

theorem stored_nonneg (u : Field D) (q : Space d × Space d) :
    0 ≤ k.stored u q := mul_nonneg (k.product_bound _ _).1 (k.nonneg _)

theorem potential_nonneg (u : Field D) : 0 ≤ k.potential u :=
  mul_nonneg (inv_nonneg.mpr k.radius.le) (integral_nonneg (k.stored_nonneg u))

variable [IsFiniteMeasure (volume.restrict D)]

theorem storedInt (hD : MeasurableSet D) (u : Field D) :
    Integrable (k.stored u) ((volume.restrict D).prod k.μ) := by
  have c : Continuous k.φ := continuous_iff_continuousAt.mpr
    (fun r => (k.hd r).continuousAt)
  have mo : Measurable (Function.uncurry k.product) := (k.meas.comp measurable_fst).mul
    (k.meas.comp (measurable_fst.add (k.offset_meas.comp measurable_snd)))
  have ms : Measurable (k.stored u) :=
    mo.mul (c.measurable.comp (k.measurableExt (extendedMeas hD u)))
  let := k.finite
  apply (integrable_const k.M).mono' ms.aestronglyMeasurable
  refine .of_forall fun q => ?_
  rw [Real.norm_of_nonneg (k.stored_nonneg u q)]
  exact (mul_le_of_le_one_left (k.nonneg _) (k.product_bound _ _).2).trans (k.cap _)

private theorem lOne (u : Field D) :
    (∫ x in D, ‖u x‖) ≤ Real.sqrt (volume.real D) * ‖u‖ := by
  let n : Lp ℝ 2 (volume.restrict D) := (Lp.memLp u).norm.toLp _
  let e : Lp ℝ 2 (volume.restrict D) := (memLp_const (1 : ℝ)).toLp _
  have en : ⇑e =ᵐ[volume.restrict D] fun _ => (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
  have nn : ⇑n =ᵐ[volume.restrict D] fun x => ‖u x‖ := (Lp.memLp u).norm.coeFn_toLp
  have h : ‖e‖ = Real.sqrt (volume.real D) := by
    rw [← Real.sqrt_sq (norm_nonneg e), ← real_inner_self_eq_norm_sq e, L2.inner_def]
    congr 1
    rw [← show (∫ _ in D, (1 : ℝ)) = volume.real D from by simp]
    apply integral_congr_ae
    filter_upwards [en] with x hx
    simp [hx]
  have b : ‖n‖ ≤ ‖u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [nn] with x hx
    simp [hx]
  have eq : (∫ x in D, ‖u x‖) = ⟪e,n⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [en, nn] with x hx hy
    simp [hx, hy]
  rw [eq]
  exact ((le_abs_self _).trans (abs_real_inner_le_norm e n)).trans
    (mul_le_mul h.le b (norm_nonneg _) (Real.sqrt_nonneg _))

private theorem distL1 (hD : MeasurableSet D) (u v : Field D) :
    Integrable (fun x => ‖extended u x - extended v x‖) ∧
    (∫ x, ‖extended u x - extended v x‖) ≤ Real.sqrt (volume.real D) * ‖u - v‖ := by
  have eq : (fun x => ‖extended u x - extended v x‖) =
      D.indicator (fun x => ‖u x - v x‖) := by
    funext x
    by_cases h : x ∈ D <;> simp [extended,h]
  have he : (fun x => ‖u x - v x‖) =ᵐ[volume.restrict D] fun x => ‖(u-v : Field D) x‖ :=
    (Lp.coeFn_sub u v).symm.mono (fun _ h => congrArg norm h)
  rw [eq, integrable_indicator_iff hD, integral_indicator hD, integral_congr_ae he]
  exact ⟨((Lp.memLp (u-v)).integrable (by norm_num)).norm.congr he.symm, lOne _⟩

/-- The center and the other endpoint contribute one copy each. -/
private theorem endpoints (g : Space d → ℝ) (gm : Measurable g)
    (gi : Integrable g) (gp : ∀ x, 0 ≤ g x) :
    Integrable (fun q : Space d × Space d =>
      k.factor q.2 * (g (q.1 + k.offset q.2) + g q.1)) (volume.prod k.μ) ∧
    (∫ q : Space d × Space d, k.factor q.2 * (g (q.1 + k.offset q.2) + g q.1)
      ∂volume.prod k.μ) = ((Real.sqrt k.ε)⁻¹ * k.halfMoment) * (2 * ∫ x, g x) := by
  let F (q : Space d × Space d) := k.factor q.2 * (g (q.1 + k.offset q.2) + g q.1)
  let := k.finite
  have m : Measurable F := (k.factor_meas.comp measurable_snd).mul
    ((gm.comp (measurable_fst.add (k.offset_meas.comp measurable_snd))).add (gm.comp measurable_fst))
  have eq (ξ : Space d) : (∫ x, F (x,ξ)) = k.factor ξ * (2 * ∫ x, g x) := by
    dsimp only [F]
    rw [integral_const_mul, integral_add (gi.comp_add_right _) gi, integral_add_right_eq_self, two_mul]
  have i : Integrable F (volume.prod k.μ) := by
    apply (integrable_prod_iff' m.aestronglyMeasurable).mpr
    refine ⟨.of_forall fun ξ => ((gi.comp_add_right (k.offset ξ)).add gi).const_mul (k.factor ξ), ?_⟩
    have h (x ξ : Space d) : ‖F (x,ξ)‖ = F (x,ξ) :=
      Real.norm_of_nonneg (mul_nonneg (k.factor_pos ξ) (add_nonneg (gp _) (gp _)))
    simp_rw [h, eq]
    exact k.factorInt.mul_const _
  refine ⟨i, ?_⟩
  rw [integral_prod_symm F i]
  simp_rw [eq]
  rw [integral_mul_const, k.facEq]

def rate (D : Set (Space d)) :=
  2 * k.C * k.halfMoment * Real.sqrt (volume.real D) / (k.ε * Real.sqrt k.ε)

omit [IsFiniteMeasure (volume.restrict D)] in
theorem rate_pos : 0 ≤ k.rate D := by
  have := k.pos
  have := k.half_pos
  have := k.radius
  unfold rate
  positivity

theorem potentialLip (hD : MeasurableSet D) (u v : Field D) :
    |k.potential u - k.potential v| ≤ k.rate D * ‖u - v‖ := by
  let g (x : Space d) := ‖extended u x - extended v x‖
  have m : Measurable g := ((extendedMeas hD u).sub (extendedMeas hD v)).norm
  have hp (x : Space d) : 0 ≤ g x := norm_nonneg _
  obtain ⟨i, b⟩ := distL1 hD u v
  obtain ⟨j, e⟩ := k.endpoints g m i hp
  let F (q : Space d × Space d) := k.factor q.2 * (g (q.1+k.offset q.2)+g q.1)
  have c := k.pos
  let := k.finite
  have dom : (volume.restrict D).prod k.μ ≤ volume.prod k.μ :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have bound (q : Space d × Space d) :
      ‖k.stored u q - k.stored v q‖ ≤ k.C * F q := by
    rw [stored, stored, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (k.product_bound _ _).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (k.product_bound _ _).2).trans
      ((k.lip _ _).trans (mul_le_mul_of_nonneg_left ?_ c))
    rw [ext, ext, ← mul_sub, ← inner_sub_right, sub_sub_sub_comm, abs_mul, abs_of_nonneg (k.factor_pos _)]
    exact mul_le_mul_of_nonneg_left ((projected _ _).trans (norm_sub_le _ _)) (k.factor_pos _)
  have upper : (∫ q, k.C * F q ∂(volume.restrict D).prod k.μ) ≤
      k.C * (((Real.sqrt k.ε)⁻¹ * k.halfMoment) * (2 * (Real.sqrt (volume.real D) * ‖u-v‖))) := by
    have hF : ∀ᵐ q ∂volume.prod k.μ, (0 : ℝ) ≤ F q :=
      .of_forall fun q => mul_nonneg (k.factor_pos _) (add_nonneg (hp _) (hp _))
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((integral_mono_measure dom hF j).trans ?_) c
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by norm_num))
      (mul_nonneg (by positivity) k.half_pos)
  have he := k.radius
  rw [potential, potential, ← mul_sub, ← integral_sub (k.storedInt hD u) (k.storedInt hD v),
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ k.ε⁻¹), ← Real.norm_eq_abs]
  have h₁ := norm_integral_le_of_norm_le ((j.mono_measure dom).const_mul k.C) (.of_forall bound)
  exact (mul_le_mul_of_nonneg_left (h₁.trans upper) (by positivity : 0 ≤ k.ε⁻¹)).trans_eq (by
    unfold rate
    simp only [div_eq_mul_inv, mul_inv]
    ring)

theorem sampled (s : Space d → Space d) (w : Space d → Space d) {a b : Field D}
    (h : ∀ᵐ x ∂volume.restrict D, a x - b x = k.force w (s x)) :
    ‖a-b‖ ≤ k.rate D := by
  have := k.pos
  have := k.half_pos
  have := k.radius
  let B := 2 * k.C * k.halfMoment / (k.ε * Real.sqrt k.ε)
  have b0 : 0 ≤ B := by unfold B; positivity
  have hb : ‖a-b‖^2 ≤ volume.real D * B^2 := by
    rw [← real_inner_self_eq_norm_sq (a-b), L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
    have i := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (a-b))).mp (Lp.memLp (a-b))
    refine (integral_mono_ae i (integrable_const (B^2)) ?_).trans_eq ?_
    · filter_upwards [h, Lp.coeFn_sub a b] with x hx he
      rw [he, Pi.sub_apply, hx]
      exact pow_le_pow_left₀ (norm_nonneg _) (k.force_bound w (s x)) 2
    · rw [setIntegral_const, smul_eq_mul]
  apply (sq_le_sq₀ (norm_nonneg _) k.rate_pos).mp
  refine hb.trans_eq ?_
  unfold rate B
  rw [div_pow, div_pow, mul_pow (_ * k.halfMoment) (Real.sqrt _), Real.sq_sqrt measureReal_nonneg]
  ring

private theorem algebra {V E Z R B : ℝ} (hv : 0 ≤ V) (he : 0 ≤ E) (hr : 0 ≤ R)
    (hb : 0 ≤ B) (hk : V^2/2 ≤ E)
    (hz : Z ≤ (V + (R+B))^2/2 + (E - V^2/2) + R * (V + (R+B))) :
    Z ≤ (Real.sqrt E + 2*R + B)^2 := by
  have h : V ≤ 2 * Real.sqrt E := by
    apply (sq_le_sq₀ hv (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt he]
    linarith
  have j := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2*R+B)
  linarith only [hz, j, Real.sq_sqrt he, sq_nonneg R, sq_nonneg B, mul_nonneg hr hb]

omit [IsFiniteMeasure (volume.restrict D)] in
private theorem integralIncrement {T t : ℝ} {x v : ℝ → Field D}
    (dx : ∀ s ∈ Icc 0 T, HasDerivWithinAt x (v s) (Icc 0 T) s)
    (cv : ContinuousOn v (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    ‖x t - x 0‖ ≤ ∫ s in (0 : ℝ)..t, ‖v s‖ := by
  have h : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hc : ContinuousOn x (Icc 0 t) :=
    fun s hs => (dx s (h hs)).continuousWithinAt.mono h
  have i : IntervalIntegrable v volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact cv.mono h
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hc
    (fun s hs => (dx s (h (Ioo_subset_Icc_self hs))).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))) i
  rw [← e]
  exact intervalIntegral.norm_integral_le_integral_norm ht.1

-- claim: P12-t5@2
/-- Theorem 5, (58) with squared velocity in (4). Use a specified
piecewise constant representative at the sample points. The estimate
is independent of cell geometry and valid for every such trajectory. -/
theorem energy (hD : MeasurableSet D)
    {u v a b : ℝ → Field D} {T t : ℝ} (ht : t ∈ Icc 0 T)
    (du : ∀ r ∈ Icc 0 T, HasDerivWithinAt u (v r) (Icc 0 T) r)
    (dv : ∀ r ∈ Icc 0 T, HasDerivWithinAt v (a r) (Icc 0 T) r)
    (ca : ContinuousOn a (Icc 0 T)) (cb : ContinuousOn b (Icc 0 T))
    (s : Space d → Space d) (w : ℝ → Space d → Space d)
    (_rep : ∀ r ∈ Icc 0 T, w r =ᵐ[volume] extended (u r))
    (_cell : ∀ r ∈ Icc 0 T, ∀ x ∈ D, w r x = w r (s x))
    (eq : ∀ r ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict D, a r x - b r x = k.force (w r) (s x)) :
    k.mechanical (u t) (v t) ≤
      (Real.sqrt (k.mechanical (u 0) (v 0)) +
        T * (4 * k.C * k.halfMoment * Real.sqrt (volume.real D)) / k.ε ^ (3 / 2 : ℝ) +
        ∫ r in (0 : ℝ)..T, ‖b r‖)^2 := by
  have hT := ht.1.trans ht.2
  have hR : 0 ≤ k.rate D := k.rate_pos
  let B := ∫ r in (0 : ℝ)..T, ‖b r‖
  let R := T * k.rate D
  have br : 0 ≤ R := mul_nonneg hT hR
  have bb : 0 ≤ B := intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _
  have i : IntervalIntegrable (fun r => k.rate D + ‖b r‖) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact continuousOn_const.add cb.norm
  have vb (r : ℝ) (hr : r ∈ Icc 0 T) : ‖v r‖ ≤ ‖v 0‖ + (R+B) := by
    have he := integralIncrement dv ca hr
    have c : IntervalIntegrable (fun r => ‖a r‖) volume 0 r := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.1]
      exact ca.norm.mono (Icc_subset_Icc_right hr.2)
    have j : IntervalIntegrable (fun r => ‖b r‖) volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hT]
      exact cb.norm
    have i' := i.mono_set (by
      rw [uIcc_of_le hr.1, uIcc_of_le hT]
      exact Icc_subset_Icc_right hr.2 : uIcc 0 r ⊆ uIcc 0 T)
    have upper := intervalIntegral.integral_mono_on hr.1 c i' (fun q hq =>
      (norm_le_norm_sub_add (a q) (b q)).trans
        (add_le_add (k.sampled s (w q) (eq q ⟨hq.1, hq.2.trans hr.2⟩)) le_rfl))
    have above := intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
      (.of_forall fun r => add_nonneg hR (norm_nonneg (b r))) i
    rw [intervalIntegral.integral_add intervalIntegrable_const j,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at above
    exact (norm_le_norm_sub_add (v r) (v 0)).trans
      ((add_le_add (he.trans (upper.trans above)) le_rfl).trans_eq (add_comm _ _))
  have cv : ContinuousOn v (Icc 0 T) := fun r hr => (dv r hr).continuousWithinAt
  have db : ‖u t - u 0‖ ≤ T * (‖v 0‖ + (R+B)) := by
    have c : IntervalIntegrable (fun r => ‖v r‖) volume 0 t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact cv.norm.mono (Icc_subset_Icc_right ht.2)
    refine (integralIncrement du cv ht).trans ?_
    refine (intervalIntegral.integral_mono_on ht.1 c
      (intervalIntegrable_const (c := ‖v 0‖+(R+B))) (fun r hr => vb r ⟨hr.1,hr.2.trans ht.2⟩)).trans ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht.2 (by positivity)
  have e : T * (4*k.C*k.halfMoment*Real.sqrt (volume.real D)) / k.ε^(3/2:ℝ) = 2*R := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add k.radius, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    unfold R rate
    ring
  rw [e]
  have hn := k.potential_nonneg (u 0)
  have hp : 0 ≤ k.mechanical (u 0) (v 0) := add_nonneg (by positivity) hn
  apply algebra (norm_nonneg (v 0)) hp br bb (le_add_of_nonneg_right hn)
  have p := (le_abs_self _).trans ((k.potentialLip hD (u t) (u 0)).trans
    (mul_le_mul_of_nonneg_left db hR))
  have r : k.rate D * (T * (‖v 0‖+(R+B))) = R * (‖v 0‖+(R+B)) := by unfold R; ring
  rw [r] at p
  unfold mechanical
  linarith only [p, pow_le_pow_left₀ (norm_nonneg _) (vb t ht) 2]

#print axioms energy

end Law

end NonLocalLib.Application.P12.Cohesion

end
