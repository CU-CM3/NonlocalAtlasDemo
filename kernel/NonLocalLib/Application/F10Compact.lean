module

public import NonLocalLib.Application.F10Smooth
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F10 · Compactness of the interior restriction

For incident pairs the second endpoint may be exterior. Approximate each
interior point by the mean over a nearby *whole* ball, without cutting at
the boundary. A fixed interior anchor also controls each such mean.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F10Compact

open MeasureTheory Set Filter Metric Topology NonLocalLib.Application.F5
open NonLocalLib.Application.F10Graph NonLocalLib.Application.F10Poincare
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} {Ω : Set (Space n)} {s r L : ℝ}

local notation "R" => Space n
local notation "ν" => Measure.prod (volume : Measure R) (volume : Measure R)

def average (f : R → ℝ) (c : R) (r : ℝ) :=
  (volume.real (ball c r))⁻¹ * ∫ y in ball c r, f y

def row (u : space Ω s) (x : R) := ∫ y, field Ω s u (x,y)^2

theorem row_integrable (u : space Ω s) : Integrable (row u) :=
  (integrable_sq (field Ω s u)).integral_prod_left

theorem row_le (u : space Ω s) : (∫ x in Ω, row u x) ≤ ‖u‖^2 := by
  rw [F10Graph.norm_eq]
  refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
  rw [norm_integral,integral_prod _ (integrable_sq _)]
  exact setIntegral_le_integral (row_integrable _) (Eventually.of_forall fun x =>
    integral_nonneg fun y => sq_nonneg _)

private theorem estimate {c : R} (hr : 0 < r) {f : R → ℝ} (a : ℝ)
    (hf : IntegrableOn f (ball c r)) (hi : IntegrableOn (fun y => (a-f y)^2) (ball c r)) :
    volume.real (ball c r) * (a-average f c r)^2 ≤ ∫ y in ball c r, (a-f y)^2 := by
  let b := a-average f c r
  let A := ball c r
  have hv : 0 < volume.real A := ENNReal.toReal_pos (measure_ball_pos volume c hr).ne'
    measure_ball_lt_top.ne
  have he : (∫ y in A, f y) = volume.real A * average f c r := by
    rw [average,← mul_assoc,mul_inv_cancel₀ hv.ne',one_mul]
  have e : (∫ y in A, 2*b*a - 2*b*f y) ≤ ∫ y in A, b^2+(a-f y)^2 := by
    refine integral_mono ((integrableOn_const measure_ball_lt_top.ne).sub (hf.const_mul _))
      ((integrableOn_const measure_ball_lt_top.ne).add hi) ?_
    intro y
    nlinarith [sq_nonneg (b-(a-f y))]
  rw [integral_sub (integrableOn_const measure_ball_lt_top.ne) (hf.const_mul _),
    integral_add (integrableOn_const measure_ball_lt_top.ne) hi,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,integral_const_mul,he] at e
  unfold b A at e
  linarith only [e]

theorem rows (hs : 0 < s) {u : space Ω s} {f : R → ℝ} (hf : represents Ω s u.val f)
    (hΩ : MeasurableSet Ω) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ c r L, 0 < r → 0 < L →
      (∀ y ∈ ball c r, dist x y ≤ L) →
      IntegrableOn f (ball c r) ∧
        volume.real (ball c r) * (state Ω s u x - average f c r)^2 ≤
          L^((n:ℝ)+2*s) * row u x := by
  have hi := integrable_sq (field Ω s u)
  filter_upwards [ae_restrict_mem hΩ, ae_restrict_of_ae hf.2.1,
    ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hf.2.2), ae_restrict_of_ae hi.prod_right_ae]
      with x hx he hg ht
  intro c r L hr hl hb
  have hm := hf.1
  let a := f x
  let A := ball c r
  let P := L^((n:ℝ)+2*s)
  have hp : 0 < P := by unfold P; positivity
  have hh : Integrable (fun y => P * field Ω s u (x,y)^2) := ht.const_mul _
  have hle : ∀ᵐ y ∂volume.restrict A, (a-f y)^2 ≤ P * field Ω s u (x,y)^2 := by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae hg] with y hy hy'
    change field Ω s u (x,y) = _ at hy'
    rw [hy',gradient,rate,indicator_of_mem (show (x,y) ∈ incident Ω from Or.inl hx),mul_pow,
      Real.sq_sqrt (by unfold kernel; positivity),← mul_assoc]
    rcases eq_or_ne x y with e|e
    · simp [a,e]
    apply le_mul_of_one_le_left (sq_nonneg _)
    have hd := norm_pos_iff.mpr (sub_ne_zero.mpr e)
    unfold P kernel
    rw [show -(n:ℝ)-2*s = -((n:ℝ)+2*s) by ring,Real.rpow_neg hd.le,
      ← div_eq_mul_inv,one_le_div (by positivity)]
    refine Real.rpow_le_rpow hd.le ?_ (by positivity)
    rw [← dist_eq_norm]
    exact hb _ hy
  have hd : IntegrableOn (fun y => (a-f y)^2) A := by
    apply hh.integrableOn.mono' (by fun_prop)
    filter_upwards [hle] with y hy
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have ha : IntegrableOn f A := by
    let _ : IsFiniteMeasure (volume.restrict A) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hlp : MemLp (fun y => a-f y) 2 (volume.restrict A) :=
      (memLp_two_iff_integrable_sq (by fun_prop)).mpr hd
    refine ((integrable_const (μ := volume.restrict A) a).sub
      (hlp.integrable (by norm_num))).congr ?_
    filter_upwards with y
    exact sub_sub_cancel _ _
  refine ⟨ha,?_⟩
  change state Ω s u x = _ at he
  rw [he,indicator_of_mem hx]
  refine (estimate hr a ha hd).trans ((integral_mono_ae hd hh.integrableOn hle).trans ?_)
  exact (setIntegral_le_integral hh (Eventually.of_forall fun y =>
    mul_nonneg hp.le (sq_nonneg _))).trans_eq (integral_const_mul _ _)

theorem mean_error (hs : 0 < s) {u : space Ω s} {f : R → ℝ} (hf : represents Ω s u.val f)
    (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) {c : R} (hr : 0 < r) (hl : 0 < L)
    (hd : ∀ x ∈ Ω, ∀ y ∈ ball c r, dist x y ≤ L) :
    volume.real Ω * (volume.real (ball c r)*average f c r^2) ≤
      2 * (L^((n:ℝ)+2*s)*‖u‖^2) + 2*volume.real (ball c r)*‖u‖^2 := by
  let P := L^((n:ℝ)+2*s)
  let A := volume.real (ball c r)
  have hP : 0 < P := by unfold P; positivity
  have ha : 0 ≤ A := measureReal_nonneg
  have H : (∫ _x in Ω, A*average f c r^2) ≤
      ∫ x in Ω, 2*P*row u x + 2*A*state Ω s u x^2 := by
    refine integral_mono_ae (integrableOn_const hb.measure_lt_top.ne)
      (((row_integrable u).integrableOn.const_mul _).add
        ((integrable_sq (state Ω s u)).integrableOn.const_mul _)) ?_
    filter_upwards [ae_restrict_mem hΩ,rows hs hf hΩ] with x hx he
    have h := (he c r L hr hl (hd x hx)).2
    change A * (state Ω s u x - average f c r)^2 ≤ P * row u x at h
    nlinarith only [h,mul_nonneg ha (sq_nonneg (2*state Ω s u x-average f c r))]
  rw [setIntegral_const,smul_eq_mul,integral_add ((row_integrable u).integrableOn.const_mul _)
    ((integrable_sq (state Ω s u)).integrableOn.const_mul _),
    integral_const_mul,integral_const_mul,← norm_state hΩ] at H
  have h : ‖state Ω s u‖^2 ≤ ‖u‖^2 := by
    rw [F10Graph.norm_eq]; exact le_add_of_nonneg_right (sq_nonneg _)
  refine H.trans ?_
  rw [← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (row_le u) (by positivity))
    (mul_le_mul_of_nonneg_left h (by positivity))

variable {ε : ℝ}

private theorem choose_radius {c α V b : ℝ} (n : ℕ) (hc : 0 < c) (hα : 0 < α)
    (hV : 0 < V) (he : 0 < ε) : ∃ r : ℝ, 0 < r ∧
      8 * 2^((n:ℝ)+α)*r^α + 4*r^2*V*b*c < V*c*ε^2 := by
  have H : Tendsto (fun r : ℝ => 8 * 2^((n:ℝ)+α)*r^α + 4*r^2*V*b*c)
      (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun r : ℝ => 8 * 2^((n:ℝ)+α)*r^α + 4*r^2*V*b*c) 0 := by
      have hp : ContinuousAt (fun r : ℝ => r^α) 0 :=
        Real.continuousAt_rpow_const 0 α (Or.inr hα.le)
      exact (continuousAt_const.mul hp).add (by fun_prop)
    simpa [Real.zero_rpow hα.ne'] using
      (h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  obtain ⟨r,h,hr⟩ := ((H.eventually (gt_mem_nhds (show (0:ℝ) < V*c*ε^2 by positivity))).and eventually_mem_nhdsWithin).exists
  exact ⟨r,hr,h⟩


private theorem close [NeZero n] (hs : 0 < s) (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    {u : space Ω s} {f : R → ℝ} (hf : represents Ω s u.val f)
    (he : 0 < ε) (hr : 0 < r)
    (hsmall : let V := volume.real (ball (0:R) 1)
              8 * 2^((n:ℝ)+2*s)*r^(2*s) + 4*r^2*V*volume.real Ω*1 < V*1*ε^2)
    (hu : ‖u‖ ≤ 2)
    (near : ∀ x ∈ Ω, ∃ c, x ∈ ball c r ∧ |average f c r| ≤ r) :
    ‖state Ω s u‖ < ε := by
  let V := volume.real (ball (0:R) 1)
  let B := volume.real (ball (0:R) r)
  let A := 2*(2*r)^((n:ℝ)+2*s)
  have ha : 0 ≤ A := by unfold A; positivity
  have hm : 0 ≤ B := measureReal_nonneg
  have hv : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  have hB : B = r^n * V := by
    unfold B V
    rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
      Measure.addHaar_real_closedBall volume _ hr.le]
    simp [Space]
  have hA : A = 2 * 2^((n:ℝ)+2*s) * r^n * r^(2*s) := by
    unfold A
    rw [Real.mul_rpow (by norm_num) hr.le,Real.rpow_add hr,Real.rpow_natCast]
    ring
  have H : (∫ x in Ω, B*(state Ω s u x)^2) ≤
      ∫ x in Ω, A * row u x + 4*r^2*B := by
    refine integral_mono_ae ((integrable_sq _).integrableOn.const_mul _)
      (((row_integrable u).integrableOn.const_mul _).add (integrableOn_const hb.measure_lt_top.ne)) ?_
    filter_upwards [ae_restrict_mem hΩ,rows hs hf hΩ] with x hx h
    obtain ⟨c,hc,ha⟩ := near x hx
    have hd := (h c r (2*r) hr (by positivity) (fun y hy => by
      linarith [dist_triangle_right x y c,mem_ball.mp hc,mem_ball.mp hy])).2
    rw [Measure.addHaar_real_ball_center volume c r] at hd
    have hδ : average f c r ^ 2 ≤ r^2 := sq_le_sq.mpr (ha.trans (le_abs_self _))
    change B * (state Ω s u x - average f c r)^2 ≤ _ at hd
    unfold A
    nlinarith only [hd, mul_le_mul_of_nonneg_left hδ hm, mul_nonneg hm (sq_nonneg r),
      mul_nonneg hm (sq_nonneg (state Ω s u x-2*average f c r))]
  rw [integral_const_mul,← norm_state hΩ,integral_add
    ((row_integrable u).integrableOn.const_mul _) (integrableOn_const hb.measure_lt_top.ne),
    setIntegral_const,smul_eq_mul,integral_const_mul] at H
  have h₁ : A * (∫ x in Ω, row u x) ≤ A * 4 :=
    mul_le_mul_of_nonneg_left ((row_le u).trans (by nlinarith [norm_nonneg u])) ha
  have H' : V*1*‖state Ω s u‖^2 ≤ 8 * 2^((n:ℝ)+2*s)*r^(2*s) + 4*r^2*V*volume.real Ω*1 := by
    apply le_of_mul_le_mul_left _ (show 0 < r^n by positivity)
    rw [hB,hA] at H
    rw [hA] at h₁
    linarith only [H,h₁]
  have hlt : ‖state Ω s u‖^2 < ε^2 := lt_of_mul_lt_mul_left (H'.trans_lt hsmall) (by positivity)
  exact lt_of_not_ge (fun hh => hlt.not_ge (pow_le_pow_left₀ he.le hh _))

theorem diff {u v : space Ω s} {f g : R → ℝ}
    (hf : represents Ω s u.val f) (hg : represents Ω s v.val g) :
    represents Ω s (u-v).val (fun x => f x-g x) := by
  refine ⟨hf.1.sub hg.1,?_,?_⟩
  · refine (Lp.coeFn_sub u.val.fst v.val.fst).trans ?_
    filter_upwards [hf.2.1,hg.2.1] with x hx hy
    by_cases h : x ∈ Ω <;> simp [hx,hy,h]
  refine (Lp.coeFn_sub u.val.snd v.val.snd).trans ?_
  filter_upwards [hf.2.2,hg.2.2] with z hz hw
  simp only [Pi.sub_apply,hz,hw,gradient]
  ring

theorem compact [NeZero n] (hs : 0 < s) (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    (hp : 0 < volume.real Ω) : IsCompactOperator (state Ω s) := by
  classical
  let S := state Ω s '' closedBall (0:space Ω s) 1
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (state Ω s).toLinearMap zero_lt_one).mpr
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨TotallyBounded.closure ?_,isClosed_closure.isComplete⟩
  change TotallyBounded S
  apply Metric.totallyBounded_of_finite_discretization
  intro ε he
  have hv : 0 < volume.real (ball (0:R) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨r,hr,hsmall⟩ := choose_radius (b := volume.real Ω) n
    one_pos (show 0 < 2*s by positivity) hv he
  obtain ⟨T,hT,ht⟩ := Metric.totallyBounded_iff.mp
    (hb.isCompact_closure.totallyBounded.subset subset_closure) r hr
  let _ := hT.fintype
  obtain ⟨D,hD⟩ := Metric.isBounded_iff.mp (hb.union hT.isBounded)
  let L := |D|+r
  have hl : 0 < L := by unfold L; positivity
  have hd (c : T) (x : R) (hx : x ∈ Ω) (y : R) (hy : y ∈ ball c.val r) :
      dist x y ≤ L := by
    unfold L
    linarith [dist_triangle_right x y c.val,mem_ball.mp hy,le_abs_self D,
      hD (Or.inl hx) (Or.inr c.property)]
  let B := volume.real (ball (0:R) r)
  let A := L^((n:ℝ)+2*s)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne'
    measure_ball_lt_top.ne
  let M := Real.sqrt ((2*A+2*B)/(volume.real Ω*B))
  obtain ⟨P,hP,hp'⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0:ℝ) M).totallyBounded (r/2) (_root_.half_pos hr)
  let _ := hP.fintype
  have lift' (f : S) : ∃ u : space Ω s, ‖u‖ ≤ 1 ∧ state Ω s u = f.val := by
    obtain ⟨u,hu,h⟩ := f.property
    rw [mem_closedBall,dist_zero_right] at hu
    exact ⟨u,hu,h⟩
  choose u hu eu using lift'
  choose w hw using fun f : S => (show ∃ g, represents Ω s (u f).val g from (u f).property)
  have data (f : S) (x : T) : ∃ y : P, average (w f) x.val r ∈ ball y.val (r/2) := by
    have hx : average (w f) x.val r ∈ closedBall (0:ℝ) M := by
      rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs]
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs,le_div_iff₀ (by positivity)]
      have h := mean_error hs (hw f) hΩ hb hr hl (hd x)
      rw [Measure.addHaar_real_ball_center volume x.val r] at h
      have h' := pow_le_one₀ (norm_nonneg _) (hu f) (n := 2)
      change volume.real Ω * (B*average (w f) x.val r^2) ≤
        2*(A*‖u f‖^2) + 2*B*‖u f‖^2 at h
      linarith only [h,mul_le_mul_of_nonneg_left h' hA.le,mul_le_mul_of_nonneg_left h' hB.le]
    obtain ⟨y,hy,H⟩ := mem_iUnion₂.mp (hp' hx)
    exact ⟨⟨y,hy⟩,H⟩
  choose G hG using data
  refine ⟨T → P,inferInstance,G,?_⟩
  intro f g heq
  have hn : ‖u f-u g‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hu f,hu g])
  rw [dist_eq_norm,← eu f,← eu g,← map_sub]
  refine close hs hΩ hb (diff (hw f) (hw g)) he hr hsmall hn ?_
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (ht hx)
  let z : T := ⟨y,hy⟩
  have hi (j : S) : IntegrableOn (w j) (ball y r) := by
    obtain ⟨a,ha,h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (show volume Ω ≠ 0 by intro he; simp [measureReal_def,he] at hp)
      (rows hs (hw j) hΩ)
    exact (h _ _ _ hr hl (hd z _ ha)).1
  refine ⟨y,hxy,?_⟩
  rw [average,integral_sub (hi f) (hi g),mul_sub]
  change |average (w f) z.val r-average (w g) z.val r| ≤ _
  rw [← Real.dist_eq]
  have e := hG f z
  rw [heq] at e
  exact (dist_triangle_right _ _ (G g z).val).trans
    ((add_le_add (mem_ball.mp e).le (mem_ball.mp (hG g z)).le).trans_eq (add_halves r))

#print axioms compact

end NonLocalLib.Application.F10Compact
