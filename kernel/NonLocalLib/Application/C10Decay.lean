module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10BallTests
public import NonLocalLib.Application.C10BVApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Application.C10.Average NonLocalLib.Application.C10.Derivative NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional Metric
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

namespace Balls

variable {n : ℕ} {s r : ℝ} {E Ω : Set (Space n)} {a : Space n}
  {μ : Measure (Space n)} {φ v : Space n → Space n} {L : ℝ≥0}

/-- Definition 4.7. The derivative is taken on a bounded open
neighbourhood of the point, with zero extension outside. -/
def ReducedAt (D : VectorMeasure (Space n) (Space n)) (a : Space n) : Prop :=
  (∀ r : ℝ, 0 < r → 0 < D.variation (ball a r)) ∧
    ∃ e : Space n, ‖e‖ = 1 ∧
      Tendsto (fun r => (D.variation.real (ball a r))⁻¹ • D (ball a r))
        (𝓝[>] (0 : ℝ)) (𝓝 e)

/-- A single product-kernel bound controls the sum of both nonlocal
remainder terms. No test support restriction is needed here. -/
theorem remainder [NeZero n] [IsFiniteMeasure μ] (hs : 0 < s) (hs' : s < 1)
    (hE : MeasurableSet E) (hv : OnRegion s E Ω μ v) (hn : ∀ᵐ x ∂μ, ‖v x‖ = 1)
    (hr : 0 < r) (hu : closedBall a (r+1) ⊆ Ω) (hμ : μ (sphere a r) = 0)
    (hl : LipschitzWith L φ) (hb : ∀ x, ‖φ x‖ ≤ 1) :
    |(∫ x in E ∩ ball a r, div s φ x) + (∫ x in ball a r, ⟪φ x,v x⟫ ∂μ)| ≤
      normalization n s * seminorm s (charField (ball a r)) := by
  let w := charField (ball a r)
  have hi : Integrable w := (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)
  have hm : StronglyMeasurable w := stronglyMeasurable_const.indicator measurableSet_ball
  obtain ⟨_,_,hc⟩ := ballJumps (n:=n) hs hs'
  have hj := (hc a r hr).1
  obtain ⟨hT,h₁,_,_,h₄⟩ := fieldBounds hs hs' hl hb hi hm hj
  have ht := tailIntegrable hs hs' hl.continuous.stronglyMeasurable hb hm hj
  let t := fun x => ∫ z, tail s w φ (x,z)
  have hit : Integrable t := ht.integral_prod_left
  have hA : (∫ x in E, div s (cut a r φ) x) =
      (∫ x in E ∩ ball a r, div s φ x) + ∫ x in E, t x := by
    have he : (∫ x in E ∩ ball a r, div s φ x) = ∫ x in E, w x * div s φ x := by
      rw [← setIntegral_indicator measurableSet_ball]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ ball a r <;> simp [w,charField,hx]
    rw [he,← integral_add h₁.integrableOn hit.integrableOn]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae h₄,ae_restrict_of_ae ht.prod_right_ae] with x hx hx'
    change (∫ z, T s (fun y => w y • φ y) (x,z)) =
      w x * (∫ z, T s φ (x,z)) + ∫ z, tail s w φ (x,z)
    simp only [expand]
    simp only [T,Function.uncurry]
    rw [integral_add (hx.1.const_mul (w x)) hx',integral_const_mul]
  rw [cutIdentity hE hv hn hu hμ hl.continuous hb hT] at hA
  have he : (∫ x in E ∩ ball a r, div s φ x) + (∫ x in ball a r, ⟪φ x,v x⟫ ∂μ) =
      -(∫ x in E, t x) := by linarith
  rw [he,abs_neg,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (setIntegral_le_integral hit.norm (ae_of_all _ fun x => norm_nonneg _)).trans ?_
  refine (integral_mono hit.norm ht.norm.integral_prod_left
    (fun x => norm_integral_le_integral_norm _)).trans ?_
  rw [← integral_prod _ ht.norm]
  have hi' := hj.const_mul (normalization n s)
  refine (integral_mono ht.norm hi' (fun p => ?_)).trans_eq ?_
  · simpa only [one_mul] using tailEstimate (w:=w) hs hs' hb p
  · rw [integral_const_mul]
    rfl

#print axioms remainder

theorem directional {D : VectorMeasure (Space n) (Space n)}
    [IsFiniteMeasure D.variation] (ha : ReducedAt D a) :
    ∃ e : Space n, ‖e‖ = 1 ∧ ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
      D.variation.real (ball a r) / 2 ≤ ⟪e,D (ball a r)⟫ := by
  obtain ⟨hp,e,he,ht⟩ := ha
  have hi := (tendsto_const_nhds (x:=e)).inner (𝕜:=ℝ) ht
  rw [real_inner_self_eq_norm_sq,he,one_pow] at hi
  obtain ⟨R,hR,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hi.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)))
  refine ⟨e,he,R,hR,?_⟩
  intro r hr hR'
  have hpos : 0 < D.variation.real (ball a r) :=
    ENNReal.toReal_pos (hp r hr).ne' (measure_ne_top _ _)
  have h1 : 1/2 < ⟪e,(D.variation.real (ball a r))⁻¹ • D (ball a r)⟫ := h ⟨hr,hR'⟩
  rw [real_inner_smul_right,← div_eq_inv_mul] at h1
  linarith [(lt_div_iff₀ hpos).mp h1]

theorem ballDirectionalBound [NeZero n] {D : VectorMeasure (Space n) (Space n)}
    [IsFiniteMeasure D.variation] (hs : 0 < s) (hs' : s < 1)
    (hE : MeasurableSet E) (hv : OnRegion s E Ω D.variation v)
    (hn : ∀ᵐ x ∂D.variation, ‖v x‖ = 1) (hD : D = D.variation.withDensityᵥ v)
    (hr : 0 < r) (hu : closedBall a (r+1) ⊆ Ω)
    (hμ : D.variation (sphere a r) = 0) {e : Space n} (he : ‖e‖ = 1) :
    ⟪e,D (ball a r)⟫ ≤ normalization n s * seminorm s (charField (ball a r)) := by
  have hl : LipschitzWith 0 (fun _ : Space n => e) := by intro x y; simp
  have h := remainder hs hs' hE hv hn hr hu hμ hl
    (fun _ => he.le)
  have hd (x : Space n) : div s (fun _ => e) x = 0 := by
    simp [div,divergence,trace]
  have h1 : D (ball a r) = ∫ x in ball a r, v x ∂D.variation := by
    exact (congrArg (fun V : VectorMeasure (Space n) (Space n) => V (ball a r)) hD).trans
      (withDensityᵥ_apply hv.1 measurableSet_ball)
  simp only [hd,integral_zero,zero_add,integral_inner hv.1.integrableOn,← h1] at h
  exact (le_abs_self _).trans h

#print axioms ballDirectionalBound

theorem testUpper [NeZero n] [IsFiniteMeasure μ] (hs : 0 < s) (hs' : s < 1)
    (hE : MeasurableSet E) (hv : OnRegion s E Ω μ v) (hn : ∀ᵐ x ∂μ, ‖v x‖ = 1)
    (hr : 0 < r) (hu : closedBall a (r+1) ⊆ Ω) (hμ : μ (sphere a r) = 0)
    (hl : LipschitzWith L φ) (hb : ∀ x, ‖φ x‖ ≤ 1) :
    (∫ x in E ∩ ball a r, div s φ x) ≤
      μ.real (ball a r) + normalization n s * seminorm s (charField (ball a r)) := by
  have h := (le_abs_self _).trans (remainder hs hs' hE hv hn hr hu hμ hl hb)
  have h1 : ∀ᵐ x ∂μ.restrict (ball a r), ‖⟪φ x,v x⟫‖ ≤ 1 := by
    filter_upwards [ae_restrict_of_ae hn] with x hx
    simpa only [hx,mul_one] using
      (norm_inner_le_norm (𝕜:=ℝ) (φ x) (v x)).trans
        (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
  have h2 := norm_integral_le_of_norm_le_const h1
  rw [Real.norm_eq_abs,one_mul,measureReal_restrict_apply_univ] at h2
  linarith [(abs_le.mp h2).1]

theorem inside [IsFiniteMeasure μ] (a : Space n) (hr : 0 < r) :
    ∃ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 r) ∧ ∀ k, 0 < ρ k ∧ ρ k < r ∧ μ (sphere a (ρ k)) = 0 := by
  let δ := fun k : ℕ => 1/((k:ℝ)+1)
  have h (k : ℕ) : ∃ t : ℝ, max 0 (r-δ k) < t ∧ t < r ∧ μ (sphere a t) = 0 := by
    have hp : 0 < δ k := by unfold δ; positivity
    have hi : max 0 (r-δ k) < r := max_lt hr (sub_lt_self _ hp)
    by_contra! hn
    have hnull : volume (Ioo (max 0 (r-δ k)) r) = 0 :=
      measure_mono_null (fun t ht => hn t ht.1 ht.2) (ae_iff.mp (almostAll μ a))
    rw [Real.volume_Ioo] at hnull
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hi)).ne' hnull
  choose ρ hρ using h
  refine ⟨ρ,?_,fun k => ⟨(le_max_left _ _).trans_lt (hρ k).1,(hρ k).2⟩⟩
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' := (tendsto_const_nhds (x:=r)).sub ht
  rw [sub_zero] at ht'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht' tendsto_const_nhds
    (fun k => (le_max_right _ _).trans (hρ k).1.le) (fun k => (hρ k).2.1.le)

/-- Pass from good radii to all radii from below. The boundary is
excluded even in the presence of positive sphere mass. -/
theorem insideLimit (a : Space n) {ρ : ℕ → ℝ} (ht : Tendsto ρ atTop (𝓝 r))
    (hr : ∀ k, ρ k < r) {f : Space n → ℝ} (hf : Integrable f μ) :
    Tendsto (fun k => ∫ x in ball a (ρ k), f x ∂μ) atTop
      (𝓝 (∫ x in ball a r, f x ∂μ)) := by
  have hb (k : ℕ) : ∀ᵐ x ∂μ, ‖(ball a (ρ k)).indicator f x‖ ≤ ‖f x‖ :=
    ae_of_all _ fun x => norm_indicator_le_norm_self _ _
  have hc : ∀ᵐ x ∂μ, Tendsto (fun k => (ball a (ρ k)).indicator f x) atTop
      (𝓝 ((ball a r).indicator f x)) := by
    filter_upwards with x
    apply tendsto_const_nhds.congr'
    by_cases h : x ∈ ball a r
    · filter_upwards [ht.eventually (lt_mem_nhds (mem_ball.mp h))] with k hk
      exact (indicator_of_mem h f).trans (indicator_of_mem (mem_ball.mpr hk) f).symm
    · filter_upwards with k
      have hx : x ∉ ball a (ρ k) := fun hx => h (ball_subset_ball (hr k).le hx)
      simp [h,hx]
  simpa only [integral_indicator measurableSet_ball] using
    tendsto_integral_of_dominated_convergence (μ:=μ)
      (F:=fun k => (ball a (ρ k)).indicator f) (f:=(ball a r).indicator f) (fun x => ‖f x‖)
      (fun k => (hf.indicator measurableSet_ball).1) hf.norm hb hc

#print axioms insideLimit

theorem goodBounds [NeZero n] {D : VectorMeasure (Space n) (Space n)}
    [IsFiniteMeasure D.variation] (hs : 0 < s) (hs' : s < 1)
    (hE : MeasurableSet E) (hD : RegionPolar s E (ball a 3) D)
    {e : Space n} (he : ‖e‖ = 1) (hr : 0 < r) (hr' : r < 1)
    (hμ : D.variation (sphere a r) = 0)
    (hdir : D.variation.real (ball a r) / 2 ≤ ⟪e,D (ball a r)⟫)
    {C : ℝ} (hb : normalization n s * seminorm s (charField (ball a r)) ≤ C) :
    D.variation.real (ball a r) ≤ 2*C ∧
    ∀ φ : Space n → Space n, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, ‖φ x‖ ≤ 1) →
      (∫ x in E ∩ ball a r, div s φ x) ≤ 3*C := by
  obtain ⟨v,hv,hn,hd⟩ := hD.2.2
  have hu : closedBall a (r+1) ⊆ ball a 3 := closedBall_subset_ball (by linarith)
  have h1 := (hdir.trans (ballDirectionalBound hs hs' hE hv hn hd hr hu hμ he)).trans hb
  refine ⟨by linarith,?_⟩
  intro φ hφ hcp hB
  obtain ⟨L,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcp hφ (by simp)
  linarith [testUpper hs hs' hE hv hn hr hu hμ hl hB]

#print axioms goodBounds

-- claim: C10-t5-3@1
/-- Theorem 5.3, (5.8) and (5.9), p. 41. The two constants depend
only on dimension and order. Local finiteness gives an actual
derivative on a fixed neighbourhood of any center. At every
reduced-boundary point, the estimates hold for every small radius,
including radii where the sphere carries positive variation. The
second measure is constructed on the whole space. -/
theorem decay [NeZero n] (hs : 0 < s) (hs' : s < 1) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ E : Set (Space n), MeasurableSet E → LocallyFinitePerimeter s E →
      ∀ a : Space n, (∃ D, RegionPolar s E (ball a 3) D) ∧
      ∀ D, RegionPolar s E (ball a 3) D → ReducedAt D a →
      ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
        D.variation.real (ball a r) ≤ A * r^((n:ℝ)-s) ∧
        ∃ F, Polar s (charField (E ∩ ball a r)) F ∧
          F.variation.real univ ≤ B * r^((n:ℝ)-s) := by
  obtain ⟨C,hC,hjump⟩ := ballJumps (n:=n) hs hs'
  have hn := normalization_pos n hs hs'
  let K := normalization n s * C + 1
  have hK : 0 < K := by unfold K; positivity
  refine ⟨2*K,3*K,by positivity,by positivity,?_⟩
  intro E hE hloc a
  refine ⟨onBall hs hs' hE hloc a 3,?_⟩
  intro D hD ha
  have hi : IsFiniteMeasure D.variation := hD.1
  obtain ⟨e,he,R,hR,hdir⟩ := directional ha
  refine ⟨min R 1,lt_min hR one_pos,?_⟩
  intro r hr hr'
  obtain ⟨ρ,ht,hρ⟩ := inside (μ:=D.variation) a hr
  have hlt (k : ℕ) : ρ k < r := (hρ k).2.1
  have hpow : 0 ≤ (n : ℝ) - s := by
    have h : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    linarith
  have hb (k : ℕ) : normalization n s * seminorm s (charField (ball a (ρ k))) ≤
      K * r^((n:ℝ)-s) := by
    have hp := (hρ k).1
    refine (mul_le_mul_of_nonneg_left (hjump a (ρ k) hp).2 hn.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (by unfold K; linarith)
      (Real.rpow_le_rpow hp.le (hlt k).le hpow) (by positivity) hK.le
  have hgood (k : ℕ) := goodBounds hs hs' hE hD he (hρ k).1
    ((hlt k).trans (lt_min_iff.mp hr').2) (hρ k).2.2
    (hdir (ρ k) (hρ k).1 ((hlt k).trans (lt_min_iff.mp hr').1)) (hb k)
  refine ⟨?_,?_⟩
  · have hm := insideLimit a ht hlt (integrable_const (μ:=D.variation) (1:ℝ))
    simp only [setIntegral_const,smul_eq_mul,mul_one] at hm
    rw [mul_assoc]
    exact le_of_tendsto hm (Eventually.of_forall fun k => (hgood k).1)
  · have hm : MeasurableSet (E ∩ ball a r) := hE.inter measurableSet_ball
    have hi' : Integrable (charField (E ∩ ball a r)) :=
      (integrable_indicator_iff hm).mpr
        (integrableOn_const (measure_mono inter_subset_right |>.trans_lt measure_ball_lt_top).ne)
    have hu : ∀ b ∈ tests s (charField (E ∩ ball a r)), b ≤ 3*K*r^((n:ℝ)-s) := by
      rintro _ ⟨φ,hd,hc,hb',rfl⟩
      rw [characteristicTest hm,mul_assoc]
      have hm' := insideLimit a ht hlt ((divergenceBounds hs hs' hd hc).1.integrableOn
        (s:=E))
      simp only [Measure.restrict_restrict measurableSet_ball,inter_comm _ E] at hm'
      exact le_of_tendsto hm' (Eventually.of_forall fun k => (hgood k).2 φ hd hc hb')
    obtain ⟨F,hF,_⟩ := uniqueDerivative hs hs' hi' ⟨_,hu⟩
    refine ⟨F,hF,?_⟩
    rw [← globalMass hF]
    exact csSup_le (tests_nonempty _ _) hu

#print axioms decay

end Balls

end NonLocalLib.Application.C10
