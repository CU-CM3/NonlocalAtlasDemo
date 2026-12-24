module

public import NonLocalLib.Application.F7
public import NonLocalLib.Kernel.Campanato
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set Real Metric Module NonLocalLib.Kernel.Campanato
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.F7

variable {p s R M : ℝ}

theorem meanPower {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (hμ : 0 < μ.real univ) (hp : 1 ≤ p)
    {f : X → ℝ} (hi : Integrable f μ) (hi' : Integrable (fun x => |f x|^p) μ) :
    |⨍ x, f x ∂μ|^p ≤ (μ.real univ)⁻¹ * ∫ x, |f x|^p ∂μ := by
  have inst : NeZero μ := by
    constructor
    intro hz
    simp [hz] at hμ
  have hj := (convexOn_rpow hp).map_average_le
    (continuous_rpow_const (zero_le_one.trans hp)).continuousOn
    isClosed_Ici (Eventually.of_forall fun _ => abs_nonneg _) hi.abs hi'
  rw [average_eq μ (fun x => |f x|^p),smul_eq_mul] at hj
  apply le_trans _ hj
  apply Real.rpow_le_rpow (abs_nonneg _) _ (zero_le_one.trans hp)
  rw [average_eq,average_eq,smul_eq_mul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hμ)]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def sobolevDensity (p s : ℝ) (u : E → ℝ) (z : E × E) : ℝ :=
  |u z.1 - u z.2|^p / dist z.1 z.2 ^ ((finrank ℝ E : ℝ) + s*p)

def ballMean (u : E → ℝ) (x : E) (r : ℝ) := ⨍ z in closedBall x r, u z

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [BorelSpace E] [NormedAddCommGroup E] in
theorem meanDifference (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : 0 < μ.real univ) (hν : 0 < ν.real univ)
    {u : E → ℝ} (hi : Integrable u μ) (hi' : Integrable u ν) :
    (⨍ z, u z.1 - u z.2 ∂μ.prod ν) =
      (⨍ x, u x ∂μ) - (⨍ y, u y ∂ν) := by
  have he : (μ.prod ν).real univ = μ.real univ * ν.real univ := by
    simpa only [univ_prod_univ] using measureReal_prod_prod (μ:=μ) (ν:=ν) univ univ
  rw [average_eq,average_eq,average_eq,he,
    integral_sub (hi.comp_fst ν) (hi'.comp_snd μ), integral_fun_fst,integral_fun_snd]
  simp only [smul_eq_mul]
  field_simp

theorem volumeBallPos (x : E) {r : ℝ} (hr : 0 < r) : 0 < volume.real (closedBall x r) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne' measure_closedBall_lt_top.ne

theorem unitVolumePos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    0 < volume.real (ball (0:E) 1) := by
  simpa only [Measure.addHaar_real_closedBall volume (0:E) zero_le_one,
    one_pow,one_mul] using volumeBallPos (0:E) zero_lt_one

theorem ballPowerDifference {u : E → ℝ} (hp : 1 ≤ p) (hs : 0 < s)
    (hu : LocallyIntegrable u) (he : Integrable (sobolevDensity p s u) (volume.prod volume))
    {x y : E} {r : ℝ} (hr : 0 < r) (hxy : dist x y ≤ r/2) :
    |ballMean u x r - ballMean u y (r/2)|^p ≤
      (volume.real (closedBall x r) * volume.real (closedBall y (r/2)))⁻¹ *
      ((2*r)^((finrank ℝ E : ℝ) + s*p) *
        ∫ z, sobolevDensity p s u z ∂volume.prod volume) := by
  let μ := volume.restrict (closedBall x r)
  have : IsFiniteMeasure μ := ⟨by unfold μ; rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  let ν := volume.restrict (closedBall y (r/2))
  have : IsFiniteMeasure ν := ⟨by unfold ν; rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  let b := (finrank ℝ E : ℝ) + s*p
  let g := fun z : E × E => u z.1 - u z.2
  have hp' : 0 < p := by linarith
  have hb : 0 < b := by unfold b; positivity
  have hu₁ : Integrable u μ := hu.integrableOn_isCompact (isCompact_closedBall x r)
  have hu₂ : Integrable u ν := hu.integrableOn_isCompact (isCompact_closedBall y (r/2))
  have hi : Integrable g (μ.prod ν) := (hu₁.comp_fst ν).sub (hu₂.comp_snd μ)
  have hv₁ : μ.real univ = volume.real (closedBall x r) := by simp [μ,measureReal_def]
  have hv₂ : ν.real univ = volume.real (closedBall y (r/2)) := by simp [ν,measureReal_def]
  have hx : 0 < μ.real univ := hv₁.symm ▸ volumeBallPos x hr
  have hy : 0 < ν.real univ := hv₂.symm ▸ volumeBallPos y (half_pos hr)
  have hv : (μ.prod ν).real univ = μ.real univ * ν.real univ := by
    simpa only [univ_prod_univ] using measureReal_prod_prod (μ:=μ) (ν:=ν) univ univ
  let H := fun z => (2*r)^b * sobolevDensity p s u z
  have hh : Integrable H (volume.prod volume) := he.const_mul _
  have hh' : Integrable H (μ.prod ν) := by
    unfold μ ν
    rw [Measure.prod_restrict]
    exact hh.integrableOn
  have hg : ∀ᵐ z ∂μ.prod ν, |g z|^p ≤ H z := by
    unfold μ ν
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_closedBall.prod measurableSet_closedBall)]
      with z hz
    have hz₁ := mem_closedBall.mp hz.1
    have hz₂ := mem_closedBall.mp hz.2
    have hz' : dist z.1 z.2 ≤ 2*r := by
      linarith [dist_triangle z.1 x z.2,dist_triangle x y z.2,dist_comm y z.2]
    unfold H sobolevDensity g
    by_cases heq : z.1 = z.2
    · simp [heq,Real.zero_rpow hp'.ne']
    have hd := Real.rpow_pos_of_pos (dist_pos.mpr heq) b
    rw [← mul_div_assoc,le_div_iff₀ hd,mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow dist_nonneg hz' hb.le) (by positivity)
  have hi' : Integrable (fun z => |g z|^p) (μ.prod ν) := by
    apply hh'.mono' (by have := hi.aestronglyMeasurable; fun_prop)
    filter_upwards [hg] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    exact hz
  have h := meanPower _ (hv.symm ▸ mul_pos hx hy) hp hi hi'
  unfold g at h
  rw [meanDifference μ ν hx hy hu₁ hu₂,hv,hv₁,hv₂] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by rw [← hv₁,← hv₂]; positivity)
  apply (integral_mono_ae hi' hh' hg).trans
  unfold μ ν
  rw [Measure.prod_restrict,← integral_const_mul]
  exact setIntegral_le_integral hh (ae_of_all _ fun z => by unfold H sobolevDensity; positivity)


def morreyFactor (n : ℕ) (p s v : ℝ) :=
  ((2:ℝ)^((n:ℝ)+s*p) * 2^n / v^2) ^ p⁻¹

theorem morreyFactorPos (n : ℕ) (p s : ℝ) {v : ℝ} (hv : 0 < v) :
    0 < morreyFactor n p s v := by
  unfold morreyFactor
  positivity

theorem scaleMorrey (n : ℕ) (s : ℝ) (hp : 0 < p) {v r : ℝ}
    (hv : 0 < v) (hr : 0 < r) (hM : 0 ≤ M) :
    (r^n * v * ((r/2)^n * v))⁻¹ * ((2*r)^((n:ℝ) + s*p) * M^p) =
    (morreyFactor n p s v * M * r^(s-(n:ℝ)/p))^p := by
  have hd := morreyFactorPos n p s hv
  have he : r^((n:ℝ)+s*p) = r^n * r^n * r^((s-(n:ℝ)/p)*p) := by
    rw [show (n:ℝ)+s*p = n + (n:ℝ) + (s-(n:ℝ)/p)*p by field_simp; ring,
      Real.rpow_add hr, Real.rpow_add hr, Real.rpow_natCast]
  rw [Real.mul_rpow (by norm_num) hr.le, he,
    Real.mul_rpow (mul_nonneg hd.le hM) (by positivity), Real.mul_rpow hd.le hM,
    morreyFactor,Real.rpow_inv_rpow (by positivity) hp.ne', ← Real.rpow_mul hr.le,div_pow]
  field_simp

theorem scaledMeans {u : E → ℝ} (hp : 1 ≤ p) (hs : 0 < s)
    (hu : LocallyIntegrable u) (he : Integrable (sobolevDensity p s u) (volume.prod volume))
    (hM : 0 ≤ M) (h : ∫ z, sobolevDensity p s u z ∂volume.prod volume ≤ M^p)
    {x y : E} {r : ℝ} (hr : 0 < r) (hxy : dist x y ≤ r/2) :
    dist (ballMean u x r) (ballMean u y (r/2)) ≤
      morreyFactor (finrank ℝ E) p s (volume.real (ball (0:E) 1)) * M *
      r^(s - (finrank ℝ E:ℝ)/p) := by
  have hpp := zero_lt_one.trans_le hp
  have hd := morreyFactorPos (finrank ℝ E) p s (unitVolumePos E)
  rw [Real.dist_eq,← Real.rpow_le_rpow_iff (abs_nonneg _) (by positivity) hpp,
    ← scaleMorrey _ _ hpp (unitVolumePos E) hr hM]
  have ht := ballPowerDifference hp hs hu he hr hxy
  rw [Measure.addHaar_real_closedBall _ x hr.le,
    Measure.addHaar_real_closedBall _ y (half_pos hr).le] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
    (by have := unitVolumePos E; positivity))

theorem meanAtOne {u : E → ℝ} (hp : 1 ≤ p) (hu : MemLp u (ENNReal.ofReal p))
    (hM : 0 ≤ M) (h : ∫ z, |u z|^p ≤ M^p) (x : E) :
    |ballMean u x 1| ≤ (volume.real (ball (0:E) 1))⁻¹ ^ p⁻¹ * M := by
  have hpp := zero_lt_one.trans_le hp
  have hi : Integrable (fun z => |u z|^p) := by
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hpp.le] using
      hu.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hpp).ne' ENNReal.ofReal_ne_top
  let μ := volume.restrict (closedBall x 1)
  have : IsFiniteMeasure μ := ⟨by unfold μ; rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hv : μ.real univ = volume.real (ball (0:E) 1) := by
    rw [show μ.real univ = volume.real (closedBall x 1) by simp [μ,measureReal_def],
      Measure.addHaar_real_closedBall volume x zero_le_one,one_pow,one_mul]
  have hj := meanPower μ (hv.symm ▸ unitVolumePos E) hp
    ((hu.locallyIntegrable (ENNReal.one_le_ofReal.mpr hp)).integrableOn_isCompact
      (isCompact_closedBall x 1)) hi.integrableOn
  have hv' := unitVolumePos E
  rw [hv] at hj
  rw [← Real.rpow_le_rpow_iff (abs_nonneg _) (by positivity) hpp,
    Real.mul_rpow (by positivity) hM,Real.rpow_inv_rpow (by positivity) hpp.ne']
  exact hj.trans (mul_le_mul_of_nonneg_left
    ((setIntegral_le_integral hi (ae_of_all _ fun _ => by positivity)).trans h)
    (by positivity))


/-- A representative with simultaneous bounds on its sup and Hölder seminorm. -/
def holderBudget (u : E → ℝ) (β B : ℝ) :=
  ∃ A L : ℝ, 0 ≤ A ∧ 0 ≤ L ∧ A + L ≤ B ∧ (∀ x, |u x| ≤ A) ∧
    ∀ x y, dist (u x) (u y) ≤ L * dist x y^β

theorem globalMorrey (hp : 1 ≤ p) (hs : 0 < s)
    (hβ : 0 < s - (finrank ℝ E:ℝ)/p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E → ℝ) (M : ℝ), 0 ≤ M →
      MemLp u (ENNReal.ofReal p) → Integrable (sobolevDensity p s u) (volume.prod volume) →
      (∫ x, |u x|^p) ≤ M^p → (∫ z, sobolevDensity p s u z ∂volume.prod volume) ≤ M^p →
      ∃ v : E → ℝ, v =ᵐ[volume] u ∧ holderBudget v (s - (finrank ℝ E:ℝ)/p) (C*M) := by
  let β := s - (finrank ℝ E:ℝ)/p
  let V := volume.real (ball (0:E) 1)
  let D := morreyFactor (finrank ℝ E) p s V
  let A := V⁻¹ ^ p⁻¹ + D / (1 - ratio β)
  let L := factor D β + 2 * A * 2^β
  have hv : 0 < V := unitVolumePos E
  have hd : 0 < D := morreyFactorPos _ _ _ hv
  have hq : ratio β < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hq' := sub_pos.mpr hq
  have ha : 0 < A := by unfold A; positivity
  have hfactor : 0 < factor D β := by unfold factor; positivity
  have hl : 0 < L := by unfold L; positivity
  refine ⟨A+L,add_pos ha hl,?_⟩
  intro u M hM hu he hm hi
  have hloc := hu.locallyIntegrable (ENNReal.one_le_ofReal.mpr hp)
  let F := fun (x:E) n => ballMean u x (radius 1 n)
  have step (x y : E) (n : ℕ) (hxy : dist x y ≤ radius 1 n / 2) :
      dist (F x n) (F y (n+1)) ≤ D * M * radius 1 n ^ β := by
    unfold F
    rw [half]
    exact scaledMeans hp hs hloc he hM hi (positive zero_lt_one n) hxy
  obtain ⟨v,lim,near⟩ := dyadic zero_lt_one hβ (mul_nonneg hd.le hM) F step
  refine ⟨v,?_,A*M,L*M,mul_nonneg ha.le hM,mul_nonneg hl.le hM,(add_mul _ _ _).symm.le,?_⟩
  · filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hloc 1] with x hx
    apply tendsto_nhds_unique (lim x)
    apply hx (fun _ => x) (radius 1) (vanishes zero_lt_one)
    filter_upwards with n
    exact mem_closedBall_self (mul_pos zero_lt_one (positive zero_lt_one n)).le
  · have hb (x : E) : |v x| ≤ A*M := by
      have hseq (n : ℕ) : dist (F x n) (F x (n+1)) ≤ D*M*ratio β ^ n := by
        simpa only [exponent zero_lt_one,Real.one_rpow,one_mul] using
          step x x n (by rw [dist_self];exact (half_pos (positive zero_lt_one n)).le)
      have htail := dist_le_of_le_geometric_of_tendsto _ _ hq hseq (lim x) 0
      have hfirst := meanAtOne hp hu hM hm x
      have hf : F x 0 = ballMean u x 1 := by simp [F,radius]
      rw [hf,pow_zero,mul_one,Real.dist_eq,abs_sub_comm] at htail
      have ht := abs_sub_le (v x) (ballMean u x 1) 0
      rw [sub_zero,sub_zero] at ht
      exact ht.trans ((add_le_add htail hfirst).trans_eq (by unfold A V; ring))
    refine ⟨hb,?_⟩
    intro x y
    rcases le_total (dist x y) (1/2) with h|h
    · apply (near x y h).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [show factor (D*M) β = factor D β * M by unfold factor; ring]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hM
    · have hh : 1 ≤ (2:ℝ)^β * dist x y^β := by
        rw [← Real.mul_rpow (by norm_num) dist_nonneg]
        exact Real.one_le_rpow (by linarith) hβ.le
      calc
        _ ≤ |v x| + |v y| := by rw [Real.dist_eq]; exact abs_sub _ _
        _ ≤ A*M + A*M := add_le_add (hb x) (hb y)
        _ ≤ (A*M + A*M) * ((2:ℝ)^β * dist x y^β) :=
          le_mul_of_one_le_right (by positivity) hh
        _ = (2*A*2^β)*M*dist x y^β := by ring
        _ ≤ L*M*dist x y^β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left hfactor.le) hM) (by positivity)


def inFractionalSpace (p s : ℝ) (μ : Measure E) (f : E → ℝ) : Prop :=
  MemLp f (ENNReal.ofReal p) μ ∧ Integrable (sobolevDensity p s f) (μ.prod μ)

def fractionalNorm (p s : ℝ) (μ : Measure E) (f : E → ℝ) :=
  ((∫ x, |f x|^p ∂μ) + ∫ z, sobolevDensity p s f z ∂μ.prod μ)^p⁻¹

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem fractionalNormNonnegative (p s : ℝ) (μ : Measure E) (f : E → ℝ) :
    0 ≤ fractionalNorm p s μ f := by
  unfold fractionalNorm
  exact Real.rpow_nonneg (add_nonneg (integral_nonneg fun _ => by positivity)
    (integral_nonneg fun _ => by unfold sobolevDensity; positivity)) _

/-- The extension domain hypothesis in terms of representatives modulo
almost everywhere equality and the full norm in (8.2). -/
def extendsFractionalSpace (p s K : ℝ) (Ω : Set E) :=
  ∀ f : E → ℝ, inFractionalSpace p s (volume.restrict Ω) f →
    ∃ u : E → ℝ, u =ᵐ[volume.restrict Ω] f ∧ inFractionalSpace p s volume u ∧
      fractionalNorm p s volume u ≤ K * fractionalNorm p s (volume.restrict Ω) f

-- claim: F7-result-7@1
/-- Theorem 8.2, p. 55, equation (8.2), finite right-hand side. From the
extension-domain hypothesis obtain a representative and a simultaneous
bound on its supremum and Hölder seminorm with exponent s-n/p. Product
volume integrates the full Gagliardo density. The constant is independent
of the input. We use the whole-space extension to take all ball averages,
so the additional no-exterior-cusps hypothesis is unnecessary here. -/
theorem holderRepresentativeOn (Ω : Set E) (hp : 1 ≤ p) (hs : 0 < s)
    (hsp : (finrank ℝ E : ℝ) < s*p) {K : ℝ} (hK : 0 < K)
    (ext : extendsFractionalSpace p s K Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → ℝ, inFractionalSpace p s (volume.restrict Ω) f →
      ∃ v : E → ℝ, v =ᵐ[volume.restrict Ω] f ∧
        holderBudget v (s-(finrank ℝ E : ℝ)/p)
          (C * fractionalNorm p s (volume.restrict Ω) f) := by
  have hpp := zero_lt_one.trans_le hp
  have hβ := sub_pos.mpr ((div_lt_iff₀ hpp).mpr hsp)
  obtain ⟨C,hC,h⟩ := globalMorrey hp hs hβ
  refine ⟨C*K,mul_pos hC hK,?_⟩
  intro f hf
  obtain ⟨u,huf,hu,hu'⟩ := ext f hf
  let M := K * fractionalNorm p s (volume.restrict Ω) f
  have hm : 0 ≤ M := mul_nonneg hK.le (fractionalNormNonnegative _ _ _ _)
  have hn : 0 ≤ ∫ x, |u x|^p := integral_nonneg fun _ => by positivity
  have hg : 0 ≤ ∫ z, sobolevDensity p s u z ∂volume.prod volume :=
    integral_nonneg fun _ => by unfold sobolevDensity; positivity
  have hh := Real.rpow_le_rpow (fractionalNormNonnegative _ _ _ _) hu' hpp.le
  unfold fractionalNorm at hh
  rw [Real.rpow_inv_rpow (add_nonneg hn hg) hpp.ne'] at hh
  obtain ⟨v,hv,hb⟩ := h u M hm hu.1 hu.2
    ((le_add_of_nonneg_right hg).trans hh) ((le_add_of_nonneg_left hn).trans hh)
  rw [mul_assoc]
  exact ⟨v,(hv.filter_mono (ae_mono Measure.restrict_le_self)).trans huf,hb⟩

#print axioms holderRepresentativeOn


end NonLocalLib.Application.F7
