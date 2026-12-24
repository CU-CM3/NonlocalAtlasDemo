module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10SobolevApproximation
public import NonLocalLib.Application.C10MeasuresOpen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Application.C10.Average NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open scoped RealInnerProductSpace ContDiff NNReal CompactlySupported

noncomputable section

namespace NonLocalLib.Application.C10

namespace Derivative

open SignedRiesz

variable {n : ℕ} {s : ℝ} {E Ω : Set (Space n)}

/-- Smooth scalar tests supported inside the specified open region. -/
def supported (Ω : Set (Space n)) : Submodule ℝ C_c(Space n,ℝ) where
  carrier := {g | ContDiff ℝ ∞ g ∧ tsupport g ⊆ Ω}
  zero_mem' := ⟨contDiff_const,by simp⟩
  add_mem' := by
    rintro g h ⟨hg,sg⟩ ⟨hh,sh⟩
    refine ⟨hg.add hh,?_⟩
    exact (tsupport_add g h).trans (union_subset sg sh)
  smul_mem' := by
    rintro c g ⟨hg,sg⟩
    exact ⟨hg.const_smul c,(tsupport_smul_subset_right (fun _ => c) g).trans sg⟩

/-- First extend from the region to all compact scalar tests,
retaining a uniform bound. Signed Riesz then applies unchanged. -/
theorem signedRegion (L : supported Ω →ₗ[ℝ] ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ (u : supported Ω) (B : ℝ), 0 ≤ B → (∀ x, |u.val x| ≤ B) → L u ≤ M * B) :
    ∃ μ ν : Measure (Space n), IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      ∀ u : supported Ω, L u = (∫ x, u.val x ∂μ) - ∫ x, u.val x ∂ν := by
  let N := fun g : C_c(Space n,ℝ) => M * height (g,-g)
  have hscale (c : ℝ) (hc : 0 < c) (g : C_c(Space n,ℝ)) : N (c • g) = c * N g := by
    have h : (c • g,-(c • g)) = c • (g,-g) := by ext x <;> simp
    unfold N
    rw [h,scale _ _ hc]
    ring
  have hadd (g h : C_c(Space n,ℝ)) : N (g+h) ≤ N g + N h := by
    have he : (g+h,-(g+h)) = (g,-g)+(h,-h) := by simp [Prod.mk_add_mk,add_comm]
    unfold N
    rw [he,← mul_add]
    exact mul_le_mul_of_nonneg_left (subadditive _ _) hM
  have h (u : supported Ω) : L u ≤ N u.val := by
    apply hb _ _ (SignedRiesz.nonneg _)
    intro x
    exact abs_le.mpr ⟨neg_le.mpr (right (u.val,-u.val) x),left (u.val,-u.val) x⟩
  obtain ⟨F,he,hF⟩ := exists_extension_of_le_sublinear ⟨supported Ω,L⟩ N hscale hadd h
  have hbound (g : C_c(Space n,ℝ)) (B : ℝ) (_ : ContDiff ℝ ∞ g)
      (hB : 0 ≤ B) (hg : ∀ x, |g x| ≤ B) : F g ≤ M * B := by
    refine (hF g).trans (mul_le_mul_of_nonneg_left (heightLe _ hB ?_ ?_) hM)
    · exact fun x => (le_abs_self _).trans (hg x)
    · exact fun x => (neg_le_abs _).trans (hg x)
  obtain ⟨μ,ν,hμ,hν,h'⟩ := signed F M hM (fun g h _ _ => map_add F g h)
    (fun c g _ => map_smul F c g) hbound
  exact ⟨μ,ν,hμ,hν,fun u => (he u).symm.trans (h' u.val u.property.1)⟩

#print axioms signedRegion

variable {φ ψ : Space n → Space n}

theorem characteristicTest (hE : MeasurableSet E) (s : ℝ) (φ : Space n → Space n) :
    (∫ x, charField E x * div s φ x) = ∫ x in E, div s φ x := by
  rw [← integral_indicator hE]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ E <;> simp [charField,h]

/-- Integrability of the divergence on the entire ambient space
permits testing unbounded sets as well as finite-volume sets. -/
theorem characteristicAdd [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hE : MeasurableSet E) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hd' : ContDiff ℝ ∞ ψ) (hc' : HasCompactSupport ψ) :
    action s (charField E) (φ+ψ) =
      action s (charField E) φ + action s (charField E) ψ := by
  have hφ := (traceControl hs hs' hd hc (integrable_zero (Space n) ℝ volume)).1
  have hψ := (traceControl hs hs' hd' hc' (integrable_zero (Space n) ℝ volume)).1
  have he (x) : div s (φ + ψ) x = div s φ x + div s ψ x := by
    unfold div divergence
    rw [← integral_add (hφ x) (hψ x)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [trace, Pi.add_apply, add_sub_add_comm, inner_add_left]
  unfold action
  simp only [characteristicTest hE]
  simp only [he]
  rw [integral_add (divergenceBounds hs hs' hd hc).1.integrableOn
    (divergenceBounds hs hs' hd' hc').1.integrableOn]
  ring

theorem regionBound {f : Space n → ℝ} (hb : BddAbove (localTests s f Ω))
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hu : tsupport φ ⊆ Ω)
    {B : ℝ} (hp : 0 ≤ B) (hn : ∀ x, ‖φ x‖ ≤ B) :
    action s f φ ≤ sSup (localTests s f Ω) * B := by
  rcases hp.eq_or_lt with rfl|hp
  · have he : φ = 0 := funext fun x => norm_le_zero_iff.mp (hn x)
    rw [he,mul_zero]
    simp [action,div,divergence,trace]
  have ht : B⁻¹ * action s f φ ∈ localTests s f Ω := by
    refine ⟨(-B⁻¹) • φ,hd.const_smul (-B⁻¹),hc.smul_left (f:=fun _ => -B⁻¹),
      (tsupport_smul_subset_right (fun _ => -B⁻¹) φ).trans hu,?_,?_⟩
    · intro x
      rw [Pi.smul_apply,norm_smul,norm_neg,Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hn x) (by positivity : 0 ≤ B⁻¹)).trans_eq
        (inv_mul_cancel₀ hp.ne')
    · have h := actionScale (s:=s) (f:=f) (φ:=φ) (-B⁻¹)
      rw [neg_mul] at h
      exact (neg_injective h).symm
  rw [mul_comm,← inv_mul_le_iff₀ hp]
  exact le_csSup hb ht

theorem regionScalar [NeZero n] (hs : 0 < s) (hs' : s < 1) (hE : MeasurableSet E)
    (hb : BddAbove (localTests s (charField E) Ω)) (e : Space n) (he : ‖e‖ = 1) :
    ∃ μ ν : Measure (Space n), IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      ∀ u : Space n → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ Ω →
        action s (charField E) (fun x => u x • e) = (∫ x, u x ∂μ) - ∫ x, u x ∂ν := by
  let L : supported Ω →ₗ[ℝ] ℝ :=
    { toFun := fun u => action s (charField E) (fun x => u.val x • e)
      map_add' := by
        intro u v
        have h := characteristicAdd hs hs' hE (u.property.1.smul_const e)
          (u.val.hasCompactSupport.smul_right (f':=fun _ => e)) (v.property.1.smul_const e)
          (v.val.hasCompactSupport.smul_right (f':=fun _ => e))
        rw [← h]
        congr 1
        funext x
        simp [add_smul]
      map_smul' := by
        intro c u
        simp only [RingHom.id_apply,smul_eq_mul]
        rw [← actionScale]
        congr 1
        funext x
        simp [smul_smul] }
  have hbound (u : supported Ω) (B : ℝ) (hp : 0 ≤ B) (hB : ∀ x, |u.val x| ≤ B) :
      L u ≤ sSup (localTests s (charField E) Ω) * B := by
    apply regionBound hb (u.property.1.smul_const e)
      (u.val.hasCompactSupport.smul_right (f':=fun _ => e))
      ((tsupport_smul_subset_left u.val (fun _ => e)).trans u.property.2) hp
    intro x
    simpa only [norm_smul,Real.norm_eq_abs,he,mul_one] using hB x
  obtain ⟨μ,ν,hμ,hν,h⟩ := signedRegion L _ (le_csSup hb (localZero _ _ _)) hbound
  exact ⟨μ,ν,hμ,hν,fun u hu hc hΩ => h ⟨⟨⟨u,hu.continuous⟩,hc⟩,hu,hΩ⟩⟩

#print axioms regionScalar

theorem characteristicSum [NeZero n] (hs : 0 < s) (hs' : s < 1) (hE : MeasurableSet E)
    (u : Fin n → Space n → Space n)
    (hd : ∀ i, ContDiff ℝ ∞ (u i)) (hc : ∀ i, HasCompactSupport (u i))
    (J : Finset (Fin n)) :
    ContDiff ℝ ∞ (∑ i ∈ J, u i) ∧ HasCompactSupport (∑ i ∈ J, u i) ∧
    action s (charField E) (∑ i ∈ J, u i) = ∑ i ∈ J, action s (charField E) (u i) := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contDiff_const,by simp [HasCompactSupport],by simp [action,div,divergence,trace]⟩
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ⟨(hd i).add ih.1,(hc i).add ih.2.1,
      (characteristicAdd hs hs' hE (hd i) (hc i) ih.1 ih.2.1).trans (congrArg _ ih.2.2)⟩

/-- Distributional action on tests supported inside Ω. -/
def OnRegion (s : ℝ) (E Ω : Set (Space n))
    (ρ : Measure (Space n)) (v : Space n → Space n) : Prop :=
  Integrable v ρ ∧ ∀ φ : Space n → Space n, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω →
      (∫ x, charField E x * div s φ x) = -(∫ x, ⟪φ x,v x⟫ ∂ρ)

theorem regionRepresentation [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hE : MeasurableSet E) (hb : BddAbove (localTests s (charField E) Ω)) :
    ∃ ρ : Measure (Space n), IsFiniteMeasure ρ ∧ ∃ v, OnRegion s E Ω ρ v := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  choose μ ν hm hn ha using fun i => regionScalar hs hs' hE hb (b i)
    (b.orthonormal.1 i)
  let ρ := Measure.sum fun i => μ i + ν i
  have hρ : IsFiniteMeasure ρ := by unfold ρ; infer_instance
  have hμ (i) : μ i ≪ ρ :=
    Measure.absolutelyContinuous_sum_right i
      (Measure.absolutelyContinuous_of_le (le_add_of_nonneg_right bot_le))
  have hν (i) : ν i ≪ ρ :=
    Measure.absolutelyContinuous_sum_right i
      (Measure.absolutelyContinuous_of_le (le_add_of_nonneg_left bot_le))
  let w := fun i x => ((μ i).rnDeriv ρ x).toReal - ((ν i).rnDeriv ρ x).toReal
  let v := fun x => ∑ i, w i x • b i
  have hw (i) : Integrable (w i) ρ :=
    Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv
  refine ⟨ρ,hρ,v,integrable_finsetSum _ (fun i _ => (hw i).smul_const (b i)),?_⟩
  intro φ hd hc hu
  let p := fun i x => ⟪φ x,b i⟫
  have hd' (i) : ContDiff ℝ ∞ (p i) := hd.inner ℝ contDiff_const
  have hc' (i) : HasCompactSupport (p i) :=
    hc.comp_left (g:=fun v => ⟪v,b i⟫) (by simp)
  have hu' (i) : tsupport (p i) ⊆ Ω :=
    (tsupport_comp_subset (g:=fun v => ⟪v,b i⟫) (by simp) φ).trans hu
  let u := fun i x => p i x • b i
  have he : ∑ i, u i = φ := by
    funext x
    rw [Finset.sum_apply]
    simpa only [u,p,real_inner_comm (φ x)] using b.sum_repr' (φ x)
  have hsum := (characteristicSum hs hs' hE u (fun i => (hd' i).smul_const (b i))
    (fun i => (hc' i).smul_right (f':=fun _ => b i)) Finset.univ).2.2
  rw [he] at hsum
  have hRN (i) := differenceRN (hμ i) (hν i) (hd' i).continuous (hc' i)
  have hid : action s (charField E) φ = ∫ x, ⟪φ x,v x⟫ ∂ρ := by
    rw [hsum]
    simp only [v,inner_sum,real_inner_smul_right]
    rw [integral_finsetSum _ (fun i _ => (hRN i).1)]
    apply Finset.sum_congr rfl
    intro i _
    exact (ha i (p i) (hd' i) (hc' i) (hu' i)).trans (hRN i).2.symm
  exact (neg_eq_iff_eq_neg.mp hid)

#print axioms regionRepresentation

/-- A finite vector measure on Ω, encoded by extending by zero
to the ambient space. The polar field represents the action only
on smooth compact tests in Ω. -/
def RegionPolar (s : ℝ) (E Ω : Set (Space n)) (D : VectorMeasure (Space n) (Space n)) : Prop :=
  IsFiniteMeasure D.variation ∧ D.variation Ωᶜ = 0 ∧
    ∃ v, OnRegion s E Ω D.variation v ∧
      (∀ᵐ x ∂D.variation, ‖v x‖ = 1) ∧ D = D.variation.withDensityᵥ v

theorem restrictAction {ρ : Measure (Space n)} {v : Space n → Space n}
    (hv : OnRegion s E Ω ρ v) : OnRegion s E Ω (ρ.restrict Ω) v := by
  refine ⟨hv.1.integrableOn,?_⟩
  intro φ hd hc hu
  rw [hv.2 φ hd hc hu]
  congr 1
  apply Eq.symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (mt (@hu x) hx),inner_zero_left]

theorem buildRegion {ρ : Measure (Space n)} {v : Space n → Space n}
    (hΩ : IsOpen Ω) (hv : OnRegion s E Ω ρ v) :
    ∃ D, RegionPolar s E Ω D := by
  let u := fun x => ‖v x‖⁻¹ • v x
  let w := fun x => ‖v x‖ₑ
  let ρ' := ρ.restrict Ω
  let μ := ρ'.withDensity w
  have hr := restrictAction hv
  have hm : AEMeasurable w ρ' := hr.1.aemeasurable.eNorm
  have ht : ∀ᵐ x ∂ρ', w x < ⊤ := ae_of_all _ fun _ => eNorm_ne_top.lt_top
  have he : (fun x => (w x).toReal • u x) = v := funext fun x => normalize (v x)
  have hi : IsFiniteMeasure μ :=
    isFiniteMeasure_withDensity (hasFiniteIntegral_iff_eNorm.mp hr.1.hasFiniteIntegral).ne
  have hu : OnRegion s E Ω μ u := by
    constructor
    · unfold μ
      rw [integrable_withDensity_iff_integrable_smul₀' hm ht,he]
      exact hr.1
    intro φ hd hc hs
    unfold μ
    rw [hr.2 φ hd hc hs,integral_withDensity_eq_integral_toReal_smul₀ hm ht]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    rw [smul_eq_mul,← real_inner_smul_right,show (w x).toReal • u x = v x from normalize (v x)]
  have hn : ∀ᵐ x ∂μ, ‖u x‖ = 1 := by
    apply (ae_withDensity_iff' hm).mpr
    filter_upwards with x hx
    have hx' : v x ≠ 0 := mt eNorm_eq_zero.mpr hx
    rw [show u x = ‖v x‖⁻¹ • v x from rfl,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx')]
  have hmass : (μ.withDensityᵥ u).variation = μ := by
    rw [Measure.variation_withDensityᵥ hu.1]
    apply Eq.trans _ withDensity_one
    apply withDensity_congr_ae
    filter_upwards [hn] with x hx
    exact (ENNReal.ofReal_toReal eNorm_ne_top).symm.trans
      (by rw [toReal_eNorm,hx,ENNReal.ofReal_one]; rfl)
  refine ⟨μ.withDensityᵥ u,?_⟩
  unfold RegionPolar
  rw [hmass]
  refine ⟨hi,?_,u,hu,hn,rfl⟩
  apply withDensity_absolutelyContinuous
  simp [ρ',Measure.restrict_apply hΩ.measurableSet.compl]

#print axioms buildRegion

variable {U K : Set (Space n)} {μ : Measure (Space n)} {v : Space n → Space n}

/-- A regional identity is available only on tests supported in Ω.
The next estimates keep each testing field inside the smaller open U. -/
theorem regionUpper [IsFiniteMeasure μ] (hv : OnRegion s E Ω μ v)
    (hn : ∀ᵐ x ∂μ, ‖v x‖ = 1) (hu : IsOpen U) (hsub : U ⊆ Ω) :
    ∀ a ∈ localTests s (charField E) U, a ≤ μ.real U := by
  rintro a ⟨φ,hd,hc,hs,hb,rfl⟩
  rw [hv.2 φ hd hc (hs.trans hsub),← integral_neg]
  have he : (∫ x, U.indicator (fun _ => (1:ℝ)) x ∂μ) = μ.real U := by
    rw [integral_indicator hu.measurableSet]
    simp
  rw [← he]
  have hle : ∀ᵐ x ∂μ, ‖-⟪φ x, v x⟫‖ ≤ U.indicator (fun _ => (1:ℝ)) x := by
    filter_upwards [hn] with x hx
    by_cases h : x ∈ U
    · rw [indicator_of_mem h,norm_neg]
      simpa only [hx,mul_one] using (norm_inner_le_norm (φ x) (v x)).trans
        (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
    · have hz := image_eq_zero_of_notMem_tsupport (f:=φ) (mt (@hs x) h)
      simp [h,hz]
  have hi := (integrable_const (1:ℝ) (μ:=μ)).indicator hu.measurableSet
  exact integral_mono_ae (hi.mono' (hd.continuous.aestronglyMeasurable.inner hv.1.1).neg hle)
    hi (hle.mono fun x hx => (le_abs_self _).trans hx)

theorem regionCutoff [IsFiniteMeasure μ] (hv : OnRegion s E Ω μ v)
    (hn : ∀ᵐ x ∂μ, ‖v x‖ = 1) (hu : IsOpen U) (hsub : U ⊆ Ω)
    (χ : Space n → ℝ) (hd : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ U) (hb : ∀ x, χ x ∈ Icc 0 1) :
    (∫ x, χ x ∂μ) ≤ sSup (localTests s (charField E) U) := by
  obtain ⟨u,hd',hu',ha⟩ := unitApprox hv.1 hn
  have hχ (x) : ‖χ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hb x).1]
    exact (hb x).2
  let F := fun k x => χ x * ⟪u k x,v x⟫
  have hm (k) : AEStronglyMeasurable (F k) μ :=
    hd.continuous.aestronglyMeasurable.mul
      ((hd' k).continuous.aestronglyMeasurable.inner hv.1.aestronglyMeasurable)
  have h₁ (k) : ∀ᵐ x ∂μ, ‖F k x‖ ≤ 1 := by
    filter_upwards [hn] with x hx
    rw [show F k x = χ x * ⟪u k x,v x⟫ from rfl,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hχ x)).trans ?_
    apply (norm_inner_le_norm _ _).trans
    rw [hx,mul_one]
    exact hu' k x
  have ha' : ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 (χ x)) := by
    filter_upwards [ha,hn] with x hx hx'
    have ht := (hx.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=v x))).const_mul (χ x)
    simpa only [F,real_inner_self_eq_norm_sq,hx',one_pow,mul_one] using ht
  have hlim : Tendsto (fun k => ∫ x, F k x ∂μ) atTop (𝓝 (∫ x, χ x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) hm
      (integrable_const 1) h₁ ha'
  apply le_of_tendsto hlim
  filter_upwards with k
  apply le_csSup (show BddAbove (localTests s (charField E) U) from ⟨_,regionUpper hv hn hu hsub⟩)
  let φ := fun x => χ x • (-u k x)
  have hφ : ContDiff ℝ ∞ φ := hd.smul (hd' k).neg
  have hφ' : HasCompactSupport φ := hc.smul_right (f':=fun x => -u k x)
  refine ⟨φ,hφ,hφ',(tsupport_smul_subset_left χ (fun x => -u k x)).trans hs,?_,?_⟩
  · intro x
    rw [show φ x = χ x • (-u k x) from rfl,norm_smul,norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ x)).trans (hu' k x)
  · rw [hv.2 φ hφ hφ'
    ((tsupport_smul_subset_left χ (fun x => -u k x)).trans (hs.trans hsub)),← integral_neg]
    simp only [F,φ,real_inner_smul_left,inner_neg_left,mul_neg,neg_neg]

theorem regionLower [IsFiniteMeasure μ] (hv : OnRegion s E Ω μ v)
    (hn : ∀ᵐ x ∂μ, ‖v x‖ = 1) (hu : IsOpen U) (hsub : U ⊆ Ω) (hk : IsCompact K) (hku : K ⊆ U) :
    μ.real K ≤ sSup (localTests s (charField E) U) := by
  obtain ⟨V,hV,h'K,h'U,hc⟩ := exists_open_between_and_isCompact_closure hk hu hku
  obtain ⟨χ,hd,hb,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤) hV hk.isClosed h'K
  have hχ : tsupport χ = closure V := by rw [tsupport,hs]
  have hχ' : HasCompactSupport χ := by unfold HasCompactSupport; rw [hχ]; exact hc
  have hb' (x) : χ x ∈ Icc 0 1 := hb (mem_range_self x)
  refine le_trans ?_ (regionCutoff hv hn hu hsub χ hd hχ' (by rw [hχ]; exact h'U) hb')
  have h₀ : (∫ x, K.indicator (fun _ => (1:ℝ)) x ∂μ) = μ.real K := by
    rw [integral_indicator hk.measurableSet]
    simp
  rw [← h₀]
  refine integral_mono ((integrable_const _).indicator hk.measurableSet)
    (hd.continuous.integrable_of_hasCompactSupport hχ') ?_
  intro x
  by_cases h : x ∈ K
  · rw [indicator_of_mem h,(he x).mp h]
  · rw [indicator_of_notMem h]
    exact (hb' x).1

theorem regionMass {D : VectorMeasure (Space n) (Space n)}
    (hD : RegionPolar s E Ω D) (hu : IsOpen U) (hsub : U ⊆ Ω) :
    BddAbove (localTests s (charField E) U) ∧ sSup (localTests s (charField E) U) = D.variation.real U := by
  obtain ⟨hi,_,v,hv,hn,_⟩ := hD
  have hB : BddAbove (localTests s (charField E) U) := ⟨_,regionUpper hv hn hu hsub⟩
  have h₀ := localZero s (charField E) U
  refine ⟨hB,le_antisymm (csSup_le ⟨_,h₀⟩ (regionUpper hv hn hu hsub)) ?_⟩
  have hle : D.variation U ≤ ENNReal.ofReal (sSup (localTests s (charField E) U)) := by
    rw [hu.measure_eq_iSup_isCompact]
    refine iSup_le fun K => iSup_le fun hku => iSup_le fun hk => ?_
    have hk' := regionLower hv hn hu hsub hk hku
    exact (ENNReal.ofReal_toReal (measure_ne_top D.variation K)).symm.trans_le
      (ENNReal.ofReal_le_ofReal hk')
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (le_csSup hB h₀))

#print axioms regionMass

/-- Perimeter test values of Definition 4.1. -/
def perimeterTests (s : ℝ) (E U : Set (Space n)) : Set ℝ :=
  {a | ∃ φ : Space n → Space n, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    tsupport φ ⊆ U ∧ (∀ x, ‖φ x‖ ≤ 1) ∧ a = ∫ x in E, div s φ x}

theorem setValues (hE : MeasurableSet E) (s : ℝ) (U : Set (Space n)) :
    perimeterTests s E U = localTests s (charField E) U := by
  simp only [perimeterTests,localTests,characteristicTest hE]

-- claim: C10-t4-2@1
/-- Theorem 4.2, (4.1) and (4.2). For a measurable set of arbitrary
volume and any open region, bounded fractional perimeter tests are
equivalent to a finite vector Radon derivative on that region. The
measure is extended by zero outside the region. Its polar formula
uses the integral over E, and its variation is identified on every
open subset of the region. -/
theorem gaussGreen [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hE : MeasurableSet E) (hΩ : IsOpen Ω) :
    (BddAbove (perimeterTests s E Ω) ↔ ∃ D, RegionPolar s E Ω D) ∧
    ∀ D, RegionPolar s E Ω D → D.variation.Regular ∧
      (∃ v, D = D.variation.withDensityᵥ v ∧ Integrable v D.variation ∧
        (∀ᵐ x ∂D.variation, ‖v x‖ = 1) ∧
        ∀ φ : Space n → Space n, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          (∫ x in E, div s φ x) = -(∫ x in Ω, ⟪φ x,v x⟫ ∂D.variation)) ∧
      ∀ U : Set (Space n), IsOpen U → U ⊆ Ω →
        BddAbove (perimeterTests s E U) ∧ sSup (perimeterTests s E U) = D.variation.real U := by
  simp only [setValues hE]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro hb
    obtain ⟨ρ,_,v,hv⟩ := regionRepresentation hs hs' hE hb
    exact buildRegion hΩ hv
  · rintro ⟨D,hD⟩
    exact (regionMass hD hΩ (Subset.refl Ω)).1
  · intro D hD
    have : IsFiniteMeasure D.variation := hD.1
    refine ⟨inferInstance,?_,fun _ hu hsub => regionMass hD hu hsub⟩
    obtain ⟨_,_,v,hv,hn,he⟩ := hD
    refine ⟨v,he,hv.1,hn,?_⟩
    intro φ hd hc hφ
    rw [← characteristicTest hE]
    exact (restrictAction hv).2 φ hd hc hφ

#print axioms gaussGreen

end Derivative

end NonLocalLib.Application.C10
