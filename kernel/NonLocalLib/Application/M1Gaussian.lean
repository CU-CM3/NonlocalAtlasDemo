module

public import NonLocalLib.Application.M1Spectrum
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.PiL2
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
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.M1.GaussianLimit

/-!
# M1 · Gaussian consistency on a periodic cell

The full periodization of (5.1) acts on the periodic extension by the
whole-space integral. In standard-normal coordinates the displacement
is δ z / √2 and the mass is 4/δ². The covariance identity gives the
trace of the second derivative. The time-dependent equation and finite
cutoffs are outside this consistency statement.
-/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} {M : ℝ}

local notation "γ" => stdGaussian E

def kernel (δ : ℝ) (f : E → ℝ) (x : E) :=
  4/δ^2 * ∫ z, (f x - f (x+(δ/Real.sqrt 2) • z)) ∂γ

private theorem secondMoment : Integrable (fun z : E => ‖z‖^2) γ :=
  (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp
    IsGaussian.memLp_two_id

private theorem mixed (v : E) (L : StrongDual ℝ E) :
    (∫ z, ⟪v,z⟫*L z ∂γ) = L v := by
  let w := (InnerProductSpace.toDual ℝ E).symm L
  have e : covarianceBilin γ v w = ⟪v,w⟫ := by
    rw [covarianceBilin_stdGaussian]
    rfl
  rw [covarianceBilin_apply IsGaussian.memLp_two_id] at e
  rw [real_inner_comm w v] at e
  simpa only [id_eq, integral_id_stdGaussian, sub_zero, w,
    InnerProductSpace.toDual_symm_apply] using e

private theorem mixedInt (v : E) (L : StrongDual ℝ E) :
    Integrable (fun z => ⟪v,z⟫*L z) γ := by
  have c : Continuous (fun z => ⟪v,z⟫*L z) :=
    (continuous_const.inner continuous_id).mul L.continuous
  apply (secondMoment.const_mul (‖v‖*‖L‖)).mono' c.aestronglyMeasurable
  refine .of_forall fun z => ?_
  rw [norm_mul]
  exact (mul_le_mul (norm_inner_le_norm (𝕜:=ℝ) v z) (L.le_opNorm z)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

private theorem trace (f : E → ℝ) (x : E) :
    (∫ z, (fderiv ℝ (fderiv ℝ f) x) z z ∂γ) =
      Laplacian.laplacian f x := by
  let b := stdOrthonormalBasis ℝ E
  let H := fderiv ℝ (fderiv ℝ f) x
  have e (z : E) : H z z = ∑ i, ⟪b i,z⟫ * H (b i) z := by
    calc
      H z z = H (∑ i, ⟪b i,z⟫ • b i) z := by rw [b.sum_repr']
      _ = _ := by
        let L := (ContinuousLinearMap.apply ℝ ℝ z).comp H
        change L (∑ i, ⟪b i,z⟫ • b i) = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  change (∫ z, H z z ∂γ) = _
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => mixedInt (b i) (H (b i))),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  simp only [mixed,H,iteratedFDeriv_two_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one]

def remainder (x z : E) (f : E → ℝ) (t : ℝ) :=
  f x - f (x+t • z) + t * fderiv ℝ f x z

def divided (f : E → ℝ) (x : E) (t : ℝ) (z : E) :=
  2*remainder x z f t/t^2

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem along {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : E → V} (hg : Differentiable ℝ g) (x z : E) (r : ℝ) :
    HasDerivAt (fun t : ℝ => g (x+t • z)) (fderiv ℝ g (x+r • z) z) r := by
  have h : HasDerivAt (fun t : ℝ => x+t • z) z r := by
    simpa using! ((hasDerivAt_id' r).smul_const z).const_add x
  exact (hg (x+r • z)).hasFDerivAt.comp_hasDerivAt r h

def velocity (f : E → ℝ) (x z : E) (r : ℝ) :=
  fderiv ℝ f x z - fderiv ℝ f (x+r • z) z

def acceleration (f : E → ℝ) (x z : E) (r : ℝ) :=
  -(fderiv ℝ (fderiv ℝ f) (x+r • z) z z)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem derivatives (hf : ContDiff ℝ 2 f) (x z : E) (r : ℝ) :
    HasDerivAt (remainder x z f) (velocity f x z r) r ∧
    HasDerivAt (velocity f x z) (acceleration f x z r) r := by
  have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  constructor
  · have d := (along (hf.differentiable (by norm_num)) x z r).const_sub (f x)
    have e : HasDerivAt (fun t => t*fderiv ℝ f x z) (fderiv ℝ f x z) r := by
      simpa using (hasDerivAt_id' r).mul_const (fderiv ℝ f x z)
    simpa only [velocity,sub_eq_add_neg,add_comm] using! d.add e
  have j := along (h.differentiable_one) x z r
  simpa only [acceleration,map_zero,add_zero] using!
    (j.clm_apply (hasDerivAt_const r z)).const_sub (fderiv ℝ f x z)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem pointwise (hf : ContDiff ℝ 2 f) (x z : E) :
    Tendsto (fun t => divided f x t z) (𝓝[>] (0:ℝ)) (𝓝 (-(fderiv ℝ (fderiv ℝ f) x z z))) := by
  have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have c : Continuous (acceleration f x z) := by
    have a := h.continuous_fderiv one_ne_zero
    have q : Continuous (fun t : ℝ => x+t • z) := continuous_const.add
      (continuous_id.smul continuous_const)
    exact (((a.comp q).clm_apply continuous_const).clm_apply continuous_const).neg
  have j := derivatives hf x z
  have d : Tendsto (fun t => velocity f x z t / t) (𝓝[>] (0:ℝ))
      (𝓝 (acceleration f x z 0)) := by
    refine HasDerivAt.lhopital_zero_right_on_Ico (f' := acceleration f x z) (g' := fun _ => 1)
      zero_lt_one (fun t _ => (j t).2) (fun t _ => hasDerivAt_id' t)
      (fun t _ => (j t).2.continuousAt.continuousWithinAt) continuousOn_id
      (fun _ _ => one_ne_zero) (by simp [velocity]) rfl ?_
    simp only [div_one]
    exact (c.continuousAt.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  have e : Tendsto (fun t => 2*velocity f x z t / (2*t)) (𝓝[>] (0:ℝ))
      (𝓝 (-(fderiv ℝ (fderiv ℝ f) x z z))) := by
    simpa only [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),acceleration,
      zero_smul,add_zero] using d
  refine HasDerivAt.lhopital_zero_right_on_Ico (f := fun t => 2*remainder x z f t)
    (g := fun t => t^2) zero_lt_one (fun t _ => (j t).1.const_mul 2) ?_ ?_
    (continuousOn_id.pow 2) (fun t ht => mul_ne_zero (by norm_num) ht.1.ne')
    (by simp [remainder]) (by norm_num) e
  · intro t _
    simpa using! (hasDerivAt_id' t).pow 2
  intro t _
  exact ((j t).1.const_mul 2).continuousAt.continuousWithinAt

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem dominate (hf : ContDiff ℝ 2 f)
    (mp : 0 ≤ M) (bound : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M)
    (x z : E) {t : ℝ} (ht : 0 < t) :
    ‖divided f x t z‖ ≤ 2*M*‖z‖^2 := by
  have j := derivatives hf x z
  have b (r : ℝ) : ‖acceleration f x z r‖ ≤ M * ‖z‖^2 := by
    let H := fderiv ℝ (fderiv ℝ f) (x+r • z)
    rw [acceleration,norm_neg]
    exact ((H z).le_opNorm z).trans ((mul_le_mul_of_nonneg_right
      ((H.le_opNorm z).trans (mul_le_mul_of_nonneg_right (bound _) (norm_nonneg _)))
      (norm_nonneg _)).trans_eq (by ring))
  have c (s : ℝ) (hs : s ∈ Ico 0 t) : ‖velocity f x z s‖ ≤ M * ‖z‖^2 * t := by
    have q := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun r _ => (j r).2.hasDerivWithinAt (s := Icc 0 t))
      (fun r _ => b r) s (Ico_subset_Icc_self hs)
    have h : velocity f x z 0 = 0 := by simp [velocity]
    rw [h,sub_zero,sub_zero] at q
    exact q.trans (mul_le_mul_of_nonneg_left hs.2.le (by positivity))
  have q := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun r _ => (j r).1.hasDerivWithinAt (s := Icc 0 t))
    c t (right_mem_Icc.mpr ht.le)
  have h : remainder x z f 0 = 0 := by simp [remainder]
  rw [h,sub_zero,sub_zero] at q
  rw [divided,norm_div,norm_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2),
    Real.norm_eq_abs (t^2), abs_of_pos (sq_pos_of_pos ht),
    div_le_iff₀ (sq_pos_of_pos ht)]
  exact (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- Every point has a representative in a common compact cell under
translation by a period of the function. -/
def CellPeriodic (f : E → ℝ) :=
  ∃ S : Set E, IsCompact S ∧ ∀ x, ∃ a, x+a ∈ S ∧ ∀ y, f (y+a) = f y

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem globalBounds (hf : ContDiff ℝ 2 f) (period : CellPeriodic f) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x, ‖f x‖ ≤ M) ∧ (∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) := by
  obtain ⟨S,c,h⟩ := period
  have a : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨A,m⟩ := c.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨B,n⟩ := c.exists_bound_of_continuousOn (a.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max 0 (max A B),le_max_left _ _,?_,?_⟩
  · intro x
    obtain ⟨t,p,q⟩ := h x
    rw [← q x]
    exact (m _ p).trans ((le_max_left _ _).trans (le_max_right _ _))
  intro x
  obtain ⟨t,p,q⟩ := h x
  have j (y : E) : fderiv ℝ f (y+t) = fderiv ℝ f y := by
    rw [← fderiv_comp_add_right,show (fun z => f (z+t)) = f from funext q]
  have k := n _ p
  rw [← fderiv_comp_add_right,show (fun z => fderiv ℝ f (z+t)) = fderiv ℝ f from funext j] at k
  exact k.trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem weightedIdentity (hf : ContDiff ℝ 2 f) (bounded : ∀ x, ‖f x‖ ≤ M)
    (x : E) {δ : ℝ} (hd : 0 < δ) :
    kernel δ f x = ∫ z, divided f x (δ/Real.sqrt 2) z ∂γ := by
  let t := δ/Real.sqrt 2
  let p (z : E) := f x - f (x+t • z)
  let L := fderiv ℝ f x
  have c : Continuous (fun z : E => f (x+t • z)) :=
    hf.continuous.comp (continuous_const.add (continuous_const.smul continuous_id))
  have i : Integrable p γ := (integrable_const (f x)).sub
    (Integrable.of_bound c.aestronglyMeasurable M (.of_forall fun z => bounded _))
  have j : Integrable (fun z => t * L z) γ :=
    (L.integrable_comp IsGaussian.integrable_id).const_mul t
  have h : (∫ z, L z ∂γ) = 0 := integral_strongDual_stdGaussian L
  change 4/δ^2 * (∫ z, p z ∂γ) =
    ∫ z, 2*(p z + t*L z)/t^2 ∂γ
  rw [integral_div,integral_const_mul,integral_add i j,integral_const_mul,h,
    mul_zero,add_zero]
  unfold t
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  ring

-- claim: M1-result-5@1
/-- Proposition 5.1, for a C² periodic function. We use full
periodization, equivalently integrating its periodic extension over
the entire Gaussian in standard coordinates. -/
theorem localLimit (hf : ContDiff ℝ 2 f) (period : CellPeriodic f) (x : E) :
    Tendsto (fun δ => kernel δ f x) (𝓝[>] (0:ℝ)) (𝓝 (-(Laplacian.laplacian f x))) := by
  obtain ⟨M,mp,b,h⟩ := globalBounds hf period
  have lim : Tendsto (fun t => ∫ z, divided f x t z ∂γ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z, -(fderiv ℝ (fderiv ℝ f) x z z) ∂γ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => 2*M*‖z‖^2)
      ?_ ?_ (secondMoment.const_mul _) (.of_forall (pointwise hf x))
    · refine .of_forall fun t => ?_
      have c : Continuous (divided f x t) := by
        have p := hf.continuous
        unfold divided remainder
        fun_prop
      exact c.aestronglyMeasurable
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact .of_forall fun z => dominate hf mp h x z ht
  rw [integral_neg,trace] at lim
  have d : Tendsto (fun δ : ℝ => δ/Real.sqrt 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((continuous_id.div_const (Real.sqrt 2)).continuousWithinAt
        (x := (0:ℝ)) (s := Ioi (0:ℝ))).tendsto
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact div_pos hδ (by positivity)
  refine (lim.comp d).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (weightedIdentity hf b x hδ).symm

#print axioms localLimit

end NonLocalLib.Application.M1.GaussianLimit

end
