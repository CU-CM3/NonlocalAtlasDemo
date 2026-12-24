module

public import NonLocalLib.Application.N18
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Ring.Units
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
open Set MeasureTheory Filter Topology NonLocalLib.Kernel.Resolvent
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.N18.CompactPair

/-!
# N18 · From a compact dense embedding to the Bochner formula

Write J for the inclusion of H¹ into H⁰. The dual load associated to x
is represented by J* x. Both resolvents are obtained from coercive
operators on H¹. Their operator-valued integrals are compared on the
dense span of the eigenvectors of J J*.
-/

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : V →L[ℝ] H)

def star := ContinuousLinearMap.adjoint J
def solution := J.comp (star J)

def lhs (a b : ℝ) : V →L[ℝ] V :=
  a • ((star J).comp J) + b • (1 : V →L[ℝ] V)

def solve (a b : ℝ) := (Ring.inverse (lhs J a b)).comp (star J)
def response (a b : ℝ) := J.comp (solve J a b)
def first (t : ℝ) := response J 1 (t^2)
def second (t : ℝ) := response J (t^2) 1

theorem test (a b : ℝ) (v w : V) :
    ⟪lhs J a b v,w⟫ = a*⟪J v,J w⟫ + b*⟪v,w⟫ := by
  change ⟪a • star J (J v) + b • v,w⟫ = _
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    star, ContinuousLinearMap.adjoint_inner_left]

theorem unit {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : IsUnit (lhs J a b) := by
  let B := (innerSL ℝ).comp (lhs J a b)
  have co : IsCoercive B := by
    refine ⟨b,hb,fun v => ?_⟩
    rw [mul_assoc, ← sq]
    change b * ‖v‖^2 ≤ ⟪lhs J a b v,v⟫
    rw [test, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_left (by positivity)
  have e : co.continuousLinearEquivOfBilin.toContinuousLinearMap = lhs J a b := by
    ext v
    exact ext_inner_right ℝ fun w => co.continuousLinearEquivOfBilin_apply v w
  exact ⟨co.continuousLinearEquivOfBilin.toUnit,e⟩

theorem weak {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (x : H) (w : V) :
    a*⟪response J a b x,J w⟫ + b*⟪solve J a b x,w⟫ = ⟪x,J w⟫ := by
  have e : lhs J a b (solve J a b x) = star J x := by
    change ((lhs J a b * Ring.inverse (lhs J a b)) : V →L[ℝ] V) (star J x) = _
    rw [Ring.mul_inverse_cancel _ (unit J ha hb)]
    rfl
  change a*⟪J (solve J a b x),J w⟫ + b*⟪solve J a b x,w⟫ = _
  rw [← test, e, star, ContinuousLinearMap.adjoint_inner_left]

private theorem firstBound (t : ℝ) (ht : 0 < t) : ‖first J t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have e := weak J zero_le_one (pow_pos ht 2) x (solve J 1 (t^2) x)
  change 1*⟪first J t x,first J t x⟫ + _ = ⟪x,first J t x⟫ at e
  rw [one_mul,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
  have b := real_inner_le_norm x (first J t x)
  rw [one_mul]
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) ((norm_nonneg x).trans_lt h),
    mul_nonneg (sq_nonneg t) (sq_nonneg ‖solve J 1 (t^2) x‖)]

private theorem stability {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    ‖response J a b‖ ≤ ‖J‖^2 / b := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  let v := solve J a b x
  have e := weak J ha hb x v
  change a*⟪J v,J v⟫+b*⟪v,v⟫ = ⟪x,J v⟫ at e
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
  have g := (real_inner_le_norm x (J v)).trans
    (mul_le_mul_of_nonneg_left (J.le_opNorm v) (norm_nonneg _))
  have q : b*‖v‖ ≤ ‖J‖*‖x‖ := by
    by_contra! h
    have p : 0 < ‖v‖ := pos_of_mul_pos_right
      ((mul_nonneg (norm_nonneg _) (norm_nonneg x)).trans_lt h) hb.le
    nlinarith [mul_lt_mul_of_pos_right h p, mul_nonneg ha (sq_nonneg ‖J v‖)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  refine (mul_le_mul_of_nonneg_right (J.le_opNorm v) hb.le).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left q (norm_nonneg J)]

private theorem measurable {a b : ℝ → ℝ} (ma : Continuous a) (mb : Continuous b)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, t ≠ 0 → 0 < b t) :
    StronglyMeasurable (fun t => response J (a t) (b t)) := by
  refine stronglyMeasurable_of_restrict_of_restrict_compl (measurableSet_singleton (0:ℝ))
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_singleton _ _)).stronglyMeasurable ?_
  suffices ContinuousOn (fun t => response J (a t) (b t)) ({0}ᶜ : Set ℝ) from
    (continuousOn_iff_continuous_domRestrict.mp this).stronglyMeasurable
  intro t ht
  have c : Continuous (fun t => lhs J (a t) (b t)) :=
    (ma.smul continuous_const).add (mb.smul continuous_const)
  have d : ContinuousAt Ring.inverse (lhs J (a t) (b t)) := by
    obtain ⟨u,hu⟩ := unit J (ha t) (hb t ht)
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  have e : ContinuousAt (fun t => Ring.inverse (lhs J (a t) (b t))) t :=
    d.comp (f := fun t => lhs J (a t) (b t)) c.continuousAt
  exact (continuousAt_const.clm_comp (e.clm_comp continuousAt_const)).continuousWithinAt

private theorem eigen {x : H} {μ : ℝ} (h : solution J x = μ • x) (hm : 0 < μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    response J a b x = (μ/(a*μ+b)) • x := by
  have e : lhs J a b (star J x) = (a*μ+b) • star J x := by
    change a • star J (solution J x) + b • star J x = _
    rw [h, map_smul, ← mul_smul, add_smul]
  have g : solve J a b x = (a*μ+b)⁻¹ • star J x := by
    have u := unit J ha hb
    apply (ContinuousLinearMap.isUnit_iff_bijective.mp u).injective
    rw [map_smul, e, inv_smul_smul₀ (by positivity : a*μ+b ≠ 0)]
    change ((lhs J a b * Ring.inverse (lhs J a b)) : V →L[ℝ] V) (star J x) = _
    rw [Ring.mul_inverse_cancel _ u]
    rfl
  change J (solve J a b x) = _
  rw [g, map_smul]
  change (a*μ+b)⁻¹ • solution J x = _
  rw [h, ← mul_smul, div_eq_inv_mul]

private theorem positive (hJ : DenseRange J) {x : H} (hx : x ≠ 0) {μ : ℝ}
    (he : solution J x = μ • x) : 0 < μ := by
  have h : star J x ≠ 0 := by
    intro h
    have eq : (fun y : H => ⟪x,y⟫) = fun _ => (0:ℝ) := by
      apply hJ.equalizer (continuous_const.inner continuous_id) continuous_const
      funext v
      change ⟪x,J v⟫ = 0
      rw [← ContinuousLinearMap.adjoint_inner_left]
      change ⟪star J x,v⟫ = 0
      rw [h, inner_zero_left]
    have q : ⟪x,x⟫ = 0 := congrFun eq x
    rw [real_inner_self_eq_norm_sq] at q
    exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)).ne' q
  have e : ‖star J x‖^2 = μ*‖x‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    rw [star, ContinuousLinearMap.adjoint_inner_left]
    change ⟪x,solution J x⟫ = _
    rw [he,real_inner_smul_right]
  exact pos_of_mul_pos_left
    ((sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)).trans_eq e) (sq_nonneg _)

def Modes := {q : ℝ × H // solution J q.2 = q.1 • q.2 ∧ q.2 ≠ 0}
def vector (i : Modes J) := i.val.2
def value (i : Modes J) := i.val.1

theorem total (compact : IsCompactOperator J) :
    Dense (Submodule.span ℝ (Set.range (vector J)) : Set H) := by
  have c : IsCompactOperator (solution J) := compact.comp_clm (star J)
  have s : (solution J).IsSymmetric := by
    intro x y
    change ⟪J (star J x),y⟫ = ⟪x,J (star J y)⟫
    rw [← ContinuousLinearMap.adjoint_inner_right J, ← ContinuousLinearMap.adjoint_inner_left J]
    rfl
  let S := ⨆ μ, Module.End.eigenspace ((solution J) : Module.End ℝ H) μ
  have e : Sᗮ = ⊥ :=
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot c s
  have h : S ≤ Submodule.span ℝ (Set.range (vector J)) := by
    refine iSup_le fun μ x hx => ?_
    by_cases hx₀ : x = 0
    · exact hx₀ ▸ Submodule.zero_mem _
    exact Submodule.subset_span ⟨⟨(μ,x),Module.End.mem_eigenspace_iff.mp hx,hx₀⟩,rfl⟩
  have d : Dense (S : Set H) := by
    have h' : S.topologicalClosure = ⊤ := by
      rw [← S.orthogonal_orthogonal_eq_closure,e,Submodule.bot_orthogonal_eq_top]
    exact dense_iff_closure_eq.mpr
      (show (S.topologicalClosure : Set H) = Set.univ by rw [h']; rfl)
  exact d.mono h

private def betaDensity (β u : ℝ) := u^(β-1) * (1-u)^(-β)

private theorem reflection {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) 1) :
    (∫ u in Ioo 0 1, betaDensity β u) = Real.pi / Real.sin (Real.pi*β) := by
  apply Complex.ofReal_inj.mp
  rw [← integral_complex_ofReal, Complex.ofReal_div, Complex.ofReal_sin,
    Complex.ofReal_mul, ← Complex.Gamma_mul_Gamma_one_sub]
  rw [Complex.Gamma_mul_Gamma_eq_betaIntegral (by simpa using hβ.1)
    (by simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; exact sub_pos.mpr hβ.2),
    show (β:ℂ)+(1-β) = 1 by ring, Complex.Gamma_one, one_mul, Complex.betaIntegral,
    intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_congr_fun measurableSet_Ioo ?_).trans (setIntegral_congr_set Ioo_ae_eq_Ioc)
  intro u hu
  dsimp only [betaDensity]
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hu.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hu.2.le)]
  simp only [Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_one,sub_sub_cancel_left]

private def ratio (t : ℝ) := t^2 / (1+t^2)

private theorem image : ratio '' Ioi 0 = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    change 0 < t at ht
    unfold ratio
    exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  intro hx
  have h := hx.1
  have h' := sub_pos.mpr hx.2
  refine ⟨Real.sqrt (x/(1-x)), Real.sqrt_pos.mpr (by positivity), ?_⟩
  rw [ratio,Real.sq_sqrt (by positivity),div_eq_iff (by positivity)]
  field_simp
  ring

private theorem inject : InjOn ratio (Ioi 0) := by
  intro x hx y hy e
  unfold ratio at e
  rw [div_eq_div_iff (by positivity) (by positivity)] at e
  exact (sq_eq_sq₀ (le_of_lt hx) (le_of_lt hy)).mp (by linarith)

private theorem density {t : ℝ} (ht : 0 < t) (β : ℝ) :
    |2*t/(1+t^2)^2| • betaDensity β (ratio t) = 2*weighted β (scalar 1) t := by
  have h : 1-ratio t = 1/(1+t^2) := by unfold ratio; field_simp; ring
  have hp : 0 < 1+t^2 := by positivity
  have q : (t^2)^(β-1) = t^(2*(β-1)) := by
    simpa using (Real.rpow_natCast_mul ht.le 2 (β-1)).symm
  have l : t * t^(2*(β-1)) = t^(2*β-1) := by
    rw [show (2*β-1) = 1+2*(β-1) by ring, Real.rpow_add ht, Real.rpow_one]
  have r : (1+t^2)^(β-1) * (1+t^2)^(-β) = (1+t^2)⁻¹ := by
    rw [← Real.rpow_add hp, show β-1 + -β = -1 by ring, Real.rpow_neg_one]
  unfold betaDensity
  rw [h,ratio,Real.div_rpow (sq_nonneg _) hp.le,
    Real.div_rpow zero_le_one hp.le,Real.one_rpow,q,smul_eq_mul,abs_of_pos (by positivity)]
  unfold weighted scalar
  rw [smul_eq_mul, ← l]
  calc
    _ = 2*t*t^(2*(β-1)) / ((1+t^2)^2 * ((1+t^2)^(β-1)*(1+t^2)^(-β))) := by
      simp only [div_eq_mul_inv,mul_inv]
      ring
    _ = _ := by rw [r]; field_simp

theorem normalize {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) 1) :
    constant β = Real.pi / (2*Real.sin (Real.pi*β)) := by
  have der (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt ratio (2*t/(1+t^2)^2) (Ioi 0) t := by
    have h : HasDerivAt (fun y : ℝ => y^2) (2*t) t := by
      simpa using! (hasDerivAt_id' t).pow 2
    have e := h.div (h.const_add 1) (by change 1 + t^2 ≠ 0; positivity)
    rw [show 2*t/(1+t^2)^2 = (2*t*(1+t^2)-t^2*(2*t))/(1+t^2)^2 by ring]
    exact e.hasDerivWithinAt
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi der inject (betaDensity β)
  rw [image,reflection hβ] at h
  have i : Real.pi / Real.sin (Real.pi*β) = 2*constant β := by
    refine h.trans ?_
    rw [constant, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => density ht β)
  rw [show Real.pi / (2 * Real.sin (Real.pi * β)) =
    (Real.pi / Real.sin (Real.pi * β)) / 2 by ring, i]
  ring

-- claim: N18-t2-1@1
/-- Theorem 2.1. The fractional solution operator is specified by the
spectral convention on p. 6. Its values on the solution eigenvectors
determine it uniquely by totality. Both resolvents solve the variational
problems for the inclusion J. The normalization is the integral in (12). -/
theorem bochner (compact : IsCompactOperator J) (dense : DenseRange J)
    {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) (Tβ : H →L[ℝ] H)
    (spectral : ∀ (x : H) (μ : ℝ), 0 < μ → solution J x = μ • x → Tβ x = μ^β • x) :
    (∀ t > 0, ∀ (x : H) (w : V),
      ⟪first J t x,J w⟫ + t^2*⟪solve J 1 (t^2) x,w⟫ = ⟪x,J w⟫ ∧
      t^2*⟪second J t x,J w⟫ + ⟪solve J (t^2) 1 x,w⟫ = ⟪x,J w⟫) ∧
    constant β = Real.pi / (2*Real.sin (Real.pi*β)) ∧
    0 < constant β ∧
    IntegrableOn (weighted β (first J)) (Ioi 0) ∧
    IntegrableOn (weighted (1 - β) (second J)) (Ioc 0 1) ∧
    (constant β)⁻¹ • (∫ t in Ioi 0, weighted β (first J) t) = Tβ ∧
    (constant β)⁻¹ • ((∫ t in Ioc 0 1, weighted β (first J) t) +
      ∫ t in Ioc 0 1, weighted (1-β) (second J) t) = Tβ := by
  constructor
  · intro t ht x w
    exact ⟨by simpa only [one_mul,first] using weak J zero_le_one (pow_pos ht 2) x w,
      by simpa only [one_mul,second] using weak J (sq_nonneg t) zero_lt_one x w⟩
  have hm (i : Modes J) : 0 < value J i := positive J dense i.property.2 i.property.1
  have h : Diagonal (vector J) (value J) β (first J) (second J) Tβ := by
    refine ⟨total J compact, hm, ?_, ?_, fun i => spectral _ _ (hm i) i.property.1⟩
    · intro i t ht
      simpa only [scalar,first,one_mul,value,vector] using eigen J i.property.1 (hm i) zero_le_one (pow_pos ht 2)
    intro i t ht
    simpa only [second,add_comm,value,vector] using eigen J i.property.1 (hm i) (sq_nonneg t) zero_lt_one
  refine ⟨normalize hβ, ?_⟩
  refine fractionalInverse (C := max 1 (‖J‖^2)) hβ h ?_ ?_ ?_ ?_ ?_
  · exact measurable J continuous_const (continuous_id.pow 2) (fun _ => zero_le_one)
      (fun t ht => sq_pos_of_ne_zero ht)
  · exact measurable J (continuous_id.pow 2) continuous_const (fun t => sq_nonneg t)
      (fun _ _ => zero_lt_one)
  · exact fun t ht => (firstBound J t ht.1).trans (le_max_left _ _)
  · intro t ht
    exact (stability J zero_le_one (pow_pos (zero_lt_one.trans ht) 2)).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  · intro t ht
    simpa only [div_one,second] using (stability J (sq_nonneg t) zero_lt_one).trans
      (div_le_div_of_nonneg_right (le_max_right 1 _) zero_le_one)

#print axioms bochner

end NonLocalLib.Application.N18.CompactPair

end
