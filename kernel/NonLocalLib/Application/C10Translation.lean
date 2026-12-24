module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10Shift
import Mathlib.Tactic.Abel
public import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional Metric
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

open scoped FourierTransform Real

namespace Inversion

variable {n : ℕ} {s t : ℝ}

open NonLocalLib.Application.C10.Derivative NonLocalLib.Kernel.Increment

variable {f : Space n → ℝ} {D : VectorMeasure (Space n) (Space n)}

theorem jumpBound [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (jump s f) (volume.prod volume) := by
  obtain ⟨hi,_⟩ := smoothGradient hs hs' hd hc
  have hn := normalization_pos n hs hs'
  apply (hi.norm.const_mul (normalization n s)⁻¹).congr
  filter_upwards with p
  simp only [Function.uncurry,increment,slope_norm,norm_kernel hn.le hs,jump]
  field_simp

theorem massGradient [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hD : Polar s f D) :
    (∫ x, ‖grad s f x‖) = D.variation.real univ := by
  have h := variationOfJumps hs hs' f hd.continuous.stronglyMeasurable
    (hd.continuous.integrable_of_hasCompactSupport hc) (jumpBound hs hs' hd hc)
  have hg : represents s f volume (grad s f) := by
    refine ⟨h.1,?_⟩
    intro φ hd' hc'
    obtain ⟨L,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc' hd' (by simp)
    obtain ⟨M,hM⟩ := hc'.exists_bound_of_continuous hd'.continuous
    exact h.2.2.2.2 φ _ _ hl hM
  rw [(variationIdentity hD hg).2,Measure.real_def,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ,integral_norm_eq_lintegral_eNorm h.1.1]

theorem smoothTranslation [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hD : Polar s f D) (h : Space n) :
    (∫ x, ‖diff f h x‖) ≤ gamma n s * ‖h‖^s * D.variation.real univ := by
  let F := fun (x z : Space n) => ‖delta s h (z-x)‖ * ‖grad s f z‖
  have hf : Integrable f := hd.continuous.integrable_of_hasCompactSupport hc
  obtain ⟨_,_,hm,hg,_⟩ := smoothGradient hs hs' hd hc
  obtain ⟨hi,he⟩ := shift hs hs' h
  have hnn (x z : Space n) : 0 ≤ F x z := by unfold F; positivity
  have hfm : StronglyMeasurable (Function.uncurry F) := by
    apply Measurable.stronglyMeasurable
    unfold F Function.uncurry delta recoveryKernel
    fun_prop
  have hv (z) : (∫ x, F x z) = raw n s * ‖h‖^s * ‖grad s f z‖ := by
    unfold F
    rw [integral_mul_const,integral_sub_left_eq_self (fun x => ‖delta s h x‖),he]
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (integrable_prod_iff' hfm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun z => (hi.norm.comp_sub_left z).mul_const ‖grad s f z‖,?_⟩
    apply (hg.norm.const_mul (raw n s * ‖h‖^s)).congr
    filter_upwards with z
    change _ = ∫ x, ‖F x z‖
    simp only [Real.norm_of_nonneg (hnn _ _),hv]
  have hp := normPos n (s:=-s) (by linarith) (by linarith)
  have h₁ (x) : ‖diff f h x‖ ≤ normalization n (-s) * ∫ z, F x z := by
    rw [diff,fundamentalTheorem hs hs' hd hc,norm_mul,Real.norm_of_nonneg hp.le]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) hp.le
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ?_ ?_
    · obtain ⟨M,hM⟩ := (smoothGradient hs hs' hd hc).2.2.2.2
      exact (hi.norm.comp_sub_right x).mul_bdd hm.norm.aestronglyMeasurable
        (ae_of_all _ fun z => (norm_norm _).trans_le (hM z))
    · filter_upwards with z
      unfold F delta
      rw [show z-x-h = z-(x+h) by abel]
      exact norm_inner_le_norm _ _
  refine (integral_mono (integrable_diff hf h).norm
    (hF.integral_prod_left.const_mul _) h₁).trans_eq ?_
  rw [integral_const_mul]
  change normalization n (-s) * (∫ x, ∫ z, F x z) = _
  rw [integral_integral_swap hF]
  simp only [hv,integral_const_mul,massGradient hs hs' hd hc hD,gamma]
  ring

#print axioms smoothTranslation

/-- Translation estimate (3.20) extended by strict approximation. -/
theorem translation [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hD : Polar s f D) (h : Space n) :
    (∫ x, ‖diff f h x‖) ≤ gamma n s * ‖h‖^s * D.variation.real univ := by
  obtain ⟨u,hu,hl,F,V,hF,hV,hM⟩ := compactBV hs hs' hf (boundedTests hD).1
  have he := polarUnique hF hD
  rw [he] at hM
  have ht := (hl.const_mul 2).add (hM.const_mul (gamma n s * ‖h‖^s))
  rw [mul_zero,zero_add] at ht
  apply ge_of_tendsto ht
  filter_upwards with k
  have hi := (hu k).2.2.1
  have h' := smoothTranslation hs hs' (hu k).1 (hu k).2.1 (hV k) h
  refine le_trans ?_ (add_le_add le_rfl h')
  let a := fun x => ‖u k x - f x‖
  have ha : Integrable a := (hi.sub hf).norm
  have hh : (2:ℝ) * (∫ x, ‖u k x - f x‖) = ∫ x, a (x+h) + a x := by
    rw [integral_add (ha.comp_add_right h) ha,integral_add_right_eq_self,two_mul]
  rw [hh,← integral_add (f:=fun x => a (x+h)+a x) ((ha.comp_add_right h).add ha) (integrable_diff hi h).norm]
  refine integral_mono (integrable_diff hf h).norm
    (g:=fun x => a (x+h)+a x + ‖diff (u k) h x‖)
    (((ha.comp_add_right h).add ha).add (integrable_diff hi h).norm) ?_
  intro x
  have he' : diff f h x = (-(u k (x+h)-f (x+h))+(u k x-f x)) + diff (u k) h x := by
    unfold diff
    ring
  dsimp only
  rw [he']
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ le_rfl
  exact (norm_add_le _ _).trans_eq (by rw [norm_neg])

#print axioms translation

variable {b R : ℝ}

def envelope (n : ℕ) [NeZero n] (s b R r : ℝ) :=
  (if r ≤ R then gamma n s * r^s else 2) * r^(-(n:ℝ)-b)

def area (n : ℕ) := (n:ℝ) * volume.real (ball (0:Space n) 1)

theorem envelopeIntegral [NeZero n] (hb : 0 < b) (hbs : b < s) (hR : 0 < R) :
    Integrable (fun x : Space n => envelope n s b R ‖x‖) ∧
    (∫ x : Space n, envelope n s b R ‖x‖) =
      area n * (gamma n s * R^(s-b)/(s-b) + 2 * R^(-b)/b) := by
  let Q := fun r : ℝ => r^(n-1) • envelope n s b R r
  have h₁ : EqOn Q (fun r => gamma n s * r^(s-b-1)) (Ioc (0:ℝ) R) := by
    intro r hr
    simp only [Q,envelope,ite_eq_left hr.2,smul_eq_mul,← Real.rpow_natCast,
      Nat.cast_sub (NeZero.one_le : 1 ≤ n),Nat.cast_one]
    rw [mul_assoc (gamma n s),mul_left_comm,← Real.rpow_add hr.1,← Real.rpow_add hr.1]
    ring_nf
  have h₂ : EqOn Q (fun r => 2 * r^(-b-1)) (Ioi R) := by
    intro r hr
    have hr' := hR.trans (mem_Ioi.mp hr)
    simp only [Q,envelope,ite_eq_right (not_le.mpr (mem_Ioi.mp hr)),smul_eq_mul,
      ← Real.rpow_natCast,Nat.cast_sub (NeZero.one_le : 1 ≤ n),Nat.cast_one]
    rw [mul_left_comm,← Real.rpow_add hr']
    ring_nf
  have hi₁ : IntegrableOn Q (Ioc 0 R) :=
    IntegrableOn.congr_fun (((intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=R)
      (show -1 < s-b-1 by linarith)).1.integrable.const_mul (gamma n s)))
        h₁.symm measurableSet_Ioc
  have hi₂ : IntegrableOn Q (Ioi R) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (show -b-1 < -1 by linarith) hR).integrable.const_mul 2)
      h₂.symm measurableSet_Ioi
  rw [integrable_fun_norm_addHaar volume (f:=envelope n s b R),
    integral_fun_norm_addHaar volume (envelope n s b R)]
  simp only [Space,finrank_euclideanSpace_fin]
  rw [← Ioc_union_Ioi_eq_Ioi hR.le]
  refine ⟨hi₁.union hi₂,?_⟩
  change n • volume.real (ball (0:Space n) 1) • (∫ r in Ioc 0 R ∪ Ioi R, Q r) = _
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi₁ hi₂,
    setIntegral_congr_fun measurableSet_Ioc h₁,setIntegral_congr_fun measurableSet_Ioi h₂,
    integral_const_mul,integral_const_mul,← intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl (by linarith)),integral_Ioi_rpow_of_lt (by linarith) hR]
  rw [sub_add_cancel,sub_add_cancel,Real.zero_rpow (sub_pos.mpr hbs).ne',
    smul_eq_mul,nsmul_eq_mul]
  unfold area
  ring

#print axioms envelopeIntegral

def BVnorm (f : Space n → ℝ) (D : VectorMeasure (Space n) (Space n)) :=
  (∫ x, ‖f x‖) + D.variation.real univ

theorem splitBound [NeZero n] (hb : 0 < b) (hbs : b < s) (hs' : s < 1)
    (hf : Integrable f) (hD : Polar s f D) (hR : 0 < R) :
    Integrable (jump b f) (volume.prod volume) ∧
    seminorm b f ≤ area n * (gamma n s * R^(s-b)/(s-b) + 2 * R^(-b)/b) * BVnorm f D := by
  let Ψ := fun z : Space n => envelope n s b R ‖z‖
  have hs := hb.trans hbs
  have hγ := gammaPos (n:=n) hs hs'
  obtain ⟨hi,he⟩ := envelopeIntegral (n:=n) hb hbs hR
  have hw (z : Space n) : 0 ≤ weight b z := Real.rpow_nonneg (norm_nonneg _) _
  have hj (x z : Space n) : 0 ≤ jump b f (x,z) := mul_nonneg (abs_nonneg _) (hw z)
  have hx (z : Space n) : Integrable (fun x => jump b f (x,z)) := by
    simpa only [jump,diff,Real.norm_eq_abs] using ((integrable_diff hf z).norm.mul_const (weight b z))
  have hJ : AEStronglyMeasurable (jump b f) (volume.prod volume) := by
    have h₁ : AEStronglyMeasurable (fun p : Space n × Space n => f p.1)
        (volume.prod volume) := hf.1.comp_fst
    have h₂ := h₁.comp_quasiMeasurePreserving
      (measurePreserving_add_prod volume volume).quasiMeasurePreserving
    have hw' : Measurable (fun p : Space n × Space n => weight b p.2) :=
      (measurable_norm.comp measurable_snd).pow measurable_const
    unfold jump
    simp_rw [← Real.norm_eq_abs]
    exact (h₂.sub h₁).norm.mul hw'.aestronglyMeasurable
  have bd (z : Space n) : (∫ x, jump b f (x,z)) ≤ Ψ z * BVnorm f D := by
    rw [show (∫ x, jump b f (x,z)) = (∫ x, ‖diff f z x‖) * weight b z by
      simp only [diff,jump,Real.norm_eq_abs,integral_mul_const]]
    have he' : Ψ z = (if ‖z‖ ≤ R then gamma n s * ‖z‖^s else 2) * weight b z := by
      simp [Ψ,envelope,weight,Space]
    rw [he',mul_right_comm _ (weight b z)]
    apply mul_le_mul_of_nonneg_right _ (hw z)
    split
    · exact (translation hs hs' hf hD z).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (integral_nonneg fun _ => norm_nonneg _)) (by positivity))
    · exact (diff_bound hf z).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right ENNReal.toReal_nonneg) (by norm_num))
  have hp : Integrable (jump b f) (volume.prod volume) := by
    apply (integrable_prod_iff' hJ).mpr
    refine ⟨ae_of_all _ hx,?_⟩
    apply (hi.mul_const (BVnorm f D)).mono' hJ.norm.prod_swap.integral_prod_right'
    filter_upwards with z
    change ‖∫ x, ‖jump b f (x,z)‖‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [Real.norm_of_nonneg (hj _ _)]
    exact bd z
  refine ⟨hp,?_⟩
  rw [seminorm,integral_prod_symm _ hp,← he,← integral_mul_const]
  exact integral_mono hp.integral_prod_right (hi.mul_const _) bd

#print axioms splitBound

theorem optimize {g : ℝ} (hg : 0 < g) (hb : 0 < b) (hbs : b < s) :
    let R := (2/g) ^ s⁻¹
    g * R^(s-b)/(s-b) + 2 * R^(-b)/b =
      s * 2^((s-b)/s) * g^(b/s) / (b*(s-b)) := by
  let R := (2/g) ^ s⁻¹
  have hs := hb.trans hbs
  have hR : 0 < R := by unfold R; positivity
  have h₁ : R^s = 2/g := Real.rpow_inv_rpow (by positivity) hs.ne'
  have h₂ : R^b = 2^(b/s) / g^(b/s) := by
    unfold R
    rw [← Real.rpow_mul (by positivity),show s⁻¹*b=b/s by ring,
      Real.div_rpow (by positivity) hg.le]
  have h₃ : (2:ℝ)^((s-b)/s) = 2/2^(b/s) := by
    rw [sub_div,div_self hs.ne',Real.rpow_sub (by positivity),Real.rpow_one]
  change g * R^(s-b)/(s-b) + 2 * R^(-b)/b = _
  rw [Real.rpow_sub hR,Real.rpow_neg hR.le,h₁,h₂,h₃]
  have hsb := sub_pos.mpr hbs
  field_simp
  ring

#print axioms optimize

def constant (n : ℕ) [NeZero n] (s b e : ℝ) :=
  area n * (s * 2^e * (gamma n s)^(b/s) / (b*(s-b)))

-- claim: C10-t3-32@1
/-- Theorem 3.32, p. 30, (3.36) and (3.37). The splitting radius
(2 / γ)^(1/s) gives the power (s−b)/s on 2. We also give the bound
with the larger power (s−b)/b in the displayed constant. The
translation constant is exactly the kernel integral in (3.21). -/
theorem lowerEmbedding [NeZero n] (hb : 0 < b) (hbs : b < s) (hs' : s < 1)
    (hf : Integrable f) (h : BddAbove (tests s f)) :
    ∃ D, Polar s f D ∧ Integrable (jump b f) (volume.prod volume) ∧
      seminorm b f ≤ constant n s b ((s-b)/s) * BVnorm f D ∧
      seminorm b f ≤ constant n s b ((s-b)/b) * BVnorm f D := by
  have hs := hb.trans hbs
  obtain ⟨D,hD,_⟩ := uniqueDerivative hs hs' hf h
  have hg := gammaPos (n:=n) hs hs'
  obtain ⟨hi,he⟩ := splitBound hb hbs hs' hf hD
    (show 0 < (2 / gamma n s)^s⁻¹ by positivity)
  have hopt : seminorm b f ≤ constant n s b ((s-b)/s) * BVnorm f D := by
    unfold constant
    rw [← optimize hg hb hbs]
    exact he
  refine ⟨D,hD,hi,hopt,hopt.trans ?_⟩
  have hN : 0 ≤ BVnorm f D :=
    add_nonneg (integral_nonneg fun _ => norm_nonneg _) ENNReal.toReal_nonneg
  have ha : 0 ≤ area n := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have hsb := sub_pos.mpr hbs
  have hpow : (2:ℝ)^((s-b)/s) ≤ 2^((s-b)/b) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_div_of_nonneg_left hsb.le hb hbs.le)
  unfold constant
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow hs.le) (by positivity)) (by positivity)) ha) hN

#print axioms lowerEmbedding

end Inversion

end NonLocalLib.Application.C10
