module

public import NonLocalLib.Application.F5ReductionGreenBoundary
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, derivatives and non-tangential limits
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J H : Test n}

def vectorForm (x : X) (t : ℝ) : (Space n × ℝ) →L[ℝ] ℝ :=
  ((innerSL ℝ) x).comp (ContinuousLinearMap.fst ℝ X ℝ) +
    t • ContinuousLinearMap.snd ℝ X ℝ

def kernelForm (s : ℝ) (p : Z) (y : X) :=
  vectorForm (horizontalK s p.1 p.2 y) (verticalK s p.1 p.2 y)

theorem vector_apply (x : X) (t : ℝ) (p : Z) :
    vectorForm x t p = ⟪x,p.1⟫ + t*p.2 := rfl

theorem vector_bound (x : X) (t : ℝ) : ‖vectorForm x t‖ ≤ ‖x‖+|t| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  rw [vector_apply,Real.norm_eq_abs,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) ?_)
  · exact le_max_left _ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)

theorem form_cont (s : ℝ) {p : Z} (ht : 0 < p.2) : Continuous (kernelForm s p) := by
  have h := poisson_cont s ht p.1
  have hm : Continuous (fun y => p.2^2+‖y-p.1‖^2) := by fun_prop
  have he (y : X) : p.2^2+‖y-p.1‖^2 ≠ 0 := by positivity
  have h₁ : Continuous (horizontalK s p.1 p.2) :=
    (((continuous_const.mul h).div hm he).smul (continuous_id.sub continuous_const))
  have h₂ : Continuous (verticalK s p.1 p.2) := by
    unfold verticalK rayFactor
    simp only [inner_zero_right]
    exact h.mul (continuous_const.sub (continuous_const.div hm he))
  unfold kernelForm vectorForm
  exact (((innerSL ℝ).continuous.comp h₁).clm_comp continuous_const).add
    (h₂.smul continuous_const)

#print axioms vector_apply
#print axioms vector_bound
#print axioms form_cont

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J H : Test n}

theorem kernel_form (s : ℝ) {p : Z} (ht : 0 < p.2) (y : X) :
    HasFDerivAt (fun z : Z => poissonAt s z.2 (y-z.1)) (kernelForm s p y) p := by
  have h₁ : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ X ℝ) p := hasFDerivAt_fst
  have h₂ : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ X ℝ) p := hasFDerivAt_snd
  have he : 0 < p.2^2+‖y-p.1‖^2 := by positivity
  let q := (-(n:ℝ)-s)/2
  have h₃ := ((h₂.pow 2).add (h₁.const_sub y).norm_sq).rpow_const
    (p:=q) (Or.inl he.ne')
  apply ((h₂.rpow_const (p:=s) (Or.inl ht.ne')).mul h₃).congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp [kernelForm,vector_apply,horizontalK,verticalK,poissonAt,rayFactor,
    real_inner_smul_left,inner_sub_left,q]
  rw [Real.rpow_sub_one ht.ne',Real.rpow_sub_one he.ne']
  field_simp
  ring

theorem kernel_form_bound (hs : 0 < s) {p : Z} (ht : 0 < p.2) (y : X) :
    ‖kernelForm s p y‖ ≤ (2*(costK n s/p.2))*poissonAt s p.2 (y-p.1) := by
  obtain ⟨ha,hb⟩ := gradient_bounds hs ht p.1 y
  rw [Real.norm_eq_abs] at hb
  exact (vector_bound _ _).trans (by linarith only [ha,hb])

#print axioms kernel_form
#print axioms kernel_form_bound

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J H : Test n}

theorem form_int [NeZero n] (hs : 0 < s) {p : Z} (ht : 0 < p.2) :
    Integrable (kernelForm s p) vol :=
  ((poisson_int hs ht p.1).const_mul (2*(costK n s/p.2))).mono'
    (form_cont s ht).aestronglyMeasurable (ae_of_all _ (kernel_form_bound hs ht))

theorem form_total [NeZero n] (hs : 0 < s) {p : Z} (ht : 0 < p.2) (E : Set X) :
    (∫ y in E, kernelForm s p y) = vectorForm (gradX s E p.1 p.2) (gradT s E p.1 p.2) := by
  have hi := (horizontal_int hs ht p.1).restrict (s:=E)
  have hv := (vertical_int hs ht p.1).restrict (s:=E)
  apply ContinuousLinearMap.ext
  intro w
  rw [ContinuousLinearMap.integral_apply (form_int hs ht).restrict,
    vector_apply,real_inner_comm,gradX,gradT,← integral_inner hi,← integral_mul_const,
    ← integral_add (hi.const_inner _) (hv.mul_const _)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [kernelForm,vector_apply,real_inner_comm _ w.1]

theorem form_domination (hs : 0 < s) (ha : 0 < a) (b M : ℝ) :
    ∃ C : ℝ, ∀ p : Z, a ≤ p.2 → p.2 ≤ b → ‖p.1‖ ≤ M → ∀ y,
      ‖kernelForm s p y‖ ≤ C * liftWeight s y := by
  refine ⟨(2*(costK n s/a)) * (b^s * ((1+2*M^2)/a^2 + 2)^(((n:ℝ)+s)/2)),?_⟩
  intro p hp hq hr y
  have ht := ha.trans_le hp
  have hc : 0 ≤ costK n s := by unfold costK; positivity
  rw [mul_assoc]
  apply (kernel_form_bound hs ht y).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hc ha hp)
    (by positivity)) (poisson_bound hs ha hp hq hr y)
    (poisson_pos ht _ _).le (by positivity)

#print axioms form_int
#print axioms form_total
#print axioms form_domination

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J H : Test n}

theorem lift_jet [NeZero n] (hs : 0 < s) {p : Z} (ht : 0 < p.2) (E : Set X) :
    HasFDerivAt (fun z : Z => extensionAt s E z.1 z.2)
      (vectorForm (gradX s E p.1 p.2) (gradT s E p.1 p.2)) p := by
  let S := {q : Z | p.2/2 ≤ q.2 ∧ q.2 ≤ 2*p.2 ∧ ‖q.1‖ ≤ ‖p.1‖+1}
  have ha := half_pos ht
  have hj : S ∈ 𝓝 p := by
    exact inter_mem (continuous_snd.continuousAt (x:=p) |>.eventually
      (le_mem_nhds (half_lt_self ht))) (inter_mem
        (continuous_snd.continuousAt (x:=p) |>.eventually (ge_mem_nhds (by linarith)))
        (continuous_fst.norm.continuousAt (x:=p) |>.eventually (ge_mem_nhds (by linarith))))
  obtain ⟨C,hC⟩ := form_domination (n:=n) hs ha (2*p.2) (‖p.1‖+1)
  rw [← form_total hs ht E]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun q : Z => fun y => poissonAt s q.2 (y-q.1)) (F':=kernelForm s)
    hj (Eventually.mono hj fun q hq =>
      (poisson_cont s (ha.trans_le hq.1) q.1).aestronglyMeasurable)
    (poisson_int hs ht p.1).restrict (form_cont s ht).aestronglyMeasurable
    (ae_of_all _ fun y q hq => hC q hq.1 hq.2.1 hq.2.2 y)
    ((liftWeight_int hs).const_mul C).restrict
    (ae_of_all _ fun y q hq => kernel_form s (ha.trans_le hq.1) y)

theorem lift_meas (s : ℝ) (E : Set X) :
    Measurable (fun p : Z => extensionAt s E p.1 p.2) := by
  have hm : Measurable (fun p : Z × X => poissonAt s p.1.2 (p.2-p.1.1)) := by
    unfold poissonAt
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=(vol).restrict E)).measurable

#print axioms lift_jet
#print axioms lift_meas

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J H : Test n}

theorem lift_le [NeZero n] (hs : 0 < s) (ht : 0 < t) (E : Set X) (x : X) :
    |extensionAt s E x t| ≤ liftMass n s := by
  have hpos (y : X) := (poisson_pos ht (y-x) s).le
  rw [extensionAt,abs_of_nonneg (integral_nonneg hpos)]
  exact (setIntegral_le_integral (poisson_int hs ht x) (ae_of_all _ hpos)).trans_eq
    (poisson_mass x s ht)

theorem lift_slab [NeZero n] (hs : 0 < s) (E : Set X) (ha : 0 < a) :
    ∃ M > (0:ℝ), ∀ x t, a ≤ t →
    |extensionAt s E x t| ≤ M ∧ ‖gradX s E x t‖ ≤ M ∧ |gradT s E x t| ≤ M := by
  have hm : 0 < liftMass n s := liftWeight_mass hs
  have hc : 0 ≤ costK n s := by unfold costK; positivity
  refine ⟨liftMass n s + costK n s / a * liftMass n s,by positivity,?_⟩
  intro x t ht
  have ht' := ha.trans_le ht
  have hu := lift_le hs ht' E x
  refine ⟨hu.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  let G := fun y : X => costK n s/t * poissonAt s t (y-x)
  have hi := ((poisson_int hs ht' x).const_mul (costK n s/t)).restrict (s:=E)
  have hb : (∫ y in E, G y) ≤ costK n s/a * liftMass n s := by
    unfold G
    rw [integral_const_mul]
    exact ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu)
      (show 0 ≤ costK n s/t by positivity))).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc ha ht) hm.le)
  have hv := hb.trans (le_add_of_nonneg_left hm.le)
  constructor
  · exact (norm_integral_le_integral_norm _).trans
      ((integral_mono (horizontal_int hs ht' x).restrict.norm hi
        (fun y => (gradient_bounds hs ht' x y).1)).trans hv)
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono (vertical_int hs ht' x).restrict.norm hi
      (fun y => (gradient_bounds hs ht' x y).2)).trans hv)

#print axioms lift_le
#print axioms lift_slab

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J H : Test n}

def Test.difference (J H : Test n) : Test n where
  val x t := J.val x t - H.val x t
  dx x t := J.dx x t - H.dx x t
  dt x t := J.dt x t - H.dt x t
  meas := by
    intro t ht
    obtain ⟨a,b,c⟩ := J.meas t ht
    obtain ⟨u,v,w⟩ := H.meas t ht
    exact ⟨a.sub u,b.sub v,c.sub w⟩
  line := by
    intro y v t ht
    convert (J.line y v t ht).sub (H.line y v t ht) using 1
    rw [inner_sub_left]
    ring
  slab := by
    intro a ha b hb
    obtain ⟨M,hm,h⟩ := J.slab a ha b hb
    obtain ⟨L,hl,k⟩ := H.slab a ha b hb
    refine ⟨M+L,add_pos hm hl,?_⟩
    intro x t ht
    obtain ⟨h₁,h₂,h₃⟩ := h x t ht
    obtain ⟨k₁,k₂,k₃⟩ := k x t ht
    exact ⟨(abs_sub _ _).trans (add_le_add h₁ k₁),(norm_sub_le _ _).trans (add_le_add h₂ k₂),
      (abs_sub _ _).trans (add_le_add h₃ k₃)⟩

def lifted [NeZero n] (hs : 0 < s) (E : Set X) : Test n where
  val := extensionAt s E
  dx := gradX s E
  dt := gradT s E
  meas := by
    intro t _
    have hm : Measurable (fun x : X => (x,t)) := measurable_id.prodMk measurable_const
    exact ⟨(lift_meas s E).comp hm,((grad_meas E s).1).comp hm,((grad_meas E s).2).comp hm⟩
  line := by
    intro y v t ht
    have h : HasDerivAt (fun a : ℝ => y+a • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add y
    have hp : HasDerivAt (fun z : ℝ => (y+z • v,z)) (v,1) t :=
      HasDerivAt.prodMk h (hasDerivAt_id' t)
    have h' := (lift_jet (p:=(y+t • v,t)) hs ht E).comp_hasDerivAt (f:=fun z : ℝ => (y+z • v,z)) t hp
    simpa only [Function.comp_def,vector_apply,mul_one] using h'
  slab := by
    intro a ha b _
    obtain ⟨M,hm,h⟩ := lift_slab hs E ha
    exact ⟨M,hm,fun x t ht => h x t ht.1⟩

theorem lift_difference [NeZero n] (hs : 0 < s) (E F : Set X) :
    sameGradient s E F ((lifted hs F).difference (lifted hs E)) :=
  fun _ _ _ => ⟨rfl,rfl⟩

#print axioms lift_difference

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J H : Test n}

def finiteAction (s : ℝ) (E : Set X) :=
  ∀ B : Set X, MeasurableSet B → Bornology.IsBounded B → perimeter s B E ≠ ∞

def goodAt (s : ℝ) (E : Set X) (x : X) :=
  IntegrableOn (fun y => ‖y-x‖^(-(n:ℝ)-s)) (opposite E x) vol

theorem good_points (he : MeasurableSet E) (hf : finiteAction s E) :
    ∀ᵐ x ∂vol, goodAt s E x := by
  have h (i : ℕ) : ∀ᵐ x ∂vol, field s (ball 0 (i:ℝ)) E x < ∞ := by
    obtain ⟨hm,hu⟩ := pair_field (B:=ball 0 (i:ℝ)) s measurableSet_ball he
    apply ae_lt_top hm
    rw [hu]
    exact ENNReal.add_ne_top.mpr ⟨hf _ measurableSet_ball isBounded_ball,
      hf _ measurableSet_ball isBounded_ball⟩
  filter_upwards [ae_all_iff.mpr h] with x hx
  obtain ⟨i,hi⟩ := exists_nat_gt ‖x‖
  have hg : x ∈ ball (0:X) (i:ℝ) := by rwa [mem_ball,dist_zero_right]
  have hm : Measurable (fun y => ‖y-x‖^(-(n:ℝ)-s)) := by fun_prop
  refine ⟨hm.aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (f:=fun y => ‖y-x‖^(-(n:ℝ)-s))
    (ae_of_all _ fun y => by dsimp; positivity)).mpr
  exact (opposite_le_field he hg s).trans_lt (hx i)

theorem close_bulk (hs : 0 < s) (ht : 0 < t) {z : X} (hz : ‖z-x‖ ≤ M*t)
    (hy : y ≠ x) :
    bulk s t (y-z) ≤ (2+2*M^2)^(((n:ℝ)+s)/2) * ‖y-x‖^(-(n:ℝ)-s) := by
  have h₁ : ‖y-x‖ ≤ ‖y-z‖+M*t := by
    simpa only [sub_add_sub_cancel] using ((norm_add_le (y-z) (z-x)).trans (by linarith))
  have h₂ : ‖y-x‖^2 ≤ (2+2*M^2) * (t^2+‖y-z‖^2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    nlinarith only [h,sq_nonneg (‖y-z‖-M*t),sq_nonneg (M*‖y-z‖),sq_nonneg t]
  have hp : 0 < ‖y-x‖ := norm_sub_pos_iff.mpr hy
  have hq : 0 < ((n:ℝ)+s)/2 := by positivity
  have h := Real.rpow_le_rpow_of_nonpos (by positivity) h₂ (neg_nonpos.mpr hq.le)
  rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity),
    ← Real.rpow_natCast ‖y-x‖ 2,← Real.rpow_mul hp.le] at h
  have hl : 0 < (2+2*M^2)^(((n:ℝ)+s)/2) := by positivity
  rw [inv_mul_le_iff₀ hl] at h
  unfold bulk
  push_cast at h
  rw [show 2*(-(((n:ℝ)+s)/2)) = -(n:ℝ)-s by ring,
    show -(((n:ℝ)+s)/2) = (-(n:ℝ)-s)/2 by ring] at h
  exact h

#print axioms good_points
#print axioms close_bulk

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J H : Test n}

theorem goodAt.error_le [NeZero n] (h : goodAt s E x) (hs : 0 < s) (ht : 0 < t)
    (he : MeasurableSet E) {z : X} (hz : ‖z-x‖ ≤ M*t) :
    |extensionAt s E z t - liftMass n s * bit E x| ≤
      (t^s * (2+2*M^2)^(((n:ℝ)+s)/2)) * ∫ y in opposite E x, ‖y-x‖^(-(n:ℝ)-s) := by
  have hi := poisson_int hs ht z
  have hp (G : Set X) : 0 ≤ extensionAt s G z t :=
    integral_nonneg (fun _ => (poisson_pos ht _ _).le)
  have h₁ : |extensionAt s E z t - liftMass n s * bit E x| =
      extensionAt s (opposite E x) z t := by
    by_cases hx : x ∈ E
    · have hm : extensionAt s E z t + extensionAt s Eᶜ z t = liftMass n s :=
        (integral_add_compl he hi).trans (poisson_mass z s ht)
      simp only [opposite,bit,ite_eq_left hx,mul_one,← hm,sub_add_cancel_left,
        abs_neg,abs_of_nonneg (hp Eᶜ)]
    simp [opposite,bit,hx,abs_of_nonneg (hp E)]
  rw [h₁,extensionAt,← integral_const_mul]
  apply integral_mono_ae hi.restrict (Integrable.const_mul h _)
  filter_upwards [ae_restrict_mem (outer_meas he x)] with y hy
  have hne : y ≠ x := by
    rintro rfl
    by_cases hh : y ∈ E <;> simp [opposite,hh] at hy
  rw [poisson_bulk,mul_assoc]
  exact mul_le_mul_of_nonneg_left (close_bulk hs ht hz hne) (by positivity)

theorem goodAt.trace [NeZero n] (h : goodAt s E x) (hs : 0 < s) (he : MeasurableSet E)
    {z : ℝ → X} {r : ℝ → ℝ} (hr : Tendsto r (𝓝[>] 0) (𝓝 0))
    (hc : ∀ t > 0, 0 < r t ∧ ‖z t-x‖ ≤ M*r t) :
    Tendsto (fun t => extensionAt s E (z t) (r t)) (𝓝[>] 0) (𝓝 (liftMass n s * bit E x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let K := (2+2*M^2)^(((n:ℝ)+s)/2)
  let A := ∫ y in opposite E x, ‖y-x‖^(-(n:ℝ)-s)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g:=fun t => (r t)^s * K * A)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact h.error_le hs (hc t ht).1 he (hc t ht).2
  simpa [Real.zero_rpow hs.ne'] using
    ((hr.rpow_const (Or.inr hs.le)).mul_const K).mul_const A

#print axioms goodAt.error_le
#print axioms goodAt.trace

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J H : Test n}

def hasTrace (s : ℝ) (E : Set X) (J : Test n) :=
  ∀ᵐ x ∂vol, Tendsto (J.val x) (𝓝[>] 0) (𝓝 (liftMass n s * bit E x))

theorem lifted_trace [NeZero n] (hs : 0 < s) (he : MeasurableSet E) (ha : finiteAction s E) :
    hasTrace s E (lifted hs E) := by
  filter_upwards [good_points he ha] with x hx
  exact hx.trace (z:=fun _ => x) (r:=id) (M:=0) hs he
    (tendsto_id.mono_right nhdsWithin_le_nhds) (fun t ht => by simp [ht])

theorem trace_sub (he : hasTrace s E J) (hf : hasTrace s F H) :
    ∀ᵐ x ∂vol, Tendsto ((H.difference J).val x) (𝓝[>] 0)
      (𝓝 (liftMass n s * (bit F x-bit E x))) := by
  filter_upwards [he,hf] with x he' hf'
  rw [mul_sub]
  exact hf'.sub he'

theorem variational [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hp : PairIn s B E F) (hm : minimizes s E) (hf : finiteAction s F)
    (hj : hasTrace s F J) (hc : (J.difference (lifted hs E)).localIn B)
    (hb : ∀ x t, 0 < t → |J.val x t| ≤ liftMass n s)
    (hi : Integrable (changeAt s E (J.difference (lifted hs E))) πx) :
    0 ≤ ∫ p, changeAt s E (J.difference (lifted hs E)) p ∂πx := by
  have ht := lifted_trace hs hp.start (fun _ _ => finite hs hs' hp.start hm)
  have hr := lifted_trace hs hp.finish hf
  have h : Traces s B E F (J.difference (lifted hs E))
      ((lifted hs F).difference (lifted hs E)) := by
    refine ⟨hc,⟨liftMass n s + liftMass n s,add_pos (liftWeight_mass hs) (liftWeight_mass hs),
      fun x t hu => ?_⟩,?_⟩
    · exact ⟨(abs_sub _ _).trans (add_le_add (hb x t hu) (lift_le hs hu E x)),
        (abs_sub _ _).trans (add_le_add (lift_le hs hu F x) (lift_le hs hu E x))⟩
    exact (trace_sub ht hj).and (trace_sub ht hr)
  exact h.comparison hp hs hm (lift_difference hs E F) hi

#print axioms lifted_trace
#print axioms trace_sub
#print axioms variational

end NonLocalLib.Application.F5.Reduction
