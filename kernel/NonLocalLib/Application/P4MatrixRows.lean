module

public import NonLocalLib.Application.P4BodyData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P4 · The two endpoint conventions and the exact splitting of (29)

Du, Gunzburger, Lehoucq and Zhou, Journal of Elasticity 113 (2013),
Appendix A.2, pp. 210–213. The printed convention in (28a) uses twice
η(x). The paired convention sums η(x) and η(y). Keep both in (29).
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open InnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {x : V}

abbrev Op3 := V →L[ℝ] V

/-- In (28a) the proof uses twice the value at x. Taking both endpoints
in (7a) instead gives the sum of the endpoint values. -/
inductive Endpoints where
  | printed
  | paired

/-- The second share of the bond coefficient. -/
def Endpoints.other (e : Endpoints) (η : V → ℝ) (x y : V) : ℝ :=
  match e with
  | .printed => η x
  | .paired => η y

def direction (x y : V) : V := (dist x y)⁻¹ • (x-y)

def phiOne (e : Endpoints) (w : V → V → ℝ) (η : V → ℝ) (x y : V) : Op3 :=
  ((η x + e.other η x y) * w x y) • rankOne ℝ (direction x y) (direction x y)

/-- Weighted difference at a fixed base point. -/
def rowVector (w : V → V → ℝ) (x y : V) : V := w x y • (x-y)

def firstRow (s : Set V) (w : V → V → ℝ) (x : V) : V :=
  ∫ y, rowVector w x y ∂dom s

def crossTerm (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (x z y : V) : Op3 :=
  (tau s w κ η z * (w x z * w z y)) • rankOne ℝ (x-z) (z-y)

def baseTerm (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (x z y : V) : Op3 :=
  tau s w κ η x • rankOne ℝ (rowVector w x z) (rowVector w x y)

/-- The inner integrand of (28b), ordered as on page 210. -/
def threeTerms (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (x y z : V) : Op3 :=
  crossTerm s w κ η x z y - crossTerm s w κ η x y z + baseTerm s w κ η x z y

def phiTwo (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (x y : V) : Op3 :=
  ∫ z, threeTerms s w κ η x y z ∂dom s

/-- (29) with the inner integral intact. -/
def matrix29 (e : Endpoints) (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (x : V) : Op3 :=
  ∫ y, phiOne e w η x y + phiTwo s w κ η x y ∂dom s

theorem direction_norm (x y : V) : ‖direction x y‖ ≤ 1 := by
  by_cases h : x = y
  · simp [direction,h]
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (dist x y)⁻¹),
    ← dist_eq_norm,inv_mul_cancel₀ (dist_ne_zero.mpr h)]

theorem direction_mul (x y v : V) : ⟪v, direction x y⟫ * dist x y = ⟪v,x-y⟫ := by
  by_cases h : x = y
  · simp [h]
  have hp := dist_ne_zero.mpr h
  rw [direction,real_inner_smul_right]
  field_simp

theorem direction_meas (x : V) : Measurable (direction x) :=
  ((measurable_const.dist measurable_id).inv).smul (measurable_const.sub measurable_id)

theorem rank_cont : Continuous (fun z : V × V => rankOne ℝ z.1 z.2) :=
  ((rankOne ℝ (E := V) (F := V)).continuous.comp continuous_fst).clm_apply continuous_snd

theorem Coefficients.mass_int (H : Coefficients s w κ η) (hx : x ∈ s) :
    Integrable (w x) (dom s) := by
  have := H.rows.finite
  exact (H.rows.square x hx).integrable (by norm_num)

theorem Coefficients.tau_bound (H : Coefficients s w κ η) :
    ∃ T ≥ 0, ∀ z ∈ s, |tau s w κ η z| ≤ T := by
  obtain ⟨c,_,h⟩ := uniform_normalization H.rows
    (fun y hy => ⟨H.kp.le.trans (H.bulk y hy).1,(H.bulk y hy).2⟩)
    (fun y hy => ⟨H.ap.le.trans (H.shear y hy).1,(H.shear y hy).2⟩)
  exact ⟨max 0 ((H.k₁ + H.a₁ * upper s H.M / 3) / c ^ 2), le_max_left ..,
    fun z hz => (h z hz).2.2.trans (le_max_right ..)⟩

theorem Coefficients.tau_meas (H : Coefficients s w κ η) :
    AEStronglyMeasurable (tau s w κ η) (dom s) := by
  have hd : AEStronglyMeasurable (fun z : V × V => dist z.1 z.2) ((dom s).prod (dom s)) :=
    (measurable_fst.dist measurable_snd).aestronglyMeasurable
  have hm : AEStronglyMeasurable (moment (dom s) w) (dom s) :=
    ((((hd.aemeasurable.pow_const 2).aestronglyMeasurable.mul
      H.weight).integral_prod_right').aemeasurable.div_const 3).aestronglyMeasurable
  exact ((H.kb.sub ((H.ea.mul hm).aemeasurable.div_const 3).aestronglyMeasurable).aemeasurable.div
    (hm.aemeasurable.pow_const 2)).aestronglyMeasurable

theorem Coefficients.vector_int (H : Coefficients s w κ η) (hx : x ∈ s) :
    Integrable (rowVector w x) (dom s) := by
  refine (H.mass_int hx).smul_bdd (diam s)
    (show Continuous (fun y : V => x-y) by fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with y hy
  rw [← dist_eq_norm]
  exact dist_le_diam_of_mem H.rows.bounded hx hy

theorem Coefficients.first_bound (H : Coefficients s w κ η) (hx : x ∈ s) :
    ‖firstRow s w x‖ ≤ diam s * (Real.sqrt (volume.real s) * Real.sqrt H.M) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (H.rows.mass hx) diam_nonneg)
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((H.mass_int hx).const_mul _)
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with y hy
  rw [rowVector,norm_smul,Real.norm_of_nonneg (H.rows.nn x hx y hy),← dist_eq_norm,mul_comm]
  exact mul_le_mul_of_nonneg_right (dist_le_diam_of_mem H.rows.bounded hx hy)
    (H.rows.nn x hx y hy)

#print axioms direction_norm
#print axioms direction_mul
#print axioms direction_meas
#print axioms rank_cont
#print axioms Coefficients.mass_int
#print axioms Coefficients.tau_bound
#print axioms Coefficients.tau_meas
#print axioms Coefficients.vector_int
#print axioms Coefficients.first_bound

end NonLocalLib.Application.P4.Body

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open InnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {x : V}

variable {y : V}

theorem op_scale (a : ℝ) (T : Op3) (v : V) : (a • T) v = a • T v := rfl

theorem scaled_outer (a b : ℝ) (u v : V) :
    rankOne ℝ (a • u) (b • v) = (a * b) • rankOne ℝ u v := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [rankOne_apply,op_scale,real_inner_smul_left,smul_smul]
  rw [mul_comm _ a,← mul_assoc]

theorem phiOne_eq (e : Endpoints) (w : V → V → ℝ) (η : V → ℝ) (x y : V) :
    phiOne e w η x y = ((η x + e.other η x y) * w x y / dist x y ^ 2) •
      rankOne ℝ (y-x) (y-x) := by
  have h : x-y = (-1:ℝ) • (y-x) := by simp
  rw [phiOne,direction,scaled_outer,h,scaled_outer,smul_smul,smul_smul]
  simp [div_eq_mul_inv,sq,mul_assoc]

theorem baseTerm_eq (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (x z y : V) :
    baseTerm s w κ η x z y = (tau s w κ η x * (w x z * w x y)) •
      rankOne ℝ (x-z) (x-y) := by
  rw [baseTerm,rowVector,rowVector,scaled_outer,smul_smul]

theorem Endpoints.bounds (e : Endpoints) (H : Coefficients s w κ η)
    (hx : x ∈ s) (hy : y ∈ s) : e.other η x y ∈ Icc H.a₀ H.a₁ := by
  cases e
  · exact H.shear x hx
  · exact H.shear y hy

theorem Endpoints.meas (e : Endpoints) (H : Coefficients s w κ η) (x : V) :
    AEStronglyMeasurable (e.other η x) (dom s) := by
  cases e
  · exact aestronglyMeasurable_const
  · exact H.ea

theorem Endpoints.cap (e : Endpoints) (H : Coefficients s w κ η)
    (hx : x ∈ s) (hy : y ∈ s) :
    ‖η x + e.other η x y‖ ≤ 2 * H.a₁ := by
  obtain ⟨ha,hb⟩ := H.shear x hx
  obtain ⟨hc,hd⟩ := e.bounds H hx hy
  rw [Real.norm_of_nonneg (add_nonneg (H.ap.le.trans ha) (H.ap.le.trans hc)),two_mul]
  exact add_le_add hb hd

theorem dir_tensor_bound (x y : V) :
    ‖rankOne ℝ (direction x y) (direction x y)‖ ≤ 1 := by
  rw [norm_rankOne]
  exact (mul_le_of_le_one_right (norm_nonneg _) (direction_norm x y)).trans (direction_norm x y)

theorem phiOne_int (e : Endpoints) (H : Coefficients s w κ η) (hx : x ∈ s) :
    Integrable (phiOne e w η x) (dom s) := by
  have hi := (H.mass_int hx).bdd_mul (c:=2*H.a₁)
    ((aestronglyMeasurable_const (b:=η x)).add (e.meas H x))
    ((ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet).mono fun _ hy => e.cap H hx hy)
  have hm := direction_meas x
  exact hi.smul_bdd 1 (rank_cont.measurable.comp
    (hm.prodMk hm)).aestronglyMeasurable (ae_of_all _ (dir_tensor_bound x))

theorem phiOne_norm (e : Endpoints) (H : Coefficients s w κ η) (hx : x ∈ s) :
    ‖∫ y, phiOne e w η x y ∂dom s‖ ≤
      2 * H.a₁ * (Real.sqrt (volume.real s) * Real.sqrt H.M) := by
  have ha := H.ap.trans_le ((H.shear x hx).1.trans (H.shear x hx).2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (H.rows.mass hx) (by positivity : 0 ≤ 2 * H.a₁))
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((H.mass_int hx).const_mul _)
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with y hy
  rw [phiOne,norm_smul,norm_mul]
  apply (mul_le_of_le_one_right (by positivity) (dir_tensor_bound x y)).trans
  rw [Real.norm_of_nonneg (H.rows.nn x hx y hy)]
  exact mul_le_mul_of_nonneg_right (e.cap H hx hy) (H.rows.nn x hx y hy)

theorem test_operator_integral {F : V → Op3} (hf : Integrable F (dom s)) (u v : V) :
    ⟪(∫ y, F y ∂dom s) u,v⟫ = ∫ y, ⟪F y u,v⟫ ∂dom s := by
  rw [ContinuousLinearMap.integral_apply hf,real_inner_comm]
  rw [← integral_inner (𝕜:=ℝ) (hf.apply_continuousLinearMap u)]
  exact integral_congr_ae (ae_of_all _ fun y => real_inner_comm ..)

theorem phiOne_form (e : Endpoints) (H : Coefficients s w κ η) (hx : x ∈ s) (u v : V) :
    ⟪(∫ y, phiOne e w η x y ∂dom s) u,v⟫ =
      ∫ y, ((η x + e.other η x y) * w x y) *
        (⟪u, direction x y⟫ * ⟪v, direction x y⟫) ∂dom s := by
  rw [test_operator_integral (phiOne_int e H hx)]
  apply integral_congr_ae
  filter_upwards with y
  rw [phiOne,op_scale,rankOne_apply,real_inner_smul_left,
    real_inner_smul_left,real_inner_comm (direction x y) u,real_inner_comm (direction x y) v]

#print axioms op_scale
#print axioms scaled_outer
#print axioms phiOne_eq
#print axioms baseTerm_eq
#print axioms Endpoints.bounds
#print axioms Endpoints.meas
#print axioms Endpoints.cap
#print axioms dir_tensor_bound
#print axioms phiOne_int
#print axioms phiOne_norm
#print axioms test_operator_integral
#print axioms phiOne_form

end NonLocalLib.Application.P4.Body

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open InnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {x : V}

theorem chain_int (H : Coefficients s w κ η) (hx : x ∈ s) :
    Integrable (fun p : V × V => w x p.1 * w p.1 p.2) ((dom s).prod (dom s)) := by
  have := H.rows.finite
  have hm := (H.mass_int hx).aestronglyMeasurable.comp_fst.mul H.weight
  have hs := ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet
  refine (integrable_prod_iff hm).mpr ⟨hs.mono fun z hz =>
    (H.mass_int hz).const_mul (w x z), ?_⟩
  refine ((H.mass_int hx).mul_const (rowCap s H.M)).mono_nonneg hm.norm.integral_prod_right'
    (ae_of_all _ fun z => integral_nonneg fun _ => norm_nonneg _) ?_
  filter_upwards [hs] with z hz
  calc
    _ = ∫ y, w x z * w z y ∂dom s := by
      apply integral_congr_ae
      filter_upwards [hs] with y hy
      exact Real.norm_of_nonneg (mul_nonneg (H.rows.nn x hx z hz) (H.rows.nn z hz y hy))
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (H.rows.mass hz) (H.rows.nn x hx z hz)

theorem tensor_dist_le (H : Coefficients s w κ η) {z y : V}
    (hx : x ∈ s) (hz : z ∈ s) (hy : y ∈ s) :
    ‖rankOne ℝ (x-z) (z-y)‖ ≤ diam s ^ 2 := by
  rw [norm_rankOne,← dist_eq_norm,← dist_eq_norm,sq]
  exact mul_le_mul (dist_le_diam_of_mem H.rows.bounded hx hz)
    (dist_le_diam_of_mem H.rows.bounded hz hy) dist_nonneg diam_nonneg

theorem crossTerm_int (H : Coefficients s w κ η) (hx : x ∈ s) :
    Integrable (Function.uncurry (crossTerm s w κ η x)) ((dom s).prod (dom s)) := by
  obtain ⟨T,_,ht⟩ := H.tau_bound
  have hs := ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet
  have hf := (Measure.quasiMeasurePreserving_fst (ν:=dom s)).ae hs
  have hg := (Measure.quasiMeasurePreserving_snd (μ:=dom s)).ae hs
  have hi := (chain_int H hx).bdd_mul (c:=T) H.tau_meas.comp_fst
    (hf.mono fun p hp => by rw [Real.norm_eq_abs]; exact ht p.1 hp)
  have hc : Continuous (fun p : V × V => (x-p.1,p.1-p.2)) := by fun_prop
  refine hi.smul_bdd (diam s ^ 2) (rank_cont.comp hc).aestronglyMeasurable ?_
  filter_upwards [hf,hg] with p hp hq
  exact tensor_dist_le H hx hp hq

theorem cross_fixed_left (H : Coefficients s w κ η) (hx : x ∈ s) {y : V} (hy : y ∈ s) :
    Integrable (crossTerm s w κ η x y) (dom s) := by
  have hi := ((H.mass_int hy).const_mul (w x y)).const_mul (tau s w κ η y)
  have hc : Continuous (fun z : V => (x-y,y-z)) := by fun_prop
  refine hi.smul_bdd (diam s ^ 2) (rank_cont.comp hc).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with z hz
  exact tensor_dist_le H hx hy hz

theorem cross_fixed_right (H : Coefficients s w κ η) (hx : x ∈ s) {y : V} (hy : y ∈ s) :
    Integrable (fun z => crossTerm s w κ η x z y) (dom s) := by
  obtain ⟨T,_,ht⟩ := H.tau_bound
  have hs := ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet
  have hi : Integrable (fun z => w x z * w z y) (dom s) := by
    apply ((H.rows.square x hx).integrable_mul (H.rows.square y hy)).congr
    filter_upwards [hs] with z hz
    exact congrArg (w x z * ·) (H.symmetric z hz y hy)
  have hb := hi.bdd_mul (c:=T) H.tau_meas
    (hs.mono fun z hz => by rw [Real.norm_eq_abs]; exact ht z hz)
  have hc : Continuous (fun z : V => (x-z,z-y)) := by fun_prop
  refine hb.smul_bdd (diam s ^ 2) (rank_cont.comp hc).aestronglyMeasurable ?_
  filter_upwards [hs] with z hz
  exact tensor_dist_le H hx hz hy

/-- The cancellation uses Fubini for the full signed operator. -/
theorem cross_cancel (H : Coefficients s w κ η) (hx : x ∈ s) :
    (∫ y, (∫ z, crossTerm s w κ η x z y ∂dom s) -
      (∫ z, crossTerm s w κ η x y z ∂dom s) ∂dom s) = 0 := by
  have hi := crossTerm_int H hx
  exact (integral_sub hi.integral_prod_right hi.integral_prod_left).trans
    (sub_eq_zero.mpr (integral_integral_swap hi).symm)

#print axioms chain_int
#print axioms tensor_dist_le
#print axioms crossTerm_int
#print axioms cross_fixed_left
#print axioms cross_fixed_right
#print axioms cross_cancel

end NonLocalLib.Application.P4.Body

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open InnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {x : V}

def outerMap : V →L[ℝ] V →L[ℝ] Op3 := rankOne ℝ

def baseLine (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (x y : V) : Op3 :=
  tau s w κ η x • rankOne ℝ (firstRow s w x) (rowVector w x y)

theorem baseTerm_int (H : Coefficients s w κ η) (hx : x ∈ s) (y : V) :
    Integrable (fun z => baseTerm s w κ η x z y) (dom s) :=
  (tau s w κ η x • outerMap.flip (rowVector w x y)).integrable_comp (H.vector_int hx)

theorem baseTerm_row (H : Coefficients s w κ η) (hx : x ∈ s) (y : V) :
    (∫ z, baseTerm s w κ η x z y ∂dom s) = baseLine s w κ η x y :=
  (tau s w κ η x • outerMap.flip (rowVector w x y)).integral_comp_comm (H.vector_int hx)

theorem baseLine_int (H : Coefficients s w κ η) (hx : x ∈ s) :
    Integrable (baseLine s w κ η x) (dom s) :=
  (tau s w κ η x • outerMap (firstRow s w x)).integrable_comp (H.vector_int hx)

theorem baseLine_row (H : Coefficients s w κ η) (hx : x ∈ s) :
    (∫ y, baseLine s w κ η x y ∂dom s) =
      tau s w κ η x • rankOne ℝ (firstRow s w x) (firstRow s w x) :=
  (tau s w κ η x • outerMap (firstRow s w x)).integral_comp_comm (H.vector_int hx)

theorem threeTerms_int (H : Coefficients s w κ η) (hx : x ∈ s) {y : V} (hy : y ∈ s) :
    Integrable (threeTerms s w κ η x y) (dom s) :=
  ((cross_fixed_right H hx hy).sub (cross_fixed_left H hx hy)).add (baseTerm_int H hx y)

theorem phiTwo_split (H : Coefficients s w κ η) (hx : x ∈ s) :
    phiTwo s w κ η x =ᵐ[dom s] fun y =>
      (∫ z, crossTerm s w κ η x z y ∂dom s) -
      (∫ z, crossTerm s w κ η x y z ∂dom s) + baseLine s w κ η x y := by
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with y hy
  have ha := cross_fixed_right H hx hy
  have hb := cross_fixed_left H hx hy
  unfold phiTwo threeTerms
  exact (integral_add (ha.sub hb) (baseTerm_int H hx y)).trans
    (congrArg₂ (· + ·) (integral_sub ha hb) (baseTerm_row H hx y))

theorem phiTwo_split_int (H : Coefficients s w κ η) (hx : x ∈ s) :
    Integrable (fun y => (∫ z, crossTerm s w κ η x z y ∂dom s) -
      (∫ z, crossTerm s w κ η x y z ∂dom s)) (dom s) :=
  (crossTerm_int H hx).integral_prod_right.sub (crossTerm_int H hx).integral_prod_left

theorem phiTwo_int (H : Coefficients s w κ η) (hx : x ∈ s) :
    Integrable (phiTwo s w κ η x) (dom s) :=
  ((phiTwo_split_int H hx).add (baseLine_int H hx)).congr (phiTwo_split H hx).symm

theorem phiTwo_row (H : Coefficients s w κ η) (hx : x ∈ s) :
    (∫ y, phiTwo s w κ η x y ∂dom s) =
      tau s w κ η x • rankOne ℝ (firstRow s w x) (firstRow s w x) := by
  rw [integral_congr_ae (phiTwo_split H hx),integral_add (phiTwo_split_int H hx)
    (baseLine_int H hx),cross_cancel H hx,zero_add,baseLine_row H hx]

-- claim: P4-result-4@1
/-- Page 212. Integrating the two exchanged parts of (28b) gives zero.
This does not require continuity of the influence function. -/
theorem matrix29_split (e : Endpoints) (H : Coefficients s w κ η) (hx : x ∈ s) :
    matrix29 e s w κ η x = (∫ y, phiOne e w η x y ∂dom s) +
      tau s w κ η x • rankOne ℝ (firstRow s w x) (firstRow s w x) := by
  rw [matrix29,integral_add (phiOne_int e H hx) (phiTwo_int H hx),phiTwo_row H hx]

theorem op_add (S T : Op3) (u : V) : (S+T) u = S u + T u := rfl

theorem matrix29_form (e : Endpoints) (H : Coefficients s w κ η) (hx : x ∈ s) (u v : V) :
    ⟪matrix29 e s w κ η x u,v⟫ =
      (∫ y, ((η x + e.other η x y) * w x y) *
        (⟪u, direction x y⟫ * ⟪v, direction x y⟫) ∂dom s) +
      tau s w κ η x * (⟪u,firstRow s w x⟫ * ⟪v,firstRow s w x⟫) := by
  rw [matrix29_split e H hx,op_add,inner_add_left,
    phiOne_form e H hx,op_scale,rankOne_apply,real_inner_smul_left,real_inner_smul_left,
    real_inner_comm (firstRow s w x) u,real_inner_comm (firstRow s w x) v]

theorem matrix29_symmetric (e : Endpoints) (H : Coefficients s w κ η) (hx : x ∈ s)
    (u v : V) : ⟪matrix29 e s w κ η x u,v⟫ = ⟪u,matrix29 e s w κ η x v⟫ := by
  rw [real_inner_comm _ u,matrix29_form e H hx,matrix29_form e H hx]
  simp only [mul_comm (⟪v,_⟫ : ℝ) (⟪u,_⟫ : ℝ)]

#print axioms baseTerm_int
#print axioms baseTerm_row
#print axioms baseLine_int
#print axioms baseLine_row
#print axioms threeTerms_int
#print axioms phiTwo_split
#print axioms phiTwo_split_int
#print axioms phiTwo_int
#print axioms phiTwo_row
#print axioms matrix29_split
#print axioms op_add
#print axioms matrix29_form
#print axioms matrix29_symmetric

end NonLocalLib.Application.P4.Body
