module

public import NonLocalLib.Application.P4MatrixBounds
public import NonLocalLib.Application.P4Tensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P4 · Testing the tensor action and exchanging the bond endpoints
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open InnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {x : V}

def shearFlux (w : V → V → ℝ) (η : V → ℝ) (u : V → V) (x y : V) : Tensor :=
  (η x * w x y) • (adjoint u x y).transpose

theorem direction_rev (x y : V) : direction y x = -direction x y := by
  rw [direction,direction,dist_comm y x,← neg_sub x y,smul_neg]

theorem adjoint_rev (u : V → V) (x y : V) : adjoint u y x = adjoint u x y := by
  change -Matrix.vecMulVec (u x - u y).ofLp (direction y x).ofLp =
    -Matrix.vecMulVec (u y - u x).ofLp (direction x y).ofLp
  rw [direction_rev,← neg_sub (u y) (u x),WithLp.ofLp_neg,WithLp.ofLp_neg]
  ext
  simp [Matrix.vecMulVec_apply]
  ring

theorem flux_sum (H : Coefficients s w κ η) (hx : x ∈ s) {y : V} (hy : y ∈ s)
    (u : V → V) :
    shearFlux w η u x y + shearFlux w η u y x =
    ((η x + η y) * w x y) • (adjoint u x y).transpose := by
  rw [shearFlux,shearFlux,adjoint_rev u x y,H.symmetric x hx y hy,← add_smul,add_mul]

theorem shear_project (u : V → V) (x y : V) :
    (adjoint u x y).transpose.mulVec (direction x y).ofLp =
      -((rankOne ℝ (direction x y) (direction x y)) (u y - u x)).ofLp := by
  change (-Matrix.vecMulVec (u y - u x).ofLp (direction x y).ofLp).transpose.mulVec
    (direction x y).ofLp = _
  rw [Matrix.transpose_neg,Matrix.transpose_vecMulVec,Matrix.neg_mulVec,
    Matrix.vecMulVec_mulVec,rankOne_apply,EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial,WithLp.ofLp_smul]
  congr 1
  funext i
  simp [Pi.smul_apply, mul_comm]

/-- Pointwise action of the first summand of -L in (12), before
integration. The sign corresponds to u(x) - u(y). -/
theorem shear_flux_action (H : Coefficients s w κ η) (hx : x ∈ s) {y : V} (hy : y ∈ s)
    (u : V → V) :
    (shearFlux w η u x y + shearFlux w η u y x).mulVec (direction x y).ofLp =
      (phiOne .paired w η x y (u x - u y)).ofLp := by
  rw [flux_sum H hx hy,Matrix.smul_mulVec,shear_project,phiOne,op_scale,
    ← neg_sub (u y) (u x),map_neg,WithLp.ofLp_smul,WithLp.ofLp_neg]
  rfl

theorem endpoints_agree (H : Coefficients s w κ η) (hx : x ∈ s)
    (hc : ∀ᵐ y ∂dom s, η y = η x) :
    matrix29 .printed s w κ η x = matrix29 .paired s w κ η x := by
  rw [matrix29_split _ H hx,matrix29_split _ H hx]
  congr 1
  apply integral_congr_ae
  filter_upwards [hc] with y hy
  simp only [phiOne,Endpoints.other,hy]

#print axioms direction_rev
#print axioms adjoint_rev
#print axioms flux_sum
#print axioms shear_project
#print axioms shear_flux_action
#print axioms endpoints_agree

end NonLocalLib.Application.P4.Body

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open InnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {x : V}

theorem chain_square (H : Coefficients s w κ η) (hx : x ∈ s) :
    MemLp (fun p : V × V => w x p.1 * w p.1 p.2) 2 ((dom s).prod (dom s)) := by
  have hm := (chain_int H hx).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  have hm' := (hm.aemeasurable.pow_const 2).aestronglyMeasurable
  have hs := ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet
  have hi : ∀ z ∈ s, Integrable (fun y => w z y ^ 2) (dom s) :=
    fun z hz => (memLp_two_iff_integrable_sq (H.mass_int hz).aestronglyMeasurable).mp
      (H.rows.square z hz)
  refine (integrable_prod_iff hm').mpr ⟨?_,?_⟩
  · filter_upwards [hs] with z hz
    change Integrable (fun y => (w x z * w z y)^2) (dom s)
    simp only [mul_pow]
    exact (hi z hz).const_mul _
  refine ((hi x hx).mul_const H.M).mono_nonneg hm'.norm.integral_prod_right'
    (ae_of_all _ fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
  filter_upwards [hs] with z hz
  change (∫ y, ‖(w x z * w z y)^2‖ ∂dom s) ≤ w x z ^ 2 * H.M
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (H.rows.cap z hz) (sq_nonneg _)

theorem crossTerm_square (H : Coefficients s w κ η) (hx : x ∈ s) :
    MemLp (Function.uncurry (crossTerm s w κ η x)) 2 ((dom s).prod (dom s)) := by
  obtain ⟨T,hT,ht⟩ := H.tau_bound
  have hs := ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet
  refine (((chain_square H hx).const_mul T).mul_const (diam s ^ 2)).mono'
    (crossTerm_int H hx).aestronglyMeasurable ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=dom s)).ae hs,
    (Measure.quasiMeasurePreserving_snd (μ:=dom s)).ae hs] with p hz hy
  obtain ⟨z,y⟩ := p
  have hp := mul_nonneg (H.rows.nn x hx z hz) (H.rows.nn z hz y hy)
  change ‖crossTerm s w κ η x z y‖ ≤ T * (w x z * w z y) * diam s ^ 2
  rw [crossTerm,norm_smul,norm_mul,Real.norm_of_nonneg hp,Real.norm_eq_abs]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (ht z hz) hp) (tensor_dist_le H hx hz hy)
    (norm_nonneg _) (mul_nonneg hT hp)

theorem action_integrable {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    {F : Y → Op3} {v : Y → V} (hf : MemLp F 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun y => F y (v y)) μ := by
  have hm : Continuous (fun p : Op3 × V => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hf.norm.integrable_mul hv.norm).mono'
    (hm.comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hv.aestronglyMeasurable))
    (ae_of_all _ fun y => (F y).le_opNorm (v y))

theorem phiOne_square (e : Endpoints) (H : Coefficients s w κ η) (hx : x ∈ s) :
    MemLp (phiOne e w η x) 2 (dom s) := by
  refine ((H.rows.square x hx).const_mul (2 * H.a₁)).mono'
    (phiOne_int e H hx).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with y hy
  rw [phiOne,norm_smul,norm_mul]
  apply (mul_le_of_le_one_right (by positivity) (dir_tensor_bound x y)).trans
  rw [Real.norm_of_nonneg (H.rows.nn x hx y hy)]
  exact mul_le_mul_of_nonneg_right (e.cap H hx hy) (H.rows.nn x hx y hy)

theorem rowVector_square (H : Coefficients s w κ η) (hx : x ∈ s) :
    MemLp (rowVector w x) 2 (dom s) := by
  refine ((H.rows.square x hx).mul_const (diam s)).mono' (H.vector_int hx).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with y hy
  rw [rowVector,norm_smul,Real.norm_of_nonneg (H.rows.nn x hx y hy),← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (dist_le_diam_of_mem H.rows.bounded hx hy) (H.rows.nn x hx y hy)

theorem baseLine_square (H : Coefficients s w κ η) (hx : x ∈ s) :
    MemLp (baseLine s w κ η x) 2 (dom s) := by
  refine (((rowVector_square H hx).norm.const_mul ‖firstRow s w x‖).const_mul
    ‖tau s w κ η x‖).mono' (baseLine_int H hx).aestronglyMeasurable ?_
  filter_upwards with y
  rw [baseLine,norm_smul,norm_rankOne]

#print axioms chain_square
#print axioms crossTerm_square
#print axioms action_integrable
#print axioms phiOne_square
#print axioms rowVector_square
#print axioms baseLine_square

end NonLocalLib.Application.P4.Body

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open InnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {x : V}

def crossRow (s : Set V) (k : V → V → Op3) (y : V) : Op3 :=
  (∫ z, k z y ∂dom s) - (∫ z, k y z ∂dom s)

def crossAction (s : Set V) (k : V → V → Op3) (v : V → V) (z : V) : V :=
  ∫ y, k z y (v y - v z) ∂dom s

theorem op_sub (T U : Op3) (v : V) : (T - U) v = T v - U v := rfl

theorem exchange_action [IsFiniteMeasure (dom s)] {k : V → V → Op3} {v : V → V}
    (hk : MemLp (Function.uncurry k) 2 ((dom s).prod (dom s))) (hv : MemLp v 2 (dom s)) :
    Integrable (fun y => crossRow s k y (v y)) (dom s) ∧
    Integrable (crossAction s k v) (dom s) ∧
    (∫ y, crossRow s k y (v y) ∂dom s) = ∫ z, crossAction s k v z ∂dom s := by
  have ha : Integrable (fun p : V × V => k p.1 p.2 (v p.2)) ((dom s).prod (dom s)) :=
    action_integrable hk (hv.comp_snd _)
  have hb : Integrable (fun p : V × V => k p.1 p.2 (v p.1)) ((dom s).prod (dom s)) :=
    action_integrable hk (hv.comp_fst _)
  have hi := hk.integrable (by norm_num)
  have hf : (fun y => crossRow s k y (v y)) =ᵐ[dom s]
      (fun y => (∫ z, k z y (v y) ∂dom s) - (∫ z, k y z (v y) ∂dom s)) := by
    filter_upwards [hi.prod_left_ae,hi.prod_right_ae] with y hal har
    rw [crossRow,op_sub]
    exact congrArg₂ (· - ·) (ContinuousLinearMap.integral_apply hal _)
      (ContinuousLinearMap.integral_apply har _)
  have hg : crossAction s k v =ᵐ[dom s]
      (fun z => (∫ y, k z y (v y) ∂dom s) - (∫ y, k z y (v z) ∂dom s)) := by
    filter_upwards [ha.prod_right_ae,hb.prod_right_ae] with z haz hbz
    simp only [crossAction,map_sub]
    exact integral_sub haz hbz
  refine ⟨(ha.integral_prod_right.sub hb.integral_prod_left).congr hf.symm,
    (ha.integral_prod_left.sub hb.integral_prod_left).congr hg.symm,?_⟩
  rw [integral_congr_ae hf,integral_congr_ae hg]
  have i₁ : Integrable (fun y => ∫ z, k z y (v y) ∂dom s) (dom s) := ha.integral_prod_right
  have i₂ : Integrable (fun z => ∫ y, k z y (v z) ∂dom s) (dom s) := hb.integral_prod_left
  have i₃ : Integrable (fun z => ∫ y, k z y (v y) ∂dom s) (dom s) := ha.integral_prod_left
  rw [integral_sub i₁ i₂,integral_sub i₃ i₂]
  exact congrArg (· - _) ((integral_prod_symm _ ha).symm.trans (integral_prod _ ha))

variable {u : V → V}

/-- For a field v on the other endpoint, apply (28b) before collapsing
the two integrated terms. -/
theorem phiTwo_action (H : Coefficients s w κ η) (hx : x ∈ s) (hu : MemLp u 2 (dom s)) :
    Integrable (fun y => phiTwo s w κ η x y (u y)) (dom s) ∧
    Integrable (crossAction s (crossTerm s w κ η x) u) (dom s) ∧
    (∫ y, phiTwo s w κ η x y (u y) ∂dom s) =
      (∫ z, crossAction s (crossTerm s w κ η x) u z ∂dom s) +
      ∫ y, baseLine s w κ η x y (u y) ∂dom s := by
  have := H.rows.finite
  obtain ⟨hf,hg,he⟩ := exchange_action (crossTerm_square H hx) hu
  have hb := action_integrable (baseLine_square H hx) hu
  have hs : (fun y => phiTwo s w κ η x y (u y)) =ᵐ[dom s] fun y =>
      crossRow s (crossTerm s w κ η x) y (u y) + baseLine s w κ η x y (u y) := by
    filter_upwards [phiTwo_split H hx] with y hy
    rw [hy,op_add]
    rfl
  refine ⟨(hf.add hb).congr hs.symm,hg,?_⟩
  rw [integral_congr_ae hs,integral_add hf hb,he]

#print axioms op_sub
#print axioms exchange_action
#print axioms phiTwo_action

end NonLocalLib.Application.P4.Body
