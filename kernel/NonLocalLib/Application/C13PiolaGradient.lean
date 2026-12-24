module

public import NonLocalLib.Application.C13PiolaHeat
public import NonLocalLib.Application.C9SchwartzJumps
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Module
open NonLocalLib.Kernel.Fractional NonLocalLib.Kernel.Translation
open scoped RealInnerProductSpace NNReal ENNReal ContDiff Real

namespace NonLocalLib.Application.C13.Piola

variable {n k : ℕ} {s : ℝ}
local notation "E" => Space n
local notation "I" => Fin k
local notation "P" => Equiv.Perm (Fin k)


open NonLocalLib.Application.C10.Inversion

variable {u : Space n → ℝ}

theorem signed_factor [NeZero n] (hs : 0 < s) :
    prefactor n s = -C10.normalization n s := by
  have eq : prefactor n s = -((n:ℝ)+s-1) * C9.gammaRiesz n (1-s) := by
    rw [prefactor,C9.gammaRiesz,show (n:ℝ)-(1-s)=(n:ℝ)+s-1 by ring]
    ring
  rw [eq,C9.factor_eq hs,factor]
  have p := denomPos (n:=n) hs
  field_simp

theorem signed_grad [NeZero n] (hs : 0 < s) (u : E → ℝ) (x : E) :
    Ds s u x = -C10.grad s u x := by
  rw [Ds,C10.grad,signed_factor hs,neg_smul,gradient,gradient,← integral_smul]
  congr 2
  funext z
  rw [NonLocalLib.Kernel.Translation.slope,NonLocalLib.Kernel.Translation.slope,
    kernel_scale (C10.normalization n s)]
  rw [smul_comm]

theorem direction [NeZero n] (hs : 0 < s) (lt : s < 1)
    (d : ContDiff ℝ ∞ u) (c : HasCompactSupport u) (v x : E) :
    ⟪v,C10.grad s u x⟫ = C9.potential s (ordinary u v) x := by
  rw [potentialSmooth hs lt d c,C9.potential_eq hs,measurePotential,
    ← integral_add_left_eq_self (fun y => riesz s (x-y) • ordinary u v y) x]
  simp [smul_eq_mul,riesz]

theorem partial_potential [NeZero n] (lt : s < 1)
    (d : ContDiff ℝ ∞ u) (c : HasCompactSupport u) (v x : E) :
    fderiv ℝ (C9.potential s u) x v = C9.potential s (ordinary u v) x :=
  C9.derivativeRiesz lt _ c (d.of_le (by simp)) x v

theorem good_partial [NeZero n] (hs : 0 < s) (lt : s < 1)
    (d : ContDiff ℝ ∞ u) (c : HasCompactSupport u) (v : E) :
    Good (fun x => ⟪v,Ds s u x⟫) := by
  obtain ⟨hd,hc⟩ := ordinarySmooth d c v
  have sm : ContDiff ℝ 1 (C9.potential s (ordinary u v)) :=
    hc.contDiff_convolution_right _ (C9.kernel_local lt) (hd.of_le (by simp))
  have p := fun x => direction hs lt d c v x
  simp only [signed_grad hs,inner_neg_right]
  obtain ⟨_,_,_,_,B,b⟩ := smoothGradient hs lt d c
  obtain ⟨_,_,_,_,L,l⟩ := smoothGradient hs lt hd hc
  refine ⟨by simp only [p]; exact sm.neg,⟨(‖v‖ * B).toNNReal,fun x => ?_⟩,L.toNNReal,?_⟩
  · rw [norm_neg]
    exact ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (b x)
      (norm_nonneg _))).trans (Real.le_coe_toNNReal _)
  simp only [p]
  apply lipschitzWith_of_nnNorm_fderiv_le (sm.neg.differentiable one_ne_zero)
  intro x
  change ‖fderiv ℝ (fun x => -C9.potential s (ordinary u v) x) x‖ ≤ (L.toNNReal:ℝ)
  rw [fderiv_fun_neg,norm_neg]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [partial_potential lt hd hc,← direction hs lt hd hc,real_inner_comm]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((l x).trans (Real.le_coe_toNNReal _)) (norm_nonneg _))

theorem mixed_ordinary (d : ContDiff ℝ ∞ u) (v w : E) :
    ordinary (ordinary u v) w = ordinary (ordinary u w) v := by
  funext x
  have b : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (d.fderiv_right (m:=1) (by simp)).differentiable one_ne_zero x
  unfold ordinary
  rw [fderiv_clm_apply b (differentiableAt_const v),fderiv_clm_apply b (differentiableAt_const w)]
  simpa using (d.contDiffAt (x:=x)).isSymmSndFDerivAt (by simp) w v

theorem mixed_partial [NeZero n] (hs : 0 < s) (lt : s < 1)
    (d : ContDiff ℝ ∞ u) (c : HasCompactSupport u) (v w x : E) :
    fderiv ℝ (fun y => ⟪v,Ds s u y⟫) x w = fderiv ℝ (fun y => ⟪w,Ds s u y⟫) x v := by
  obtain ⟨dv,cv⟩ := ordinarySmooth d c v
  obtain ⟨dw,cw⟩ := ordinarySmooth d c w
  simp only [signed_grad hs,inner_neg_right,direction hs lt d c,fderiv_fun_neg]
  change -(fderiv ℝ (C9.potential s (ordinary u v)) x w) =
    -(fderiv ℝ (C9.potential s (ordinary u w)) x v)
  rw [partial_potential lt dv cv,partial_potential lt dw cw,mixed_ordinary d v w]

theorem smooth_pv [NeZero n] (hs : 0 < s) (lt : s < 1)
    (d : ContDiff ℝ ∞ u) (c : HasCompactSupport u) (x : E) :
    Integrable (massRow s u x) ∧
    Principal x (gradRow s u x) (gradient volume (kernel 1 s) u x) := by
  have m : Integrable (gradRow s u x) := by
    have i := (smoothGradient hs lt d c).2.1 x
    have p := normPos n (show -1 < s by linarith) lt
    have eq (z : E) : C10.Inversion.increment s u x z =
        C10.normalization n s • gradRow s u x (x+z) := by
      rw [C13.increment,C10.Inversion.increment,NonLocalLib.Kernel.Translation.slope,
        NonLocalLib.Kernel.Translation.slope,kernel_scale (C10.normalization n s),smul_comm]
    have a : Integrable (fun z => gradRow s u x (x+z)) := by
      apply (i.smul (C10.normalization n s)⁻¹).congr
      filter_upwards with z
      rw [Pi.smul_apply,eq,inv_smul_smul₀ p.ne']
    simpa only [← add_assoc,add_neg_cancel,zero_add] using a.comp_add_left (-x)
  constructor
  · apply m.norm.congr
    filter_upwards with y
    rw [gradRow,norm_smul,kernel_norm hs,Real.norm_eq_abs,
      abs_sub_comm (u x),mul_one_div,massRow]
  · have eq : (∫ y, gradRow s u x y) = gradient volume (kernel 1 s) u x := by
      rw [← integral_add_left_eq_self _ x]
      simp only [C13.increment,gradient]
    rw [← eq]
    exact principal_of_integrable x m

open Metric

def basis (j : Fin n) : E := EuclideanSpace.basisFun (Fin n) ℝ j

def coord (U : E → E) (i : Fin n) (x : E) := ⟪basis i,U x⟫

theorem coord_smooth {U : E → E} (d : ContDiff ℝ ∞ U) (c : HasCompactSupport U) (i : Fin n) :
    ContDiff ℝ ∞ (coord U i) ∧ HasCompactSupport (coord U i) :=
  ⟨contDiff_const.inner ℝ d,c.comp_left (g:=fun z => ⟪basis i,z⟫) (inner_zero_right _)⟩

variable (a b : Fin k ↪o Fin n)

/-- The minor selected in Definition 4.1(a), with one row per
component of U and one column per differentiation direction. -/
def entries (s : ℝ) (U : E → E) (i j : I) (x : E) :=
  ⟪basis (b j),Ds s (coord U (a i)) x⟫

/-- Embed the transpose of the adjugate in the selected row and
column slots of the original n-by-n array, as in Definition 4.1(b).
All other entries are zero. -/
def embedded (s : ℝ) (U : E → E) (i : Fin n) : E → E :=
  ∑ r, if a r = i then row (cof (entries a b s U) r) (fun j => basis (b j)) else 0

theorem selected (s : ℝ) (U : E → E) (r : I) :
    embedded a b s U (a r) = row (cof (entries a b s U) r) (fun j => basis (b j)) := by
  simp [embedded,a.injective.eq_iff]

theorem outside (s : ℝ) (U : E → E) {i} (h : ∀ r, a r ≠ i) :
    embedded a b s U i = 0 := by
  simp [embedded,h]

theorem row_properties [NeZero n] (hs : 0 < s) (lt : s < 1) {U : E → E}
    (d : ContDiff ℝ ∞ U) (c : HasCompactSupport U) (i : Fin n) :
    Good (embedded a b s U i) ∧
      ∀ x, divergence volume (kernel 1 s) (embedded a b s U i) x = 0 := by
  by_cases h : ∃ r, a r = i
  · obtain ⟨r,rfl⟩ := h
    rw [selected]
    let v := fun j => basis (b j)
    have g (i j) : Good (entries a b s U i j) :=
      good_partial hs lt (coord_smooth d c (a i)).1 (coord_smooth d c (a i)).2 _
    have m (i j l x) : fderiv ℝ (entries a b s U i j) x (v l) =
        fderiv ℝ (entries a b s U i l) x (v j) :=
      mixed_partial hs lt (coord_smooth d c (a i)).1 (coord_smooth d c (a i)).2 _ _ _
    have z := cancellation (entries a b s U) v
      (fun i j => (g i j).smooth.differentiable one_ne_zero) m r
    exact ⟨good_row (good_cof g r) v,divergence_zero hs lt (good_cof g r) v z⟩
  rw [outside a b s U (not_exists.mp h)]
  exact ⟨good_const _,fun x => by simp [divergence,trace]⟩

theorem coordinate (x : E) (i : Fin n) : ⟪basis i,x⟫ = x i := by
  rw [basis,EuclideanSpace.basisFun_inner]

theorem basis_coord (i j : Fin n) :
    ⟪basis i,basis j⟫ = if j = i then (1:ℝ) else 0 := by
  rw [coordinate]
  simp [basis,EuclideanSpace.basisFun_apply,eq_comm]

theorem on_minor (s : ℝ) (U : E → E) (r j : I) (x : E) :
    embedded a b s U (a r) x (b j) =
      (Matrix.of fun i l => Ds s (fun y => U y (a i)) x (b l)).adjugate j r := by
  rw [← coordinate,selected,row,inner_sum]
  simp only [real_inner_smul_right,basis_coord,b.injective.eq_iff,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have e (i) : coord U i = fun y => U y i := funext (fun y => coordinate _ _)
  simp only [cof,entries,e,coordinate]

theorem outside_column (s : ℝ) (U : E → E) {j : Fin n} (h : ∀ l, b l ≠ j)
    (i : Fin n) (x : E) : embedded a b s U i x j = 0 := by
  by_cases e : ∃ r, a r = i
  · obtain ⟨r,rfl⟩ := e
    rw [← coordinate,selected,row,inner_sum]
    simp [real_inner_smul_right,basis_coord,h]
  rw [outside a b s U (not_exists.mp e)]
  simp

-- claim: C13-t4-2@1
/-- Bellido, Cueto and Mora-Corral, Theorem 4.2 (2020, p. 972).
For every choice of strictly increasing rows and columns and every
smooth compactly supported vector map, the embedded cofactor has
zero fractional divergence row by row. The defining tails converge
absolutely, and the centered principal values exist at every point.
The proof uses the potential representation of the signed gradient,
commuting second derivatives, and Gaussian integration by parts. -/
theorem fractionalPiola [NeZero n] [NeZero k] (hs : 0 < s) (lt : s < 1)
    {U : E → E} (d : ContDiff ℝ ∞ U) (c : HasCompactSupport U) :
    (∀ i x, Integrable (massRow s (coord U i) x) ∧
      Principal x (gradRow s (coord U i) x) (gradient volume (kernel 1 s) (coord U i) x)) ∧
    ∀ i x, let φ := embedded a b s U i
      (∀ r : ℝ, 0 < r → IntegrableOn
        (fun y => ‖φ x + φ y‖ / ‖x-y‖ ^ ((n:ℝ)+s)) (ball x r)ᶜ) ∧
      Principal x (divRow s φ x) 0 ∧ divs s φ x = 0 := by
  refine ⟨fun i => smooth_pv hs lt (coord_smooth d c i).1 (coord_smooth d c i).2,?_⟩
  intro i x φ
  obtain ⟨g,z⟩ := row_properties a b hs lt d c i
  have p := row_pv hs lt g x
  rw [z,neg_zero] at p
  exact ⟨fun _ h => row_tail hs lt h g x,p,by unfold φ divs; rw [z,mul_zero]⟩

#print axioms fractionalPiola

end NonLocalLib.Application.C13.Piola
