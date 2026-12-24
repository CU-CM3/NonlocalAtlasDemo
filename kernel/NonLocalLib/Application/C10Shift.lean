module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10Inversion
public import NonLocalLib.Application.C10RoundTwoOrders
public import NonLocalLib.Application.C10BVApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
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

def delta (s : ℝ) (h x : Space n) := recoveryKernel s x - recoveryKernel s (x-h)

def axis (n : ℕ) [NeZero n] : Space n := EuclideanSpace.basisFun (Fin n) ℝ 0

theorem unit (n : ℕ) [NeZero n] : ‖axis n‖ = 1 :=
  (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 _

theorem near [NeZero n] (hs : 0 < s) (hs' : s < 1) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (recoveryKernel (n:=n) s) (ball 0 R) := by
  have hn : 1 ≤ n := NeZero.one_le
  have hnear : IntegrableOn (fun z : Space n => ‖z‖^(-(n:ℝ)+s)) (ball 0 R) := by
    rw [integrableOn_fun_norm_addHaar volume (f:=fun r => r^(-(n:ℝ)+s))]
    have ht : IntegrableOn (fun r : ℝ => r^(-1+s)) (Ioo 0 R) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by linarith)
    apply ht.congr_fun _ measurableSet_Ioo
    intro r hr
    dsimp only
    rw [smul_eq_mul,← Real.rpow_natCast,← Real.rpow_add hr.1]
    congr 1
    simp [Space,Nat.cast_sub hn]
    ring
  exact hnear.integrable.mono' (by unfold recoveryKernel; fun_prop)
    (ae_of_all _ fun z => (recoveryNorm hs' z).le)

theorem tailBound (hs : s < 1) {h x : Space n} (hh : ‖h‖ = 1) (hx : 2 ≤ ‖x‖) :
    let p := -(n:ℝ)-1+s
    ‖delta s h x‖ ≤ (1 + ‖p‖ * (1/2:ℝ)^(p-1) * 2) * ‖x‖^p := by
  let p := -(n:ℝ)-1+s
  have hp : p < 0 := by
    have hn : 0 ≤ (n:ℝ) := by positivity
    unfold p
    linarith
  have hx' : 0 < ‖x‖ := by linarith
  have hlo : ‖x‖ / 2 ≤ ‖x-h‖ := by
    have h' := norm_sub_norm_le x h
    linarith
  have hhi : ‖x-h‖ ≤ 2*‖x‖ := by linarith [norm_sub_le x h]
  have hd : ∀ r ∈ Ici (‖x‖/2), DifferentiableAt ℝ (fun r => r^p) r :=
    fun r hr => (Real.hasDerivAt_rpow_const (Or.inl
      ((show 0 < ‖x‖/2 by positivity).trans_le (mem_Ici.mp hr)).ne')).differentiableAt
  have hm : ∀ r ∈ Ici (‖x‖/2), ‖deriv (fun y => y^p) r‖ ≤ ‖p‖ * (‖x‖/2)^(p-1) := by
    intro r hr
    have hr' : 0 < r := (show 0 < ‖x‖/2 by positivity).trans_le (mem_Ici.mp hr)
    rw [Real.deriv_rpow_const,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg hr'.le _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hr
      (by linarith)) (norm_nonneg _)
  have hnorm : ‖‖x‖ - ‖x-h‖‖ ≤ 1 := by
    simpa [hh] using abs_norm_sub_norm_le x (x-h)
  have hv : ‖‖x‖ ^ p - ‖x-h‖ ^ p‖ ≤ ‖p‖ * (‖x‖/2)^(p-1) :=
    ((convex_Ici _).norm_image_sub_le_of_norm_deriv_le hd hm hlo
      (show ‖x‖ ∈ Ici (‖x‖/2) by rw [mem_Ici]; linarith)).trans
      (mul_le_of_le_one_right (by positivity) hnorm)
  have he : delta s h x = ‖x‖^p • h + (‖x‖^p - ‖x-h‖^p) • (x-h) := by
    unfold delta recoveryKernel p
    simp only [sub_smul,smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,hh,mul_one,Real.norm_of_nonneg (by positivity)]
  refine (add_le_add le_rfl (mul_le_mul hv hhi (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [show ‖x‖/2 = 1/2 * ‖x‖ by ring,Real.mul_rpow (by norm_num) (by positivity),
    Real.rpow_sub_one hx'.ne']
  dsimp only [p]
  field_simp

#print axioms tailBound

theorem unitIntegrable [NeZero n] (hs : 0 < s) (hs' : s < 1)
    {h : Space n} (hh : ‖h‖ = 1) : Integrable (delta s h) := by
  rw [← integrableOn_univ,← union_compl_self (ball (0:Space n) 2)]
  apply IntegrableOn.union
  · have hi := (integrable_indicator_iff measurableSet_ball).mpr
      (near (n:=n) hs hs' (by norm_num : (0:ℝ) < 3))
    apply (near hs hs' (by norm_num : (0:ℝ) < 2)).sub
    apply ((hi.comp_add_right (-h)).integrableOn).congr_fun _ measurableSet_ball
    intro x hx
    have h' : x + -h ∈ ball (0:Space n) 3 := by
      have ha : ‖x‖ < 2 := by simpa using hx
      rw [mem_ball_zero_iff]
      linarith [norm_add_le x (-h),norm_neg h]
    dsimp only
    rw [indicator_of_mem h',sub_eq_add_neg]
  · let p := -(n:ℝ)-1+s
    let C := 1 + ‖p‖ * (1/2:ℝ)^(p-1) * 2
    have hi : Integrable (fun z : Space n =>
        majorant (Module.finrank ℝ (Space n)) C (1-s) 0 (1/2) ‖z‖) :=
      majorant_integrable (by linarith) (by linarith) _ _ _
    apply hi.integrableOn.integrable.mono' (by unfold delta recoveryKernel; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
    have hx : 2 ≤ ‖z‖ := by simpa using hz
    apply (tailBound hs' hh hx).trans_eq
    simp only [majorant,Space,finrank_euclideanSpace_fin,
      ite_eq_right (by linarith : ¬ ‖z‖ ≤ 1),C,p]
    rw [show -(n:ℝ)-(1-s) = -(n:ℝ)-1+s by ring]
    ring

#print axioms unitIntegrable

theorem Kscale {r : ℝ} (hr : 0 < r) (A : Space n ≃ₗᵢ[ℝ] Space n)
    (s : ℝ) (z : Space n) :
    recoveryKernel s (r • A z) = r^(-(n:ℝ)+s) • A (recoveryKernel s z) := by
  unfold recoveryKernel
  rw [norm_smul,Real.norm_of_nonneg hr.le,A.norm_map,
    Real.mul_rpow hr.le (norm_nonneg _),A.map_smul,smul_smul,smul_smul]
  have he : r^(-(n:ℝ)+s) = r^(-(n:ℝ)-1+s) * r := by
    rw [← Real.rpow_add_one hr.ne',show -(n:ℝ)-1+s+1 = -(n:ℝ)+s by ring]
  rw [he]
  ring_nf

theorem scaleCost [NeZero n] {h : Space n} (hh : h ≠ 0) (s : ℝ) :
    ∃ A : Space n ≃ₗᵢ[ℝ] Space n, ∀ x,
      ‖delta s h (‖h‖ • A x)‖ = ‖h‖^(-(n:ℝ)+s) * ‖delta s (axis n) x‖ := by
  let w := ‖h‖⁻¹ • h
  have hw : ‖axis n‖ = ‖w‖ := (unit n).trans (norm_smul_inv_norm (𝕜:=ℝ) hh).symm
  let A := (Submodule.span ℝ {axis n - w})ᗮ.reflection
  have ha : A (axis n) = w := Submodule.reflection_sub hw
  have he : ‖h‖ • A (axis n) = h := by
    rw [ha,show w = ‖h‖⁻¹ • h from rfl,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hh),one_smul]
  refine ⟨A,?_⟩
  intro x
  have hsub : ‖h‖ • A x - h = ‖h‖ • A (x-axis n) := by rw [map_sub,smul_sub,he]
  have hp := norm_pos_iff.mpr hh
  rw [delta,hsub,Kscale hp,Kscale hp,← smul_sub,← map_sub,norm_smul,A.norm_map,
    Real.norm_of_nonneg (by positivity)]
  rfl

def raw (n : ℕ) [NeZero n] (s : ℝ) := ∫ x, ‖delta s (axis n) x‖

/-- The translation constant in (3.21). -/
def gamma (n : ℕ) [NeZero n] (s : ℝ) := normalization n (-s) * raw n s

theorem shift [NeZero n] (hs : 0 < s) (hs' : s < 1) (h : Space n) :
    Integrable (delta s h) ∧ (∫ x, ‖delta s h x‖) = raw n s * ‖h‖^s := by
  by_cases hh : h = 0
  · have hzero : delta s h = 0 := by ext x; simp [hh,delta]
    rw [hzero]
    simp [hh,Real.zero_rpow hs.ne']
  have hp := norm_pos_iff.mpr hh
  obtain ⟨A,he⟩ := scaleCost hh s
  let g := fun x => ‖delta s h (‖h‖ • x)‖
  have h1 : g ∘ A = fun x => ‖h‖^(-(n:ℝ)+s) * ‖delta s (axis n) x‖ := funext he
  have hm : Measurable (delta s h) := by unfold delta recoveryKernel; fun_prop
  constructor
  · apply (integrable_norm_iff hm.aestronglyMeasurable).mp
    apply (integrable_comp_smul_iff volume _ hp.ne').mp
    change Integrable g
    rw [← A.measurePreserving.integrable_comp_emb A.toHomeomorph.measurableEmbedding,h1]
    exact (unitIntegrable hs hs' (unit n)).norm.const_mul _
  · have hi := A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding g
    change (∫ x, (g ∘ A) x) = ∫ x, g x at hi
    rw [h1,integral_const_mul] at hi
    unfold g at hi
    rw [volume.integral_comp_smul_of_nonneg (fun x => ‖delta s h x‖) ‖h‖
      (hR:=hp.le),smul_eq_mul,show Module.finrank ℝ (Space n) = n by simp [Space]] at hi
    have hi' := congrArg (fun x => ‖h‖^n * x) hi
    rw [← mul_assoc _ _ (∫ x, ‖delta s h x‖),mul_inv_cancel₀ (by positivity),one_mul] at hi'
    rw [← hi']
    unfold raw
    rw [← mul_assoc,← Real.rpow_natCast,← Real.rpow_add hp,
      show (n:ℝ)+(-(n:ℝ)+s) = s by ring,mul_comm]

#print axioms shift

theorem gammaPos [NeZero n] (hs : 0 < s) (hs' : s < 1) : 0 < gamma n s := by
  refine mul_pos (normPos _ (by linarith) (by linarith)) ?_
  have hi := (unitIntegrable hs hs' (unit n)).norm
  apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => norm_nonneg _) hi).mpr
  let U := {x | ⟪x,axis n⟫ ∈ Ioo (0:ℝ) 1}
  have hu : IsOpen U := isOpen_Ioo.preimage (continuous_id.inner continuous_const)
  have hn : U.Nonempty := by
    refine ⟨(1/2 : ℝ) • axis n,?_⟩
    change ⟪(1/2:ℝ) • axis n,axis n⟫ ∈ Ioo (0:ℝ) 1
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,unit]
    norm_num
  refine (hu.measure_pos volume hn).trans_le (measure_mono ?_)
  intro x hx
  have h₀ : 0 < ⟪x,axis n⟫ := hx.1
  have h₁ : ⟪x-axis n,axis n⟫ < 0 := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq,unit,one_pow,sub_neg]
    exact hx.2
  have hx₀ : x ≠ 0 := by intro h; simp [h] at h₀
  have hx₁ : x-axis n ≠ 0 := by intro h; simp [h] at h₁
  show ‖delta s (axis n) x‖ ≠ 0
  rw [norm_ne_zero_iff,delta,sub_ne_zero]
  intro he
  have hh := congrArg (fun y => ⟪y,axis n⟫) he
  simp only [recoveryKernel,real_inner_smul_left] at hh
  exact (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx₀) _) h₀).not_ge
    (hh.trans_le (mul_nonpos_of_nonneg_of_nonpos (by positivity) h₁.le))

#print axioms gammaPos

end Inversion

end NonLocalLib.Application.C10
