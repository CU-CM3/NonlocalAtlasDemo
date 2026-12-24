module

public import NonLocalLib.Application.S15CartesianPoisson
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# S15 · Quadratic variation after removal of the Hessian

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), 607–625.
https://doi.org/10.1093/imanum/dry011

This file gives derivative estimates for the residual in the proof
of Theorem 3.8. The estimates hold before division by the interpolation
weight, across all orthants including the origin.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Cartesian
open MeasureTheory Set NonLocalLib.Kernel NonLocalLib.Kernel.SymmetricMoments

variable {d : ℕ} {h R M K B : ℝ} {x y z v : Site d} {D : Set (Site d)} {u : Site d → ℝ}

def tensorH (u : Site d → ℝ) := fderiv ℝ (fderiv ℝ u)

def HessChange (u : Site d → ℝ) (x y : Site d) :=
  tensorH u (x+y) + tensorH u (x-y) - (2 : ℝ) • tensorH u x

def hessTail (u : Site d → ℝ) (x y : Site d) :=
  ∫ t in (0 : ℝ)..1, (1-t) • iteratedFDeriv ℝ 2 (tensorH u) (x+t • y) (fun _ => y)

lemma hess_taylor (hu : SmoothAround D K u) (hx : x ∈ D) (hy : ‖y‖ ≤ K) :
    tensorH u (x+y) = tensorH u x + fderiv ℝ (tensorH u) x y + hessTail u x y := by
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ (1+1) (tensorH u) (x+t • y) := by
    have hd := hu x hx _ (segment_norm ht hy)
    exact (hd.fderiv_right (m := 3) (by norm_num)).fderiv_right (by norm_num)
  have ht := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) hp
  rw [ht]
  norm_num [Finset.sum_range_succ,Nat.factorial,iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply,hessTail]

lemma dominated_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ) (w : E) : ‖b • w‖ ≤ ‖b‖ * ‖w‖ := norm_smul_le _ _

lemma hess_bound (hb : FourthBound D K u B) (hx : x ∈ D) (hy : ‖y‖ ≤ K) :
    ‖hessTail u x y‖ ≤ B * ‖y‖^2 := by
  have h (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) :
      ‖(1-t) • iteratedFDeriv ℝ 2 (tensorH u) (x+t • y) (fun _ => y)‖ ≤ B * ‖y‖^2 := by
    rw [uIoc_of_le zero_le_one] at ht
    apply (dominated_smul (1-t) (iteratedFDeriv ℝ 2 (tensorH u) (x+t • y) (fun _ => y))).trans
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg (iteratedFDeriv ℝ 2 (tensorH u) (x+t • y) (fun _ => y))) (sub_le_self _ ht.1.le))
    have hm := (iteratedFDeriv ℝ 2 (tensorH u) (x+t • y)).le_opNorm (fun _ => y)
    have h₁ : ‖iteratedFDeriv ℝ 2 (tensorH u) (x+t • y)‖ ≤ B := by
      rw [tensorH,norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
      exact hb x hx _ (segment_norm ⟨ht.1.le,ht.2⟩ hy)
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      hm.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  simpa [hessTail] using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun t : ℝ => (1-t) • iteratedFDeriv ℝ 2 (tensorH u) (x+t • y) (fun _ => y)) h

lemma hess_change (hu : SmoothAround D K u) (hb : FourthBound D K u B)
    (hx : x ∈ D) (hy : ‖y‖ ≤ K) : ‖HessChange u x y‖ ≤ 2 * B * ‖y‖^2 := by
  have hn : ‖-y‖ ≤ K := (norm_neg _).le.trans hy
  have he : HessChange u x y = hessTail u x y + hessTail u x (-y) := by
    rw [HessChange,sub_eq_add_neg x,hess_taylor hu hx hy,hess_taylor hu hx hn,
      map_neg,two_smul ℝ (tensorH u x)]
    abel
  rw [he]
  have hm := hess_bound hb hx hn
  rw [norm_neg] at hm
  exact ((norm_add_le (hessTail u x y) (hessTail u x (-y))).trans (add_le_add (hess_bound hb hx hy) hm)).trans_eq (by ring)

def defect (u : Site d → ℝ) (x y : Site d) : ℝ := increment u x y - directional 2 u x y

def slope (u : Site d → ℝ) (x y : Site d) : Site d →L[ℝ] ℝ :=
  fderiv ℝ u (x+y) - fderiv ℝ u (x-y) - (2 : ℝ) • tensorH u x y

lemma slope_zero (u : Site d → ℝ) (x : Site d) : slope u x 0 = 0 := by simp [slope]

lemma Hess_symmetry (hu : SmoothAround D K u) (hx : x ∈ D) (hK : 0 ≤ K)
    (y z : Site d) : tensorH u x y z = tensorH u x z y := by
  have hd : ContDiffAt ℝ 4 u x := by simpa using hu x hx 0 (by simpa)
  exact (hd.isSymmSndFDerivAt (by norm_num [minSmoothness_of_isRCLikeNormedField])).eq _ _

variable {a : ℝ → Site d} {t : ℝ}

lemma smooth_pair (hu : SmoothAround D K u) (hx : x ∈ D) (hy : ‖y‖ ≤ K) :
    ContDiffAt ℝ 4 u (x+y) ∧ ContDiffAt ℝ 4 u (x-y) := by
  rw [sub_eq_add_neg]
  exact ⟨hu _ hx _ hy,hu _ hx _ ((norm_neg _).le.trans hy)⟩

lemma defect_derivative (hu : SmoothAround D K u) (hx : x ∈ D) (ha : HasDerivAt a z t)
    (hy : ‖a t‖ ≤ K) :
    HasDerivAt (fun s => defect u x (a s)) (slope u x (a t) z) t := by
  obtain ⟨hp,hm⟩ := smooth_pair hu hx hy
  have h₁ := (hp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (ha.const_add x)
  have h₂ := (hm.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (ha.const_sub x)
  have h₃ := ((tensorH u x).hasFDerivAt.comp_hasDerivAt t ha).clm_apply ha
  have hi := ((h₁.add h₂).sub_const (2*u x)).sub h₃
  have hs := Hess_symmetry hu hx ((norm_nonneg _).trans hy) z (a t)
  simp only [Function.comp_def, map_neg, hs] at hi
  have he (s : ℝ) : directional 2 u x (a s) = tensorH u x (a s) (a s) :=
    iteratedFDeriv_two_apply u x _
  simp only [defect,increment,he,slope,sub_apply,
    smul_apply,smul_eq_mul]
  convert hi using 1
  ring

lemma slope_derivative (hu : SmoothAround D K u) (hx : x ∈ D) (ha : HasDerivAt a z t)
    (hy : ‖a t‖ ≤ K) (v : Site d) :
    HasDerivAt (fun s => slope u x (a s) v) (HessChange u x (a t) z v) t := by
  obtain ⟨hp,hm⟩ := smooth_pair hu hx hy
  have h₁ := ((hp.fderiv_right (m := 3) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt t (ha.const_add x)
  have h₂ := ((hm.fderiv_right (m := 3) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt t (ha.const_sub x)
  have h₃ := ((tensorH u x).hasFDerivAt.comp_hasDerivAt t ha).const_smul (2 : ℝ)
  have hi := ((h₁.sub h₂).sub h₃).clm_apply (hasDerivAt_const t v)
  change HasDerivAt (fun s => slope u x (a s) v) _ _ at hi
  convert hi using 1
  simp only [HessChange,tensorH,sub_apply,
    add_apply,smul_apply,smul_eq_mul,map_neg,map_zero,neg_apply]
  ring

lemma line_estimate {f g : ℝ → ℝ} {C : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ C) : |f 1 - f 0| ≤ C := by
  simpa using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (C := C) (fun t ht => (h t ht).hasDerivWithinAt)
    (fun t ht => by simpa using hg t ht) (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)

lemma along {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : ‖y‖ ≤ M) (hz : ‖z‖ ≤ M) :
    ‖y+t • (z-y)‖ ≤ M := by
  have hc := convex_closedBall (0 : Site d) M
  have hm := hc (show y ∈ Metric.closedBall (0 : Site d) M by simpa)
    (show z ∈ Metric.closedBall (0 : Site d) M by simpa)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rw [Metric.mem_closedBall,dist_zero_right] at hm
  rw [show y + t • (z-y) = (1-t) • y + t • z by
    rw [sub_smul,one_smul,smul_sub]; abel]
  exact hm

lemma affine_line (y v : Site d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => y + s • v) v t := by
  simpa using ((hasDerivAt_id' t).smul_const v).const_add y

lemma slope_lipschitz (hu : SmoothAround D K u) (hb : FourthBound D K u B)
    (hB : 0 ≤ B) (hx : x ∈ D) (hy : ‖y‖ ≤ K) (hz : ‖z‖ ≤ K)
    (hy' : ‖y‖ ≤ M) (hz' : ‖z‖ ≤ M) (v : Site d) :
    |slope u x z v - slope u x y v| ≤ 2 * B * M^2 * ‖z-y‖ * ‖v‖ := by
  let a (t : ℝ) := y + t • (z-y)
  have ha (t : ℝ) : HasDerivAt a (z-y) t := affine_line y (z-y) t
  have hh (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    slope_derivative hu hx (ha t) (along ht hy hz) v
  have hq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |HessChange u x (a t) (z-y) v| ≤ 2 * B * M^2 * ‖z-y‖ * ‖v‖ := by
    have hm := (hess_change hu hb hx (along ht hy hz)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (along ht hy' hz') 2)
        (by positivity : 0 ≤ 2*B))
    rw [← Real.norm_eq_abs]
    apply ((HessChange u x (a t) (z-y)).le_opNorm v).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply ((HessChange u x (a t)).le_opNorm (z-y)).trans
    exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)
  simpa [a] using line_estimate hh hq

lemma slope_length (hu : SmoothAround D K u) (hb : FourthBound D K u B)
    (hB : 0 ≤ B) (hx : x ∈ D) (hy : ‖y‖ ≤ K) (v : Site d) :
    |slope u x y v| ≤ 2 * B * ‖y‖^3 * ‖v‖ := by
  have hz : ‖(0 : Site d)‖ ≤ ‖y‖ := by simp
  have h := slope_lipschitz hu hb hB hx (hz.trans hy) hy hz le_rfl v
  simp only [slope_zero,zero_apply,sub_zero] at h
  exact h.trans_eq (by ring)

lemma defect_estimate (hu : SmoothAround D K u) (hb : FourthBound D K u B)
    (hB : 0 ≤ B) (hx : x ∈ D) (hy : ‖y‖ ≤ K) (hz : ‖z‖ ≤ K)
    (hy' : ‖y‖ ≤ M) (hz' : ‖z‖ ≤ M) :
    |defect u x z - defect u x y - slope u x y (z-y)| ≤ 2 * B * M^2 * ‖z-y‖^2 := by
  let a (t : ℝ) := y + t • (z-y)
  have ha (t : ℝ) : HasDerivAt a (z-y) t := affine_line y (z-y) t
  have hh (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    (defect_derivative hu hx (ha t) (along ht hy hz)).sub
      ((hasDerivAt_id' t).mul_const (slope u x y (z-y)))
  have hq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |slope u x (a t) (z-y) - 1 * slope u x y (z-y)| ≤ 2 * B * M^2 * ‖z-y‖^2 := by
    rw [one_mul]
    apply (slope_lipschitz hu hb hB hx hy (along ht hy hz) hy' (along ht hy' hz') (z-y)).trans
    have hn : ‖a t - y‖ ≤ ‖z-y‖ := by
      rw [show a t - y = t • (z-y) by unfold a; abel]
      exact segment_norm ht le_rfl
    rw [sq ‖z-y‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) (norm_nonneg _)
  have he := line_estimate hh hq
  simp [a] at he
  rw [map_sub]
  exact le_trans (le_of_eq (congrArg abs (by ring))) he

#print axioms hess_change
#print axioms slope_lipschitz
#print axioms slope_length
#print axioms defect_estimate

end NonLocalLib.Application.S15.Cartesian
