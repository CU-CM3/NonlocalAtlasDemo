module

public import NonLocalLib.Application.G7Tests
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G7Taylor

open MeasureTheory Set Metric NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Tests

variable {d : ℕ} {u : Vec d → ℝ} {h F : ℝ}

def D (u : Vec d → ℝ) := fderiv ℝ u
def H (u : Vec d → ℝ) := fderiv ℝ (D u)
def directional (u : Vec d → ℝ) (z x : Vec d) := H u x z z

def e (i : Fin d) : Vec d := EuclideanSpace.single i 1
def grad (u : Vec d → ℝ) (i : Fin d) := D u 0 (e i)
def hess (u : Vec d → ℝ) (i j : Fin d) := H u 0 (e i) (e j)

theorem coord (z : Vec d) : ∑ i, z i • e i = z := by
  ext j
  simp [e,EuclideanSpace.single,Pi.single_apply,mul_ite]

theorem first (u : Vec d → ℝ) (z : Vec d) :
    D u 0 z = linear (grad u) z := by
  calc
    _ = D u 0 (∑ i, z i • e i) := by rw [coord]
    _ = _ := by simp [linear,grad,map_sum,mul_comm]

theorem second (u : Vec d → ℝ) (z : Vec d) :
    H u 0 z z = quad (hess u) z := by
  calc
    _ = H u 0 (∑ i, z i • e i) (∑ j, z j • e j) := by rw [coord]
    _ = _ := by
      have he (j : Fin d) : (∑ i, z i • H u 0 (e i)) (e j) =
          ∑ i, z i * H u 0 (e i) (e j) := by
        let L := ContinuousLinearMap.apply ℝ ℝ (e j)
        change L (∑ i, z i • H u 0 (e i)) = _
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ => map_smul L _ _)
      simp only [map_sum,map_smul,smul_eq_mul,he,Finset.mul_sum,quad,hess]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      ring

theorem short {t : ℝ} (ht : t ∈ Ioo 0 h)
    {z : Vec d} (hz : ‖z‖ < 2) : t • z ∈ ball 0 (2*h) := by
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.1.le,mul_comm]
  exact (mul_lt_mul_of_pos_right hz ht.1).trans (mul_lt_mul_of_pos_left ht.2 (by norm_num))

/-- Version at scale h using exactly two derivatives. -/
private theorem expansion (hu : ContDiff ℝ 2 u) (x y : Vec d) (hh : 0 < h) :
    ∃ t ∈ Ioo (0 : ℝ) h, u (x + h • y) - u x =
      h * D u x y + h^2 * H u (x + t • y) y y / 2 := by
  have hd : ContDiff ℝ 1 (D u) := hu.fderiv_right (by norm_num)
  let p := fun t : ℝ => x + t • y
  have hp (t : ℝ) : HasDerivAt p y t := by
    simpa [p] using (((hasDerivAt_id' t).smul_const y).const_add x)
  let f := fun t : ℝ => u (p t) - t * D u x y
  let g := fun t : ℝ => D u (p t) y
  have hf (t : ℝ) : HasDerivAt f (g t - D u x y) t := by
    have hv : HasDerivAt (fun t => u (p t)) (g t) t :=
      ((hu.differentiable (by norm_num)) (p t)).hasFDerivAt.comp_hasDerivAt t (hp t)
    simpa only [one_mul] using! hv.sub ((hasDerivAt_id' t).mul_const (D u x y))
  have hg (t : ℝ) : HasDerivAt g (H u (p t) y y) t := by
    have hv : HasDerivAt (fun t => D u (p t)) (H u (p t) y) t :=
      ((hd.differentiable one_ne_zero) (p t)).hasFDerivAt.comp_hasDerivAt t (hp t)
    simpa only [map_zero, add_zero] using hv.clm_apply (hasDerivAt_const t y)
  have hsq (t : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2 * t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  obtain ⟨r, hr, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f
    (fun t => g t - D u x y) hh
    (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt).continuousOn
    (fun t _ => hf t) (fun t => t^2) (fun t => 2*t)
    (continuous_iff_continuousAt.mpr fun t => (hsq t).continuousAt).continuousOn
    (fun t _ => hsq t)
  obtain ⟨t, ht, he'⟩ := exists_hasDerivAt_eq_slope g (fun t => H u (p t) y y) hr.1
    (continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt).continuousOn
    (fun t _ => hg t)
  refine ⟨t, ⟨ht.1, ht.2.trans hr.2⟩, ?_⟩
  simp only [f, g, p, zero_smul, add_zero, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0)]
    at he he'
  rw [eq_div_iff hr.1.ne'] at he'
  rw [← he'] at he
  apply mul_right_cancel₀ hr.1.ne'
  linarith only [he]


structure DensityBound (u : Vec d → ℝ) (h F : ℝ) : Prop where
  smooth : ContDiff ℝ 2 u
  pos : 0 < F
  val : ∀ v ∈ ball 0 (2*h), |u v| ≤ F
  first : ∀ v ∈ ball 0 (2*h), ‖D u v‖ ≤ F
  second : ∀ v ∈ ball 0 (2*h), ‖H u v‖ ≤ F

theorem displacement (hh : 0 < h) {z : Vec d} (hz : ‖z‖ < 2) : h • z ∈ ball 0 (2*h) := by
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hh.le,mul_comm]
  exact mul_lt_mul_of_pos_right hz hh

theorem density_order (hh : 0 < h) (hu : DensityBound u h F) {z : Vec d} (hz : ‖z‖ < 2) :
    |u (h • z) - u 0| ≤ (2*F)*h := by
  have hv := displacement hh hz
  have h0 : (0 : Vec d) ∈ ball 0 (2*h) := mem_ball_self (by positivity)
  have H := (convex_ball (0:Vec d) (2*h)).norm_image_sub_le_of_norm_fderiv_le
    (fun v _ => hu.smooth.differentiable (by norm_num) v) hu.first h0 hv
  rw [Real.norm_eq_abs,sub_zero] at H
  have hn := mem_ball.mp hv
  rw [dist_zero_right] at hn
  exact H.trans ((mul_le_mul_of_nonneg_left hn.le hu.pos.le).trans_eq (by ring))

theorem density_second (hh : 0 < h) (hu : DensityBound u h F) {z : Vec d} (hz : ‖z‖ < 2) :
    |u (h • z) - (u 0 + h * linear (grad u) z)| ≤ (2*F)*h^2 := by
  obtain ⟨t,ht,e⟩ := expansion hu.smooth 0 z hh
  rw [zero_add,zero_add,first] at e
  have hb := hu.second _ (short ht hz)
  have h₁ : ‖H u (t • z) z‖ ≤ F*2 := by
    exact ((H u (t • z)).le_opNorm z).trans (mul_le_mul hb hz.le (norm_nonneg _) hu.pos.le)
  have h₂ : |H u (t • z) z z| ≤ F*2*2 :=
    ((H u (t • z) z).le_opNorm z).trans (mul_le_mul h₁ hz.le (norm_nonneg _)
      (mul_nonneg hu.pos.le (by norm_num)))
  rw [← sub_sub,show u (h • z)-u 0-h*linear (grad u) z = h^2*H u (t • z) z z/2 by linarith,
    abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg h)]

structure Cubic (u : Vec d → ℝ) (h β : ℝ) : Prop where
  smooth : ContDiff ℝ 3 u
  nonneg : 0 ≤ β
  first : ‖D u 0‖ ≤ β
  second : ‖H u 0‖ ≤ β
  third : ∀ v ∈ ball 0 (2*h), ∀ z, ‖fderiv ℝ (directional u z) v‖ ≤ β*‖z‖^2

variable {β : ℝ}

theorem third (hh : 0 < h) (hu : Cubic u h β) {z : Vec d} (hz : ‖z‖ < 2) :
    |u (h • z)-u 0-h*linear (grad u) z-h^2/2*quad (hess u) z| ≤ (4*β)*h^3 := by
  obtain ⟨t,ht,he⟩ := expansion (hu.smooth.of_le (by norm_num)) 0 z hh
  rw [zero_add,zero_add,first] at he
  have h0 : (0 : Vec d) ∈ ball 0 (2*h) := mem_ball_self (by positivity)
  have hH : ContDiff ℝ 1 (H u) := by
    have hD : ContDiff ℝ 2 (D u) := hu.smooth.fderiv_right (by norm_num)
    exact hD.fderiv_right (by norm_num)
  have hv := short ht hz
  have hd : Differentiable ℝ (directional u z) :=
    ((hH.differentiable one_ne_zero).clm_apply (differentiable_const z)).clm_apply (differentiable_const z)
  have hb := (convex_ball (0:Vec d) (2*h)).norm_image_sub_le_of_norm_fderiv_le
    (fun v _ => hd v) (fun v hv => hu.third v hv z) h0 hv
  rw [sub_zero,Real.norm_eq_abs] at hb
  have ht' := mem_ball.mp hv
  rw [dist_zero_right] at ht'
  have hn := hu.nonneg
  have h₂ : |H u (t • z) z z-H u 0 z z| ≤ β*2^2*(2*h) :=
    hb.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz.le _) hn)
      ht'.le (norm_nonneg _) (by positivity))
  have e' : u (h • z)-u 0-h*linear (grad u) z-h^2/2*quad (hess u) z =
      h^2/2*(H u (t • z) z z-H u 0 z z) := by
    rw [← second]
    linarith only [he]
  rw [e',abs_mul,abs_of_nonneg (by positivity : 0 ≤ h^2/2)]
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq (by ring)

theorem chart_test {E : Type} [MeasurableSpace E] {μ : Measure E} {P : Profile d}
    {A : Chart P μ h} {φ : E → ℝ} {x : E} (hh : 0 < h)
    (hs : ∀ y, A.w x y ≠ 0 → ‖A.D x y‖ < 2)
    (hu : Cubic u h β) (h0 : φ x = u 0)
    (hv : ∀ y, A.w x y ≠ 0 → φ y = u (h • A.D x y)) :
    Test A x φ (grad u) (hess u) (4*β) := by
  have hn := hu.nonneg
  have he (i : Fin d) : ‖e i‖ = 1 := by simp [e,EuclideanSpace.single]
  have hle : β ≤ 4*β := by linarith
  refine ⟨by positivity,fun i => ?_,fun i j => ?_,fun y hy => ?_⟩
  · have b := (D u 0).le_opNorm (e i)
    rw [he,mul_one] at b
    exact b.trans (hu.first.trans hle)
  · have b := (H u 0).le_opNorm (e i)
    have c := (H u 0 (e i)).le_opNorm (e j)
    rw [he,mul_one] at b c
    exact c.trans (b.trans (hu.second.trans hle))
  rw [G7Tests.residual,h0,hv y hy]
  exact third hh hu (hs y hy)

#print axioms density_order
#print axioms density_second
#print axioms chart_test

end NonLocalLib.Application.G7Taylor
