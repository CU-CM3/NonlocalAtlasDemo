module

public import NonLocalLib.Application.P3Energy
public import NonLocalLib.Application.P3Homogeneous
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.P3.Spectral

open NonLocalLib.Kernel.SecondOrder

/-!
# P3 · Duhamel's formula on a spectral component

The spectral parameter a is the square root of a multiplier eigenvalue.
The common expression a=0 is included. We integrate a Wronskian by
absolute continuity, retaining the full integrable-in-time load.
-/

def mul (c : ℝ) : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ

theorem mul_apply (c x : ℝ) : mul c x = c*x := rfl

def S (a t : ℝ) := P3Homogeneous.sine a t
def C (a t : ℝ) := cos (a*t)
def D (a t : ℝ) := -a * sin (a*t)

theorem S_eq {a : ℝ} (ha : a ≠ 0) : S a = fun t => sin (a*t)/a := by
  funext t
  by_cases ht : t = 0
  · simp [S,P3Homogeneous.sine,ht]
  rw [S,P3Homogeneous.sine,sinc_of_ne_zero (mul_ne_zero ha ht)]
  field_simp

theorem derivS (a t : ℝ) : HasDerivAt (S a) (C a t) t := by
  by_cases ha : a = 0
  · have e : S 0 = fun x => x := by funext x; simp [S,P3Homogeneous.sine]
    rw [ha,e]
    simpa [C] using hasDerivAt_id' t
  rw [S_eq ha,C]
  have h := ((hasDerivAt_id' t).const_mul a).sin.div_const a
  convert h using 1
  field_simp

theorem derivC (a t : ℝ) : HasDerivAt (C a) (D a t) t := by
  change HasDerivAt (fun x => cos (a*x)) _ _
  convert ((hasDerivAt_id' t).const_mul a).cos using 1
  unfold D
  ring

theorem derivD (a t : ℝ) : HasDerivAt (D a) (-a^2*C a t) t := by
  change HasDerivAt (fun x => -a*sin (a*x)) _ _
  convert (((hasDerivAt_id' t).const_mul a).sin.const_mul (-a)) using 1
  unfold C
  ring

variable {a x y T t : ℝ} {u v b : ℝ → ℝ}

private theorem smooth {F G : ℝ → ℝ} (h : ∀ t, HasDerivAt F (G t) t)
    (g : Continuous G) : ContDiff ℝ 1 F := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (h t).differentiableAt,?_⟩
  exact g.congr (fun t => (h t).deriv.symm)

private theorem wronskian (h : Mild (mul (-a^2)) b x y T u v)
    (hT : 0 < T) (hb : IntervalIntegrable b volume 0 T) (ht : t ∈ Icc 0 T)
    (F G : ℝ → ℝ) (df : ∀ r, HasDerivAt F (G r) r)
    (dg : ∀ r, HasDerivAt G (-a^2*F r) r) :
    G 0*u t + F 0*v t =
      G t*x + F t*y + ∫ s in (0:ℝ)..t, F (t-s)*b s := by
  let W := fun s => G (t-s)*u s + F (t-s)*v s
  let B := fun s => mul (-a^2) (u s) + b s
  have hi : IntervalIntegrable B volume 0 T := by
    have hc := (mul (-a^2)).continuous.comp_continuousOn h.continuous_position
    rw [← uIcc_of_le hT.le] at hc
    exact hc.intervalIntegrable.add hb
  have hv : AbsolutelyContinuousOnInterval v 0 T := by
    have hc : ContDiffOn ℝ 1 (fun _ : ℝ => y) (uIcc 0 T) := contDiffOn_const
    apply (hc.absolutelyContinuousOnInterval.fun_add
      (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr
    rw [uIcc_of_le hT.le]
    exact fun r hr => (h.momentum r hr).symm
  have hu : ContDiffOn ℝ 1 u (uIcc 0 T) := by
    rw [uIcc_of_le hT.le,contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)]
    refine ⟨fun s hs => (h.first s hs).differentiableWithinAt,?_⟩
    apply (h.continuous_velocity hT.le hb).congr
    exact fun s h₀ => (h.first s h₀).derivWithin (uniqueDiffOn_Icc hT s h₀)
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun r => (df r).continuousAt
  have cg : Continuous G := continuous_iff_continuousAt.mpr fun r => (dg r).continuousAt
  have hf := smooth df cg
  have hg := smooth dg (continuous_const.mul cf)
  have ht' : ContDiff ℝ 1 (fun s => t-s) := contDiff_const.sub contDiff_id
  have hw : AbsolutelyContinuousOnInterval W 0 t := by
    have a₁ : ContDiffOn ℝ 1 (fun s => G (t-s)*u s) (uIcc 0 T) :=
      (hg.comp ht').contDiffOn.mul hu
    have a₂ : ContDiffOn ℝ 1 (fun s => F (t-s)) (uIcc 0 T) := (hf.comp ht').contDiffOn
    apply (a₁.absolutelyContinuousOnInterval.fun_add
      (a₂.absolutelyContinuousOnInterval.fun_mul hv)).mono
    rw [uIcc_of_le ht.1,uIcc_of_le hT.le]
    exact Icc_subset_Icc_right ht.2
  have derivEq : (∫ s in (0:ℝ)..t, deriv W s) =
      ∫ s in (0:ℝ)..t, F (t-s)*b s := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le ht.1]
    filter_upwards [hi.ae_hasDerivAt_integral,show ∀ᵐ x : ℝ, x ≠ T from by simp [ae_iff]] with s he hs'
    intro hs
    have hp : s ∈ Ioo 0 T := ⟨hs.1,lt_of_le_of_ne (hs.2.trans ht.2) hs'⟩
    have hn := Icc_mem_nhds hp.1 hp.2
    have hus := (h.first s (Ioo_subset_Icc_self hp)).hasDerivAt hn
    have hvs : HasDerivAt v (B s) s := by
      refine ((he (by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self hp)
        0 left_mem_uIcc).const_add y).congr_of_eventuallyEq ?_
      filter_upwards [hn] with r hr
      exact h.momentum r hr
    have d := (hasDerivAt_id' s).const_sub t
    have dF := (df (t-s)).comp s d
    have dG := (dg (t-s)).comp s d
    change deriv (fun r => (G ∘ (fun p => t-p)) r * u r +
      (F ∘ (fun p => t-p)) r * v r) s = _
    erw [((dG.mul hus).add (dF.mul hvs)).deriv]
    simp only [Function.comp_apply,B,mul_apply]
    ring
  rw [hw.integral_deriv_eq_sub] at derivEq
  have v0 : v 0 = y := by simpa using h.momentum 0 (left_mem_Icc.mpr hT.le)
  simp only [W,sub_self,sub_zero,h.position,v0] at derivEq
  linarith only [derivEq]

def X (a x y : ℝ) (b : ℝ → ℝ) (t : ℝ) :=
  C a t*x + S a t*y + ∫ s in (0:ℝ)..t, S a (t-s)*b s

def V (a x y : ℝ) (b : ℝ → ℝ) (t : ℝ) :=
  D a t*x + C a t*y + ∫ s in (0:ℝ)..t, C a (t-s)*b s

theorem formula (h : Mild (mul (-a^2)) b x y T u v)
    (hT : 0 < T) (hb : IntervalIntegrable b volume 0 T) (ht : t ∈ Icc 0 T) :
    u t = X a x y b t ∧ v t = V a x y b t := by
  have e : ∀ s, HasDerivAt (C a) (-a^2*S a s) s := by
    intro s
    have eq : -a^2*S a s = D a s := by
      by_cases ha : a = 0
      · simp [ha,D]
      rw [S_eq ha,D]
      field_simp
    rw [eq]
    exact derivC a s
  have c0 : C a 0 = 1 := by simp [C]
  have s0 : S a 0 = 0 := by simp [S,P3Homogeneous.sine]
  have d0 : D a 0 = 0 := by simp [D]
  constructor
  · simpa only [c0,s0,one_mul,zero_mul,add_zero,X] using
      wronskian h hT hb ht (S a) (C a) (derivS a) e
  simpa only [c0,d0,one_mul,zero_mul,zero_add,V] using
    wronskian h hT hb ht (C a) (D a) (derivC a) (derivD a)

theorem solve (a x y : ℝ) (hT : 0 < T) (hb : IntervalIntegrable b volume 0 T) :
    Mild (mul (-a^2)) b x y T (X a x y b) (V a x y b) := by
  obtain ⟨u,v,h,_⟩ := solve_mild (mul (-a^2)) x y hT.le hb
  have hu (s : ℝ) (hs : s ∈ Icc 0 T) := (formula h hT hb hs).1
  have hv (s : ℝ) (hs : s ∈ Icc 0 T) := (formula h hT hb hs).2
  refine ⟨(hu 0 (left_mem_Icc.mpr hT.le)).symm.trans h.position,?_,?_⟩
  · intro s hs
    rw [← hv s hs]
    exact (h.first s hs).congr (fun r hr => (hu r hr).symm) (hu s hs).symm
  intro s hs
  rw [← hv s hs,h.momentum s hs]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hs.1]
  intro r hr
  dsimp only
  rw [hu r (Icc_subset_Icc_right hs.2 hr)]

def W (a x y : ℝ) := (1+a^2)*x^2 + y^2

private theorem form (a x y : ℝ) : waveEnergy (mul (-a^2)) x y = W a x y := by
  simp only [W,waveEnergy,Real.norm_eq_abs,sq_abs,mul_apply,Real.inner_apply]
  ring

theorem bound (a x y : ℝ) (hT : 0 < T) (hb : IntervalIntegrable b volume 0 T)
    (hb₂ : IntervalIntegrable (fun s => ‖b s‖^2) volume 0 T) (ht : t ∈ Icc 0 T) :
    W a (X a x y b t) (V a x y b t) ≤ (W a x y + squaredLoad b T) * exp (2*T) := by
  rw [← form,← form]
  apply Moment.Wave.estimate (solve a x y hT hb) hT _ _ hb hb₂ ht
  · intro z w
    simp only [mul_apply,Real.inner_apply]
    ring
  intro z
  simp only [mul_apply,Real.inner_apply]
  nlinarith only [sq_nonneg (a*z)]

end NonLocalLib.Application.P3.Spectral
end
