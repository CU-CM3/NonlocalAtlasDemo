module

public import NonLocalLib.Application.G1Expansion
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G1 · Gaussian method noise at a smooth pixel

The image coordinates are translated to the pixel under study.
The (bounded) image on the sampling region can be extended by zero
away from that region. Only its second-order expansion at the pixel
is used. The two filters are written in unit-bandwidth coordinates.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G1Heat
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

def linear (p q x y : ℝ) := p*x + q*y
def quad (a b c x y : ℝ) := (a/2)*x^2 + b*(x*y) + (c/2)*y^2
def error (u : ℝ × ℝ → ℝ) (p q a b c x y : ℝ) :=
  u (x,y) - u (0,0) - linear p q x y - quad a b c x y

/-- Peano's second-order expansion at the origin, in squared radius.
The first derivatives are p,q and the Hessian has entries a,b,c. -/
structure SmoothPixel (u : ℝ × ℝ → ℝ) (p q a b c : ℝ) : Prop where
  meas : Measurable u
  bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |u z| ≤ M
  local_error : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, x^2 + y^2 ≤ δ →
    |error u p q a b c x y| ≤ ε*(x^2+y^2)

variable {u : ℝ × ℝ → ℝ} {p q a b c : ℝ}

theorem global_error (s : SmoothPixel u p q a b c) :
    ∃ C : ℝ, ∀ x y, |error u p q a b c x y| ≤ C*(x^2+y^2) := by
  obtain ⟨M,m0,m⟩ := s.bounded
  obtain ⟨δ,d0,near⟩ := s.local_error 1 one_pos
  let A := 2*M + p^2 + q^2
  let B := |a/2|+|b|+|c/2|
  refine ⟨1+B+A/δ, fun x y => ?_⟩
  have nonneg : 0 ≤ x^2+y^2 := by positivity
  by_cases h : x^2+y^2 ≤ δ
  · apply (near x y h).trans
    apply mul_le_mul_of_nonneg_right _ nonneg
    unfold B A
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have far : A ≤ (A/δ) * (x^2+y^2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ d0]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (by unfold A; positivity)
  have l : |linear p q x y| ≤ p^2 + q^2 + (x^2+y^2) := by
    unfold linear
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    nlinarith [sq_nonneg (|p|-|x|), sq_nonneg (|q|-|y|),
      sq_abs p, sq_abs q, sq_abs x, sq_abs y, sq_nonneg p, sq_nonneg q]
  have r : |quad a b c x y| ≤ B * (x^2+y^2) := by
    unfold quad B
    rw [add_mul, add_mul]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · apply (abs_add_le _ _).trans
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (abs_nonneg _)
      · rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rw [abs_mul]
        nlinarith [sq_abs x, sq_abs y, sq_nonneg (|x|-|y|)]
    · rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (abs_nonneg _)
  unfold error
  apply (abs_sub _ _).trans
  have m' := (abs_sub (u (x,y)) (u (0,0))).trans (add_le_add (m _) (m _))
  have l' := (abs_sub (u (x,y)-u (0,0)) (linear p q x y)).trans (add_le_add m' l)
  unfold A at *
  linarith only [far,l',r]

variable {h : ℕ → ℝ}

theorem error_limit (s : SmoothPixel u p q a b c) (x y : ℝ)
    (hn : ∀ n, h n ≠ 0) (hs : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => error u p q a b c (h n*x) (h n*y) / h n^2) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε e0 => ?_
  have pos : 0 < x^2+y^2+1 := by positivity
  obtain ⟨δ,d0,near⟩ := s.local_error (ε/(x^2+y^2+1)) (div_pos e0 pos)
  have lim : Tendsto (fun n => (h n*x)^2 + (h n*y)^2) atTop (𝓝 0) := by
    simpa using ((hs.mul_const x).pow 2).add ((hs.mul_const y).pow 2)
  filter_upwards [lim.eventually (gt_mem_nhds d0)] with n hδ
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (sq_nonneg (h n)),
    div_lt_iff₀ (sq_pos_of_ne_zero (hn n))]
  apply (near _ _ hδ.le).trans_lt
  rw [div_mul_eq_mul_div, div_lt_iff₀ pos]
  nlinarith only [mul_pos e0 (sq_pos_of_ne_zero (hn n))]

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem data (s : SmoothPixel u p q a b c) (X Y Q : Z → ℝ)
    (xm : Measurable X) (ym : Measurable Y)
    (xi : Integrable X ν) (yi : Integrable Y ν)
    (xi₂ : Integrable (fun z => X z ^ 2) ν) (yi₂ : Integrable (fun z => Y z ^ 2) ν)
    (xc : (∫ z, X z ∂ν) = 0) (yc : (∫ z, Y z ∂ν) = 0)
    (hq : ∀ z, quad a b c (X z) (Y z) = Q z)
    (hn : ∀ n, h n ≠ 0) (hs : Tendsto h atTop (𝓝 0)) :
    ∃ R B, G1Expansion.Expansion ν h
      (fun n z => u (h n * X z,h n * Y z) - u (0,0)) R
      (fun z => linear p q (X z) (Y z)) Q B := by
  obtain ⟨C,hC⟩ := global_error s
  let B := fun z => C*(X z ^ 2 + Y z ^ 2)
  let R := fun n z => error u p q a b c (h n * X z) (h n * Y z) / h n^2
  have ib : Integrable B ν := (xi₂.add yi₂).const_mul C
  have bound (n : ℕ) : ∀ᵐ z ∂ν, ‖R n z‖ ≤ B z := by
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs]
    unfold R B
    rw [abs_div, abs_of_nonneg (sq_nonneg (h n)), div_le_iff₀ (sq_pos_of_ne_zero (hn n))]
    exact (hC _ _).trans_eq (by ring)
  refine ⟨R,B,hn,hs,(xi.const_mul _).add (yi.const_mul _),?_,?_,?_,?_,ib,bound⟩
  · unfold linear
    rw [integral_add (xi.const_mul _) (yi.const_mul _), integral_const_mul,
      integral_const_mul, xc, yc, mul_zero, mul_zero, add_zero]
  · intro n
    refine Filter.Eventually.of_forall fun z => ?_
    rw [← hq z]
    have ne := hn n
    unfold R error linear quad
    field_simp
    ring
  · intro n
    apply ib.mono' _ (bound n)
    have mu := s.meas
    unfold R error linear quad
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · exact Filter.Eventually.of_forall fun z => error_limit s (X z) (Y z) hn hs

theorem pixel_residual (s : SmoothPixel u p q a b c) (X Y : Z → ℝ)
    (xm : Measurable X) (ym : Measurable Y) (t : ℝ) :
    -(∫ z, u (t * X z,t * Y z) - u (0,0) ∂ν) =
      u (0,0) - ∫ z, u (t * X z,t * Y z) ∂ν := by
  obtain ⟨M,_,ub⟩ := s.bounded
  have eint : Integrable (fun z => u (t * X z,t * Y z)) ν := by
    have mu := s.meas
    apply (integrable_const M).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    exact Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact ub _
  rw [integral_sub eint (integrable_const _), integral_const, probReal_univ, one_smul, neg_sub]

theorem gaussian_second (v : ℝ≥0) : (∫ t : ℝ, t^2 ∂gaussianReal 0 v) = v := by
  have m := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at m
  simpa only [integral_id_gaussianReal, sub_zero] using m

/-- Unit-bandwidth planar Gaussian with density
(4π)⁻¹ exp(−(x²+y²)/4). Dilation by h gives the filter of Section 2.1. -/
def heat (u : ℝ × ℝ → ℝ) (t : ℝ) :=
  ∫ z : ℝ × ℝ, u (t*z.1,t*z.2) ∂(gaussianReal 0 2).prod (gaussianReal 0 2)

-- claim: G1-t2-1@1
/-- Theorem 2.1. For a bounded image with a second-order Taylor
expansion at the selected pixel, the residual from heat smoothing,
divided by h², tends to minus the Laplacian along every sequence of
nonzero bandwidths tending to zero. Both Gaussian moments and the
dominated remainder are proved here. -/
theorem heat_noise (s : SmoothPixel u p q a b c)
    (hn : ∀ n, h n ≠ 0) (hs : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => (u (0,0) - heat u (h n))/h n^2) atTop (𝓝 (-(a+c))) := by
  let γ := gaussianReal 0 2
  have L2 : MemLp (fun t : ℝ => t) 2 γ :=
    memLp_id_gaussianReal' 2 (by simp)
  have first := L2.integrable one_le_two
  have second := L2.integrable_sq
  let A := fun z : ℝ × ℝ => z.1^2
  let M := fun z : ℝ × ℝ => z.1*z.2
  let D := fun z : ℝ × ℝ => z.2^2
  let Q := fun z => (a/2)*A z + b*M z + (c/2)*D z
  obtain ⟨R,B,e⟩ := data (ν := γ.prod γ) s Prod.fst Prod.snd Q measurable_fst measurable_snd
    (first.comp_fst γ) (first.comp_snd γ) (second.comp_fst γ) (second.comp_snd γ)
    (by simpa [γ] using integral_fun_fst (μ := γ) (ν := γ) (fun t => t))
    (by simpa [γ] using integral_fun_snd (μ := γ) (ν := γ) (fun t => t))
    (fun _ => rfl) hn hs
  have mA : (∫ z, A z ∂γ.prod γ) = 2 := by
    unfold A
    rw [integral_fun_fst (fun t : ℝ => t^2), probReal_univ, one_smul]
    simpa using gaussian_second 2
  have mD : (∫ z, D z ∂γ.prod γ) = 2 := by
    unfold D
    rw [integral_fun_snd (fun t : ℝ => t^2), probReal_univ, one_smul]
    simpa using gaussian_second 2
  have mM : (∫ z, M z ∂γ.prod γ) = 0 := by
    unfold M
    rw [integral_prod_mul (fun t : ℝ => t) (fun t : ℝ => t)]
    simp [γ]
  have limit := G1Expansion.planar (A := A) (M := M) (C := D) a b c
    (second.comp_fst γ) (first.mul_prod first) (second.comp_snd γ) mA mM mD e
  apply limit.congr
  intro n
  exact congrArg (fun z => z / h n^2)
    (pixel_residual (ν := γ.prod γ) s Prod.fst Prod.snd measurable_fst measurable_snd (h n))

#print axioms heat_noise

/-- Dilation by t of the standard Gaussian along the tangent (-q,p)/d. -/
def along (u : ℝ × ℝ → ℝ) (p q d t : ℝ) :=
  ∫ z : ℝ, u (t*((-q/d)*z),t*((p/d)*z)) ∂gaussianReal 0 1

-- claim: G1-t2-3@1
/-- Theorem 2.3. Smooth the image along the level-line tangent of a
pixel with nonzero gradient. With d the gradient length, the normalized
residual tends to minus d times the level-line curvature divided by two.
The limit holds along every sequence of nonzero bandwidths. -/
theorem tangent_noise (s : SmoothPixel u p q a b c)
    (hd : 0 < Real.sqrt (p^2+q^2))
    (hn : ∀ n, h n ≠ 0) (hs : Tendsto h atTop (𝓝 0)) :
    let d := Real.sqrt (p^2+q^2)
    Tendsto (fun n => (u (0,0) - along u p q d (h n))/h n^2) atTop
      (𝓝 (-(d/2) * ((a*q^2 - 2*b*p*q + c*p^2) / d^3))) := by
  intro d
  let γ := gaussianReal 0 1
  have L2 : MemLp (fun t : ℝ => t) 2 γ :=
    memLp_id_gaussianReal' 2 (by simp)
  have first := L2.integrable one_le_two
  have second := L2.integrable_sq
  let Q := fun z : ℝ =>
    ((a*(-q/d)^2 + 2*b*(-q/d)*(p/d) + c*(p/d)^2)/2) * z^2
  have l (r : ℝ) : Integrable (fun t => (r*t)^2) γ := by
    simpa only [mul_pow] using second.const_mul (r^2)
  have m (r : ℝ) : (∫ t, r*t ∂γ) = 0 := by
    rw [integral_const_mul]
    simp [γ]
  obtain ⟨R,B,e⟩ := data (ν := γ) s (fun z => (-q/d)*z) (fun z => (p/d)*z) Q
    (by fun_prop) (by fun_prop) (first.const_mul _) (first.const_mul _)
    (l _) (l _) (m _) (m _) (by intro z; unfold quad Q; ring) hn hs
  have m₂ : (∫ t, t^2 ∂γ) = 1 := by simpa using gaussian_second 1
  have limit := G1Expansion.tangent (Z := fun t : ℝ => t^2) a b c p q d hd second m₂ e
  apply limit.congr
  intro n
  exact congrArg (fun z => z / h n^2) (pixel_residual (ν := γ) s
    (fun z => (-q/d)*z) (fun z => (p/d)*z) (by fun_prop) (by fun_prop) (h n))

#print axioms tangent_noise

end NonLocalLib.Application.G1Heat
