module

public import NonLocalLib.Application.E6Strong
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Order contraction by tests on the weighted extension

De Pablo, Quirós, Rodríguez and Vázquez (2011), Theorem 6.2, equation
(6.1), PDF p. 17, using Definition 3.2 on p. 9. In the whole-space
case X is the boundary, Y the ambient space one dimension higher,
ι(x)=(x,0), and ν is μσ y^(1-σ) dx dy supported on the upper half-space.
The proof also works for other extension measures.

Use the energy completion (3.7) with trace represented by the boundary
values of an approximating sequence. Time derivatives on positive
strips are realized by absolutely continuous representatives. No
sign testing of the equation is an input. The tests are constructed
from two smooth approximants. A square controls the defect in their
gradient pairing and tends to zero in the energy completion.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Extension
open Real MeasureTheory Filter Topology Set NonLocalLib.Kernel
open SignTest StrongGap OrderGap
open scoped RealInnerProductSpace
variable {X Y : Type*} [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {μ : Measure X} {a b m : ℝ} {u v : ℝ → X → ℝ}
  {φ ψ : Y × ℝ → ℝ}

/-- Compactly supported smooth test in an open time strip. -/
structure Test (a b : ℝ) (φ : Y × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 φ
  compact : HasCompactSupport φ
  time : tsupport φ ⊆ {z | z.2 ∈ Ioo a b}

omit [CompleteSpace Y] in
theorem Test.sub (hφ : Test a b φ) (hψ : Test a b ψ) : Test a b (φ-ψ) :=
  ⟨hφ.smooth.sub hψ.smooth,hφ.compact.sub hψ.compact,
    (tsupport_sub φ ψ).trans (union_subset hφ.time hψ.time)⟩

omit [CompleteSpace Y] in
theorem Test.endpoint (h : Test a b φ) (y : Y) {t : ℝ} (ht : t ∉ Ioo a b) :
    φ (y,t) = 0 := by
  by_contra hn
  exact ht (h.time (subset_tsupport φ (show (y,t) ∈ Function.support φ from hn)))

theorem sign_c1 (n : ℕ) : ContDiff ℝ 1 (SignTest.smooth n) :=
  smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

theorem sign_zero (n : ℕ) : SignTest.smooth n 0 = 0 := by simp [SignTest.smooth]

omit [CompleteSpace Y] in
theorem Test.sign (h : Test a b φ) (n : ℕ) : Test a b (SignTest.smooth n ∘ φ) :=
  ⟨(sign_c1 n).comp h.smooth,h.compact.comp_left (sign_zero n),
    (tsupport_comp_subset (sign_zero n) φ).trans h.time⟩

def grad (φ : Y × ℝ → ℝ) (z : Y × ℝ) := gradient (fun y => φ (y,z.2)) z.1

omit [CompleteSpace Y] in
theorem Test.spatial (h : Test a b φ) (t : ℝ) :
    Differentiable ℝ (fun y => φ (y,t)) :=
  (h.smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero

theorem grad_sub (hφ : Test a b φ) (hψ : Test a b ψ) (z : Y × ℝ) :
    grad (φ-ψ) z = grad φ z - grad ψ z := by
  change gradient ((fun y => φ (y,z.2)) - (fun y => ψ (y,z.2))) z.1 = _
  unfold grad gradient
  rw [fderiv_sub (hφ.spatial _ _) (hψ.spatial _ _),map_sub]

theorem grad_sign (hφ : Test a b φ) (n : ℕ) (z : Y × ℝ) :
    grad (SignTest.smooth n ∘ φ) z = deriv (SignTest.smooth n) (φ z) • grad φ z := by
  let f := fun y => φ (y,z.2)
  have h := ((sign_c1 n).differentiable one_ne_zero (f z.1)).hasDerivAt.comp_hasFDerivAt
    z.1 (hφ.spatial z.2 z.1).hasFDerivAt
  change gradient (SignTest.smooth n ∘ f) z.1 = deriv (SignTest.smooth n) (f z.1) • gradient f z.1
  unfold gradient
  rw [h.fderiv]
  simp [f]

theorem sign_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, deriv (SignTest.smooth n) x ≤ C := by
  have hd : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hd.continuous_deriv le_rfl).continuousOn
  have h (x : ℝ) : deriv smoothTransition x ≤ max C 0 := by
    rcases lt_or_ge x 0 with hx|hx
    · have he : smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [gt_mem_nhds hx] with y hy
        exact smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [he.deriv_eq,deriv_const]
      exact le_max_right _ _
    rcases le_or_gt x 1 with hx'|hx'
    · have hh := hC x ⟨hx,hx'⟩
      rw [Real.norm_eq_abs] at hh
      exact ((le_abs_self _).trans hh).trans (le_max_left _ _)
    · have he : smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [lt_mem_nhds hx'] with y hy
        exact smoothTransition.one_of_one_le (le_of_lt hy)
      rw [he.deriv_eq,deriv_const]
      exact le_max_right _ _
  refine ⟨max C 0 * n,mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _),?_⟩
  intro x
  have hx : HasDerivAt (fun x : ℝ => (n:ℝ) * x) (n:ℝ) x := by
    simpa using (hasDerivAt_id' x).const_mul (n:ℝ)
  change deriv (smoothTransition ∘ (fun s : ℝ => (n:ℝ) * s)) x ≤ _
  rw [deriv_comp x (hd.differentiable one_ne_zero _) hx.differentiableAt,hx.deriv]
  exact mul_le_mul_of_nonneg_right (h _) (Nat.cast_nonneg _)

omit [CompleteSpace Y] in
theorem defect (G H P Q : Y) {r C : ℝ} (hr : 0 ≤ r) (h : r ≤ C) :
    -⟪G-H, r • (P-Q)⟫ ≤ C * (‖G-P‖^2 + ‖H-Q‖^2) := by
  rw [real_inner_smul_right,← mul_neg]
  have h1 : ‖(G-H)-(P-Q)‖^2 ≤ 2 * (‖G-P‖^2 + ‖H-Q‖^2) := by
    rw [show G-H-(P-Q) = (G-P)-(H-Q) by abel]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    nlinarith [sq_nonneg (‖G-P‖-‖H-Q‖)]
  rw [norm_sub_sq_real] at h1
  exact (mul_le_mul_of_nonneg_left (by
      linarith only [h1,sq_nonneg ‖G-H‖,sq_nonneg ‖P-Q‖] :
      -⟪G-H,P-Q⟫ ≤ ‖G-P‖^2 + ‖H-Q‖^2) hr).trans
    (mul_le_mul_of_nonneg_right h (by positivity))

/-- Boundary value of an ambient test. -/
def edge (ι : X → Y) (φ : Y × ℝ → ℝ) (z : X × ℝ) := φ (ι z.1,z.2)

def rate (u : ℝ → X → ℝ) (z : X × ℝ) := deriv (fun t => u t z.1) z.2

def timeTerm (u : ℝ → X → ℝ) (ι : X → Y) (φ : Y × ℝ → ℝ) (z : X × ℝ) :=
  u z.2 z.1 * deriv (fun t => φ (ι z.1,t)) z.2

def action (G : Y × ℝ → Y) (φ : Y × ℝ → ℝ) (z : Y × ℝ) := ⟪G z,grad φ z⟫

def mismatch (G : Y × ℝ → Y) (φ : Y × ℝ → ℝ) (z : Y × ℝ) := ‖G z - grad φ z‖^2

variable [MeasurableSpace Y] {ν : Measure Y} {ι : X → Y} {G H : Y × ℝ → Y}
  {P Q : ℕ → Y × ℝ → ℝ}

/-- A realizing sequence for the weighted energy completion on
a positive strip, with a representative of its trace. -/
structure Recovery (μ : Measure X) (ν : Measure Y) (ι : X → Y) (m a b : ℝ)
    (u : ℝ → X → ℝ) (G : Y × ℝ → Y) (P : ℕ → Y × ℝ → ℝ) : Prop where
  test : ∀ k, Test a b (P k)
  boundary : ∀ᵐ z ∂slab μ a b, Tendsto (fun k => edge ι (P k) z) atTop
    (𝓝 (ImplicitFlow.pressure m (u z.2 z.1)))
  finite : ∀ k, Integrable (mismatch G (P k)) (slab ν a b)
  energy : Tendsto (fun k => ∫ z, mismatch G (P k) z ∂slab ν a b) atTop (𝓝 0)

/-- Equation (3.6) and the strong time derivative restricted to
a positive strip. Both integrals in the equation are finite. -/
structure Strip (μ : Measure X) (ν : Measure Y) (ι : X → Y) (a b : ℝ)
    (u : ℝ → X → ℝ) (G : Y × ℝ → Y) : Prop where
  ac : ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => u t x) a b
  finite : Integrable (rate u) (slab μ a b)
  weak : ∀ φ, Test a b φ → Integrable (timeTerm u ι φ) (slab μ a b) ∧
    Integrable (action G φ) (slab ν a b) ∧
    (∫ z, timeTerm u ι φ z ∂slab μ a b) = ∫ z, action G φ z ∂slab ν a b

/-- Only local L¹ integrability of the strong time derivative is
needed. Definition 6.1 gives an L∞-in-time bound away from zero. -/
structure Solution (μ : Measure X) (ν : Measure Y) (ι : X → Y) (m : ℝ)
    (u : ℝ → X → ℝ) : Prop where
  measurable : Measurable (fun z : X × ℝ => u z.2 z.1)
  finite : ∀ t ≥ 0, Integrable (u t) μ
  continuous : ∀ t ≥ 0, Tendsto (fun s => ∫ x, |u s x-u t x| ∂μ) (𝓝[>] t) (𝓝 0)
  strips : ∀ a b : ℝ, 0 < a → a < b →
    ∃ G P, Strip μ ν ι a b u G ∧ Recovery μ ν ι m a b u G P

variable [BorelSpace Y]

omit [CompleteSpace Y] in
theorem Test.meas (h : Test a b φ) (hi : Measurable ι) : Measurable (edge ι φ) :=
  h.smooth.continuous.measurable.comp ((hi.comp measurable_fst).prodMk measurable_snd)

omit [CompleteSpace Y] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem Test.bound (h : Test a b φ) (ι : X → Y) : ∃ C, ∀ z, ‖edge ι φ z‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.compact.exists_bound_of_continuous h.smooth.continuous
  exact ⟨C,fun z => hC (ι z.1,z.2)⟩

theorem Strip.rate_int (hu : Strip μ ν ι a b u G)
    (hφ : Test a b φ) (hi : Measurable ι) :
    Integrable (fun z => rate u z * edge ι φ z) (slab μ a b) := by
  obtain ⟨C,hC⟩ := hφ.bound ι
  exact hu.finite.mul_bdd (hφ.meas hi).aestronglyMeasurable (Eventually.of_forall hC)

theorem Strip.by_parts [SFinite μ] (hu : Strip μ ν ι a b u G)
    (hφ : Test a b φ) (hi : Measurable ι) (hab : a ≤ b) :
    (∫ z, rate u z * edge ι φ z ∂slab μ a b) = -(∫ z, action G φ z ∂slab ν a b) := by
  obtain ⟨h1,_,he⟩ := hu.weak φ hφ
  rw [← he,integral_prod _ h1,integral_prod _ (hu.rate_int hφ hi),← integral_neg]
  apply integral_congr_ae
  filter_upwards [hu.ac] with x hx
  have hd : ContDiff ℝ 1 (fun t => φ (ι x,t)) :=
    hφ.smooth.comp (contDiff_const.prodMk contDiff_id)
  have ht := hx.integral_mul_deriv_eq_deriv_mul hd.contDiffOn.absolutelyContinuousOnInterval
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,
    hφ.endpoint (ι x) (show b ∉ Ioo a b from fun h => (lt_irrefl _) h.2),
    hφ.endpoint (ι x) (show a ∉ Ioo a b from fun h => (lt_irrefl _) h.1),
    mul_zero,mul_zero,sub_zero,zero_sub] at ht
  have hu' := congrArg Neg.neg ht
  rw [neg_neg] at hu'
  exact hu'.symm

theorem sign_test [SFinite μ] (hi : Measurable ι) (hab : a ≤ b)
    (hu : Strip μ ν ι a b u G) (hv : Strip μ ν ι a b v H)
    (hP : Recovery μ ν ι m a b u G P) (hQ : Recovery μ ν ι m a b v H Q)
    {C : ℝ} (n k : ℕ) (hc : ∀ x, deriv (SignTest.smooth n) x ≤ C) :
    (∫ z, (rate u z - rate v z) * SignTest.smooth n (edge ι (P k-Q k) z) ∂slab μ a b) ≤
      C * ((∫ z, mismatch G (P k) z ∂slab ν a b) +
        (∫ z, mismatch H (Q k) z ∂slab ν a b)) := by
  let ψ := SignTest.smooth n ∘ (P k - Q k)
  have ht := (hP.test k).sub (hQ.test k)
  have hψ : Test a b ψ := ht.sign n
  have hG := (hu.weak ψ hψ).2.1
  have hH := (hv.weak ψ hψ).2.1
  change (∫ z, (rate u z - rate v z) * edge ι ψ z ∂slab μ a b) ≤ _
  simp_rw [sub_mul]
  rw [integral_sub (hu.rate_int hψ hi) (hv.rate_int hψ hi),
    hu.by_parts hψ hi hab,hv.by_parts hψ hi hab,neg_sub_neg,← neg_sub,← integral_sub hG hH,
    ← integral_neg,← integral_add (hP.finite k) (hQ.finite k),← integral_const_mul]
  refine integral_mono (hG.sub hH).neg (((hP.finite k).add (hQ.finite k)).const_mul C) ?_
  intro z
  simp only [action,← inner_sub_left,ψ,grad_sign ht,grad_sub (hP.test k) (hQ.test k),mismatch]
  exact defect _ _ _ _ (SignTest.increasing n).deriv_nonneg (hc _)

theorem sign_limit [SFinite μ] (hi : Measurable ι) (hab : a ≤ b)
    (hu : Strip μ ν ι a b u G) (hv : Strip μ ν ι a b v H)
    (hP : Recovery μ ν ι m a b u G P) (hQ : Recovery μ ν ι m a b v H Q)
    (n : ℕ) :
    (∫ z, (rate u z - rate v z) * SignTest.smooth n (E6.pressureGap m u v z) ∂slab μ a b)
      ≤ 0 := by
  have hd := hu.finite.sub hv.finite
  obtain ⟨C,_,hc⟩ := sign_bound n
  have h1 : Tendsto (fun k => ∫ z, (rate u z - rate v z) *
      SignTest.smooth n (edge ι (P k-Q k) z) ∂slab μ a b) atTop
      (𝓝 (∫ z, (rate u z - rate v z) * SignTest.smooth n (E6.pressureGap m u v z)
        ∂slab μ a b)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖(rate u - rate v) z‖)
      (fun k => hd.aestronglyMeasurable.mul ((SignTest.continuous n).comp_aestronglyMeasurable
        (((hP.test k).sub (hQ.test k)).meas hi).aestronglyMeasurable))
      hd.norm (fun k => Eventually.of_forall fun z => ?_) ?_
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (SignTest.unit n _)
    · filter_upwards [hP.boundary,hQ.boundary] with z hp hq
      exact tendsto_const_nhds.mul ((SignTest.continuous n).continuousAt.tendsto.comp (hp.sub hq))
  have h2 := (hP.energy.add hQ.energy).const_mul C
  rw [add_zero,mul_zero] at h2
  exact le_of_tendsto_of_tendsto h1 h2
    (Eventually.of_forall fun k => sign_test hi hab hu hv hP hQ n k hc)

omit [BorelSpace Y] in
theorem pressure_meas (hu : Solution μ ν ι m u) (hv : Solution μ ν ι m v) :
    Measurable (E6.pressureGap m u v) := by
  have hm : Measurable (ImplicitFlow.pressure m) := by
    unfold ImplicitFlow.pressure
    fun_prop
  exact (hm.comp hu.measurable).sub (hm.comp hv.measurable)

theorem rate_endpoints [SFinite μ] (hm : 0 < m) (hab : a ≤ b)
    (hac : ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => u t x) a b)
    (hbc : ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => v t x) a b)
    (ha : Integrable (u a - v a) μ) (hb : Integrable (u b - v b) μ)
    (hd : Integrable (rate u - rate v) (slab μ a b))
    (hp : Measurable (E6.pressureGap m u v))
    (h : ∀ n, (∫ z, (rate u z - rate v z) * SignTest.smooth n (E6.pressureGap m u v z)
      ∂slab μ a b) ≤ 0) : gap μ (u b) (v b) ≤ gap μ (u a) (v a) := by
  have hi : Integrable (fun z =>
      if 0 < E6.pressureGap m u v z then (rate u-rate v) z else 0) (slab μ a b) := by
    refine (hd.indicator (measurableSet_lt (measurable_const (a := (0:ℝ))) hp)).congr ?_
    exact Eventually.of_forall fun z => by simp [Set.indicator_apply]
  have hh := StrongGap.tested hd hp h
  rw [integral_prod _ hi] at hh
  rw [← sub_nonpos,gap,gap,plus,plus,← integral_sub (integrable_plus hb) (integrable_plus ha)]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hh
  filter_upwards [hac,hbc] with x hx hy
  refine (StrongGap.increase hab (hx.sub hy)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hx.ae_differentiableAt,
    ae_restrict_of_ae hy.ae_differentiableAt,ae_restrict_mem measurableSet_Ioc] with t ht ht' hmem
  have ht0 : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self hmem
  rw [deriv_sub (ht ht0) (ht' ht0)]
  simp only [Pi.sub_apply,rate,E6.pressureGap,sub_pos,(ImplicitFlow.pressure_strict hm).lt_iff_lt]

theorem gap_bound {f g h k : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (hk : Integrable k μ) :
    gap μ f g ≤ gap μ h k + ((∫ x, |f x-h x| ∂μ) + ∫ x, |g x-k x| ∂μ) := by
  have h1 : Integrable (fun x => |f x-h x|) μ := (hf.sub hh).abs
  have h2 : Integrable (fun x => |g x-k x|) μ := (hg.sub hk).abs
  have h4 : Integrable (fun x => |f x-h x| + |g x-k x|) μ := h1.add h2
  have h3 := integrable_plus (hh.sub hk)
  rw [gap,gap,plus,plus,← integral_add h1 h2,← integral_add h3 h4]
  refine integral_mono (integrable_plus (hf.sub hg)) (h3.add h4) ?_
  intro x
  simp only [Pi.sub_apply]
  have he := (abs_max_sub_max_le_abs (f x-g x) (h x-k x) 0)
  apply sub_le_iff_le_add'.mp
  refine (le_abs_self _).trans (he.trans ?_)
  rw [show f x-g x-(h x-k x) = f x-h x-(g x-k x) by ring]
  exact abs_sub _ _

theorem positive_time [SFinite μ] (hi : Measurable ι) (hm : 0 < m)
    (hu : Solution μ ν ι m u) (hv : Solution μ ν ι m v)
    (ha : 0 < a) (hab : a < b) : gap μ (u b) (v b) ≤ gap μ (u a) (v a) := by
  obtain ⟨G,P,hG,hP⟩ := hu.strips a b ha hab
  obtain ⟨H,Q,hH,hQ⟩ := hv.strips a b ha hab
  have hb := ha.trans hab
  exact rate_endpoints hm hab.le hG.ac hH.ac
    ((hu.finite a ha.le).sub (hv.finite a ha.le))
    ((hu.finite b hb.le).sub (hv.finite b hb.le)) (hG.finite.sub hH.finite)
    (pressure_meas hu hv) (sign_limit hi hab.le hG hH hP hQ)

-- archived version: E6-t6-2@2
/-- Equation (6.1), including a=0. Use the weighted extension
completion (3.7) with realizing traces and equation (3.6) against
ordinary compact tests. The sign tests are derived on each strip. -/
theorem contraction [SFinite μ] (hi : Measurable ι) (hm : 0 < m)
    (hu : Solution μ ν ι m u) (hv : Solution μ ν ι m v)
    (ha : 0 ≤ a) (hab : a < b) : gap μ (u b) (v b) ≤ gap μ (u a) (v a) := by
  have ht := ((hu.continuous a ha).add (hv.continuous a ha)).const_add (gap μ (u a) (v a))
  rw [add_zero,add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT hab] with s hs
  have hs' := ha.trans_lt hs.1
  exact (positive_time hi hm hu hv hs' hs.2).trans (gap_bound (hu.finite _ hs'.le)
    (hv.finite _ hs'.le) (hu.finite _ ha) (hv.finite _ ha))

#print axioms contraction

end NonLocalLib.Application.E6Extension
