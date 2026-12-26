module

public import NonLocalLib.Application.E6Extension
public import NonLocalLib.Application.E6Coercivity
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E5 · The time derivative of the nonnegative flow

De Pablo, Quirós, Rodríguez and Vázquez, Theorem 5.4, PDF p. 22.
Use the continuous positive representative (or the zero trajectory),
the absolutely continuous time slices of the power in Proposition 5.3,
and comparison with rescaled solutions from (3.12)–(3.14). These
earlier inputs are separate from the result here.

The first two inputs exclude a singular time derivative. Comparison
alone would not justify that step. We differentiate with respect to the
amplitude of the scaling at amplitude one, using Fatou to obtain (5.7).
Finally integrate the bound on a positive strip and identify the
boundary flux with the resulting L¹ function by integration by parts.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Rate
open Real MeasureTheory Filter Set NonLocalLib.Kernel StrongGap E6Coercivity E6Extension
open scoped Topology

variable {X Y : Type*} [MeasurableSpace X]
    {μ : Measure X} {m a b t p M : ℝ} {u : ℝ → X → ℝ}

/-- Inversion of the power along a strictly positive continuous
slice. The Lipschitz constant may depend on this slice. -/
theorem recover {f : ℝ → ℝ} (hp : 0 < p)
    (hf : AbsolutelyContinuousOnInterval (fun t => f t ^ p) a b)
    (h : (∀ t ∈ uIcc a b, f t = 0) ∨ ∀ t ∈ uIcc a b, 0 < f t) :
    AbsolutelyContinuousOnInterval f a b := by
  rcases h with h|h
  · have hc : AbsolutelyContinuousOnInterval (fun _ => (0:ℝ)) a b :=
      (show ContDiff ℝ 1 (fun _ : ℝ => (0:ℝ)) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval
    exact hc.congr fun t ht => (h t ht).symm
  let g := fun t => f t ^ p
  let S := g '' uIcc a b
  have hS : IsCompact S := isCompact_uIcc.image_of_continuousOn hf.continuousOn
  have hn : S.Nonempty := nonempty_uIcc.image g
  obtain ⟨r,⟨x,hx,rfl⟩,hr⟩ := hS.exists_isMinOn hn continuousOn_id
  obtain ⟨s,⟨y,hy,rfl⟩,hs⟩ := hS.exists_isMaxOn hn continuousOn_id
  have hx' : 0 < g x := rpow_pos_of_pos (h x hx) _
  have hd : ContDiffOn ℝ 1 (fun z : ℝ => z^p⁻¹) (Icc (g x) (g y)) :=
    fun _ hz => (Real.contDiffAt_rpow_const_of_ne (hx'.trans_le hz.1).ne').contDiffWithinAt
  obtain ⟨K,hK⟩ := hd.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have ht : MapsTo g (uIcc a b) (Icc (g x) (g y)) :=
    fun z hz => ⟨hr (mem_image_of_mem g hz), hs (mem_image_of_mem g hz)⟩
  apply (hK.comp_absolutelyContinuousOnInterval ht hf).congr
  intro z hz
  change (f z ^ p) ^ p⁻¹ = f z
  rw [← rpow_mul (h z hz).le,mul_inv_cancel₀ hp.ne',rpow_one]

/-- Comparison with the solutions of initial amplitude k ≥ 1,
and the L¹ bound (3.14). -/
structure Scaling (μ : Measure X) (m M : ℝ) (u : ℝ → X → ℝ) : Prop where
  size : 0 ≤ M
  finite : ∀ t > 0, Integrable (u t) μ
  mass : ∀ t > 0, (∫ x, |u t x| ∂μ) ≤ M
  compare : ∀ t > 0, ∀ k : ℝ, 1 ≤ k →
    (∫ x, |k*u (k^(m-1)*t) x - u t x| ∂μ) ≤ (k-1)*M

theorem Scaling.difference (h : Scaling μ m M u) (ht : 0 < t) {δ : ℝ} (hd : 0 < δ) :
    let T := (1+δ)^(m-1)*t
    Integrable (fun x => |δ⁻¹ * (u T x - u t x)|) μ ∧
    (∫ x, |δ⁻¹ * (u T x - u t x)| ∂μ) ≤ 2*M := by
  intro T
  have hT : 0 < T := mul_pos (rpow_pos_of_pos (by positivity) _) ht
  have h₁ := h.finite _ hT
  have h₂ := h.finite _ ht
  have h₃ := (((h₁.sub h₂).const_mul δ⁻¹)).abs
  refine ⟨h₃,?_⟩
  have h₄ : Integrable (fun x => |(1+δ)*u T x - u t x|) μ :=
    ((h₁.const_mul (1+δ)).sub h₂).abs
  have he (x : X) : |δ⁻¹ * (u T x - u t x)| ≤
      δ⁻¹ * (|(1+δ)*u T x - u t x| + δ * |u T x|) := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hd)]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hd).le
    have hs := abs_sub ((1+δ)*u T x - u t x) (δ * u T x)
    rw [show (1+δ)*u T x - u t x - δ*u T x = u T x - u t x by ring,
      abs_mul,abs_of_pos hd] at hs
    exact hs
  have hb := integral_mono h₃ ((h₄.add (h₁.abs.const_mul δ)).const_mul δ⁻¹) he
  simp only [Pi.add_apply] at hb
  rw [integral_const_mul,integral_add h₄ (h₁.abs.const_mul δ),integral_const_mul] at hb
  have hu : (∫ x, |(1+δ)*u T x - u t x| ∂μ) ≤ δ*M := by
    simpa only [add_sub_cancel_left] using h.compare t ht (1+δ) (by linarith)
  refine hb.trans ((mul_le_mul_of_nonneg_left
    (add_le_add hu (mul_le_mul_of_nonneg_left (h.mass _ hT) hd.le)) (inv_pos.mpr hd).le).trans_eq ?_)
  field_simp
  ring

def delta (n : ℕ) := 1 / ((n:ℝ)+1)

theorem delta_small : Tendsto delta atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun n => show 0 < delta n by unfold delta; positivity⟩

theorem scaled_limit {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f t) (m : ℝ) :
    Tendsto (fun n => |(delta n)⁻¹ * (f ((1+delta n)^(m-1)*t) - f t)|) atTop
      (𝓝 |deriv f t * ((m-1)*t)|) := by
  have h : HasDerivAt (fun k : ℝ => k^(m-1)*t) ((m-1)*t) 1 := by
    simpa only [one_rpow,mul_one] using
      (Real.hasDerivAt_rpow_const (x := 1) (p := m-1) (Or.inl one_ne_zero)).mul_const t
  have h' : HasDerivAt (fun k : ℝ => f (k^(m-1)*t)) (deriv f t * ((m-1)*t)) 1 := by
    have hg : HasDerivAt f (deriv f t) ((1:ℝ)^(m-1)*t) := by
      rw [one_rpow,one_mul]
      exact hf.hasDerivAt
    exact hg.comp 1 h
  simpa only [one_rpow,one_mul,smul_eq_mul,Function.comp_apply] using
    (h'.tendsto_slope_zero_right.comp delta_small).abs

theorem Scaling.slice (h : Scaling μ m M u) (hm : m ≠ 1) (ht : 0 < t)
    (hs : MeasurableSet {x | DifferentiableAt ℝ (fun r => u r x) t})
    (hr : Measurable (fun x => rate u (x,t))) :
    Integrable (fun x => rate u (x,t)) μ ∧
    (∫ x, |rate u (x,t)| ∂μ) ≤ 2*M / (|m-1| * t) := by
  let D := {x | DifferentiableAt ℝ (fun r => u r x) t}
  let B := |m-1| * t
  have hb : 0 < B := mul_pos (abs_pos.mpr (sub_ne_zero.mpr hm)) ht
  let F := fun n x => |(delta n)⁻¹ * (u ((1+delta n)^(m-1)*t) x - u t x)|
  let f := fun x => |rate u (x,t)| * B
  have hd (n : ℕ) : 0 < delta n := by unfold delta; positivity
  have h₁ (n : ℕ) : Integrable (F n) μ := (h.difference ht (hd n)).1
  have h₂ (n : ℕ) : (∫ x, D.indicator (F n) x ∂μ) ≤ 2*M := by
    rw [integral_indicator hs]
    exact (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => abs_nonneg _) (h₁ n)).trans (h.difference ht (hd n)).2
  have h₃ (n : ℕ) (x : X) : 0 ≤ D.indicator (F n) x := by
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      exact abs_nonneg _
    · rw [indicator_of_notMem hx]
  have h₄ (x : X) : Tendsto (fun n => D.indicator (F n) x) atTop (𝓝 (f x)) := by
    by_cases hx : x ∈ D
    · simp only [indicator_of_mem hx]
      have hh := scaled_limit (f := fun r => u r x) hx m
      rw [abs_mul _ ((m-1)*t),abs_mul (m-1) t,abs_of_pos ht] at hh
      exact hh
    · have hz : rate u (x,t) = 0 := deriv_zero_of_not_differentiableAt hx
      simp only [indicator_of_notMem hx,f,hz,abs_zero,zero_mul]
      exact tendsto_const_nhds
  have hf : Measurable f := (continuous_abs.measurable.comp hr).mul_const _
  obtain ⟨h₅,h₆⟩ := bounded_limit (fun n => (h₁ n).indicator hs)
    h₃ h₂ tendsto_const_nhds hf h₄
  constructor
  · apply (integrable_norm_iff hr.aestronglyMeasurable).mp
    simpa only [f,mul_div_cancel_right₀ _ hb.ne',Real.norm_eq_abs] using h₅.div_const B
  · unfold f at h₆
    rw [integral_mul_const] at h₆
    exact (le_div_iff₀ hb).mpr h₆

variable [TopologicalSpace X] [BorelSpace X]

def clamp (u : ℝ → X → ℝ) (a : ℝ) (x : X) (r : ℝ) := u (max a r) x

omit [TopologicalSpace X] [BorelSpace X] [MeasurableSpace X] in
theorem clamp_eq (u : ℝ → X → ℝ) (x : X) (h : a < t) :
    clamp u a x =ᶠ[𝓝 t] fun r => u r x := by
  filter_upwards [lt_mem_nhds h] with r hr
  rw [clamp,max_eq_right (le_of_lt hr)]

theorem Scaling.point (h : Scaling μ m M u) (hm : m ≠ 1) (ha : 0 < a) (ht : a < t)
    (hc : Continuous (clamp u a).uncurry) :
    Integrable (fun x => rate u (x,t)) μ ∧
    (∫ x, |rate u (x,t)| ∂μ) ≤ 2*M / (|m-1| * t) := by
  have hj : Measurable (fun x : X => (x,t)) := measurable_id.prodMk measurable_const
  apply h.slice hm (ha.trans ht)
  · have hs := (measurableSet_of_differentiableAt_with_param ℝ hc).preimage hj
    convert hs using 1
    ext x
    exact (clamp_eq u x ht).differentiableAt_iff.symm
  · have hr := (measurable_deriv_with_param hc).comp hj
    convert hr using 1
    funext x
    exact (clamp_eq u x ht).deriv_eq.symm

theorem Scaling.slab [SFinite μ] (h : Scaling μ m M u) (hm : m ≠ 1) (ha : 0 < a)
    (hc : Continuous (clamp u a).uncurry) (b : ℝ) :
    Integrable (rate u) (StrongGap.slab μ a b) := by
  let R := fun z : X × ℝ => deriv (clamp u a z.1) z.2
  have hr : Measurable R := measurable_deriv_with_param hc
  have he (t : ℝ) (ht : a < t) : (fun x => R (x,t)) = fun x => rate u (x,t) :=
    funext fun x => (clamp_eq u x ht).deriv_eq
  have hR : Integrable R (StrongGap.slab μ a b) := by
    rw [integrable_prod_iff' hr.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [he t ht.1]
      exact (h.point hm ha ht.1 hc).1
    · refine (integrable_const (2*M / (|m-1| * a))).mono'
        hr.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h₀ : 0 ≤ ∫ x, ‖R (x,t)‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
      rw [Real.norm_eq_abs,abs_of_nonneg h₀]
      simp_rw [show ∀ x, R (x,t) = rate u (x,t) from fun x => congrFun (he t ht.1) x,
        Real.norm_eq_abs]
      refine (h.point hm ha ht.1 hc).2.trans ?_
      exact div_le_div_of_nonneg_left (mul_nonneg zero_le_two h.size)
        (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hm)) ha)
        (mul_le_mul_of_nonneg_left ht.1.le (abs_nonneg _))
  apply hR.congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b)))] with z hz
  exact congrFun (he z.2 hz.1) z.1

variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {ν : Measure Y} {ι : X → Y} {G : Y × ℝ → Y}

-- archived version: E5-t5-4@2
/-- The time derivative on any positive strip is an L¹ function
representing the boundary flux. Its spatial norm obeys (5.7).
At an exceptional time the scalar deriv convention returns zero
where the pointwise derivative does not exist. -/
theorem strong [SFinite μ] (hi : Measurable ι)
    (h : Scaling μ m M u) (hm : 0 < m) (hne : m ≠ 1) (ha : 0 < a) (hab : a < b)
    (hc : Continuous (clamp u a).uncurry)
    (hpos : ∀ᵐ x ∂μ, (∀ t ∈ uIcc a b, u t x = 0) ∨ ∀ t ∈ uIcc a b, 0 < u t x)
    (hp : ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => u t x ^ ((m+1)/2)) a b)
    (weak : ∀ φ, E6Extension.Test a b φ →
      Integrable (timeTerm u ι φ) (slab μ a b) ∧
      Integrable (action G φ) (slab ν a b) ∧
      (∫ z, timeTerm u ι φ z ∂slab μ a b) = ∫ z, action G φ z ∂slab ν a b) :
    Strip μ ν ι a b u G ∧
    (∀ t > a, Integrable (fun x => rate u (x,t)) μ ∧
      (∫ x, |rate u (x,t)| ∂μ) ≤ 2*M / (|m-1| * t)) ∧
    (∀ φ, E6Extension.Test a b φ → (∫ z, rate u z * edge ι φ z ∂slab μ a b) =
      -(∫ z, action G φ z ∂slab ν a b)) := by
  have hS : Strip μ ν ι a b u G := by
    refine ⟨?_,h.slab hne ha hc b,weak⟩
    filter_upwards [hpos,hp] with x hx h₁
    exact recover (by positivity : 0 < (m+1)/2) h₁ hx
  exact ⟨hS,fun _ ht => h.point hne ha ht hc,fun _ hφ => hS.by_parts hφ hi hab.le⟩

#print axioms strong

end NonLocalLib.Application.E5Rate
