module

public import NonLocalLib.Application.E7TailLaplacian
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · From a weak time derivative to the excess integral
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ : ℝ}

variable {f g φ θ : ℝ → ℝ}

/-- The weak initial-value equation tested by time functions that vanish near T.
Here g is the pairing with the time derivative, including its sign. -/
def Moment (T : ℝ) (f g : ℝ → ℝ) :=
  ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → (∀ᶠ t in 𝓝 T, θ t = 0) →
    (∫ t in Ioc 0 T, deriv θ t * f t) + (∫ t in Ioc 0 T, θ t * g t) = -θ 0 * f 0

def restore (f g : ℝ → ℝ) (t : ℝ) := f 0 + ∫ s in Ioc (0:ℝ) t, g s

theorem restore_zero (f g : ℝ → ℝ) : restore f g 0 = f 0 := by simp [restore]

theorem restore_ac (ht : 0 ≤ T) (hg : Integrable g (during T)) (f : ℝ → ℝ) :
    AbsolutelyContinuousOnInterval (restore f g) 0 T ∧
    ∀ᵐ t ∂during T, HasDerivAt (restore f g) (g t) t :=
  integrated_time ht hg (fun t _ => by rw [restore_zero,restore,add_sub_cancel_left])

theorem restore_int (ht : 0 ≤ T) (hg : Integrable g (during T)) (f : ℝ → ℝ) :
    Integrable (restore f g) (during T) := by
  have hc := (restore_ac ht hg f).1.continuousOn
  rw [uIcc_of_le ht] at hc
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem restore_moment (ht : 0 ≤ T) (hg : Integrable g (during T)) (f : ℝ → ℝ) :
    Moment T (restore f g) g := by
  intro θ hθ hv
  have h₁ := hθ.contDiffOn.absolutelyContinuousOnInterval
    (a:=0) (b:=T)
  have h₂ := restore_ac ht hg f
  have he := h₁.integral_deriv_mul_eq_sub h₂.1
  rw [intervalIntegral.integral_of_le ht,hv.self_of_nhds,zero_mul,zero_sub,← neg_mul] at he
  have hk : IsCompact (Icc (0:ℝ) T) := isCompact_Icc
  have hf : IntegrableOn (restore f g) (Icc 0 T) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact restore_int ht hg f
  have hi : IntegrableOn g (Icc 0 T) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hg
  have hj := (hf.continuousOn_mul (contDiff_one_iff_deriv.mp hθ).2.continuousOn hk).mono_set
    Ioc_subset_Icc_self
  have hl := (hi.continuousOn_mul hθ.continuous.continuousOn hk).mono_set Ioc_subset_Icc_self
  rw [← integral_add hj hl]
  exact (integral_congr_ae (h₂.2.mono fun t hx => by rw [hx.deriv])).trans he

#print axioms restore_zero
#print axioms restore_ac
#print axioms restore_int
#print axioms restore_moment

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ : ℝ}

variable {f g φ θ : ℝ → ℝ}

theorem time_primitive (hc : Continuous φ) (hs : tsupport φ ⊆ Ioo 0 T) :
    ∃ θ, ContDiff ℝ 1 θ ∧ (∀ᶠ t in 𝓝 T, θ t = 0) ∧ deriv θ = φ := by
  let θ := fun t => ∫ r in T..t, φ r
  have hd (t : ℝ) : HasDerivAt θ (φ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable T t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : deriv θ = φ := funext fun t => (hd t).deriv
  have hc' := contDiff_one_iff_deriv.mpr
    ⟨show Differentiable ℝ θ from fun t => (hd t).differentiableAt, he.symm ▸ hc⟩
  refine ⟨θ,hc',?_,he⟩
  have ht : T ∈ (tsupport φ)ᶜ := fun h => lt_irrefl T (hs h).2
  obtain ⟨a,b,ht',hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isClosed_tsupport φ).isOpen_compl.mem_nhds ht)
  filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with t ht''
  refine (intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_).trans
    intervalIntegral.integral_zero
  intro y hy
  exact image_eq_zero_of_notMem_tsupport (hh (Icc_subset_Ioo (lt_min ht'.1 ht''.1)
    (max_lt ht'.2 ht''.2) hy))

theorem Moment.agree (h : Moment T f g) (ht : 0 ≤ T)
    (hf : Integrable f (during T)) (hg : Integrable g (during T)) :
    f =ᵐ[during T] restore f g := by
  have hh := restore_int ht hg f
  have hi : IntegrableOn (f-restore f g) (Ioo 0 T) :=
    (show IntegrableOn (f-restore f g) (Ioc 0 T) volume from hf.sub hh).mono_set Ioo_subset_Ioc_self
  have he : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → (f-restore f g) t = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn
    intro φ hc hs hφ
    obtain ⟨θ,hθ,hv,hφ'⟩ := time_primitive hc.continuous hφ
    have h₁ := h θ hθ hv
    have h₂ := restore_moment ht hg f θ hθ hv
    rw [hφ'] at h₁ h₂
    rw [restore_zero] at h₂
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioc 0 T) (by
      intro t ht'
      simp [image_eq_zero_of_notMem_tsupport (f:=φ) (fun hx => ht' (Ioo_subset_Ioc_self (hφ hx)))])]
    have hφ₁ := hf.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hc.continuous hs
    have hφ₂ := hh.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hc.continuous hs
    simp only [smul_eq_mul] at hφ₁ hφ₂
    simp only [smul_eq_mul,Pi.sub_apply,mul_sub]
    rw [integral_sub hφ₁ hφ₂]
    exact sub_eq_zero.mpr (add_right_cancel (h₁.trans h₂.symm))
  have hnt : ∀ᵐ t ∂during T, t ≠ T := ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [hnt,ae_restrict_of_ae he,ae_restrict_mem (μ:=volume) measurableSet_Ioc]
    with t hn he' hx
  exact sub_eq_zero.mp (he' ⟨hx.1,lt_of_le_of_ne hx.2 hn⟩)

#print axioms time_primitive
#print axioms Moment.agree

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

structure WeakPath (L M T : ℝ) (W H : ℝ → E → ℝ) : Prop where
  slice : ∀ t ∈ Icc 0 T, Slice L M (W t)
  meas : Measurable (Function.uncurry W)
  deriv : Measurable (Function.uncurry H)
  bound : ∃ d : ℝ → ℝ, Integrable d (during T) ∧ ∀ᵐ t ∂during T, ∀ x, |H t x| ≤ d t
  law : ∀ x, Moment T (fun t => W t x) (fun t => H t x)

def recovered (W H : ℝ → E → ℝ) (t : ℝ) (x : E) :=
  restore (fun τ => W τ x) (fun τ => H τ x) t

omit [Nontrivial E] in
theorem WeakPath.finite (h : WeakPath L M T W H) (x : E) :
    Integrable (fun t => H t x) (during T) := by
  obtain ⟨d,hd,hb⟩ := h.bound
  apply hd.mono' (h.deriv.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  exact hb.mono fun t ht => ht x

omit [Nontrivial E] in
theorem WeakPath.by_point (h : WeakPath L M T W H) (ht : 0 ≤ T) (x : E) :
    ∀ᵐ t ∂during T, W t x = recovered W H t x := by
  apply (h.law x).agree ht _ (h.finite x)
  apply (integrable_const L).mono'
    (h.meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
  have h₁ := (h.slice t (Ioc_subset_Icc_self ht)).bounds x
  change ‖W t x‖ ≤ L
  rw [Real.norm_of_nonneg h₁.1]
  exact h₁.2

omit [Nontrivial E] in
theorem WeakPath.recovered_meas (h : WeakPath L M T W H) :
    Measurable (Function.uncurry (recovered W H)) := by
  let S : Set ((ℝ × E) × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ p.1.1}
  have hs : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  let g := S.indicator (fun p => H p.2 p.1.2)
  have hg : Measurable g := (h.deriv.comp
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).indicator hs
  have he : Function.uncurry (recovered W H) = fun p : ℝ × E => W 0 p.2 +
      ∫ s, g (p,s) := by
    funext p
    change W 0 p.2 + (∫ s in Ioc (0:ℝ) p.1, H s p.2) = _
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  rw [he]
  exact (h.meas.comp (measurable_const.prodMk measurable_snd)).add
    hg.stronglyMeasurable.integral_prod_right'.measurable

omit [Nontrivial E] in
theorem WeakPath.by_time (h : WeakPath L M T W H) (ht : 0 ≤ T) :
    ∀ᵐ t ∂during T, W t =ᵐ[volume] recovered W H t := by
  exact (Measure.ae_ae_comm (p:=fun t x => W t x = recovered W H t x)
    (measurableSet_eq_fun h.meas h.recovered_meas)).mpr (Eventually.of_forall (h.by_point ht))

#print axioms WeakPath.finite
#print axioms WeakPath.by_point
#print axioms WeakPath.recovered_meas
#print axioms WeakPath.by_time

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

theorem prefix_le (ht : t ≤ T) : during t ≤ during T :=
  Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht)

omit [Nontrivial E] in
theorem substrip (ht : t ≤ T) : strip t E ≤ strip T E :=
  Measure.prod_mono (prefix_le ht) le_rfl

omit [Nontrivial E] in
theorem WeakPath.rate_int (h : WeakPath L M T W H)
    (hA : 0 < A) (hη : 0 < η) (hc : 0 < C) (e : E) :
    Integrable (Function.uncurry (rateWork A η C e W H)) (strip T E) := by
  let f := rateWork A η C e W H
  obtain ⟨d,hd,hD⟩ := h.bound
  have hm : Measurable (Function.uncurry f) := by
    have hw : Measurable (fun p : ℝ × E => W p.1 p.2) := h.meas
    have hh : Measurable (fun p : ℝ × E => H p.1 p.2) := h.deriv
    unfold Function.uncurry f rateWork weight over excess plane growing
    fun_prop
  have hf : ∀ᵐ t ∂during T, Integrable (f t) := by
    filter_upwards [hD,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht ht'
    have hu := h.slice t (Ioc_subset_Icc_self ht')
    apply (hu.int.const_mul (3*L*(d t+C*L))).mono'
      ((hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    exact Eventually.of_forall fun x => work_point hu (ht x) hA hη hc ht'.1.le e
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨hf,?_⟩
  have hb : Integrable (fun t => (3*L*(d t+C*L))*M) (during T) :=
    ((hd.add (integrable_const (C*L))).const_mul (3*L)).mul_const M
  refine hb.mono' hm.norm.aestronglyMeasurable.integral_prod_right' ?_
  filter_upwards [hf,hD,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t hi ht ht'
  have hu := h.slice t (Ioc_subset_Icc_self ht')
  have hl := hu.nn.1
  have hn := (abs_nonneg _).trans (ht 0)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  apply (integral_mono hi.norm (hu.int.const_mul (3*L*(d t+C*L)))
    (fun x => work_point hu (ht x) hA hη hc ht'.1.le e)).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hu.mass (by positivity)

omit [Nontrivial E] in
theorem WeakPath.endpoint (h : WeakPath L M T W H) (ht : t ∈ Icc 0 T)
    (he : W t =ᵐ[volume] recovered W H t) (A η C : ℝ) (e : E) :
    ∀ᵐ x ∂volume, stock A η C e W t x - stock A η C e W 0 x =
      ∫ s in Ioc (0:ℝ) t, rateWork A η C e W H s x := by
  filter_upwards [he] with x hx
  have hg := (h.finite x).mono_measure (prefix_le ht.2)
  have ha := restore_ac ht.1 hg (fun s => W s x)
  have hw := stock_change (W:=recovered W H) (H:=H) (x:=x) ht.1 ha.1 ha.2 A η C e
  have h₀ : W 0 x = recovered W H 0 x := (restore_zero (fun s => W s x) (fun s => H s x)).symm
  have h₁ : stock A η C e W t x = stock A η C e (recovered W H) t x := by simp [stock,hx]
  have h₂ : stock A η C e W 0 x = stock A η C e (recovered W H) 0 x := by simp [stock,h₀]
  rw [h₁,h₂,← hw]
  apply integral_congr_ae
  filter_upwards [ae_mono (prefix_le ht.2) (h.by_point (ht.1.trans ht.2) x)] with s hs
  simp only [rateWork,weight,over,hs]

#print axioms prefix_le
#print axioms substrip
#print axioms WeakPath.rate_int
#print axioms WeakPath.endpoint

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

variable {φ ψ : E → E → ℝ}

structure WeakFlow (s c k L M δ μ T : ℝ) (W H : ℝ → E → ℝ)
    (Gw Zw Jw : ℝ → E → E) : Prop where
  path : WeakPath L M T W H
  space : ∀ᵐ t ∂during T, Frame s c k L M δ μ (W t) (H t) (Gw t) (Zw t) (Jw t)
  finite : Integrable (defect W Zw Jw) (strip T E)

omit [Nontrivial E] in
theorem WeakPath.stock_int (h : WeakPath L M T W H) (ht : t ∈ Icc 0 T)
    (hA : 0 < A) (hη : 0 < η) (C : ℝ) (e : E) :
    Integrable (stock A η C e W t) := by
  have hw := h.slice t ht
  apply hw.test (growing_pos hA C t) (growing_pos hη C t) e
  · have hs := hw.cont
    unfold stock escalator cap plane; fun_prop
  · intro x hx
    change exp _ * (over (growing C t A) (growing C t η) e (W t) x) ^ 3 = 0
    rw [hx,zero_pow (by decide),mul_zero]

omit [Nontrivial E] in
theorem WeakPath.history (h : WeakPath L M T W H) (ht : t ∈ Icc 0 T)
    (he : W t =ᵐ[volume] recovered W H t)
    (hA : 0 < A) (hη : 0 < η) (hc : 0 < C) (e : E) :
    (∫ x, stock A η C e W t x) - (∫ x, stock A η C e W 0 x) =
      ∫ s in Ioc (0:ℝ) t, ∫ x, rateWork A η C e W H s x := by
  rw [← integral_sub (h.stock_int ht hA hη C e)
    (h.stock_int ⟨le_rfl,ht.1.trans ht.2⟩ hA hη C e),
    integral_integral_swap ((h.rate_int hA hη hc e).mono_measure (substrip ht.2))]
  exact integral_congr_ae (h.endpoint ht he A η C e)

theorem WeakFlow.control (h : WeakFlow s c k L M δ μ T W H Gw Zw Jw)
    (hu : t ∈ Icc 0 T) (hd : δ ∈ Ioc (0:ℝ) 1) (hm : μ ∈ Icc 0 η)
    (hA : 0 < A) (hη : 0 < η)
    (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hk : 0 < k)
    (ha : 0 < a) (he : ‖e‖ ≤ a) (hC : Rate E s c k a L M C)
    (heq : W t =ᵐ[volume] recovered W H t) :
    (∫ x, stock A η C e W t x) - (∫ x, stock A η C e W 0 x) ≤
      3*(L/δ) * ∫ p, defect W Zw Jw p ∂strip t E := by
  have hw := ((h.path.rate_int hA hη hC.pos e).mono_measure (substrip hu.2)).integral_prod_left
  have hi := h.finite.mono_measure (substrip hu.2)
  rw [h.path.history hu heq hA hη hC.pos e,integral_prod _ hi,← integral_const_mul]
  apply integral_mono_ae hw (hi.integral_prod_left.const_mul _)
  filter_upwards [ae_mono (prefix_le hu.2) h.space,hi.prod_right_ae,ae_restrict_mem (μ:=volume) measurableSet_Ioc]
    with t hf ht' htime
  have hpos := htime.1.le
  have hle : μ ∈ Icc 0 (growing C t η) :=
    ⟨hm.1,hm.2.trans (growing_le hη hC.pos hpos)⟩
  have hwork := hf.weighted hd ht' (growing_pos hA C t) (growing_pos hη C t) hle hs hc hk ha he hC
  change (∫ x, rateWork A η C e W H t x) ≤
    3*(L/δ)*(∫ x, ‖error (W t) (Zw t) (Jw t) x‖^2)
  unfold rateWork
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hwork (by positivity : 0 ≤ 3*exp _)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
  have hl : 0 ≤ L / δ := div_nonneg hf.slice.nn.1 hd.1.le
  apply mul_le_mul_of_nonneg_right _ hl
  simpa using mul_le_mul_of_nonneg_left (discount hC.pos hpos) (show (0:ℝ) ≤ 3 by norm_num)

#print axioms WeakPath.stock_int
#print axioms WeakPath.history
#print axioms WeakFlow.control

end NonLocalLib.Application.E7Fifth.Viscous
