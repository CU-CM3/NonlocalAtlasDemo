module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.SmoothApprox
public import NonLocalLib.Application.G5VectorMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G5, duality with an interior continuous weight

Clip continuous approximants, cut off in D and rescale after smoothing. This controls the exact pointwise bound even for a singular derivative.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {D : Set E} {w : E → ℝ} {a b C : ℝ} {q : E → F}
structure Admissible (D : Set E) (w : E → ℝ) (ψ : E → F) : Prop where
  regular : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  inside : tsupport ψ ⊆ D
  bound : ∀ x ∈ D, ‖ψ x‖ ≤ w x

theorem interior_cuts (hd : IsOpen D) (hb : Bornology.IsBounded D) :
    ∃ θ : ℕ → E → ℝ, (∀ n, Continuous (θ n) ∧ HasCompactSupport (θ n) ∧
        tsupport (θ n) ⊆ D ∧ ∀ x, θ n x ∈ Icc (0:ℝ) 1) ∧
      ∀ x ∈ D, ∀ᶠ n in atTop, θ n x = 1 := by
  obtain ⟨f,hf,hc,hr⟩ := hd.exists_contDiff_support_eq (n:=1)
  let θ := fun (n : ℕ) x => max (0:ℝ) (min 1 (n * f x - 1))
  refine ⟨θ,fun n => ?_,fun x hx => ?_⟩
  · have hs : tsupport (θ n) ⊆ {x | 1 ≤ n * f x} := by
      refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_const
        (continuous_const.mul hc.continuous))
      change 1 ≤ n * f x
      by_contra! h
      have h₀ : min 1 (n * f x - 1) ≤ 0 :=
        (min_le_right _ _).trans (sub_nonpos.mpr h.le)
      exact hx (max_eq_left h₀)
    have ht : tsupport (θ n) ⊆ D := by
      intro x hx
      rw [← hf]
      intro he
      have hh : 1 ≤ n * f x := hs hx
      simp [he] at hh
      exact (not_le_of_gt zero_lt_one) hh
    refine ⟨continuous_const.max (continuous_const.min
      ((continuous_const.mul hc.continuous).sub continuous_const)),
      (isCompact_iff_isClosed_bounded.mpr ⟨isClosed_tsupport _,hb.subset ht⟩),ht,fun x =>
        ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩⟩
  · have hx' : 0 < f x := lt_of_le_of_ne (hr (mem_range_self x)).1
      (Ne.symm (show f x ≠ 0 by rw [← hf] at hx; exact hx))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/f x))] with n hn
    have hl : 1 ≤ n * f x - 1 := by linarith only [(div_le_iff₀ hx').mp hn]
    exact (congrArg (max (0:ℝ)) (min_eq_left hl)).trans (max_eq_right zero_le_one)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem cut_continuous {θ : E → ℝ} (hd : IsOpen D) (hw : ContinuousOn w D)
    (hc : Continuous θ) (ht : tsupport θ ⊆ D) : Continuous (fun x => θ x * w x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ D
  · exact hc.continuousAt.mul (hw.continuousAt (hd.mem_nhds hx))
  have h₀ : (fun y => θ y * w y) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [isClosed_tsupport θ |>.isOpen_compl.mem_nhds (mt (@ht x) hx)] with y hy
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _
  exact continuousAt_const.congr h₀.symm

theorem exact_smoothing (hc : Continuous q) (hs : HasCompactSupport q)
    (ht : tsupport q ⊆ D) (hb : ∀ x ∈ D, ‖q x‖ ≤ w x)
    (ha : 0 < a) (hl : ∀ x ∈ D, a ≤ w x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : E → F, Admissible D w ((a/(a+δ)) • p) ∧ ∀ x, dist (p x) (q x) < δ := by
  obtain ⟨p,hp,he,hi⟩ := hc.exists_contDiff_approx (ε:=fun _ => δ) ⊤ continuous_const
    (fun _ => hδ)
  have hpt : tsupport p ⊆ tsupport q := closure_mono hi
  let c := a/(a+δ)
  have hc' : 0 ≤ c := by unfold c; positivity
  have hs' : tsupport (c • p) ⊆ tsupport q :=
    (tsupport_smul_subset_right (fun _ => c) p).trans hpt
  refine ⟨p,⟨hp.const_smul c,hs.of_isClosed_subset (isClosed_tsupport _) hs',
    hs'.trans ht,fun x hx => ?_⟩,he⟩
  change ‖c • p x‖ ≤ w x
  rw [norm_smul,Real.norm_of_nonneg hc']
  have hle : ‖p x‖ ≤ w x + δ := by
    have hh := norm_sub_norm_le (p x) (q x)
    rw [← dist_eq_norm] at hh
    linarith only [hb x hx,he x,hh]
  refine (mul_le_mul_of_nonneg_left hle hc').trans ?_
  rw [show c = a/(a+δ) from rfl,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < a+δ)]
  nlinarith only [mul_le_mul_of_nonneg_right (hl x hx) hδ.le]

#print axioms interior_cuts
#print axioms cut_continuous
#print axioms exact_smoothing

end NonLocalLib.Application.G5.Variation

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {D : Set E} {w : E → ℝ} {a b C : ℝ} {q : E → F}
variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsFiniteMeasure ν]

theorem unit_continuous (hq : AEStronglyMeasurable q ν) (hb : ∀ x, ‖q x‖ ≤ 1) :
    ∃ p : ℕ → E → F, (∀ n, Continuous (p n) ∧ ∀ x, ‖p n x‖ ≤ 1) ∧
      ∀ᵐ x ∂ν, Tendsto (fun n => p n x) atTop (𝓝 (q x)) := by
  have hi : MemLp q 1 ν := MemLp.of_bound hq 1 (Eventually.of_forall hb)
  let δ := fun n : ℕ => ENNReal.ofReal (1/((n:ℝ)+1))
  have hp (n) : δ n ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  choose g _hg he hc _hi using fun n =>
    hi.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.one_ne_top (hp n)
  have hm : TendstoInMeasure ν g atTop q := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
      (fun _ => bot_le) (fun n => ?_)
    rw [eLpNorm_sub_comm]
    exact he n
  obtain ⟨σ,_,ht⟩ := hm.exists_seq_tendsto_ae
  let p := fun n x => (max 1 ‖g (σ n) x‖)⁻¹ • g (σ n) x
  refine ⟨p,fun n => ⟨?_,fun x => ?_⟩,?_⟩
  · exact ((continuous_const.max (hc (σ n)).norm).inv₀
      (fun x => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))).smul (hc _)
  · have h : 0 < max 1 ‖g (σ n) x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    unfold p
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr h).le,inv_mul_le_iff₀ h,mul_one]
    exact le_max_right _ _
  · filter_upwards [ht] with x hx
    have ht' := (((tendsto_const_nhds (x:=(1:ℝ))).max hx.norm).inv₀
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))).smul hx
    rw [max_eq_left (hb x),inv_one,one_smul] at ht'
    exact ht'

theorem weight_approx (hq : AEStronglyMeasurable q ν) (hb : ∀ x, ‖q x‖ ≤ 1)
    (hd : IsOpen D) (hD : Bornology.IsBounded D)
    (hw : ContinuousOn w D) (ha : 0 < a) (hl : ∀ x ∈ D, a ≤ w x) :
    ∃ ψ : ℕ → E → F, (∀ n, Admissible D w (ψ n)) ∧
      ∀ᵐ x ∂ν, x ∈ D → Tendsto (fun n => ψ n x) atTop (𝓝 (w x • q x)) := by
  obtain ⟨p,hp,ht⟩ := unit_continuous hq hb
  obtain ⟨θ,hθ,hθ'⟩ := interior_cuts hd hD
  let v := fun n x => (θ n x * w x) • p n x
  let δ := fun n : ℕ => 1/((n:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have happ (n) : ∃ f : E → F, Admissible D w ((a/(a+δ n)) • f) ∧
      ∀ x, dist (f x) (v n x) < δ n := by
    obtain ⟨hc,hs,hi,hb'⟩ := hθ n
    have hvs : tsupport (v n) ⊆ tsupport (θ n) := by
      apply closure_mono
      intro x hx he
      exact hx (by simp [v,he])
    refine exact_smoothing ((cut_continuous hd hw hc hi).smul (hp n).1)
      (hs.of_isClosed_subset (isClosed_tsupport _) hvs) (hvs.trans hi) ?_ ha hl
      (by unfold δ; positivity)
    intro x hx
    have hw' := ha.le.trans (hl x hx)
    change ‖(θ n x * w x) • p n x‖ ≤ w x
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg (hb' x).1 hw')]
    exact (mul_le_of_le_one_right (mul_nonneg (hb' x).1 hw') ((hp n).2 x)).trans
      (mul_le_of_le_one_left hw' (hb' x).2)
  choose f hf he using happ
  refine ⟨fun n => (a/(a+δ n)) • f n,hf,?_⟩
  filter_upwards [ht] with x hx hdx
  have ht' : Tendsto (fun n => v n x) atTop (𝓝 (w x • q x)) := by
    apply (hx.const_smul (w x)).congr'
    filter_upwards [hθ' x hdx] with n hn
    simp [v,hn]
  have ht'' : Tendsto (fun n => f n x) atTop (𝓝 (w x • q x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hlim := hδ.add (tendsto_iff_dist_tendsto_zero.mp ht')
    rw [zero_add] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => dist_nonneg) (fun n => (dist_triangle _ (v n x) _).trans
        (add_le_add (he n x).le le_rfl))
  have hlim := ((tendsto_const_nhds (x:=a)).div
    (tendsto_const_nhds.add hδ) (by simpa using ha.ne')).smul ht''
  rw [add_zero,div_self ha.ne',one_smul] at hlim
  exact hlim

#print axioms unit_continuous
#print axioms weight_approx

end NonLocalLib.Application.G5.Variation

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {D : Set E} {w : E → ℝ} {a b C : ℝ} {q : E → F}
open NonLocalLib.Application.G6.Physical
variable [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsFiniteMeasure ν]

def unit_part (y : F) : F := ‖y‖⁻¹ • y

theorem norm_unit_part (y : F) : ‖unit_part y‖ ≤ 1 := by
  by_cases hy : y = 0
  · simp [hy,unit_part]
  rw [unit_part,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

theorem unit_pair (y : F) (c : ℝ) : ⟪c • unit_part y,y⟫ = c * ‖y‖ := by
  by_cases hy : y = 0
  · simp [hy]
  rw [unit_part,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    sq,← mul_assoc ‖y‖⁻¹,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy),one_mul]

theorem weight_dual (hq : Integrable q ν) (hd : IsOpen D) (hD : Bornology.IsBounded D)
    (hs : ∀ᵐ x ∂ν, x ∈ D) (hw : ContinuousOn w D) (ha : 0 < a)
    (hl : ∀ x ∈ D, a ≤ w x) (hu : ∀ x ∈ D, w x ≤ b)
    (h : ∀ ψ : E → F, Admissible D w ψ → (∫ x, ⟪ψ x,q x⟫ ∂ν) ≤ C) :
    (∫ x, w x * ‖q x‖ ∂ν) ≤ C := by
  have hm : AEStronglyMeasurable (fun x => unit_part (q x)) ν :=
    hq.aestronglyMeasurable.norm.aemeasurable.inv.aestronglyMeasurable.smul
      hq.aestronglyMeasurable
  obtain ⟨ψ,hψ,ht⟩ := weight_approx hm (fun x => norm_unit_part _) hd hD hw ha hl
  have he : Tendsto (fun n => ∫ x, ⟪ψ n x,q x⟫ ∂ν) atTop
      (𝓝 (∫ x, w x * ‖q x‖ ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => b * ‖q x‖)
    · exact fun n => (hψ n).regular.continuous.aestronglyMeasurable.inner
        hq.aestronglyMeasurable
    · exact hq.norm.const_mul _
    · intro n
      filter_upwards [hs] with x hx
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (((hψ n).bound x hx).trans (hu x hx)) (norm_nonneg _))
    · filter_upwards [hs,ht] with x hx hx'
      rw [← unit_pair]
      exact (hx' hx).inner tendsto_const_nhds
  exact le_of_tendsto he (Eventually.of_forall fun n => h _ (hψ n))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem scalar_test {f : E → ℝ} (ht : Admissible D w f) : Test D f :=
  ⟨ht.regular,ht.compact,ht.inside⟩

theorem scalar_dual {f : E → ℝ} (hf : Integrable f ν) (hd : IsOpen D)
    (hD : Bornology.IsBounded D) (hs : ∀ᵐ x ∂ν, x ∈ D) (hw : ContinuousOn w D)
    (ha : 0 < a) (hl : ∀ x ∈ D, a ≤ w x) (hu : ∀ x ∈ D, w x ≤ b)
    (h : ∀ ψ : E → ℝ, Admissible D w ψ → (∫ x, ψ x * f x ∂ν) ≤ C) :
    (∫ x, w x * |f x| ∂ν) ≤ C := by
  have ht := weight_dual hf hd hD hs hw ha hl hu (C:=C)
  simp only [Real.inner_apply,Real.norm_eq_abs] at ht
  exact ht fun ψ hp => by simpa only [mul_comm] using h ψ hp

#print axioms norm_unit_part
#print axioms unit_pair
#print axioms weight_dual
#print axioms scalar_test
#print axioms scalar_dual

end NonLocalLib.Application.G5.Variation
