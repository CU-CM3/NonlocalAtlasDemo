module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10MeasuresComplete
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.Translation
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

namespace Derivative

variable {n : ℕ} {s : ℝ} {f : Space n → ℝ} {U K : Set (Space n)}
variable {μ : Measure (Space n)} {v : Space n → Space n}

/-- Local test values of (3.2). Requiring topological support inside
the open set is the compact-support condition on the restricted test. -/
def localTests (s : ℝ) (f : Space n → ℝ) (U : Set (Space n)) : Set ℝ :=
  {a | ∃ φ : Space n → Space n, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    tsupport φ ⊆ U ∧ (∀ x, ‖φ x‖ ≤ 1) ∧ a = ∫ x, f x * div s φ x}

theorem localZero (s : ℝ) (f : Space n → ℝ) (U : Set (Space n)) :
    0 ∈ localTests s f U := by
  refine ⟨0,contDiff_const,by simp [HasCompactSupport],by simp,fun _ => by simp,?_⟩
  simp [div,divergence,trace]

/-- A smooth unit-ball-valued map fixing every unit vector. -/
def cap (x : Space n) := (2 / (1 + ‖x‖^2) : ℝ) • x

theorem capBound (x : Space n) : ‖cap x‖ ≤ 1 := by
  rw [cap,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖x‖-1)]

theorem capFix (x : Space n) (h : ‖x‖ = 1) : cap x = x := by
  unfold cap
  rw [h,show (2 / (1+(1:ℝ)^2)) = 1 by norm_num,one_smul]

theorem capSmooth : ContDiff ℝ ∞ (cap : Space n → Space n) := by
  have h : ContDiff ℝ ∞ (fun x : Space n => (2 / (1 + ‖x‖^2) : ℝ)) :=
    contDiff_const.div (contDiff_const.add (contDiff_id.norm_sq ℝ))
      (fun x => by change 1 + ‖x‖^2 ≠ (0:ℝ); positivity)
  exact h.smul contDiff_id

/-- Approximation of the polar field by smooth, pointwise normalized
tests. The subsequence converges with respect to the variation itself. -/
theorem unitApprox [IsFiniteMeasure μ] (hi : Integrable v μ)
    (hn : ∀ᵐ x ∂μ, ‖v x‖ = 1) :
    ∃ u : ℕ → Space n → Space n, (∀ k, ContDiff ℝ ∞ (u k)) ∧
      (∀ k x, ‖u k x‖ ≤ 1) ∧ ∀ᵐ x ∂μ, Tendsto (fun k => u k x) atTop (𝓝 (v x)) := by
  have hp : MemLp v 1 μ := memLp_one_iff_integrable.mpr hi
  choose w _ hw he using fun k : ℕ =>
    MemLp.exist_eLpNorm_sub_le (ε:=1/((k:ℝ)+1)) ENNReal.one_ne_top le_rfl hp (by positivity)
  have ht : Tendsto (fun k => eLpNorm (w k - v) 1 μ) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    rw [ENNReal.ofReal_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) ?_
    intro k
    exact (eLpNorm_sub_comm (w k) v 1 μ).trans_le (he k)
  obtain ⟨φ,_,ha⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (f:=w) (g:=v) one_ne_zero ht).exists_seq_tendsto_ae
  refine ⟨fun k => cap ∘ w (φ k),fun k => capSmooth.comp (hw _),
    fun _ _ => capBound _,?_⟩
  filter_upwards [ha,hn] with x hx hx'
  have h := (capSmooth.continuous.tendsto _).comp hx
  rw [capFix _ hx'] at h
  exact h

#print axioms unitApprox

theorem upper [IsFiniteMeasure μ] (hv : represents s f μ v)
    (hn : ∀ᵐ x ∂μ, ‖v x‖ = 1) (hu : IsOpen U) :
    ∀ a ∈ localTests s f U, a ≤ μ.real U := by
  rintro a ⟨φ,hd,hc,hs,hb,rfl⟩
  rw [hv.2 φ hd hc,← integral_neg]
  have he : (∫ x, U.indicator (fun _ => (1:ℝ)) x ∂μ) = μ.real U := by
    rw [integral_indicator hu.measurableSet]
    simp
  rw [← he]
  have hle : ∀ᵐ x ∂μ, ‖-⟪φ x, v x⟫‖ ≤ U.indicator (fun _ => (1:ℝ)) x := by
    filter_upwards [hn] with x hx
    by_cases h : x ∈ U
    · rw [indicator_of_mem h,norm_neg]
      simpa only [hx,mul_one] using (norm_inner_le_norm (φ x) (v x)).trans
        (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
    · have hz := image_eq_zero_of_notMem_tsupport (f:=φ) (mt (@hs x) h)
      simp [h,hz]
  have hi := (integrable_const (1:ℝ) (μ:=μ)).indicator hu.measurableSet
  exact integral_mono_ae (hi.mono' (hd.continuous.aestronglyMeasurable.inner hv.1.1).neg hle)
    hi (hle.mono fun x hx => (le_abs_self _).trans hx)

#print axioms upper

theorem cutoffPairing [IsFiniteMeasure μ] (hv : represents s f μ v)
    (hn : ∀ᵐ x ∂μ, ‖v x‖ = 1) (hu : IsOpen U)
    (χ : Space n → ℝ) (hd : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ U) (hb : ∀ x, χ x ∈ Icc 0 1) :
    (∫ x, χ x ∂μ) ≤ sSup (localTests s f U) := by
  obtain ⟨u,hd',hu',ha⟩ := unitApprox hv.1 hn
  have hχ (x) : ‖χ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hb x).1]
    exact (hb x).2
  let F := fun k x => χ x * ⟪u k x,v x⟫
  have hm (k) : AEStronglyMeasurable (F k) μ :=
    hd.continuous.aestronglyMeasurable.mul
      ((hd' k).continuous.aestronglyMeasurable.inner hv.1.aestronglyMeasurable)
  have h₁ (k) : ∀ᵐ x ∂μ, ‖F k x‖ ≤ 1 := by
    filter_upwards [hn] with x hx
    rw [show F k x = χ x * ⟪u k x,v x⟫ from rfl,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hχ x)).trans ?_
    apply (norm_inner_le_norm _ _).trans
    rw [hx,mul_one]
    exact hu' k x
  have ha' : ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 (χ x)) := by
    filter_upwards [ha,hn] with x hx hx'
    have ht := (hx.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=v x))).const_mul (χ x)
    simpa only [F,real_inner_self_eq_norm_sq,hx',one_pow,mul_one] using ht
  have hlim : Tendsto (fun k => ∫ x, F k x ∂μ) atTop (𝓝 (∫ x, χ x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) hm
      (integrable_const 1) h₁ ha'
  apply le_of_tendsto hlim
  filter_upwards with k
  apply le_csSup (show BddAbove (localTests s f U) from ⟨_,upper hv hn hu⟩)
  let φ := fun x => χ x • (-u k x)
  have hφ : ContDiff ℝ ∞ φ := hd.smul (hd' k).neg
  have hφ' : HasCompactSupport φ := hc.smul_right (f':=fun x => -u k x)
  refine ⟨φ,hφ,hφ',(tsupport_smul_subset_left χ (fun x => -u k x)).trans hs,?_,?_⟩
  · intro x
    rw [show φ x = χ x • (-u k x) from rfl,norm_smul,norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ x)).trans (hu' k x)
  · rw [hv.2 φ hφ hφ',← integral_neg]
    simp only [F,φ,real_inner_smul_left,inner_neg_left,mul_neg,neg_neg]

#print axioms cutoffPairing

theorem lowerCompact [IsFiniteMeasure μ] (hv : represents s f μ v)
    (hn : ∀ᵐ x ∂μ, ‖v x‖ = 1) (hu : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U) :
    μ.real K ≤ sSup (localTests s f U) := by
  obtain ⟨V,hV,h'K,h'U,hc⟩ := exists_open_between_and_isCompact_closure hk hu hku
  obtain ⟨χ,hd,hb,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤) hV hk.isClosed h'K
  have hχ : tsupport χ = closure V := by rw [tsupport,hs]
  have hχ' : HasCompactSupport χ := by unfold HasCompactSupport; rw [hχ]; exact hc
  have hb' (x) : χ x ∈ Icc 0 1 := hb (mem_range_self x)
  refine le_trans ?_ (cutoffPairing hv hn hu χ hd hχ' (by rw [hχ]; exact h'U) hb')
  have h₀ : (∫ x, K.indicator (fun _ => (1:ℝ)) x ∂μ) = μ.real K := by
    rw [integral_indicator hk.measurableSet]
    simp
  rw [← h₀]
  refine integral_mono ((integrable_const _).indicator hk.measurableSet)
    (hd.continuous.integrable_of_hasCompactSupport hχ') ?_
  intro x
  by_cases h : x ∈ K
  · rw [indicator_of_mem h,(he x).mp h]
  · rw [indicator_of_notMem h]
    exact (hb' x).1

theorem openMass {D : VectorMeasure (Space n) (Space n)}
    (hD : Polar s f D) (hu : IsOpen U) :
    BddAbove (localTests s f U) ∧ sSup (localTests s f U) = D.variation.real U := by
  obtain ⟨hi,v,hv,hn,_⟩ := hD
  have hB : BddAbove (localTests s f U) := ⟨_,upper hv hn hu⟩
  have h₀ := localZero s f U
  refine ⟨hB,le_antisymm (csSup_le ⟨_,h₀⟩ (upper hv hn hu)) ?_⟩
  have hle : D.variation U ≤ ENNReal.ofReal (sSup (localTests s f U)) := by
    rw [hu.measure_eq_iSup_isCompact]
    refine iSup_le fun K => iSup_le fun hku => iSup_le fun hk => ?_
    have hk' := lowerCompact hv hn hu hk hku
    exact (ENNReal.ofReal_toReal (measure_ne_top D.variation K)).symm.trans_le
      (ENNReal.ofReal_le_ofReal hk')
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (le_csSup hB h₀))

#print axioms openMass

-- claim: C10-t3-2@1
/-- Theorem 3.2, p. 15. The global test bound is equivalent to
existence of a unique finite vector Radon measure satisfying (3.1)
in polar coordinates. On every open set the total variation equals
the supremum of normalized tests in (3.2). The lower bound tests
against smooth approximations to the polar field localized inside
the open set, using inner regularity. -/
theorem structureTheorem [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) :
    (BddAbove (tests s f) ↔ ∃! D, Polar s f D) ∧
    ∀ D, Polar s f D → D.variation.Regular ∧
      ∀ U : Set (Space n), IsOpen U →
        BddAbove (localTests s f U) ∧ sSup (localTests s f U) = D.variation.real U := by
  refine ⟨⟨uniqueDerivative hs hs' hf,?_⟩,?_⟩
  · rintro ⟨D,hD,_⟩
    exact (boundedTests hD).1
  · intro D hD
    have : IsFiniteMeasure D.variation := hD.1
    exact ⟨inferInstance,fun _ hu => openMass hD hu⟩

#print axioms structureTheorem

end Derivative

end NonLocalLib.Application.C10
