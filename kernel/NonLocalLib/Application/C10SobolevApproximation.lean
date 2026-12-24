module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10Average
public import NonLocalLib.Application.C10MeasuresComplete
public import NonLocalLib.Application.C10RoundTwoCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Application.C10.Average NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

namespace Derivative

variable {n : ℕ} {s : ℝ} {p : ENNReal}
variable {f : Space n → ℝ} {φ g : Space n → Space n}

/-- The nonlocal divergence has tails even for a compact test.
The two endpoints of an increment give two translates of the same
integrable product majorant, proving both L¹ and uniform bounds. -/
theorem divergenceBounds [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (div s φ) ∧ ∃ B : ℝ, ∀ x, ‖div s φ x‖ ≤ B := by
  obtain ⟨L,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  obtain ⟨B,hB⟩ := ((hc.isCompact_range hd.continuous).image continuous_norm).bddAbove
  have hb : ∀ x, ‖φ x‖ ≤ B := fun x => hB ⟨φ x,⟨x,rfl⟩,rfl⟩
  let c := normalization n s
  let d := fun z : Space n => majorant (Module.finrank ℝ (Space n)) c s L B ‖z‖
  have hi : Integrable d := majorant_integrable hs hs' _ _ _
  have hdom := majorizes (normalization_pos n hs hs').le hs hl hb
  have hm := hd.continuous.stronglyMeasurable
  have hk := measurable_kernel (E := Space n) c s
  let T := Function.uncurry (trace (kernel c s) φ)
  have ht : StronglyMeasurable T :=
    ((hm.comp_measurable (measurable_fst.add measurable_snd)).sub
      (hm.comp_measurable measurable_fst)).inner (hk.comp_measurable measurable_snd)
  have he (x z : Space n) : ‖T (x,z)‖ ≤ d z :=
    (norm_inner_le_norm _ _).trans (hdom x z)
  have hnn (z) : 0 ≤ d z := (norm_nonneg _).trans (he 0 z)
  constructor
  · let χ := (tsupport φ).indicator (fun _ => (1:ℝ))
    have hχ : Integrable χ := (integrable_indicator_iff hc.measurableSet).mpr
      (integrableOn_const hc.measure_lt_top.ne)
    have hf := hχ.mul_prod hi
    have hg := (measurePreserving_add_prod volume volume).integrable_comp_of_integrable hf
    suffices ht' : Integrable T (volume.prod volume) from ht'.integral_prod_left
    apply (hf.add hg).mono' ht.aestronglyMeasurable
    filter_upwards with p
    obtain ⟨x,z⟩ := p
    change ‖T (x,z)‖ ≤ χ x * d z + χ (x+z) * d z
    by_cases h : x ∈ tsupport φ
    · rw [show χ x = 1 from indicator_of_mem h _,one_mul]
      refine (he _ _).trans (le_add_of_nonneg_right (mul_nonneg ?_ (hnn _)))
      exact indicator_nonneg (fun _ _ => zero_le_one) _
    rw [show χ x = 0 from indicator_of_notMem h _,zero_mul,zero_add]
    by_cases h' : x+z ∈ tsupport φ
    · rw [show χ (x+z) = 1 from indicator_of_mem h' _,one_mul]
      exact he _ _
    simp [χ,T,trace,h',image_eq_zero_of_notMem_tsupport h,image_eq_zero_of_notMem_tsupport h']
  · refine ⟨∫ z, d z,fun x => ?_⟩
    have hi' := trace_integrable hm hk hi hdom x
    exact (norm_integral_le_integral_norm _).trans (integral_mono hi'.norm hi (he x))

#print axioms divergenceBounds

theorem testProduct {u : Space n → ℝ} {F : Space n × Space n → ℝ}
    (hp : 1 ≤ p) (ht : p ≠ ⊤)
    (ν : Measure (Space n)) [IsProbabilityMeasure ν]
    (hf : MemLp u p volume) (d : Space n → ℝ) (hd : Integrable d)
    (hb : ∃ B, ∀ x, ‖d x‖ ≤ B) (hm : AEStronglyMeasurable F (volume.prod ν))
    (he : ∀ x z, ‖F (x,z)‖ ≤ ‖u (x-z)‖ * ‖d x‖) :
    Integrable F (volume.prod ν) := by
  obtain ⟨B,hB⟩ := hb
  have hB' := (norm_nonneg _).trans (hB 0)
  have hi := moved (movePoint n) ν hf
  have hu := hi.integrable_norm_rpow (zero_lt_one.trans_le hp).ne' ht
  have h₁ : Integrable (fun q : Space n × Space n => ‖d q.1‖) (volume.prod ν) :=
    measurePreserving_fst.integrable_comp_of_integrable hd.norm
  apply (h₁.add (hu.mul_const B)).mono' hm
  filter_upwards with q
  obtain ⟨x,z⟩ := q
  apply (he x z).trans
  change _ ≤ ‖d x‖ + ‖u (x-z)‖ ^ p.toReal * B
  rcases le_total ‖u (x-z)‖ 1 with h|h
  · exact (mul_le_of_le_one_left (norm_nonneg _) h).trans
      (le_add_of_nonneg_right (by positivity))
  · have hpr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
    have hpow : ‖u (x-z)‖ ≤ ‖u (x-z)‖ ^ p.toReal := by
      simpa using Real.rpow_le_rpow_of_exponent_le h hpr
    exact (mul_le_mul hpow (hB x) (norm_nonneg _) (by positivity)).trans
      (le_add_of_nonneg_left (norm_nonneg _))

#print axioms testProduct

/-- Weak fractional gradient equation from Definition 3.19. -/
def equation (s : ℝ) (f : Space n → ℝ) (g : Space n → Space n) : Prop :=
  ∀ φ : Space n → Space n, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, f x * div s φ x) = -(∫ x, ⟪φ x, g x⟫)

theorem averageEquation [NeZero n] (hs : 0 < s) (hs' : s < 1) (hp : 1 ≤ p) (ht : p ≠ ⊤)
    (hf : MemLp f p volume) (hg : MemLp g p volume) (hw : equation s f g)
    (ν : Measure (Space n)) [IsProbabilityMeasure ν] :
    equation s (mean (movePoint n) ν f) (mean (movePoint n) ν g) := by
  intro φ hd hc
  obtain ⟨hd₁,hb⟩ := divergenceBounds hs hs' hd hc
  apply weakAverage s f g hw ν φ hd hc
  · apply testProduct hp ht ν hf (div s φ) hd₁ hb
    · exact (moved (movePoint n) ν hf).aestronglyMeasurable.mul hd₁.1.comp_fst
    · intro x z
      exact (norm_mul _ _).le
  · obtain ⟨B,hB⟩ := ((hc.isCompact_range hd.continuous).image continuous_norm).bddAbove
    have hbφ : ∀ x, ‖‖φ x‖‖ ≤ B := fun x => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hB ⟨φ x,⟨x,rfl⟩,rfl⟩
    apply testProduct hp ht ν hg.norm (fun x => ‖φ x‖)
      (hd.continuous.integrable_of_hasCompactSupport hc).norm ⟨B,hbφ⟩
    · exact hd.continuous.aestronglyMeasurable.comp_fst.inner
        (moved (movePoint n) ν hg).aestronglyMeasurable
    · intro x z
      simp only [Function.uncurry,Real.norm_of_nonneg (norm_nonneg _)]
      rw [mul_comm]
      exact norm_inner_le_norm _ _
  · exact sectionIntegrable ν hp ht (moved (movePoint n) ν hg)

#print axioms averageEquation

-- claim: C10-t3-22@1
/-- Theorem 3.22, p. 25. Mollification preserves the weak
fractional gradient equation for all smooth compact tests and
converges simultaneously in both Lᵖ components of (3.28), for
every finite p ≥ 1. Both the data and the gradients become smooth. -/
theorem smoothSobolev [NeZero n] (hs : 0 < s) (hs' : s < 1) (hp : 1 ≤ p) (ht : p ≠ ⊤)
    (hf : MemLp f p volume) (hg : MemLp g p volume) (hw : equation s f g) :
    ∃ (u : ℕ → Space n → ℝ) (v : ℕ → Space n → Space n),
      (∀ k, ContDiff ℝ ∞ (u k) ∧ ContDiff ℝ ∞ (v k) ∧
        MemLp (u k) p volume ∧ MemLp (v k) p volume ∧ equation s (u k) (v k)) ∧
      Tendsto (fun k => eLpNorm (u k - f) p volume + eLpNorm (v k - g) p volume)
        atTop (𝓝 0) := by
  refine ⟨fun k => mean (movePoint n) (law n k) f,fun k => mean (movePoint n) (law n k) g,
    fun k => ⟨smooth (hf.locallyIntegrable hp) k,smooth (hg.locallyIntegrable hp) k,
      meanMemLp _ _ hp ht hf,meanMemLp _ _ hp ht hg,
      averageEquation hs hs' hp ht hf hg hw (law n k)⟩,?_⟩
  simpa only [add_zero] using (lpConverges (movePoint n) hp ht hf).add
    (lpConverges (movePoint n) hp ht hg)

#print axioms smoothSobolev

theorem unrestricted (hw : Cutoffs.weak s f g) : equation s f g := by
  intro φ hd hc
  obtain ⟨B,hB⟩ := ((hc.isCompact_range hd.continuous).image continuous_norm).bddAbove
  let c := (1 + |B|)⁻¹
  have hp : 0 < c := by unfold c; positivity
  have hb (x) : ‖(c • φ) x‖ ≤ 1 := by
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hp.le]
    unfold c
    rw [inv_mul_le_iff₀ (by positivity)]
    have h : ‖φ x‖ ≤ B := hB ⟨φ x,⟨x,rfl⟩,rfl⟩
    linarith [le_abs_self B]
  have h := hw (c • φ) (hd.const_smul c) (hc.smul_left (f:=fun _ => c)) hb
  have h' : action s f (c • φ) = c * (∫ x, ⟪φ x, g x⟫) := by
    unfold action
    rw [h,neg_neg]
    simp only [Pi.smul_apply,real_inner_smul_left,integral_const_mul]
  rw [actionScale] at h'
  exact neg_eq_iff_eq_neg.mp (mul_left_cancel₀ hp.ne' h')

-- claim: C10-t3-23@1
/-- Theorem 3.23, p. 25. Construct smooth compactly supported
approximants in S^{s,1}. Select the cutoff radius on each smooth
average so that both L¹ errors are small. The gradient includes
the nonlocal commutator, and the final identity holds against
every compact smooth test, without a normalization condition. -/
theorem compactSobolev [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hg : Integrable g) (hw : equation s f g) :
    ∃ (w : ℕ → Space n → ℝ) (h : ℕ → Space n → Space n),
      (∀ k, ContDiff ℝ ∞ (w k) ∧ HasCompactSupport (w k) ∧
        Integrable (w k) ∧ Integrable (h k) ∧ equation s (w k) (h k)) ∧
      Tendsto (fun k => (∫ x, ‖w k x - f x‖) + ∫ x, ‖h k x - g x‖)
        atTop (𝓝 0) := by
  let u := fun k => mean (movePoint n) (law n k) f
  let v := fun k => mean (movePoint n) (law n k) g
  have hu₀ := memLp_one_iff_integrable.mpr hf
  have hv₀ := memLp_one_iff_integrable.mpr hg
  have hu (k) : Integrable (u k) := memLp_one_iff_integrable.mp
    (meanMemLp _ _ le_rfl ENNReal.one_ne_top hu₀)
  have hv (k) : Integrable (v k) := memLp_one_iff_integrable.mp
    (meanMemLp _ _ le_rfl ENNReal.one_ne_top hv₀)
  have hd (k) : ContDiff ℝ ∞ (u k) := smooth hf.locallyIntegrable k
  have he (k) : Cutoffs.weak s (u k) (v k) :=
    fun φ hφ hc _ => averageEquation hs hs' le_rfl ENNReal.one_ne_top
      hu₀ hv₀ hw (law n k) φ hφ hc
  obtain ⟨a⟩ := Cutoffs.existsCutoffs n
  choose W hW hU hV using fun k => a.cutoffWeak hs hs' (hu k)
    (hd k).continuous.measurable (hv k) (he k)
  let w := fun k i x => u k x * a.η i x
  have hgood (k) : ∃ i, (∫ x, ‖w k i x - u k x‖) ≤ radius k ∧
      (∫ x, ‖W k i x - v k x‖) ≤ radius k := by
    have hr : 0 < radius k := by unfold radius; positivity
    obtain ⟨i,h₁,h₂⟩ := (((hU k).eventually (gt_mem_nhds hr)).and
      ((hV k).eventually (gt_mem_nhds hr))).exists
    exact ⟨i,h₁.le,h₂.le⟩
  choose i h₁ h₂ using hgood
  have hw' (k) : Integrable (w k (i k)) := a.integralTimes (hu k) (i k)
  refine ⟨fun k => w k (i k),fun k => W k (i k),?_,?_⟩
  · intro k
    exact ⟨(hd k).mul (a.smooth _),(a.compact _).mul_left,hw' k,
      (hW k (i k)).1,unrestricted (hW k (i k)).2⟩
  have hl := twice hf hu hw' (l1Converges (movePoint n) hf) h₁
  have hl' := twice hg hv (fun k => (hW k (i k)).1) (l1Converges (movePoint n) hg) h₂
  simpa only [add_zero] using hl.add hl'

#print axioms compactSobolev

end Derivative

end NonLocalLib.Application.C10
