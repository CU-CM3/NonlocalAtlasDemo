module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10Average
public import NonLocalLib.Application.C10RoundTwoCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Application.C10.Average NonLocalLib.Kernel.Fractional
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

namespace Derivative

variable {n : ℕ} {s : ℝ} {f : Space n → ℝ}

abbrev pairVolume (n : ℕ) :=
  (volume : Measure (Space n)).prod (volume : Measure (Space n))

/-- Signed difference quotient in increment coordinates. -/
def quotient (s : ℝ) (f : Space n → ℝ) (p : Space n × Space n) :=
  (f (p.1+p.2) - f p.1) * weight s p.2

theorem quotientNorm (s : ℝ) (f : Space n → ℝ) (p : Space n × Space n) :
    ‖quotient s f p‖ = jump s f p := by
  unfold quotient jump
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (by unfold weight; positivity)]

theorem signedIntegrable (hf : Integrable f)
    (hj : Integrable (jump s f) (pairVolume n)) :
    Integrable (quotient s f) (pairVolume n) := by
  have h₀ : AEStronglyMeasurable (fun p : Space n × Space n => f p.1)
      (pairVolume n) := hf.1.comp_fst
  have h₁ : AEStronglyMeasurable (fun p : Space n × Space n => f (p.1+p.2))
      (pairVolume n) := h₀.comp_quasiMeasurePreserving
    (measurePreserving_add_prod volume volume).quasiMeasurePreserving
  have h₂ : Measurable (fun p : Space n × Space n => weight s p.2) := by
    unfold weight
    fun_prop
  exact hj.mono' ((h₁.sub h₀).mul h₂.aestronglyMeasurable)
    (ae_of_all _ fun p => (quotientNorm s f p).le)

theorem quotientSub (s : ℝ) (f g : Space n → ℝ) :
    quotient s (f-g) = quotient s f - quotient s g := by
  funext p
  simp only [quotient,Pi.sub_apply]
  ring

theorem commuteQuotient (s : ℝ) (hf : Integrable f) (k : ℕ) :
    quotient s (mean (movePoint n) (law n k) f) =
      mean (moveBase n) (law n k) (quotient s f) := by
  funext p
  obtain ⟨x,z⟩ := p
  change ((∫ t, f (x+z-t) ∂law n k) - ∫ t, f (x-t) ∂law n k) * weight s z =
    ∫ t, (f (x-t+z) - f (x-t)) * weight s z ∂law n k
  rw [← integral_sub (pointwise hf.locallyIntegrable k (x+z))
    (pointwise hf.locallyIntegrable k x), ← integral_mul_const]
  simp only [add_sub_right_comm x z]

#print axioms commuteQuotient

theorem errorFormula (s : ℝ) (u v : Space n → ℝ) :
    seminorm s (u-v) = ∫ p, ‖quotient s u p - quotient s v p‖ ∂pairVolume n := by
  unfold seminorm
  apply integral_congr_ae
  filter_upwards with p
  rw [← quotientNorm,quotientSub,Pi.sub_apply]

theorem averageJumps (hf : Integrable f) (hj : Integrable (jump s f) (pairVolume n)) :
    let u := fun k => mean (movePoint n) (law n k) f
    (∀ k, Integrable (jump s (u k)) (pairVolume n)) ∧
    Tendsto (fun k => seminorm s (u k - f)) atTop (𝓝 0) := by
  have hi := signedIntegrable hf hj
  constructor
  · intro k
    have he := memLp_one_iff_integrable.mp (meanMemLp (moveBase n) (law n k) le_rfl
      ENNReal.one_ne_top (memLp_one_iff_integrable.mpr hi))
    rw [← commuteQuotient s hf] at he
    exact he.norm.congr (ae_of_all _ (quotientNorm _ _))
  · simpa only [errorFormula,commuteQuotient s hf] using l1Converges (moveBase n) hi

#print axioms averageJumps

theorem jumpProduct [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hm : Measurable f)
    (hj : Integrable (jump s f) (pairVolume n))
    (a : Cutoffs n) (i : ℕ) :
    Integrable (jump s (fun x => a.η i x * f x)) (pairVolume n) := by
  apply (hj.add (a.costIntegrable hs hs' hf hm i)).mono'
    (Cutoffs.measJump s ((a.lip i).continuous.measurable.mul hm)).aestronglyMeasurable
  filter_upwards with p
  obtain ⟨x,z⟩ := p
  have hw : 0 ≤ weight s z := by unfold weight; positivity
  have hη : |a.η i (x+z)| ≤ 1 := a.bound i (x+z)
  have he : a.η i (x+z) * f (x+z) - a.η i x * f x =
      a.η i (x+z) * (f (x+z) - f x) + f x * (a.η i (x+z) - a.η i x) := by ring
  simp only [Pi.add_apply,Pi.mul_apply,jump,Cutoffs.cost]
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hw),he]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hw).trans ?_
  rw [add_mul,abs_mul,abs_mul,mul_assoc |f x|]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (abs_nonneg _) hη) hw) le_rfl

-- claim: C10-ta-1@1
/-- Theorem A.1, p. 45. The signed weighted increment is an L¹
function of the base point and increment. Mollifying only the base
point commutes with this map, giving convergence in the fractional
seminorm as well as L¹. A separate cutoff for each smooth function
then yields a compactly supported sequence in W^{s,1}. -/
theorem compactJumps [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hf : Integrable f) (hj : Integrable (jump s f) (pairVolume n)) :
    ∃ w : ℕ → Space n → ℝ,
      (∀ k, ContDiff ℝ ∞ (w k) ∧ HasCompactSupport (w k) ∧
        Integrable (w k) ∧ Integrable (jump s (w k)) (pairVolume n)) ∧
      Tendsto (fun k => (∫ x, ‖w k x - f x‖) + seminorm s (w k - f)) atTop (𝓝 0) := by
  let u := fun k => mean (movePoint n) (law n k) f
  have hu (k) : Integrable (u k) := memLp_one_iff_integrable.mp
    (meanMemLp (movePoint n) (law n k) le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.mpr hf))
  have hd (k) : ContDiff ℝ ∞ (u k) := smooth hf.locallyIntegrable k
  have hv (k) : Integrable (jump s (u k)) (pairVolume n) := (averageJumps hf hj).1 k
  obtain ⟨a⟩ := Cutoffs.existsCutoffs n
  let W := fun k i x => a.η i x * u k x
  have hgood (k) : ∃ i, (∫ x, ‖W k i x - u k x‖) ≤ radius k ∧
      seminorm s (W k i - u k) ≤ radius k := by
    have hr : 0 < radius k := by unfold radius; positivity
    obtain ⟨h₁,h₂⟩ := a.jumpConvergence hs hs' (hd k).continuous.measurable (hu k) (hv k)
    obtain ⟨i,hi,hi'⟩ := ((h₁.eventually (gt_mem_nhds hr)).and
      (h₂.eventually (gt_mem_nhds hr))).exists
    exact ⟨i,hi.le,hi'.le⟩
  choose i h₁ h₂ using hgood
  let w := fun k => W k (i k)
  have hd' (k) : ContDiff ℝ ∞ (w k) := (a.smooth _).mul (hd k)
  have hc (k) : HasCompactSupport (w k) := (a.compact _).mul_right
  have hw (k) := (hd' k).continuous.integrable_of_hasCompactSupport (μ:=volume) (hc k)
  have hw' (k) : Integrable (jump s (w k)) (pairVolume n) :=
    jumpProduct hs hs' (hu k) (hd k).continuous.measurable (hv k) a _
  refine ⟨w,fun k => ⟨hd' k,hc k,hw k,hw' k⟩,?_⟩
  have hL := twice hf hu hw (l1Converges (movePoint n) hf) h₁
  have hQ := twice (signedIntegrable hf hj)
    (fun k => signedIntegrable (hu k) (hv k))
    (fun k => signedIntegrable (hw k) (hw' k))
    (by simpa only [errorFormula] using (averageJumps hf hj).2)
    (fun k => by rw [← errorFormula]; exact h₂ k)
  simpa only [errorFormula,add_zero] using hL.add hQ

#print axioms compactJumps

end Derivative

end NonLocalLib.Application.C10
