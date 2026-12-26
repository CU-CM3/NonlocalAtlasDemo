module

public import NonLocalLib.Application.H7ContinueScalar
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# H7 · From the Caputo equation to the difference integral

We only need differentiability at positive times and integrability
of the actual weighted derivative. The boundary term at the singular
upper limit vanishes by continuity of the divided difference.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Set MeasureTheory Real NonLocalLib.Kernel.CaputoCell

variable {α t T μ : ℝ} {u du : ℝ → ℝ}

theorem quotient_identity (u : ℝ → ℝ) (t s : ℝ) :
    (t-s) * dslope u t s = u t-u s := by
  have e := sub_smul_dslope u t s
  rw [smul_eq_mul, sub_mul] at e
  rw [sub_mul]
  linarith only [e]

theorem memory_divided (ha : 0 < α) (u : ℝ → ℝ) (t : ℝ) :
    memory α u t = fun s => kernel α t s * dslope u t s := by
  funext s
  unfold memory kernel
  rcases eq_or_ne t s with rfl|hne
  · simp [zero_rpow (neg_ne_zero.mpr ha.ne')]
  · rw [← quotient_identity, show -α = -(α+1)+1 by ring,
      rpow_add_one (sub_ne_zero.mpr hne)]
    ring

/-- Integration by parts at one positive time, with no finite initial
derivative required. -/
theorem caputo_identity (ha : 0 < α) (ha' : α < 1) (ht : 0 < t)
    (hc : ContinuousOn u (Icc 0 t))
    (hd : ∀ s ∈ Ioc 0 t, HasDerivAt u (du s) s)
    (hi : IntervalIntegrable (fun s => kernel α t s * du s) volume 0 t) :
    IntervalIntegrable (memory α u t) volume 0 t ∧
    marchaud α u t = ∫ s in (0:ℝ)..t, kernel α t s * du s := by
  have hq : ContinuousOn (dslope u t) (Icc 0 t) := by
    intro s hs
    rcases eq_or_ne s t with rfl|hne
    · exact (continuousAt_dslope_same.mpr (hd s ⟨ht,le_rfl⟩).differentiableAt).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne hne).mpr (hc s hs)
  have hm : IntervalIntegrable (memory α u t) volume 0 t := by
    rw [memory_divided ha]
    apply (integrable_kernel ha').mul_continuousOn
    rwa [uIcc_of_le ht.le]
  refine ⟨hm, ?_⟩
  let F := fun s => (u t-u s) * kernel α t s
  have hF : ContinuousOn F (Icc 0 t) := by
    have he : F = fun s => dslope u t s * (t-s)^(1-α) := by
      funext s
      dsimp [F,kernel]
      rcases eq_or_ne t s with rfl|hne
      · simp [zero_rpow (sub_pos.mpr ha').ne']
      · rw [← quotient_identity, show 1-α = -α+1 by ring,
          rpow_add_one (sub_ne_zero.mpr hne)]
        ring
    rw [he]
    exact hq.mul ((continuousOn_const.sub continuousOn_id).rpow_const
      (fun _ _ => .inr (sub_nonneg.mpr ha'.le)))
  have hdF (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt F
      (α * memory α u t s - kernel α t s * du s) s := by
    have h₁ := (hd s ⟨hs.1,hs.2.le⟩).const_sub (u t)
    have h₂ := ((hasDerivAt_id' s).const_sub t).rpow_const (p := -α)
      (.inl (sub_ne_zero.mpr hs.2.ne'))
    convert h₁.mul h₂ using 1 <;> try rfl
    simp only [memory,kernel]
    rw [show -α-1 = -(α+1) by ring]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hF hdF
    ((hm.const_mul α).sub hi)
  rw [intervalIntegral.integral_sub (hm.const_mul α) hi,
    intervalIntegral.integral_const_mul] at h
  simp only [F,kernel,sub_self,zero_mul,sub_zero] at h
  unfold marchaud kernel
  linarith only [h]

/-- A classical Caputo eigenmode in (2.5) solves the scaled equation. -/
theorem mode_of_caputo (ha : 0 < α) (ha' : α < 1)
    (hc : ContinuousOn u (Icc 0 T))
    (hd : ∀ t ∈ Ioc 0 T, HasDerivAt u (du t) t)
    (hi : ∀ t ∈ Ioc 0 T, IntervalIntegrable (fun s => kernel α t s * du s) volume 0 t)
    (he : ∀ t ∈ Ioc 0 T, caputo α t du + μ * u t = 0) :
    Mode α (Gamma (1-α) * μ) T u := by
  have h (t : ℝ) (ht : t ∈ Ioc 0 T) := caputo_identity ha ha' ht.1
    (hc.mono (Icc_subset_Icc le_rfl ht.2))
    (fun s hs => hd s ⟨hs.1,hs.2.trans ht.2⟩) (hi t ht)
  refine ⟨hc, fun t ht => (h t ht).1, ?_⟩
  intro t ht
  rw [(h t ht).2]
  have e := he t ht
  rw [caputo, ← eq_neg_iff_add_eq_zero, div_eq_iff (Gamma_pos_of_pos (sub_pos.mpr ha')).ne'] at e
  rw [e]
  ring

#print axioms mode_of_caputo

end NonLocalLib.Application.H7Continue
