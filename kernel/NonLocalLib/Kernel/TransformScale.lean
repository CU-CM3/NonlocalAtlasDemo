module

public import NonLocalLib.Kernel.PositiveTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recover scaling from Laplace transforms

The test at one positive frequency detects a moving rescaling when the common limit is strictly positive. This avoids any moment bound on the laws.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PositiveTransform

open MeasureTheory Set Filter Topology
open scoped ENNReal
open ProbabilityTheory Real

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W] {P : Measure Ω} {Q : Measure W}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : Ω → ℝ} {Y : W → ℝ} {a b : ℝ}

omit [IsProbabilityMeasure P] in
theorem dilate (hx : ∀ᵐ ω ∂P, 0 ≤ X ω) (ha : 0 ≤ a) :
    trans P (fun ω => a*X ω) 1 = trans P X a := by
  apply integral_congr_ae
  filter_upwards [hx] with ω hω
  rw [eval zero_le_one (mul_nonneg ha hω),eval ha hω]
  ring_nf

theorem antitone (hm : Measurable X) (hx : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    Antitone (trans P X) := by
  intro a b h
  apply integral_mono_ae (int hm _) (int hm _)
  filter_upwards [hx] with ω hω
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (max_le_max h (le_refl 0)))
      (le_max_right _ _))

theorem scale {ι : Type*} {l : Filter ι} {Z : ι → Ω → ℝ} {u : ι → ℝ}
    (h : TendstoInDistribution Z l Y (fun _ => P) Q)
    (hm : ∀ i, Measurable (Z i)) (hp : ∀ i, ∀ᵐ ω ∂P, 0 ≤ Z i ω)
    (hy : Measurable Y) (hy' : ∀ᵐ w ∂Q, 0 < Y w) (ha : 0 < a)
    (hl : Tendsto (fun i => trans P (Z i) (u i)) l (𝓝 (trans Q Y a))) :
    Tendsto u l (𝓝 a) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    let z := max x 0
    have hz : z < a := max_lt hx ha
    obtain ⟨d,h₁,h₂⟩ := exists_between (strict hy hy' (show 0 ≤ z from le_max_right _ _) hz)
    filter_upwards [hl.eventually (gt_mem_nhds h₁),(weak h z).eventually (lt_mem_nhds h₂)]
      with i he hf
    by_contra! hc
    exact (he.trans hf).not_ge (antitone (hm i) (hp i) (hc.trans (le_max_left _ _)))
  · intro x hx
    obtain ⟨d,h₁,h₂⟩ := exists_between (strict hy hy' ha.le hx)
    filter_upwards [(weak h x).eventually (gt_mem_nhds h₁),hl.eventually (lt_mem_nhds h₂)]
      with i he hf
    by_contra! hc
    exact (he.trans hf).not_ge (antitone (hm i) (hp i) hc)

#print axioms scale

end NonLocalLib.Kernel.PositiveTransform
