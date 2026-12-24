module

public import NonLocalLib.Kernel.Pucci
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith

/-!
# Strict maximum test for the upper integral operator

On a bounded domain the far tail sees exterior data. A positive maximum
with nonpositive exterior values makes the upper operator strictly negative.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set

namespace NonLocalLib.Kernel.Pucci

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {a b σ : ℝ} {u v : E → ℝ}

/-- Only one translated point needs to lie strictly outside. -/
theorem negative_at_max (ha : 0 < a) (hab : a ≤ b) (hs : σ < 2)
    (hb : Bornology.IsBounded Ω) (hu : ∀ y ∉ Ω, u y ≤ 0) {x : E} (hx : x ∈ Ω)
    (hp : 0 < u x) (hm : ∀ y, u y ≤ u x) (hi : Integrable (integrand b a σ u x)) :
    extremal b a σ u x < 0 := by
  have hδ (z : E) : delta u x z ≤ 0 := by
    rw [delta_eq]
    linarith [hm (x+z), hm (x-z)]
  have he (z : E) : mix b a (delta u x z) = a * delta u x z := by
    rw [mix_max hab, max_eq_left (mul_le_mul_of_nonpos_right hab (hδ z))]
  have hsign : 0 ≤ fun z => -integrand b a σ u x z := by
    intro z
    change 0 ≤ -integrand b a σ u x z
    rw [integrand, he]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Fractional.weight_nonneg _ _)
      (mul_nonpos_of_nonneg_of_nonpos ha.le (hδ z)))
  obtain ⟨R, hR⟩ := hb.subset_ball 0
  let S := {z : E | R < ‖x+z‖}
  have hS : IsOpen S := isOpen_lt continuous_const (continuous_const.add continuous_id).norm
  have hn : S.Nonempty := by
    obtain ⟨y, hy⟩ := NormedSpace.exists_lt_norm ℝ E R
    exact ⟨y - x, by simpa [S] using hy⟩
  have hsub : S ⊆ Function.support (fun z => -integrand b a σ u x z) := by
    intro z hz
    have hout : x + z ∉ Ω := fun h => by
      have ht := hR h
      rw [mem_ball, dist_zero_right] at ht
      exact ht.not_ge (le_of_lt hz)
    have hz0 : z ≠ 0 := fun h => hout (by simpa [h] using hx)
    have hneg : delta u x z < 0 := by
      rw [delta_eq]
      linarith [hu (x+z) hout, hm (x-z)]
    have hw : 0 < Fractional.weight σ z := Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _
    change -integrand b a σ u x z ≠ 0
    rw [integrand, he]
    exact neg_ne_zero.mpr (mul_neg_of_pos_of_neg hw (mul_neg_of_pos_of_neg ha hneg)).ne
  have hpos := (integral_pos_iff_support_of_nonneg hsign hi.neg).mpr
    ((hS.measure_pos volume hn).trans_le (measure_mono hsub))
  rw [integral_neg] at hpos
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hs) (neg_pos.mp hpos)

/-- Comparison for the pointwise upper operator on an arbitrary bounded domain.
Only semicontinuity on its closure is used to attain a maximum. -/
theorem comparison (ha : 0 < a) (hab : a ≤ b) (hs : σ < 2)
    (hb : Bornology.IsBounded Ω)
    (hu : UpperSemicontinuousOn u (closure Ω)) (hv : LowerSemicontinuousOn v (closure Ω))
    (hext : ∀ x ∉ Ω, u x ≤ v x)
    (h : ∀ x ∈ Ω, Integrable (integrand b a σ u x) ∧ Integrable (integrand b a σ v x) ∧
      Integrable (integrand b a σ (u-v) x) ∧ extremal b a σ v x ≤ extremal b a σ u x) :
    ∀ x, u x ≤ v x := by
  intro y
  by_contra! hpos
  have hy : y ∈ Ω := by
    by_contra h'
    exact hpos.not_ge (hext y h')
  have hsc : UpperSemicontinuousOn (u-v) (closure Ω) := by
    have he : u - v = (fun z => u z + (-v) z) := by
      ext z
      rw [Pi.sub_apply, sub_eq_add_neg, Pi.neg_apply]
    rw [he]
    exact hu.add hv.neg
  obtain ⟨x, hx, hm⟩ := hsc.exists_isMaxOn ⟨y, subset_closure hy⟩ hb.isCompact_closure
  have hp : 0 < (u-v) x := (sub_pos.mpr hpos).trans_le (hm (subset_closure hy))
  have hout (z : E) (hz : z ∉ Ω) : (u-v) z ≤ 0 := sub_nonpos.mpr (hext z hz)
  have hx' : x ∈ Ω := by
    by_contra hn
    exact hp.not_ge (hout x hn)
  have hmax (z : E) : (u-v) z ≤ (u-v) x := by
    by_cases hz : z ∈ Ω
    · exact hm (subset_closure hz)
    · exact (hout z hz).trans hp.le
  obtain ⟨hi, hj, hd, hle⟩ := h x hx'
  exact (negative_at_max ha hab hs hb hout hx' hp hmax hd).not_ge
    ((sub_nonneg.mpr hle).trans (difference hab hs.le hi hj hd))

end NonLocalLib.Kernel.Pucci
