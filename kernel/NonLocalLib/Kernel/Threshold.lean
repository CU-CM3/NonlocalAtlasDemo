module

public import NonLocalLib.Kernel.Frequency
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-!
# Joining monotonicity estimates through a moving threshold

At first and last contact, the signs of the one-sided difference quotients
determine which of the two expressions is larger. This avoids any hypothesis
of finitely many contacts or differentiability of the maximum at a crossing.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace NonLocalLib.Kernel.Threshold

/-- Use the comparison value at equality. -/
def select (gap active base : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 < gap r then active r else base r

variable {x y R : ℝ} {gap active base : ℝ → ℝ}

/-- The active expression must increase on every closed interval where the gap
is nonnegative. At contacts its order relative to the comparison value must
agree with the sign of the derivative of the gap. -/
theorem monotone (hg : ContinuousOn gap (Ioo 0 R)) (hb : MonotoneOn base (Ioo 0 R))
    (ha : ∀ a b : ℝ, Icc a b ⊆ Ioo 0 R → (∀ r ∈ Icc a b, 0 ≤ gap r) →
      MonotoneOn active (Icc a b))
    (hc : ∀ r ∈ Ioo 0 R, gap r = 0 → ∃ v, HasDerivAt gap v r ∧
      (v ≤ 0 → active r ≤ base r) ∧ (0 ≤ v → base r ≤ active r)) :
    MonotoneOn (select gap active base) (Ioo 0 R) := by
  intro x hx y hy hxy
  have sub : Icc x y ⊆ Ioo 0 R :=
    fun _ hz => ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
  let S := {r | r ∈ Icc x y ∧ gap r ≤ 0}
  by_cases h : S.Nonempty
  · have compact : IsCompact S :=
      isCompact_Icc.of_isClosed_subset
        (isClosed_Icc.isClosed_le (hg.mono sub) continuousOn_const) (fun _ hz => hz.1)
    obtain ⟨a, ha'⟩ := compact.exists_isLeast h
    obtain ⟨b, hb'⟩ := compact.exists_isGreatest h
    have haI := sub ha'.1.1
    have hbI := sub hb'.1.1
    have left : select gap active base x ≤ base a := by
      by_cases hpos : 0 < gap x
      · rw [select, ite_eq_left hpos]
        have hxa := lt_of_le_of_ne ha'.1.1.1 (fun he => hpos.not_ge (he.symm ▸ ha'.1.2))
        have hseg (s : ℝ) (hs : s ∈ Ico x a) : 0 < gap s := by
          by_contra! hn
          exact hs.2.not_ge (ha'.2 ⟨⟨hs.1, hs.2.le.trans ha'.1.1.2⟩, hn⟩)
        have hlim : ContinuousAt gap a := hg.continuousAt (isOpen_Ioo.mem_nhds haI)
        have hzero : gap a = 0 :=
          le_antisymm ha'.1.2 (ge_of_tendsto (hlim.tendsto.mono_left
            (nhdsWithin_le_nhds (s := Iio a))) (Filter.eventually_of_mem (Ioo_mem_nhdsLT hxa)
              fun s hs => (hseg s ⟨hs.1.le, hs.2⟩).le))
        obtain ⟨v, hv, hle, _⟩ := hc a haI hzero
        have hv0 : v ≤ 0 := by
          apply le_of_tendsto hv.tendsto_slope_zero_left
          filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hxa)] with t ht
          rw [smul_eq_mul, hzero, sub_zero]
          exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht.2.le)
            (hseg (a+t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).le
        have hm := ha x a (fun s hs => sub ⟨hs.1, hs.2.trans ha'.1.1.2⟩) (by
          intro s hs
          rcases hs.2.eq_or_lt with he | hlt
          · exact (he.symm ▸ hzero).ge
          · exact (hseg s ⟨hs.1, hlt⟩).le)
        exact (hm (left_mem_Icc.mpr hxa.le) (right_mem_Icc.mpr hxa.le) hxa.le).trans (hle hv0)
      · rw [select, ite_eq_right hpos]
        exact hb hx haI ha'.1.1.1
    have right : base b ≤ select gap active base y := by
      by_cases hpos : 0 < gap y
      · rw [select, ite_eq_left hpos]
        have hby := lt_of_le_of_ne hb'.1.1.2 (fun he => hpos.not_ge (he ▸ hb'.1.2))
        have hseg (s : ℝ) (hs : s ∈ Ioc b y) : 0 < gap s := by
          by_contra! hn
          exact hs.1.not_ge (hb'.2 ⟨⟨hb'.1.1.1.trans hs.1.le, hs.2⟩, hn⟩)
        have hlim : ContinuousAt gap b := hg.continuousAt (isOpen_Ioo.mem_nhds hbI)
        have hzero : gap b = 0 :=
          le_antisymm hb'.1.2 (ge_of_tendsto (hlim.tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi b))) (Filter.eventually_of_mem (Ioo_mem_nhdsGT hby)
              fun s hs => (hseg s ⟨hs.1, hs.2.le⟩).le))
        obtain ⟨v, hv, _, hle⟩ := hc b hbI hzero
        have hv0 : 0 ≤ v := by
          apply ge_of_tendsto hv.tendsto_slope_zero_right
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hby)] with t ht
          rw [smul_eq_mul, hzero, sub_zero]
          exact mul_nonneg (inv_nonneg.mpr ht.1.le)
            (hseg (b+t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).le
        have hm := ha b y (fun s hs => sub ⟨hb'.1.1.1.trans hs.1, hs.2⟩) (by
          intro s hs
          rcases hs.1.eq_or_lt with he | hlt
          · exact (he ▸ hzero).ge
          · exact (hseg s ⟨hlt, hs.2⟩).le)
        exact (hle hv0).trans (hm (left_mem_Icc.mpr hby.le) (right_mem_Icc.mpr hby.le) hby.le)
      · rw [select, ite_eq_right hpos]
        exact hb hbI hy hb'.1.1.2
    exact left.trans ((hb haI hbI (ha'.2 hb'.1)).trans right)
  · have hp (r : ℝ) (hr : r ∈ Icc x y) : 0 < gap r := by
      by_contra! hn
      exact h ⟨r, hr, hn⟩
    have hx' := left_mem_Icc.mpr hxy
    have hy' := right_mem_Icc.mpr hxy
    rw [select, ite_eq_left (hp x hx'), select, ite_eq_left (hp y hy')]
    exact ha x y sub (fun r hr => (hp r hr).le) hx' hy' hxy

end NonLocalLib.Kernel.Threshold
