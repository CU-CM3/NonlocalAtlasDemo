module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Elastic, transitional and saturated increments of a cohesive potential -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace

/-- Only the properties on nonnegative arguments enter the estimates.
The domain of f can be extended to negative arguments by zero. -/
structure Potential (f : ℝ → ℝ) (a b : ℝ) : Prop where
  measurable : Measurable f
  origin : f 0 = 0
  pos : 0 < a
  cap : 0 < b
  mono : MonotoneOn f (Ici 0)
  linear : Tendsto (fun t => f t / t) (𝓝[>] 0) (𝓝 a)
  tail : Tendsto f atTop (𝓝 b)

variable {f : ℝ → ℝ} {a b ε : ℝ}

theorem Potential.nonneg (H : Potential f a b) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x :=
  H.origin.symm.trans_le (H.mono le_rfl hx hx)

theorem Potential.le (H : Potential f a b) {x : ℝ} (hx : 0 ≤ x) : f x ≤ b :=
  ge_of_tendsto H.tail ((eventually_ge_atTop x).mono fun _ h => H.mono hx (hx.trans h) h)

/-- The middle range can be removed in the limit: for a sufficiently
short bond its increment is at most ε times its energy. -/
structure Cut (f : ℝ → ℝ) (a b ε : ℝ) where
  low : ℝ
  high : ℝ
  positive : 0 < low
  lt : low < high
  small : ∀ t : ℝ, 0 ≤ t → t ≤ low → (a-ε)*t ≤ f t
  large : ∀ t : ℝ, high ≤ t → b-ε ≤ f t
  floor : 0 < f low

theorem Potential.cut (H : Potential f a b) (he : 0 < ε) (ha : ε < a) :
    Nonempty (Cut f a b ε) := by
  have h := H.linear.eventually (lt_mem_nhds (show a-ε < a by linarith))
  obtain ⟨δ,hδ,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have hp : 0 < δ/2 := half_pos hδ
  have hs (t : ℝ) (ht : 0 ≤ t) (hl : t ≤ δ/2) : (a-ε)*t ≤ f t := by
    rcases ht.eq_or_lt with h|h
    · subst t; rw [mul_zero,H.origin]
    have hc : a-ε < f t / t := hh (show t ∈ Ioo 0 δ from ⟨h,by linarith⟩)
    exact ((lt_div_iff₀ h).mp hc).le
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    (H.tail.eventually (lt_mem_nhds (show b-ε < b by linarith)))
  exact ⟨⟨δ/2,max δ R,hp,lt_of_lt_of_le (by linarith) (le_max_left _ _),hs,
    fun t ht => (show b-ε < f t from hR _ ((le_max_right _ _).trans ht)).le,
    (mul_pos (sub_pos.mpr ha) hp).trans_le (hs _ hp.le le_rfl)⟩⟩

theorem Cut.middle (L : Cut f a b ε) (H : Potential f a b) (he : 0 < ε)
    {h d : ℝ} (hp : 0 < h) (hh : h ≤ (ε * f L.low)^2/L.high)
    (hx : L.low ≤ d^2/h) (hy : d^2/h ≤ L.high) : |d| ≤ ε * f (d^2/h) := by
  have ht := (le_div_iff₀ (L.positive.trans L.lt)).mp hh
  have hg := (div_le_iff₀ hp).mp hy
  have hk := L.floor
  have hz : |d| ≤ ε * f L.low := by
    have hd : d^2 ≤ (ε * f L.low)^2 := hg.trans (by rwa [mul_comm])
    nlinarith [sq_abs d,show 0 ≤ ε * f L.low from (mul_pos he hk).le]
  exact hz.trans (mul_le_mul_of_nonneg_left (H.mono L.positive.le (L.positive.le.trans hx) hx) he.le)

#print axioms Potential.nonneg
#print axioms Potential.le
#print axioms Potential.cut
#print axioms Cut.middle
end NonLocalLib.Kernel.SliceLimit
