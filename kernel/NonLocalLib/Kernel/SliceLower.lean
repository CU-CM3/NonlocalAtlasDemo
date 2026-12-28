module

public import NonLocalLib.Kernel.SliceWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Sharp cohesive liminf on every open slice of finite measure -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ} {L : ℝ}

theorem essential (hz : ∀ n, AEMeasurable (z n) volume)
    (hu : MemLp u 2 (volume.restrict D))
    (hv : Tendsto (fun n => eLpNorm (z n-u) 2 (volume.restrict D)) atTop (𝓝 0))
    (hM : 0 ≤ M) (hw : Uniform D f s z M) :
    MemLp u ∞ (volume.restrict D) := by
  have hm (n : ℕ) : ∀ᵐ x ∂volume.restrict D, |z n x| ≤ M := by
    have ht := hz n
    have he : z n =ᵐ[volume.restrict D] ht.mk _ := ae_restrict_of_ae ht.ae_eq_mk
    have hh : eLpNorm (ht.mk (z n)) ∞ (volume.restrict D) ≤ ENNReal.ofReal M := by
      rw [← eLpNorm_congr_ae he]
      exact le_add_self.trans (hw n)
    filter_upwards [he,ae_abs_bound ht.measurable_mk hM hh] with x hx hx'
    rwa [hx]
  obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
    hv).exists_seq_tendsto_ae
  apply memLp_top_of_bound hu.aestronglyMeasurable M
  filter_upwards [hφ,ae_all_iff.mpr hm] with x hx hx'
  exact le_of_tendsto hx.norm (Eventually.of_forall fun n => hx' (φ n))

theorem finite_lower (H : Potential f a b) (hD : IsOpen D) [IsFiniteMeasure (volume.restrict D)]
    (hs : ∀ n, 0 < s n) (ht : Tendsto s atTop (𝓝 0))
    (hz : ∀ n, AEMeasurable (z n) volume)
    (hu : MemLp u 2 (volume.restrict D))
    (hv : Tendsto (fun n => eLpNorm (z n-u) 2 (volume.restrict D)) atTop (𝓝 0))
    (hM : 0 ≤ M) (hw : Uniform D f s z M) :
    FiniteSBV D u ∧ MemLp u ∞ (volume.restrict D) ∧
    griffith D a b u ≤ ENNReal.ofReal (lowerLimit D f s z) := by
  let r := fun n : ℕ => (n:ℝ)+1
  let U := fun n => D ∩ Set.Ioo (-r n) (r n)
  have ho (n : ℕ) : IsOpen (U n) := hD.inter isOpen_Ioo
  have hd (n : ℕ) : U n ⊆ D := inter_subset_left
  have hm : Monotone U := by
    intro i j hij
    have hr : r i ≤ r j := add_le_add_left (Nat.cast_le.mpr hij) _
    exact inter_subset_inter Set.Subset.rfl (Ioo_subset_Ioo (neg_le_neg hr) hr)
  have hx (q : Test D) : ∀ᶠ n in atTop, tsupport q.φ ⊆ U n := by
    obtain ⟨C,hC⟩ := q.compact.isBounded.exists_norm_le
    filter_upwards [eventually_ge_atTop ⌈C⌉₊] with n hn x hx
    have hl : |x| < r n := (hC x hx).trans_lt (by
      have h₁ := (Nat.le_ceil C).trans (Nat.cast_le.mpr hn)
      unfold r
      linarith)
    exact ⟨q.inside hx,abs_lt.mp hl⟩
  have hl (n : ℕ) : -r n < r n := by unfold r; linarith [Nat.cast_nonneg (α := ℝ) n]
  choose R hR using fun n => window H (hd n) (ho n) inter_subset_right (hl n) hs ht hz hu hv hM hw
  obtain ⟨S,hS⟩ := exhaust ho hd hm hx H.pos H.cap R hR
  exact ⟨⟨hu.integrable (by norm_num),S,
    ((Lp.memLp S.g).restrict D).integrable (by norm_num)⟩,essential hz hu hv hM hw,
      (iInf_le _ S).trans (ENNReal.ofReal_le_ofReal hS)⟩

#print axioms essential
#print axioms finite_lower
end NonLocalLib.Kernel.SliceLimit
