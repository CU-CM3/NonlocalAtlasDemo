module
public import NonLocalLib.Kernel.SpecialAtom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational tests for one-sided almost-everywhere inequalities
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide leftSide_ne rightSide_ne jumps)
variable {w f g : ℝ → ℝ} {t l r : ℝ} {P : ℝ → Prop}

theorem left_detect :
    (∀ᶠ s in leftSide t, P s) ↔
      ∃ a : ℚ, (a : ℝ) < t ∧ ∀ᵐ s ∂volume, s ∈ Ioo (a : ℝ) t → P s := by
  constructor
  · intro h
    obtain ⟨A,hA,B,hB,hab⟩ := mem_inf_iff.mp h
    obtain ⟨b,hb,hd⟩ := (nhdsLT_basis t).mem_iff.mp hA
    obtain ⟨q,hq,ht⟩ := exists_rat_btwn hb
    refine ⟨q,ht,?_⟩
    filter_upwards [hB] with s hs hu
    exact show s ∈ {s | P s} from hab.symm ▸
      (show s ∈ A ∩ B from ⟨hd ⟨hq.trans hu.1,hu.2⟩,hs⟩)
  rintro ⟨a,ha,hp⟩
  unfold leftSide
  filter_upwards [Eventually.filter_mono inf_le_left (Ioo_mem_nhdsLT ha),
    hp.filter_mono inf_le_right] with s hs hh
  exact hh hs

theorem right_detect :
    (∀ᶠ s in rightSide t, P s) ↔
      ∃ a : ℚ, t < (a : ℝ) ∧ ∀ᵐ s ∂volume, s ∈ Ioo t (a : ℝ) → P s := by
  constructor
  · intro h
    obtain ⟨A,hA,B,hB,hab⟩ := mem_inf_iff.mp h
    obtain ⟨b,hb,hd⟩ := (nhdsGT_basis t).mem_iff.mp hA
    obtain ⟨q,ht,hq⟩ := exists_rat_btwn hb
    refine ⟨q,ht,?_⟩
    filter_upwards [hB] with s hs hu
    exact show s ∈ {s | P s} from hab.symm ▸
      (show s ∈ A ∩ B from ⟨hd ⟨hu.1,hu.2.trans hq⟩,hs⟩)
  rintro ⟨a,ha,hp⟩
  unfold rightSide
  filter_upwards [Eventually.filter_mono inf_le_left (Ioo_mem_nhdsGT ha),
    hp.filter_mono inf_le_right] with s hs hh
  exact hh hs

def rising (w : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ a b : ℚ, (a:ℝ) < b ∧ (∀ᶠ s in leftSide t, w s < a) ∧
    (∀ᶠ s in rightSide t, (b:ℝ) < w s)

theorem rising_iff (hl : Tendsto w (leftSide t) (𝓝 l)) (hr : Tendsto w (rightSide t) (𝓝 r)) :
    rising w t ↔ l < r := by
  have := leftSide_ne t
  have := rightSide_ne t
  constructor
  · rintro ⟨a,b,hab,ha,hb⟩
    exact lt_of_le_of_lt (le_of_tendsto hl (ha.mono fun _ hh => hh.le))
      (lt_of_lt_of_le hab (ge_of_tendsto hr (hb.mono fun _ hh => hh.le)))
  intro h
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn h
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn ha'
  exact ⟨a,b,hb,hl.eventually (gt_mem_nhds ha),hr.eventually (lt_mem_nhds hb')⟩

def separated (w : ℝ → ℝ) (t : ℝ) : Prop := rising w t ∨ rising (fun s => -w s) t

theorem separated_iff (hl : Tendsto w (leftSide t) (𝓝 l)) (hr : Tendsto w (rightSide t) (𝓝 r)) :
    separated w t ↔ l ≠ r := by
  rw [separated,rising_iff hl hr,rising_iff hl.neg hr.neg,neg_lt_neg_iff,ne_iff_lt_or_gt]

#print axioms left_detect
#print axioms right_detect
#print axioms rising_iff
#print axioms separated_iff

end NonLocalLib.Kernel.Slicing
