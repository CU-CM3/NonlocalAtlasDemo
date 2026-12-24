module

public import NonLocalLib.Application.N3EnergyMaximum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Running suprema without endpoint continuity

For application to (25), pp. 289–291 of Tao, Tian and Du
(2017), the solution may have no continuous extension through
the constrained interface. Here we only use a finite upper
bound and continuity on each compact interval in (0,1).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1


variable {δ a b c M d r : ℝ} {w m : ℝ → ℝ} {k : ℝ → ℝ≥0}

/-- Interaction between interior points only. -/
def insideRow (k : ℝ → ℝ≥0) (w : ℝ → ℝ) (x y : ℝ) :=
  (J).indicator (fun t => 2*(k |t-x| : ℝ)*(w x-w t)) y

/-- Strict subsolution condition needed only above the level b. -/
def Internal (k : ℝ → ℝ≥0) (w : ℝ → ℝ) (b c : ℝ) : Prop :=
  ∀ x ∈ J, b < w x → Integrable (insideRow k w x) ∧ (∫ y, insideRow k w x y) ≤ -c

def flip (w : ℝ → ℝ) (x : ℝ) := w (1-x)

theorem flip_mem {x : ℝ} : 1-x ∈ J ↔ x ∈ J := by
  simp only [mem_Ioo]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem Internal.flip_side (h : Internal k w b c) : Internal k (flip w) b c := by
  intro x hx hbx
  have e : insideRow k (flip w) x = fun y => insideRow k w (1-x) (1-y) := by
    funext y
    simp only [insideRow,indicator,flip,flip_mem,
      show 1-y-(1-x) = -(y-x) by ring,abs_neg]
    split <;> rfl
  obtain ⟨i,le⟩ := h (1-x) (flip_mem.mpr hx) hbx
  rw [e,integral_sub_left_eq_self]
  exact ⟨i.comp_sub_left 1,le⟩

theorem flip_continuous (h : ContinuousOn w J) : ContinuousOn (flip w) J :=
  h.comp (show ContinuousOn (fun x : ℝ => 1-x) J from by fun_prop)
    (fun _ hx => flip_mem.mpr hx)

/-- For x positive the interval [min(a,x),a] is a nonempty
compact subinterval of the open bar. Extend the running
supremum to x ≤ 0 by the given upper bound. -/
theorem open_envelope (ha : a ∈ J) (hc : ContinuousOn w J) (hb : ∀ x ∈ J, w x ≤ M) :
    ∃ m B, Envelope a w m ∧ Decreasing m B := by
  let left (x : ℝ) := if 0 < x then min a x else a
  have l (x : ℝ) : left x ∈ Ioc 0 a := by
    unfold left
    split
    · exact ⟨lt_min ha.1 ‹_›,min_le_left _ _⟩
    · exact ⟨ha.1,le_rfl⟩
  have sub (x : ℝ) : Icc (left x) a ⊆ J :=
    fun _ hy => ⟨(l x).1.trans_le hy.1,hy.2.trans_lt ha.2⟩
  have pick (x : ℝ) : ∃ q ∈ Icc (left x) a, IsMaxOn w (Icc (left x) a) q :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (l x).2) (hc.mono (sub x))
  choose point mem top using pick
  let m := fun x => if 0 < x then w (point x) else M
  have hl (x : ℝ) (hx : x ∈ Ioc 0 a) : left x = x := by
    unfold left
    rw [ite_eq_left hx.1,min_eq_right hx.2]
  have up (x : ℝ) : m x ≤ M := by
    unfold m
    split
    · exact hb _ (sub x (mem x))
    · exact le_rfl
  have lo (x : ℝ) : w a ≤ m x := by
    unfold m
    split
    · exact top x ⟨(l x).2,le_rfl⟩
    · exact hb _ ha
  have anti : Antitone m := by
    intro x y hxy
    by_cases h : 0 < x
    · have hy := h.trans_le hxy
      have he : left x ≤ left y := by
        simp only [left,ite_eq_left h,ite_eq_left hy]
        exact min_le_min le_rfl hxy
      unfold m
      rw [ite_eq_left h,ite_eq_left hy]
      exact top x (show point y ∈ Icc (left x) a from ⟨he.trans (mem y).1,(mem y).2⟩)
    · exact (up y).trans_eq (show M = m x from (ite_eq_right h).symm)
  refine ⟨m,max M (-w a),⟨anti,?_,?_⟩,anti,?_⟩
  · intro x hx
    unfold m
    rw [ite_eq_left hx.1]
    exact top x (show x ∈ Icc (left x) a from ⟨(hl x hx).le,hx.2⟩)
  · intro x hx
    exact ⟨point x,by simpa only [hl x hx] using mem x,(ite_eq_left hx.1).symm⟩
  · intro x
    exact abs_le.mpr ⟨(neg_le.mp (le_max_right M (-w a))).trans (lo x),
      (up x).trans (le_max_left _ _)⟩

/-- Discard interactions with the constrained layer only at
points where their sign is favorable. -/
theorem internal_of_strict (hd : 0 < δ) (rows : ∀ x ∈ J,
    Integrable (spatial δ k w x) ∧ action δ k w x ≤ -c)
    (collar : ∀ y ∈ Icc 1 (1+δ), w y ≤ b) : Internal k w b c := by
  intro x hx hb
  have e : insideRow k w x = (J).indicator (spatial δ k w x) := by
    funext y
    by_cases hy : y ∈ J
    · have he : y ∈ Icc 0 (1+δ) :=
        ⟨hy.1.le,hy.2.le.trans (le_add_of_nonneg_right hd.le)⟩
      rw [insideRow,indicator_of_mem hy,indicator_of_mem hy,spatial,indicator_of_mem he]
    · rw [insideRow,indicator_of_notMem hy,indicator_of_notMem hy]
  have i : Integrable (insideRow k w x) := e.symm ▸ (rows x hx).1.indicator measurableSet_Ioo
  refine ⟨i, le_trans (integral_mono_ae i (rows x hx).1 ?_) (rows x hx).2⟩
  filter_upwards [show ∀ᵐ y : ℝ, y ≠ 0 by simp [ae_iff]] with y hy
  rw [e]
  by_cases h : y ∈ J
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h, spatial]
  by_cases hm : y ∈ Icc 0 (1+δ)
  · rw [indicator_of_mem hm]
    have yh : 1 ≤ y := le_of_not_gt (fun he => h ⟨lt_of_le_of_ne hm.1 hy.symm,he⟩)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr ((collar y ⟨yh,hm.2⟩).trans hb.le))
  · rw [indicator_of_notMem hm]

#print axioms open_envelope
#print axioms internal_of_strict

end NonLocalLib.Application.N3.Mixed
