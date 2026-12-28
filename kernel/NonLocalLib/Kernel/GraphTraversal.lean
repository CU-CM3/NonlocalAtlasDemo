module

public import NonLocalLib.Kernel.GraphLine
public import NonLocalLib.Kernel.GraphStretch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Ordered traversal of graph segments

The inverse time is constant on each inserted interval. Its
interpolation fraction moves monotonically from zero to one on that
interval. At a degenerate interval both endpoint values coincide.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Skorokhod

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : ℝ → E} {s t : ℕ → ℝ}
    {n : ℕ} {a b c d h T ε δ : ℝ}

variable {p q r v u : ℝ}

namespace Stretch

variable (z : Stretch)

def fraction (u p : ℝ) := (p - z.lo u)/(z.hi u - z.lo u)

def part (p : ℝ) := z.fraction (z.time p) p

def lift (x : ℝ → E) (p : ℝ) := node x (z.time p) (z.part p)

def Covers (x : ℝ → E) := ∀ t ∈ jumps x, z.lo t < z.hi t

theorem time_nn (hp : 0 ≤ p) : 0 ≤ z.time p := z.zero.symm.trans_le (z.mono hp)

theorem here (hp : 0 ≤ p) : p ∈ Icc (z.lo (z.time p)) (z.hi (z.time p)) :=
  (z.fiber _ (z.time_nn hp) _ hp).mp rfl

theorem part_mem (hp : 0 ≤ p) : z.part p ∈ Icc (0:ℝ) 1 := by
  have h := z.here hp
  have ho := z.order _ (z.time_nn hp)
  refine ⟨div_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr ho),?_⟩
  rcases ho.eq_or_lt with he|he
  · simp [part,fraction,he]
  exact (div_le_one (sub_pos.mpr he)).mpr (sub_le_sub_right h.2 _)

theorem part_order (hp : 0 ≤ p) (hq : p ≤ q) (he : z.time p = z.time q) : z.part p ≤ z.part q := by
  rw [part,part,← he,fraction,fraction]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hq _)
    (sub_nonneg.mpr (z.order _ (z.time_nn hp)))

theorem fixed (hc : z.Covers x) (_hu : 0 ≤ u) (he : z.lo u = z.hi u) (r : ℝ) :
    node x u r = x u := by
  have hm : before x u = x u := by
    rw [before]
    split
    · rename_i hv
      exact by_contra fun h => (hc u ⟨hv,h⟩).ne he
    rfl
  rw [node,hm,const_line]

theorem first (p : ℝ) (he : p = z.lo u) :
    node x u (z.fraction u p) = before x u := by
  simp [node,fraction,he,line]

theorem last (hc : z.Covers x) (hu : 0 ≤ u) (p : ℝ) (he : p = z.hi u) :
    node x u (z.fraction u p) = x u := by
  rcases (z.order u hu).eq_or_lt with h|h
  · exact z.fixed hc hu h _
  simp [node,fraction,he,line,div_self (sub_pos.mpr h).ne']

theorem onto (hc : z.Covers x) (hu : 0 ≤ u) (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ p ≥ 0, z.time p = u ∧ z.lift x p = node x u r := by
  let p := z.lo u + r*(z.hi u-z.lo u)
  have hv := sub_nonneg.mpr (z.order _ hu)
  have ha : p ∈ Icc (z.lo u) (z.hi u) :=
    ⟨le_add_of_nonneg_right (mul_nonneg hr.1 hv),by
      unfold p
      linarith [mul_le_of_le_one_left hv hr.2]⟩
  have hp := (z.nn _ hu).trans ha.1
  have he := (z.fiber u hu p hp).mpr ha
  refine ⟨p,hp,he,?_⟩
  rw [lift,part,he]
  rcases (z.order _ hu).eq_or_lt with h|h
  · rw [z.fixed hc hu h,z.fixed hc hu h]
  rw [fraction,show p - z.lo u = r*(z.hi u-z.lo u) by simp [p],
    mul_div_cancel_right₀ _ (sub_pos.mpr h).ne']

#print axioms onto
end Stretch

end NonLocalLib.Kernel.Skorokhod
