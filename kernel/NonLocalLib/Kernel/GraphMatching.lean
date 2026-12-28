module

public import NonLocalLib.Kernel.GraphParam
public import NonLocalLib.Kernel.OrderedComposition
public import NonLocalLib.Kernel.ClosedPathMeasurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Passing from J1 to strong M1 on the half-line

Use the union of the two countable jump sets after the J1 time
change. Traversing both graphs at the same fractional position on
each inserted interval also controls line segments through large
jumps. The comparison runs until both time components have passed
the given finite horizon.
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

/-- Local strong M1: two continuous ordered representations with
small uniform differences on the compared time window. -/
def NearM (T ε : ℝ) (x y : ℝ → E) :=
  ∃ f g : ℝ → ℝ, ∃ v w : ℝ → E, Param x f v ∧ Param y g w ∧
    ∀ p ≥ 0, f p ≤ T ∨ g p ≤ T → |g p - f p| ≤ ε ∧ dist (v p) (w p) ≤ ε

/-- Relative closedness on the space of cadlag paths, in local M1. -/
def ClosedM (C : Set (ℝ → E)) :=
  ∀ x, IsCadlag x → (∀ T > 0, ∀ ε > 0, ∃ y ∈ C, IsCadlag y ∧ NearM T ε x y) → x ∈ C

omit [NormedSpace ℝ E] in
theorem paired_before (hx : IsCadlag x) (hy : IsCadlag y)
    (hc : ∀ s ∈ Icc (0:ℝ) T, dist (x s) (y s) ≤ ε) (hu : u ∈ Icc (0:ℝ) T) :
    dist (before x u) (before y u) ≤ ε := by
  by_cases h : 0 < u
  · rw [before,before,ite_eq_left h,ite_eq_left h]
    apply le_of_tendsto ((hx.tendsto_nhdsLT_leftLim u).dist (hy.tendsto_nhdsLT_leftLim u))
    filter_upwards [Ioo_mem_nhdsLT h] with v hv
    exact hc v ⟨hv.1.le,hv.2.le.trans hu.2⟩
  simpa only [before,h,↓reduceIte] using hc u hu

theorem Near.strong (hx : IsCadlag x) (hy : IsCadlag y) (he : 0 < ε)
    (h : Near (T+ε) ε x y) : NearM T ε x y := by
  obtain ⟨τ,hτ,hh⟩ := h
  have ht := composed (x := y) (N := τ) hy τ.monotone τ.continuous
  let w := y ∘ τ
  have hw : IsCadlag w := ht
  have hu : ∀ t ∈ jumps x ∪ jumps w, 0 < t :=
    fun t h => h.elim (fun h => h.1) (fun h => h.1)
  obtain ⟨z,hz⟩ := stretched ((countable_jumps hx).union (countable_jumps hw)) hu
  have h₁ := z.param hx (fun t h => hz t (Or.inl h))
  have h₂ := z.param hw (fun t h => hz t (Or.inr h))
  refine ⟨_,_,_,_,h₁,Param.retime hy hτ h₂,?_⟩
  intro s hs hst
  have hnn := z.time_nn hs
  have hm : z.time s ≤ T+ε := by
    rcases hst with ha|ha
    · exact ha.trans (le_add_of_nonneg_right he.le)
    change τ (z.time s) ≤ T at ha
    have h' := (hτ.symm.trans_le (τ.monotone hnn)).trans ha
    have hl := (abs_le.mp (hh (T+ε) ⟨by positivity,le_rfl⟩).1).1
    exact τ.le_iff_le.mp (ha.trans (by linarith))
  have h' : z.time s ∈ Icc (0:ℝ) (T+ε) := ⟨hnn,hm⟩
  exact ⟨(hh _ h').1,line_dist (z.part_mem hs)
    (paired_before hx hw (fun u h => (hh u h).2) h') (hh _ h').2⟩

theorem closed_restriction {C : Set (ℝ → E)} (hc : ClosedM C) :
    ClosedJ (C ∩ {y | IsCadlag y}) := by
  intro x hx h
  refine ⟨hc x hx ?_,hx⟩
  intro T hT ε he
  obtain ⟨y,⟨hy,hy'⟩,hh⟩ := h (T+ε) (by positivity) ε he
  exact ⟨y,hy,hy',hh.strong hx hy' he⟩

#print axioms closed_restriction

end NonLocalLib.Kernel.Skorokhod
