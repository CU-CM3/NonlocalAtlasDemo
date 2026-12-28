module

public import NonLocalLib.Kernel.GraphWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Stretching every jump into an interval

The inverse runs through all calendar times. Each nonnegative level
has a compact interval as its inverse image on the parameter half-line.
Positive atomic mass guarantees a nondegenerate interval.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Skorokhod

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open Function
open InverseClock

variable {E : Type*} [MetricSpace E] {x y : ℝ → E} {s t : ℕ → ℝ}
    {n : ℕ} {a b c d h T ε δ : ℝ}

variable {p q r v u : ℝ}

structure Stretch where
  time : ℝ → ℝ
  lo : ℝ → ℝ
  hi : ℝ → ℝ
  continuous : Continuous time
  mono : Monotone time
  zero : time 0 = 0
  nn : ∀ u ≥ 0, 0 ≤ lo u
  order : ∀ u ≥ 0, lo u ≤ hi u
  fiber : ∀ u ≥ 0, ∀ p ≥ 0, time p = u ↔ p ∈ Icc (lo u) (hi u)

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem lower_member (h : μ (Iic 0) = 0) (hu : 0 ≤ u) :
    inverse (expanded μ) (u + μ.real (Iio u)) = u := by
  have hp := expanded_path h
  have ha := hp.inverse_nonneg (u + μ.real (Iio u))
  refine le_antisymm ((hp.inverse_le_iff hu).mpr
    (add_le_add le_rfl (measureReal_mono Iio_subset_Iic_self))) ?_
  by_contra! he
  exact (add_lt_add_of_lt_of_le he (measureReal_mono (μ := μ) (Iic_subset_Iio.mpr he))).not_ge
    ((hp.inverse_le_iff ha).mp le_rfl)

theorem stretched {D : Set ℝ} (hd : D.Countable) (hp : ∀ t ∈ D, 0 < t) :
    ∃ z : Stretch, ∀ t ∈ D, z.lo t < z.hi t := by
  obtain ⟨ν,hν,hzero,hpos⟩ := weights hd hp
  let _ := hν
  let f := inverse (expanded ν)
  have he := expanded_path hzero
  let F (u : ℝ) := {p : ℝ | 0 ≤ p ∧ f p = u}
  let a (u : ℝ) := sInf (F u)
  have hb (u : ℝ) : BddBelow (F u) := ⟨0,fun _ h => h.1⟩
  have hh (u : ℝ) (hu : 0 ≤ u) : expanded ν u ∈ F u := by
    refine ⟨add_nonneg hu measureReal_nonneg,le_antisymm ((he.inverse_le_iff hu).mpr le_rfl) ?_⟩
    exact expanded_mono.le_iff_le.mp
      ((he.inverse_le_iff (he.inverse_nonneg (expanded ν u))).mp le_rfl)
  have ha (u) (hu : 0 ≤ u) : a u ∈ F u :=
    (isClosed_Ici.inter (isClosed_eq he.inverse_continuous continuous_const)).csInf_mem
      ⟨_,hh u hu⟩ (hb u)
  have hm : Monotone f := he.inverse_monotone
  refine ⟨⟨f,a,expanded ν,he.inverse_continuous,hm,by simpa only [he.start] using (hh 0 le_rfl).2,
    fun u hu => (ha u hu).1,fun u hu => csInf_le (hb u) (hh u hu),?_⟩,?_⟩
  · intro u hu p hv
    constructor
    · intro heq
      exact ⟨csInf_le (hb u) ⟨hv,heq⟩,(he.inverse_le_iff hu).mp heq.le⟩
    rintro ⟨h₁,h₂⟩
    exact le_antisymm ((he.inverse_le_iff hu).mpr h₂) ((ha u hu).2.symm.trans_le (hm h₁))
  intro u hu
  have hn := (hp u hu).le
  have hu' : u + ν.real (Iio u) ∈ F u :=
    ⟨add_nonneg hn measureReal_nonneg,lower_member hzero hn⟩
  have hd' : Disjoint (Iio u) {u} := by simp
  have hv : 0 < ν.real {u} := ENNReal.toReal_pos (hpos u hu).ne' (measure_ne_top _ _)
  refine (csInf_le (hb u) hu').trans_lt ?_
  change u + ν.real (Iio u) < expanded ν u
  rw [expanded,← Iio_union_right,measureReal_union hd' (measurableSet_singleton _)]
  exact add_lt_add_of_le_of_lt le_rfl (lt_add_of_pos_right _ hv)

#print axioms stretched

end NonLocalLib.Kernel.Skorokhod
