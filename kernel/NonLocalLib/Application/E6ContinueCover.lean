module

public import NonLocalLib.Application.E6ContinueCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Passing the uniform relative estimate from balls to all signed data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Linear

open TopologicalSpace Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {κ : Measure (X × X)}
    {J : Resolver μ} {T : Flow (bounded μ)} {s t R : ℝ}

def Localized (R : ℝ) (z : X) (f : bounded μ) : Prop :=
  ∀ᵐ x ∂μ, 0 ≤ f.val x ∧ (f.val x ≠ 0 → dist x z < R)

theorem positive [SeparableSpace X] [Nonempty X]
    (hT : BoundedFlow κ 1 J T) (hs : 0 < s) (ht : 0 < t) (hR : 0 < R)
    (h : ∀ z : X, ∀ f : bounded μ, Localized R z f → Good T s t f.val)
    (u : bounded μ) (hu : ∀ᵐ x ∂μ, 0 ≤ u.val x) : Good T s t u.val := by
  let z := denseSeq X
  let D := fun n : ℕ => ⋃ k ≤ n, ball (z k) R
  have hm (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_ball
  have hmono : Monotone D := by
    intro i j hij x hx
    obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨k,hk.trans hij,hx⟩
  have hfull : ⋃ n, D n = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨n,hn⟩ := (denseRange_denseSeq X).exists_dist_lt x hR
    exact mem_iUnion.mpr ⟨n,mem_iUnion₂.mpr ⟨n,le_rfl,hn⟩⟩
  have step (n : ℕ) (v : bounded μ)
      (hv : ∀ᵐ x ∂μ, 0 ≤ v.val x ∧ (v.val x ≠ 0 → x ∈ D n)) :
      Good T s t v.val := by
    induction n generalizing v with
    | zero =>
      apply h (z 0)
      filter_upwards [hv] with x hx
      refine ⟨hx.1,fun hn => ?_⟩
      obtain ⟨k,hk,hx'⟩ := mem_iUnion₂.mp (hx.2 hn)
      have he : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      exact hx'
    | succ n ih =>
      apply join hT hs ht v (hm n)
      · apply ih
        filter_upwards [hv,cut_ae v (hm n)] with x hx he
        rw [he]
        by_cases hh : x ∈ D n <;> simp [hh,hx.1]
      apply h (z (n+1))
      filter_upwards [hv,cut_ae v (hm n).compl] with x hx he
      rw [he]
      by_cases hh : x ∈ D n
      · simp [hh]
      rw [indicator_of_mem (show x ∈ (D n)ᶜ from hh)]
      refine ⟨hx.1,fun hn => ?_⟩
      obtain ⟨k,hk,hx'⟩ := mem_iUnion₂.mp (hx.2 hn)
      rcases hk.eq_or_lt with he'|hlt
      · subst k; exact hx'
      exact (hh (mem_iUnion₂.mpr ⟨k,Nat.le_of_lt_succ hlt,hx'⟩)).elim
  apply stable T (cut_limit u hm hmono hfull)
  intro n
  apply step n
  filter_upwards [hu,cut_ae u (hm n)] with x hx he
  rw [he]
  by_cases hh : x ∈ D n <;> simp [hh,hx]

theorem global [SeparableSpace X] [Nonempty X]
    (hT : BoundedFlow κ 1 J T) (hs : 0 < s) (ht : 0 < t) (hR : 0 < R)
    (h : ∀ z : X, ∀ f : bounded μ, Localized R z f → Good T s t f.val)
    (f : Lp ℝ 1 μ) : Good T s t f := by
  obtain ⟨u,hu,_⟩ := truncate f
  apply stable T hu
  intro n
  let v := u n
  let A := {x | 0 ≤ v.val x}
  have hA : MeasurableSet A := measurableSet_le measurable_const
    (Lp.stronglyMeasurable _).measurable
  let w := cut v hA.compl
  apply join hT hs ht v hA
  · apply positive hT hs ht hR h
    filter_upwards [cut_ae v hA] with x hx
    rw [hx]
    by_cases hh : x ∈ A
    · rw [indicator_of_mem hh]; exact hh
    rw [indicator_of_notMem hh]
  let g : bounded μ := ⟨-w.val,MemLp.ae_eq (Lp.coeFn_neg _).symm
    (show MemLp w.val ∞ μ from w.property).neg⟩
  have hg : ∀ᵐ x ∂μ, 0 ≤ g.val x := by
    filter_upwards [Lp.coeFn_neg w.val,cut_ae v hA.compl] with x hx hw
    change 0 ≤ (-w.val) x
    rw [hx,Pi.neg_apply,show w.val x = _ from hw]
    by_cases hh : x ∈ A
    · simp [hh]
    rw [indicator_of_mem (show x ∈ Aᶜ from hh),neg_nonneg]
    exact le_of_not_ge hh
  have hi := negative hT hs ht (positive hT hs ht hR h g hg)
  change Good T s t (- -w.val) at hi
  rwa [neg_neg] at hi

#print axioms global

end Linear

end NonLocalLib.Application.E6Continue
