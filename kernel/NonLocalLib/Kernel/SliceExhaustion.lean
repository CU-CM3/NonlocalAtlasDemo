module

public import NonLocalLib.Kernel.SliceLocalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Exhaustion without charging the artificial ends of the intervals -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ} {L : ℝ}

/-- A uniform bound stabilizes the atoms along an exhaustion.
Restriction identifies both locations and masses, so the density
may be extracted independently of the compact test. -/
theorem exhaust {U : ℕ → Set ℝ} (ho : ∀ n, IsOpen (U n)) (hd : ∀ n, U n ⊆ D)
    (hm : Monotone U) (hx : ∀ q : Test D, ∀ᶠ n in atTop, tsupport q.φ ⊆ U n)
    (ha : 0 < a) (hb : 0 < b) (R : ∀ n, Derivative (U n) u)
    (hr : ∀ n, (R n).cost a b ≤ L) : ∃ S : Derivative D u, S.cost a b ≤ L := by
  let v := fun n => (R n).cut (ho n).measurableSet
  have hc (n : ℕ) := (R n).bounds (ho n).measurableSet ha hb (hr n)
  obtain ⟨m,φ,hφ,h₁⟩ := constant_card (fun n => (R n).J.card) (fun n => (hc n).2)
  let r := R (φ 0)
  have h₂ (n : ℕ) := r.nested (ho _) (hm (hφ.monotone (Nat.zero_le n))) (R (φ n))
  have h₃ (n : ℕ) : r.J = (R (φ n)).J :=
    Finset.eq_of_subset_of_card_le (h₂ n).1 (by rw [h₁ n]; exact (h₁ 0).symm.le)
  let _ : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨g,ψ,hψ,_,ht⟩ := Trajectory.weak_subsequence (v ∘ φ) (fun n => (hc (φ n)).1)
  have hw (q : Test D) : -(∫ x in D, u x * q.d x) =
      (∫ x in D, g x * q.φ x) + ∑ t ∈ r.J, r.c t * q.φ t := by
    rw [← inner_on]
    refine tendsto_nhds_unique (f := fun n => ⟪v (φ (ψ n)),q.field⟫ +
      ∑ t ∈ r.J, r.c t * q.φ t) (tendsto_const_nhds.congr' ?_) ((ht q.field).add_const _)
    filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually (hx q)] with n hn
    rw [(R (φ (ψ n))).cut_pair (ho _).measurableSet q hn,← h₃ (ψ n)]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i hi =>
      congrArg (· * q.φ i) ((h₂ (ψ n)).2 i hi).symm)
  refine ⟨⟨g,r.J,r.c,fun i hi => ⟨hd _ (r.atoms i hi).1,(r.atoms i hi).2⟩,hw⟩,?_⟩
  have hc' : a*‖g‖^2+b*r.J.card ≤ L := by
    apply weak_cost (e := fun _ => 0) tendsto_const_nhds (fun _ => ha.le) (ht g)
    intro n
    simp only [sub_zero,add_zero,Function.comp_apply,h₃ (ψ n)]
    unfold v
    rw [Derivative.cut_square]
    exact hr _
  exact (add_le_add (mul_le_mul_of_nonneg_left (bulk_le _ _) ha.le) le_rfl).trans hc'

#print axioms exhaust
end NonLocalLib.Kernel.SliceLimit
