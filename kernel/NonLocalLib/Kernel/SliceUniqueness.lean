module

public import NonLocalLib.Kernel.SliceDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The atom locations and the Griffith cost are independent of the representation -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable (R S : Derivative D u)

open scoped Classical

theorem isolate (F : Finset ℝ) (hD : IsOpen D) {t : ℝ} (ht : t ∈ D) :
    ∃ q : Test D, q.φ t = 1 ∧ ∀ x ∈ F, x ≠ t → q.φ x = 0 := by
  have ho := hD.sdiff (F.erase t).finite_toSet.isClosed
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho t ⟨ht,by simp⟩
  let b : ContDiffBump t := ⟨r/4,r/2,by positivity,by linarith⟩
  have h : tsupport b ⊆ D \ (↑(F.erase t) : Set ℝ) := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show b.rOut < r from half_lt_self hr)).trans hb
  let q := Test.smooth b b.contDiff b.hasCompactSupport (fun _ hx => (h hx).1)
  exact ⟨q,b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),
    fun _ hx hn => by_contra fun hy =>
      (h (q.support hy)).2 (Finset.mem_erase.mpr ⟨hn,hx⟩)⟩

theorem Derivative.atom_subset (hD : IsOpen D) : R.J ⊆ S.J := by
  intro t ht
  by_contra h
  obtain ⟨q,hq,h₀⟩ := isolate (R.J ∪ S.J) hD (R.atoms t ht).1
  have h₁ : (∫ x in D, R.g x*q.φ x) = ∫ x in D, S.g x*q.φ x :=
    integral_congr_ae ((R.density_unique S hD).mono fun x hx => congrArg (· * q.φ x) hx)
  have hs := S.no_atoms q (fun x hx => h₀ x (Finset.mem_union.mpr (Or.inr hx))
    (fun he => h (he ▸ hx)))
  have hr := R.weak q
  rw [hs,inner_on,h₁,Finset.sum_eq_single_of_mem t ht,hq,mul_one] at hr
  · exact (R.atoms t ht).2 (by linarith only [hr])
  · intro x hx hn
    rw [h₀ x (Finset.mem_union.mpr (Or.inl hx)) hn,mul_zero]

theorem Derivative.cost_unique (hD : IsOpen D) (a b : ℝ) : R.cost a b = S.cost a b := by
  have hJ := Finset.Subset.antisymm (R.atom_subset S hD) (S.atom_subset R hD)
  have h₁ : (∫ x in D, (R.g x)^2) = ∫ x in D, (S.g x)^2 :=
    integral_congr_ae ((R.density_unique S hD).mono fun _ hx => congrArg (· ^ 2) hx)
  rw [cost,cost,hJ,h₁]

#print axioms isolate
#print axioms Derivative.atom_subset
#print axioms Derivative.cost_unique
end NonLocalLib.Kernel.SliceLimit
