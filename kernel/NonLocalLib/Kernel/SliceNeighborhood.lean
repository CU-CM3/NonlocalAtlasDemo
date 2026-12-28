module

public import NonLocalLib.Kernel.SliceStep
public import NonLocalLib.Kernel.SliceConstant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Localizing the derivative in an interval with at most one atom -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {t : ℝ}

variable (R : Derivative D u)

open scoped Classical

def Derivative.size (t : ℝ) := if t ∈ R.J then R.c t else 0

theorem Derivative.nonzero : R.size t ≠ 0 ↔ t ∈ R.J := by
  by_cases ht : t ∈ R.J
  · simp [size,ht,(R.atoms t ht).2]
  · simp [size,ht]

structure Near (R : Derivative D u) (t A B : ℝ) : Prop where
  mem : t ∈ Ioo A B
  inside : Icc A B ⊆ D
  only : ∀ x ∈ R.J, x ∈ Ioo A B → x = t

theorem Derivative.near (hD : IsOpen D) (ht : t ∈ D) : ∃ A B, Near R t A B := by
  have ho := hD.sdiff (R.J.erase t).finite_toSet.isClosed
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho t ⟨ht,by simp⟩
  have hs : Icc (t-r/2) (t+r/2) ⊆ D \ (↑(R.J.erase t) : Set ℝ) := by
    intro x hx
    apply hb
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hx.1,hx.2]
  refine ⟨t-r/2,t+r/2,⟨by linarith,by linarith⟩,fun x hx => (hs hx).1,?_⟩
  intro x hx hy
  exact by_contra fun hn => (hs (Ioo_subset_Icc_self hy)).2 (Finset.mem_erase.mpr ⟨hn,hx⟩)

variable {R}

theorem Near.identity (H : Near R t A B) (q : Test D)
    (hz : ∀ x ∉ Ioo A B, q.φ x = 0) (hd : ∀ x ∉ Ioo A B, q.d x = 0) :
    -(∫ x in Ioo A B, u x*q.d x) = (∫ x in Ioo A B, R.g x*q.φ x) + R.size t*q.φ t := by
  have hs : Ioo A B ⊆ D := Ioo_subset_Icc_self.trans H.inside
  have h₁ {U : Set ℝ} (h : Ioo A B ⊆ U) : (∫ x in U, u x*q.d x) = ∫ x, u x*q.d x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hd x (mt (@h x) hx),mul_zero]
  have h₂ {U : Set ℝ} (h : Ioo A B ⊆ U) : (∫ x in U, R.g x*q.φ x) = ∫ x, R.g x*q.φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hz x (mt (@h x) hx),mul_zero]
  rw [h₁ (Set.Subset.refl _),← h₁ hs,h₂ (Set.Subset.refl _),← h₂ hs,R.weak]
  have hh (x : ℝ) (hx : x ∈ R.J) (hne : x ≠ t) : R.c x*q.φ x = 0 := by
    rw [hz x (mt (H.only x hx) hne),mul_zero]
  by_cases ht : t ∈ R.J
  · rw [Finset.sum_eq_single_of_mem t ht hh,Derivative.size,ite_eq_left ht]
  · rw [Finset.sum_eq_zero (fun x hx => hh x hx (fun he => ht (he ▸ hx))),Derivative.size,
      ite_eq_right ht,zero_mul]

#print axioms Derivative.nonzero
#print axioms Derivative.near
#print axioms Near.identity
end NonLocalLib.Kernel.SliceLimit
