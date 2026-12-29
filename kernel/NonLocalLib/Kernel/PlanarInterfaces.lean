module
public import NonLocalLib.Kernel.PlaneOrientation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interior cancellation in a conforming mesh
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
variable {ι σ : Type*} {C : ι → Set E}
    {P : ∀ i, Faces (C i) σ}

/-- Adjacent pieces coincide up to area-null sets. The permutation
fixes exterior faces and exchanges each pair of interior faces. -/
structure Interfaces (P : ∀ i, Faces (C i) σ) where
  mate : Equiv.Perm (ι × σ)
  twice : Function.Involutive mate
  matchFace : ∀ a, mate a ≠ a →
    let b := mate a
    (P b.1).n b.2 = -(P a.1).n a.2 ∧
    (P b.1).level b.2 = -(P a.1).level a.2 ∧
    (P a.1).piece a.2 =ᵐ[area ((P a.1).n a.2) ((P a.1).level a.2)] (P b.1).piece b.2

namespace Interfaces

variable (M : Interfaces P)
open scoped Classical

def term (P : ∀ i, Faces (C i) σ) (e : E) (f : E → ℝ) (a : ι × σ) : ℝ :=
  ⟪(P a.1).n a.2,e⟫ *
    ∫ x in (P a.1).piece a.2, f x ∂area ((P a.1).n a.2) ((P a.1).level a.2)

theorem cancel (e : E) (f : E → ℝ) (a : ι × σ) (ha : M.mate a ≠ a) :
    term P e f (M.mate a) = -term P e f a := by
  obtain ⟨hn,hl,hs⟩ := M.matchFace a ha
  rw [term,term,hn,hl]
  exact opposite ((P a.1).unit a.2) _ e f hs

variable [Fintype ι] [Fintype σ]

def outer : Finset (ι × σ) := Finset.univ.filter (fun a => M.mate a = a)

theorem sum_outer (e : E) (f : E → ℝ) :
    (∑ a, term P e f a) = ∑ a ∈ M.outer, term P e f a := by
  have ht : (∑ a, (term P e f a + term P e f (M.mate a))) =
      2 * ∑ a ∈ M.outer, term P e f a := by
    rw [outer,Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : M.mate a = a
    · rw [ite_eq_left h,h,two_mul]
    rw [M.cancel e f a h,ite_eq_right h,add_neg_cancel,mul_zero]
  rw [Finset.sum_add_distrib,Equiv.sum_comp M.mate] at ht
  linarith only [ht]

theorem boundary_sum (he : ‖e‖ = 1) (hk : ∀ i, IsCompact (C i))
    (hc : ∀ i, Convex ℝ (C i)) (hne : ∀ i, (interior (C i)).Nonempty)
    {f : E → ℝ} (hf : Measurable f)
    (hi : ∀ i j, IntegrableOn f ((P i).piece j) (area ((P i).n j) ((P i).level j))) :
    (∑ i, component (C i) e f) = ∑ a ∈ M.outer, term P e f a := by
  rw [← M.sum_outer,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun i _ =>
    (P i).face_integral he (hk i) (hc i) (hne i) hf (hi i))


#print axioms cancel
#print axioms sum_outer
#print axioms boundary_sum

end Interfaces
end NonLocalLib.Kernel.Slicing
