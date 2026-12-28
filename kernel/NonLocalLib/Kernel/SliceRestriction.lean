module

public import NonLocalLib.Kernel.SliceBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Restriction to smaller open sets and stabilization of the atoms -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable (R S : Derivative D u)

variable {U : Set ℝ}

def Test.place (q : Test D) (h : tsupport q.φ ⊆ U) : Test U :=
  ⟨q.φ,q.d,q.deriv,q.continuous,q.compact,h⟩

theorem Test.local (q : Test D) (h : tsupport q.φ ⊆ U) (u : ℝ → ℝ) :
    (∫ t in U, u t*q.d t) = ∫ t, u t*q.d t := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : q.d x = 0 := by
    rw [← (q.deriv x).deriv]
    exact by_contra fun hn => hx (h (tsupport_deriv_subset
      (subset_closure (show x ∈ Function.support (_root_.deriv q.φ) from hn))))
  rw [hz,mul_zero]

theorem Test.local_value (q : Test D) (h : tsupport q.φ ⊆ U) (g : ℝ → ℝ) :
    (∫ t in U, g t*q.φ t) = ∫ t, g t*q.φ t :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [show q.φ x = 0 from (q.place h).zero hx,mul_zero]

open scoped Classical in
def Derivative.restrict (h : U ⊆ D) : Derivative U u where
  g := R.g
  J := R.J.filter (· ∈ U)
  c := R.c
  atoms := fun _ hi => ⟨(Finset.mem_filter.mp hi).2,(R.atoms _ (Finset.mem_filter.mp hi).1).2⟩
  weak := by
    intro q
    have h₁ := q.inside.trans h
    have hh := R.weak (q.place h₁)
    change -(∫ x in D, u x * q.d x) =
      (∫ x in D, R.g x * q.φ x) + ∑ t ∈ R.J, R.c t * q.φ t at hh
    rw [q.local h₁,q.local_value h₁] at hh
    rw [q.local q.inside,q.local_value q.inside,hh]
    congr 1
    exact (Finset.sum_filter_of_ne fun x _ hn =>
      by_contra fun hx => hn (by rw [q.zero hx,mul_zero])).symm

theorem Derivative.amplitude_unique (hD : IsOpen D) {t : ℝ} (ht : t ∈ R.J) :
    R.c t = S.c t := by
  obtain ⟨q,hq,h₀⟩ := isolate (R.J ∪ S.J) hD (R.atoms t ht).1
  have h₁ : (∫ x in D, R.g x*q.φ x) = ∫ x in D, S.g x*q.φ x :=
    integral_congr_ae ((R.density_unique S hD).mono fun x hx => congrArg (· * q.φ x) hx)
  have he := (R.weak q).symm.trans (S.weak q)
  rw [h₁,add_right_inj,Finset.sum_eq_single_of_mem t ht,
    Finset.sum_eq_single_of_mem t (R.atom_subset S hD ht),hq,mul_one,mul_one] at he
  · exact he
  · intro i hi hn
    rw [h₀ i (Finset.mem_union.mpr (Or.inr hi)) hn,mul_zero]
  · intro i hi hn
    rw [h₀ i (Finset.mem_union.mpr (Or.inl hi)) hn,mul_zero]

theorem Derivative.nested (hD : IsOpen D) (h : D ⊆ U) (Q : Derivative U u) :
    R.J ⊆ Q.J ∧ ∀ t ∈ R.J, R.c t = Q.c t := by
  classical
  have hs := R.atom_subset (Q.restrict h) hD
  exact ⟨hs.trans (Finset.filter_subset _ _),fun _ ht => R.amplitude_unique (Q.restrict h) hD ht⟩

#print axioms Test.local
#print axioms Derivative.restrict
#print axioms Derivative.amplitude_unique
#print axioms Derivative.nested
end NonLocalLib.Kernel.SliceLimit
