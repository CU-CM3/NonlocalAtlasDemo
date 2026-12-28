module

public import NonLocalLib.Kernel.SliceUpperGlobal
public import NonLocalLib.Kernel.SliceRestriction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Interior energy agrees with whole-line energy for interior support -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric

open scoped ENNReal RealInnerProductSpace

variable {f : ℝ → ℝ} {a b h x A B : ℝ} {D : Set ℝ} {u : ℝ → ℝ}
variable {R : Derivative D u}


open scoped Classical

def zero_derivative (hz : ∀ x ∈ D, u x = 0) : Derivative D u where
  g := 0
  J := ∅
  c := fun _ => 0
  atoms := by simp
  weak := by
    intro q
    rw [Finset.sum_empty,add_zero,← inner_on,inner_zero_left]
    rw [setIntegral_eq_zero_of_forall_eq_zero (fun t ht => by rw [hz t ht,zero_mul]),neg_zero]

theorem support_cost (hD : IsOpen D) {K : Set ℝ} (hk : IsClosed K) (hs : K ⊆ D)
    (hz : ∀ t ∉ K, u t = 0) (R : Derivative univ u) (a b : ℝ) :
    griffith univ a b u = griffith D a b u := by
  let Z : Derivative Kᶜ u := zero_derivative hz
  let Q := R.restrict (subset_univ Kᶜ)
  have he (t : ℝ) (ht : t ∈ R.J) : t ∈ D := by
    apply hs
    by_contra hn
    have hj := Q.atom_subset Z hk.isOpen_compl
      (show t ∈ Q.J by simp [Q,Derivative.restrict,ht,hn])
    exact Finset.notMem_empty _ hj
  have hh : ∀ᵐ t ∂volume, t ∉ K → R.g t = 0 := by
    apply (ae_restrict_iff' hk.isOpen_compl.measurableSet).mp
    exact (Q.density_unique Z hk.isOpen_compl).trans (ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 volume))
  have hi : (∫ t in D, (R.g t)^2) = ∫ t, (R.g t)^2 := by
    rw [← integral_indicator hD.measurableSet]
    apply integral_congr_ae
    filter_upwards [hh] with t ht
    by_cases hx : t ∈ D
    · exact indicator_of_mem hx _
    simp [hx,ht (mt (@hs t) hx)]
  rw [R.griffith_eq isOpen_univ,(R.restrict (subset_univ D)).griffith_eq hD,
    Measure.restrict_univ]
  change ENNReal.ofReal _ = ENNReal.ofReal
    (a*(∫ t in D, (R.g t)^2)+b*(R.J.filter (· ∈ D)).card)
  rw [hi,Finset.filter_true_of_mem he]

#print axioms zero_derivative
#print axioms support_cost
end NonLocalLib.Kernel.SliceLimit
