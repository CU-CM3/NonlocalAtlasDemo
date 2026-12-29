module
public import NonLocalLib.Application.P18LocalSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Decomposition of the crack energy, including any trace on the boundary
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {U O A : Set (Body 2)} {w : Body 2 → ℝ} {q e : Body 2}
    {J f : ℝ → ℝ} {a b K C M B ε : ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.BondPassage
variable {p : ℝ → ℝ}

def edgeCost (U : Set (Body 2)) (w : Body 2 → ℝ) (b : ℝ) (J : ℝ → ℝ) :=
  ENNReal.ofReal (4 * b * radialMass 2 J) *
    surface 1 (Body 2) (genuineJump univ w ∩ frontier U)

theorem Variation.bulk_inside (s : Variation O A w) (hq : ‖q‖ = 1)
    (hj : Measurable J) (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ∈ Icc 0 K) (ha : 0 < a)
    (hU : IsOpen U) (hi : U ⊆ O) (hz : ∀ x ∉ U, w x = 0) :
    ENNReal.ofReal (Real.pi * a * radialMass 2 J) * gradientMass O s.grad =
      ENNReal.ofReal (Real.pi * a * radialMass 2 J) * gradientMass U s.grad := by
  have hp := fun r hr => (hJ r hr).1
  have hW := fun r hr => (hJ r hr).2
  have he := lintegral_congr_ae (μ := bondMeasure 2 1 J)
    (.of_forall fun ξ => s.zero_bulk (dir_unit hq ξ) hU hi hz)
  rw [bulk_scalar s.density hj hp hW hq,bulk_scalar (s.density.mono_set hi) hj hp hW hq,
    planar_volume] at he
  rw [show Real.pi * a * radialMass 2 J = a * (Real.pi * radialMass 2 J) by ring,
    ENNReal.ofReal_mul ha.le,mul_assoc,mul_assoc,he]

theorem Variation.split_cost (s : Variation O (genuineJump O w) w) (hq : ‖q‖ = 1)
    (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Ico (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hw : Measurable w) (hM : 0 ≤ M) (hm : ∀ x, ‖w x‖ ≤ M) (hz : ∀ x ∉ U, w x = 0) :
    sectionCost q O a b J w = sectionCost q U a b J w + edgeCost U w b J := by
  have hs := subset_closure.trans hi
  obtain ⟨t,ht,_,_⟩ := s.localize hU hs
  rw [s.cost_eq hq H hj hJ hB hw hM hm,t.cost_eq hq H hj hJ (hB.subset hs) hw hM hm,
    angularCost,angularCost,ht,s.bulk_inside hq hj hJ H.pos hU hs hz,
    split_jump_measure _ hU hi hz,mul_add,add_assoc]
  rfl

#print axioms Variation.bulk_inside
#print axioms Variation.split_cost

end NonLocalLib.Application.P18.ScalarSections
