module
public import NonLocalLib.Application.P18SquareLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Matching the rescaled square-root strain and constitutive force
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondPassage
open NonLocalLib.Kernel.FractureScale NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P18P19.BondFlow
variable {U S : Set (Body 2)} {φ : Body 2 → ℝ} {G : Body 2 → Body 2} {q : Body 2}
variable {f p J : ℝ → ℝ} {a b K C M B ε T ρ t : ℝ} {δ : ℕ → ℝ}
variable {u v g : SliceField U ℝ} {z : ℕ → SliceField U ℝ}

theorem physical_strain (k : Radial) (u : SliceField U ℝ) (y : Pair 2) :
    (Antiplane.bonds k).strain u (k.ε • y.1,y.2) =
      Real.sqrt (k.ε*radius y.1) * chord (transverse 2) k.ε (zeroOutside u) y := by
  have he := k.radius
  change ⟪(1:ℝ),zeroOutside u (y.2+k.ε • y.1)-zeroOutside u y.2⟫ / Real.sqrt ‖k.ε • y.1‖ = _
  rw [chord,transverse_increment,Real.inner_apply,one_mul,norm_smul,Real.norm_of_nonneg he.le]
  by_cases h : y.1 = 0
  · simp [h]
  have ht : 0 < k.ε * ‖y.1‖ := mul_pos he (norm_pos_iff.mpr h)
  rw [radius,ite_eq_right h]
  generalize k.ε*‖y.1‖ = s at *
  have hs := Real.sqrt_pos_of_pos ht
  field_simp
  rw [Real.sq_sqrt ht.le]

theorem physical_strain_sq (k : Radial) (u : SliceField U ℝ) (y : Pair 2) :
    (Antiplane.bonds k).strain u (k.ε • y.1,y.2) ^ 2 =
      k.ε*radius y.1 * chord (transverse 2) k.ε (zeroOutside u) y ^ 2 := by
  rw [physical_strain,mul_pow,Real.sq_sqrt (mul_pos k.radius (radius_pos _)).le]

theorem physical_product (H : Law f p a b) (k : Radial)
    (u v : SliceField U ℝ) (y : Pair 2) :
    (squareLaw H).d ((Antiplane.bonds k).strain u (k.ε • y.1,y.2)) *
      (Antiplane.bonds k).strain v (k.ε • y.1,y.2) / (k.ε*radius y.1) =
    forceAt (transverse 2) p k.ε (zeroOutside u) y *
      chord (transverse 2) k.ε (zeroOutside v) y := by
  simp only [squareLaw,physical_strain_sq,forceAt,stress]
  rw [physical_strain,physical_strain]
  have ht := mul_pos k.radius (radius_pos y.1)
  generalize k.ε*radius y.1 = s at *
  field_simp
  ring_nf
  rw [Real.sq_sqrt ht.le]
  ring

#print axioms physical_strain
#print axioms physical_strain_sq
#print axioms physical_product

end NonLocalLib.Application.P18.ScalarSections
