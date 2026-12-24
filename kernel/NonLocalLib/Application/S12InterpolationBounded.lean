module

public import NonLocalLib.Application.S12InterpolationGrid
public import NonLocalLib.Application.S12InterpolationMeasures
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Consistency in the observed reconstruction norm

Leng et al. (2020), Lemma 4.7, pp. 16–19. This version
observes only grid points in bounded Ω, extending the
resulting sequence by zero as after (29). It does not
assert an L² estimate on all untruncated samples in ℤᵈ.
The reconstruction is the product spline in (24)–(25).
The paired bond integral uses the symmetric principal-value
convention. The positive density includes the physical
horizon rescaling.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

open scoped NNReal

variable {Ω : Set (ι → ℝ)} {R H₀ : ℝ} {U : Displacement ι}

def defect (ν : Measure (ι → ℝ)) (h : ι → ℝ) (α β : ℝ) (U : Displacement ι) :=
  projectedOp ν h α β U - exactOp ν α β U

theorem observed (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (q : Moment ν) (d : ∀ j, Data (U j) M B) (hm : 0 ≤ M) (hb : 0 ≤ B)
    (α β : ℝ) :
    Integrable (squaredField h Ω (defect ν h α β U)) ∧
    gridNorm h Ω (defect ν h α β U) ≤
      (boxConstant ι R H₀*coeff ι α β)*B*Hmax^2 := by
  have hc := coeff_nonneg ι α β
  obtain ⟨fi,est⟩ := reconstruction_L2 (W := defect ν h α β U) m le hp bounded
    (fun i x _ => pointwise m q d hm hb α β i x) (by positivity)
  exact ⟨fi,est.trans_eq (by ring)⟩

-- claim: S12-L4.7@2
/-- Bounded-observation version of Lemma 4.7. The coefficient
α is Cα μ/d and β is Cβ (λ−μ)/d. The constant here depends
only on these coefficients, the dimension, the observation
radius R and the fixed mesh cap H₀. First and second partial
bounds M are used only for integrability. B is any uniform
fourth partial bound across the vector components. -/
theorem bounded_consistency [Nonempty ι] {δ : ℝ} {ρ : ℝ → ℝ≥0}
    (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (hρ : Measurable ρ)
    (moment : (∫ s in horizon ι δ, (ρ (Real.sqrt (lengthSq s)) : ℝ)*lengthSq s) = dim ι)
    (d : ∀ j, Data (U j) M B) (hm : 0 ≤ M) (hb : 0 ≤ B) (α β : ℝ) :
    gridNorm h Ω (defect (continuum ι δ ρ) h α β U) ≤
      (boxConstant ι R H₀*coeff ι α β)*B*Hmax^2 :=
  (observed m le hp bounded (continuum_moment hρ moment) d hm hb α β).2

-- claim: S12-L5.5@2
/-- The same consistency estimate for the finite scheme,
comparing projected and unprojected atomic operators.
Comparison with the local operator requires additional
symmetry and moment conditions. -/
theorem atomic_consistency [Nonempty ι] {κ : Type*} [Fintype κ]
    {z : κ → ι → ℝ} {w : κ → ℝ≥0}
    (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (moment : (∑ k, (w k : ℝ)*lengthSq (z k)) = dim ι)
    (d : ∀ j, Data (U j) M B) (hm : 0 ≤ M) (hb : 0 ≤ B) (α β : ℝ) :
    gridNorm h Ω (defect (atomic z w) h α β U) ≤
      (boxConstant ι R H₀*coeff ι α β)*B*Hmax^2 :=
  (observed m le hp bounded (atomic_moment moment) d hm hb α β).2

#print axioms bounded_consistency
#print axioms atomic_consistency

end NonLocalLib.Application.S12.Interpolation
