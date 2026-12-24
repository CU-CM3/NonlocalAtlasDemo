module

public import NonLocalLib.Application.S12InterpolationTrialLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Stability and residuals in the reconstruction norm

Stability below is exactly the inverse estimate used in
Theorems 4.1 and 5.1, with reciprocal constant K and
zero extension of the interior residual samples. It is
an explicit hypothesis. Collocation constrains the actual
operator values only at the interior grid sites.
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

variable {δ R H₀ K E : ℝ} {Ω : Set (ι → ℝ)}
variable {U V W F : Displacement ι}

variable {α β A C : ℝ}

def Stability (ν : Measure (ι → ℝ)) (h : ι → ℝ) (Ω : Set (ι → ℝ))
    (α β K : ℝ) : Prop :=
  ∀ V, InteriorArray h Ω V →
    gridNorm h Ω V ≤ K * gridNorm h Ω (-projectedOp ν h α β V)

def Collocation (ν : Measure (ι → ℝ)) (h : ι → ℝ) (Ω : Set (ι → ℝ))
    (α β : ℝ) (V F : Displacement ι) : Prop :=
  ∀ i k, lattice h k ∈ Ω → -projectedOp ν h α β V i (lattice h k) = F i (lattice h k)

omit [DecidableEq ι] in
theorem grid_only (h : ι → ℝ) (Ω : Set (ι → ℝ)) (W : Displacement ι) :
    gridNorm h Ω W = gridNorm h (Ω ∩ Set.range (lattice h)) W := by
  have e (i : ι) : reconstruct h Ω (W i) =
      reconstruct h (Ω ∩ Set.range (lattice h)) (W i) := by
    apply RK_same
    intro k
    simp [indicator]
  unfold gridNorm squaredField
  simp only [e]

theorem sample_bound (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (hc : 0 ≤ C)
    (b : ∀ j k, lattice h k ∈ Ω → |W j (lattice h k)| ≤ C) :
    gridNorm h Ω W ≤ boxConstant ι R H₀ * C := by
  rw [grid_only]
  refine (reconstruction_L2 (Ω := Ω ∩ Set.range (lattice h)) (W := W)
    m le hp (fun x e => bounded x e.1) ?_ hc).2
  rintro j _ ⟨e,k,rfl⟩
  exact b j k e

theorem coefficient_error (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (q : SymmetricBonds ν δ) (a : Angular ν)
    (d : ∀ j, Jet (U j) B) (hb : 0 ≤ B) (z : InteriorArray h Ω (U-V))
    (stab : Stability ν h Ω α β K) (hk : 0 ≤ K) (sol : Collocation ν h Ω α β V F)
    (hc : 0 ≤ C) (ha : 0 ≤ A)
    (err : ∀ i x, |projectedOp ν h α β U i x - W i x| ≤ C)
    (load : ∀ i k, lattice h k ∈ Ω → |W i (lattice h k) + F i (lattice h k)| ≤ A) :
    gridNorm h Ω (U-V) ≤ K * (boxConstant ι R H₀ * (C+A)) := by
  apply (stab _ z).trans
  apply mul_le_mul_of_nonneg_left _ hk
  apply sample_bound m le hp bounded (add_nonneg hc ha)
  intro i k hΩ
  rw [homogeneous_error m bounded q a d hb z,Pi.neg_apply,Pi.neg_apply,abs_neg,
    Pi.sub_apply,Pi.sub_apply]
  refine (abs_sub_le _ (W i (lattice h k)) _).trans (add_le_add (err i _) ?_)
  rw [sub_eq_add_neg,sol i k hΩ]
  exact load i k hΩ

#print axioms coefficient_error

end NonLocalLib.Application.S12.Interpolation
