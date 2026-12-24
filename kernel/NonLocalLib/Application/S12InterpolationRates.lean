module

public import NonLocalLib.Application.S12InterpolationStability
public import NonLocalLib.Application.S12InterpolationLift
public import NonLocalLib.Application.S12InterpolationSolutions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Uniform rates with solvability of the discrete systems

Leng et al., arXiv:2001.00649v2 (2020), Theorems 4.8,
4.10 and 5.6. The constants are chosen before the mesh,
the horizon and the choice of normalized kernel or stencil.
The solution is unique in its coefficient values and its
reconstruction. The error is measured against the latter.
No inverse estimate or solvability is assumed.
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

variable {S : Finset (ι → ℤ)} {δ₀ : ℝ}

open scoped NNReal

variable {μ lam : ℝ}

omit [DecidableEq ι] in
theorem ErrorBound.enlarge {L t : ℝ} (a : ErrorBound h Ω U V (L*t)) (ht : 0 ≤ t) :
    ErrorBound h Ω U V ((1+|L|)*t) := by
  refine ⟨a.1,a.2.trans (mul_le_mul_of_nonneg_right ?_ ht)⟩
  exact (le_abs_self L).trans (le_add_of_nonneg_left zero_le_one)

variable [Nonempty ι]

-- claim: S12-T4.8@2
/-- Theorem 4.8 on a mesh family with a common upper bound.
For a classical nonlocal solution with zero exterior values
the fourth derivative bound is required on the open 2δ
collar. The reconstructed numerical solution of (27) has
a uniform quadratic error bound on Ω. -/
theorem nonlocal_rate (hr : 0 ≤ R) (hp : 0 ≤ H₀) (δ₀ : ℝ)
    (hm : 0 < μ) (hl : μ ≤ lam) (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {h : ι → ℝ} {Hmax δ : ℝ} {Ω : Set (ι → ℝ)} {ρ : ℝ → ℝ≥0}
      {U F : Displacement ι},
      Mesh h Hmax → Hmax ≤ H₀ → (∀ x ∈ Ω, ‖x‖ ≤ R) → MeasurableSet Ω →
      0 < δ → δ ≤ δ₀ → Measurable ρ → normalized ι ρ →
      ExteriorZero Ω U → (∀ j, ContDiffOn ℝ 4 (U j) (collar Ω δ)) →
      FourthOn (collar Ω δ) U B →
      (∀ i, ∀ x ∈ Ω, -exactOp (model ι δ ρ) (bondScale ι μ) (lam-μ) U i x = F i x) →
      ∃ V, Solved (model ι δ ρ) h Ω (bondScale ι μ) (lam-μ) U F V ∧
        InteriorArray h Ω V ∧ ErrorBound h Ω U V (C*Hmax^2) := by
  obtain ⟨K,hk,st⟩ := continuous_stability (ι := ι) hr hp δ₀ hm
  let L := transferConstant ι R H₀ K (B*(2*R+1)^2) B
    (coeff ι (bondScale ι μ) (lam-μ)) 0
  refine ⟨1+|L|,by positivity,?_⟩
  intro h Hmax δ Ω ρ U F m le bounded ho hd cap hρ eq z d b pde
  have q := model_bonds hd hρ eq
  have r := smooth_rows m q (model_angular hd hρ eq) (extend_jet hd z d b hb) hb
  obtain ⟨V,v⟩ := solve_lift m le hp hr bounded q hd.le (bondScale_pos ι hm)
    (sub_nonneg.mpr hl) r F
  have w : InteriorArray h Ω V := fun i k hx => (v.exterior i k hx).symm.trans (z i _ hx)
  have e := nonlocal_solution_error m le hp bounded hr ho hd hρ eq z d b hb pde
    (st m le bounded hd cap hρ eq hl).1 hk.le w v.equations
  exact ⟨V,v,w,e.enlarge (sq_nonneg _)⟩

-- claim: S12-T4.10@2
/-- Theorem 4.10 with explicitly matched exterior samples
and an interior load perturbation of size at most E δ².
The reference field is the chosen smooth extension of the
local solution. The bound holds for independent h and δ. -/
theorem local_rate (hr : 0 ≤ R) (hp : 0 ≤ H₀) (δ₀ : ℝ)
    (hm : 0 < μ) (hl : μ ≤ lam) (hb : 0 ≤ B) (hM : 0 ≤ M) (he : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {h : ι → ℝ} {Hmax δ : ℝ} {Ω : Set (ι → ℝ)} {ρ : ℝ → ℝ≥0}
      {U F F₀ : Displacement ι},
      Mesh h Hmax → Hmax ≤ H₀ → (∀ x ∈ Ω, ‖x‖ ≤ R) → MeasurableSet Ω →
      0 < δ → δ ≤ δ₀ → Measurable ρ → normalized ι ρ →
      (∀ j, ContDiff ℝ 4 (U j)) → (∀ j, Order4 (U j) B) → (∀ j, Order2 (U j) M) →
      LocalProblem Ω μ lam U F₀ → CompatibleLoads Ω δ E F F₀ →
      ∃ V, Solved (model ι δ ρ) h Ω (bondScale ι μ) (lam-μ) U F V ∧
        ErrorBound h Ω U V (C*(Hmax^2+δ^2)) := by
  obtain ⟨K,hk,st⟩ := continuous_stability (ι := ι) hr hp δ₀ hm
  let L := transferConstant ι R H₀ K M B (totalCoeff ι μ lam) E
  refine ⟨1+|L|,by positivity,?_⟩
  intro h Hmax δ Ω ρ U F F₀ m le bounded ho hd cap hρ eq d b b₂ pde load
  have q := model_bonds hd hρ eq
  have j : ∀ i, Jet (U i) B := fun i => ⟨d i,b i⟩
  have r := smooth_rows m q (model_angular hd hρ eq) j hb
  obtain ⟨V,v⟩ := solve_lift m le hp hr bounded q hd.le (bondScale_pos ι hm)
    (sub_nonneg.mpr hl) r F
  have e := local_solution_error m le hp bounded ho hd hρ eq d b hb b₂ hM v.exterior
    pde load he (st m le bounded hd cap hρ eq hl).1 hk.le v.equations
  exact ⟨V,v,e.enlarge (by positivity)⟩

-- claim: S12-T5.6@2
/-- Theorem 5.6 on a fixed-ratio refinement path, with
the same explicit exterior and load compatibility as
in local_rate. The returned solution satisfies the actual
finite sums of (28), for any admissible symmetric rule. -/
theorem finite_rate {M₀ : ℝ} (hr : 0 ≤ R) (hp : 0 < δ₀)
    (hm : 0 < μ) (hl : μ ≤ lam) (hb : 0 ≤ B) (hM : 0 ≤ M)
    (he : 0 ≤ E) (ht : 0 < M₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {κ : Type*} [Fintype κ] {Z : κ → ι → ℝ} {ω : κ → ℝ≥0}
      {h : ι → ℝ} {Hmax δ : ℝ} {Ω : Set (ι → ℝ)} {ρ : ℝ → ℝ≥0}
      {U F F₀ : Displacement ι},
      Mesh h Hmax → δ = M₀*Hmax → (∀ x ∈ Ω, ‖x‖ ≤ R) → MeasurableSet Ω →
      0 < δ → δ ≤ δ₀ → Measurable ρ → normalized ι ρ → Rule ρ Z ω →
      (∀ j, ContDiff ℝ 4 (U j)) → (∀ j, Order4 (U j) B) → (∀ j, Order2 (U j) M) →
      LocalProblem Ω μ lam U F₀ → CompatibleLoads Ω δ E F F₀ →
      ∃ V, Solved (quadrature δ ρ Z ω) h Ω (bondScale ι μ) (lam-μ) U F V ∧
        (∀ i k, lattice h k ∈ Ω →
          -projectedSum (site δ Z) (mass δ ρ Z ω) h (bondScale ι μ) (lam-μ) V i
            (lattice h k) = F i (lattice h k)) ∧
        ErrorBound h Ω U V (C*(Hmax^2+δ^2)) := by
  obtain ⟨K,hk,st⟩ := finite_stability (ι := ι) hr hp hm ht
  let L := transferConstant ι R (δ₀/M₀) K M B (totalCoeff ι μ lam) E
  refine ⟨1+|L|,by positivity,?_⟩
  intro κ _ Z ω h Hmax δ Ω ρ U F F₀ m tie bounded ho hd cap hρ eq a d b b₂ pde load
  have le : Hmax ≤ δ₀/M₀ := (le_div_iff₀ ht).mpr (by rw [mul_comm,← tie];exact cap)
  have hp' : 0 ≤ δ₀/M₀ := by positivity
  have q := a.bonds hd hρ eq
  have j : ∀ i, Jet (U i) B := fun i => ⟨d i,b i⟩
  have r := smooth_rows m q (a.angular hd hρ eq) j hb
  obtain ⟨V,v⟩ := solve_lift m le hp' hr bounded q hd.le (bondScale_pos ι hm)
    (sub_nonneg.mpr hl) r F
  have sol : ∀ i k, lattice h k ∈ Ω →
      -projectedSum (site δ Z) (mass δ ρ Z ω) h (bondScale ι μ) (lam-μ) V i
        (lattice h k) = F i (lattice h k) := by
    unfold quadrature at q
    rw [projectedSum_eq q]
    exact v.equations
  have e := finite_solution_error m le hp' bounded ho hd hρ eq a d b hb b₂ hM v.exterior
    pde load he (st m tie bounded hd cap hρ eq a hl).1 hk.le sol
  exact ⟨V,v,sol,e.enlarge (by positivity)⟩

#print axioms nonlocal_rate
#print axioms local_rate
#print axioms finite_rate

end NonLocalLib.Application.S12.Interpolation
