module

public import NonLocalLib.Application.S12InterpolationNormTransfer
public import NonLocalLib.Application.S12NormEquivalence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Uniform stability for continuous and finite collocation

Leng et al., arXiv:2001.00649v2 (2020), Theorems 4.1
and 5.1. The continuous family has a fixed mesh cap H₀.
For the finite family it follows from δ = M₀ Hmax ≤ δ₀.
The proof works in physical space by translated spline
correlations and skew symmetry of the two gradient rows.
All constants are chosen before the mesh and horizon.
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

theorem comparison_exists (ι : Type*) [DecidableEq ι] [Fintype ι] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ Comparison ι c C := by
  obtain ⟨c,C,hc,hC,a⟩ := grid_equivalence ι
  refine ⟨c,C,hc,hC,?_⟩
  intro h Hmax R Ω m bounded S g U
  simpa only [siteSquare_finset] using a m bounded S g U

theorem trial_principal (m : Mesh h Hmax) (q : SymmetricBonds ν δ)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (z : InteriorArray h Ω U) (j : ι) :
    Principal ν (RK h (U j)) := by
  let W : Displacement ι := fun _ => U j
  have zw : InteriorArray h Ω W := fun _ => z j
  have w := array_rows m q.toMoment bounded zw
  exact principal q (RK_measurable h (U j)) w.inner w.pair

theorem bondScale_pos (ι : Type*) [Fintype ι] {μ : ℝ} (hm : 0 < μ) :
    0 < bondScale ι μ := by
  have p := dim_nonneg ι
  unfold bondScale
  positivity

variable [Nonempty ι]

-- claim: S12-T4.1@2
/-- Theorem 4.1 with a fixed upper bound on the side lengths.
Stability uses the norm in (29) on the interior residual and
the full L² norm of the reconstructed trial field. For every
trial component the one-sided bond integral exists in the
symmetric principal-value sense. -/
theorem continuous_stability {μ : ℝ} (hr : 0 ≤ R) (hp : 0 ≤ H₀)
    (δ₀ : ℝ) (hm : 0 < μ) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {h : ι → ℝ} {Hmax δ lam : ℝ} {Ω : Set (ι → ℝ)} {ρ : ℝ → ℝ≥0},
      Mesh h Hmax → Hmax ≤ H₀ → (∀ x ∈ Ω, ‖x‖ ≤ R) →
      0 < δ → δ ≤ δ₀ → Measurable ρ → normalized ι ρ → μ ≤ lam →
      Stability (model ι δ ρ) h Ω (bondScale ι μ) (lam-μ) K ∧
      ∀ U, InteriorArray h Ω U → ∀ j, Principal (model ι δ ρ) (RK h (U j)) := by
  obtain ⟨c,C,hc,hC,n⟩ := comparison_exists ι
  refine ⟨inverseConstant ι R H₀ δ₀ (bondScale ι μ) c C,ratio_pos _ _ _ _,?_⟩
  intro h Hmax δ lam Ω ρ m le bounded hd cap hρ eq hl
  have q := model_bonds hd hρ eq
  exact ⟨stability_from_comparison hc hC n m le hp hr bounded q hd.le cap
    (bondScale_pos ι hm) (sub_nonneg.mpr hl), fun _ z => trial_principal m q bounded z⟩

-- claim: S12-T5.1@2
/-- Theorem 5.1 for a positive unit stencil invariant under
independent coordinate reflections, with (13) and (22). The
stability estimate is given both for the atomic measure and
for the finite sums in the collocation scheme (28). -/
theorem finite_stability {μ M₀ : ℝ} (hr : 0 ≤ R) (hp : 0 < δ₀)
    (hm : 0 < μ) (hM : 0 < M₀) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {κ : Type*} [Fintype κ] {Z : κ → ι → ℝ} {ω : κ → ℝ≥0}
      {h : ι → ℝ} {Hmax δ lam : ℝ} {Ω : Set (ι → ℝ)} {ρ : ℝ → ℝ≥0},
      Mesh h Hmax → δ = M₀*Hmax → (∀ x ∈ Ω, ‖x‖ ≤ R) →
      0 < δ → δ ≤ δ₀ → Measurable ρ → normalized ι ρ → Rule ρ Z ω → μ ≤ lam →
      Stability (quadrature δ ρ Z ω) h Ω (bondScale ι μ) (lam-μ) K ∧
      ∀ U, InteriorArray h Ω U →
      gridNorm h Ω U ≤ K * gridNorm h Ω
        (-projectedSum (site δ Z) (mass δ ρ Z ω) h (bondScale ι μ) (lam-μ) U) := by
  obtain ⟨c,C,hc,hC,n⟩ := comparison_exists ι
  refine ⟨inverseConstant ι R (δ₀/M₀) δ₀ (bondScale ι μ) c C,ratio_pos _ _ _ _,?_⟩
  intro κ _ Z ω h Hmax δ lam Ω ρ m tie bounded hd cap hρ eq a hl
  have q := a.bonds hd hρ eq
  have le : Hmax ≤ δ₀/M₀ := (le_div_iff₀ hM).mpr (by rw [mul_comm,← tie];exact cap)
  have st := stability_from_comparison hc hC n m le (by positivity) hr bounded q hd.le
    cap (bondScale_pos ι hm) (sub_nonneg.mpr hl)
  refine ⟨st,?_⟩
  intro U z
  unfold quadrature at q
  rw [projectedSum_eq q]
  exact st U z

#print axioms continuous_stability
#print axioms finite_stability

end NonLocalLib.Application.S12.Interpolation
