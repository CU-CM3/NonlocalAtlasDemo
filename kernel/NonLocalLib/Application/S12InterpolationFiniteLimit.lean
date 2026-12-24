module

public import NonLocalLib.Application.S12InterpolationFinite
public import NonLocalLib.Application.S12InterpolationLocalLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Consistency of finite quadrature for peridynamic elasticity

Leng et al., arXiv:2001.00649v2 (2020), Lemmas 5.4
and 5.5 on pp. 25–28. The meaning of symmetry is made
explicit in Rule.signs. The normalized stencil is fixed
when scaling to the physical horizon. Both sides of
Lemma 5.5 act on the same smooth test displacement,
as in its proof on p. 28.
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

variable [Nonempty ι] {κ : Type*} [Fintype κ] {Z : κ → ι → ℝ} {ω : κ → ℝ≥0}
variable {δ R H₀ : ℝ} {ρ : ℝ → ℝ≥0} {Ω : Set (ι → ℝ)} {U : Displacement ι}

theorem finite_error (hd : 0 < δ) (hρ : Measurable ρ) (eq : normalized ι ρ)
    (a : Rule ρ Z ω) (d : ∀ j, Jet (U j) B) (hb : 0 ≤ B)
    (μ lam : ℝ) (i : ι) (x : ι → ℝ) :
    |sumOp (site δ Z) (mass δ ρ Z ω) (bondScale ι μ) (lam-μ) U i x -
      exactOp (model ι δ ρ) (bondScale ι μ) (lam-μ) U i x| ≤
      (2*localCoeff ι μ lam)*B*δ^2 := by
  have q := a.bonds hd hρ eq
  unfold quadrature at q
  rw [sumOp_eq q]
  refine (abs_sub_le _ (navier μ lam U i x) _).trans ?_
  rw [abs_sub_comm (navier μ lam U i x)]
  exact (add_le_add (exact_local q (a.angular hd hρ eq) d hb μ lam i x)
    (exact_local (model_bonds hd hρ eq) (model_angular hd hρ eq) d hb μ lam i x)).trans_eq
      (by ring)

-- claim: S12-L5.4@2
/-- Lemma 5.4 for positive quadrature invariant under
independent coordinate reflections, satisfying (13) and (22).
The conclusion is pointwise. No global bound on first,
second or third derivatives enters the statement. -/
theorem finite_consistency (hd : 0 < δ) (hρ : Measurable ρ) (eq : normalized ι ρ)
    (a : Rule ρ Z ω) (d : ∀ j, ContDiff ℝ 4 (U j))
    (b : BddAbove (magnitudes (field4 U))) (μ lam : ℝ) :
    (∀ j, Principal (model ι δ ρ) (U j)) ∧
    ∀ i x, |sumOp (site δ Z) (mass δ ρ Z ω) (bondScale ι μ) (lam-μ) U i x -
      exactOp (model ι δ ρ) (bondScale ι μ) (lam-μ) U i x| ≤
      (2*localCoeff ι μ lam)*norm4 U*δ^2 := by
  have hb : 0 ≤ norm4 U := majorant_nonneg b
  have q := model_bonds hd hρ eq
  have g := model_angular hd hρ eq
  refine ⟨?_,finite_error hd hρ eq a (jets d b) hb μ lam⟩
  intro j
  exact principal q (d j).continuous.measurable (q.grad_integrable (d j) (by norm_num))
    (fun i k x => (pair_local q g (jets d b j) hb i k x).1)

/-- Patch test (21), valid whenever all fourth partial
derivatives vanish, including for cubic displacements. -/
theorem finite_exact (hd : 0 < δ) (hρ : Measurable ρ) (eq : normalized ι ρ)
    (a : Rule ρ Z ω) (d : ∀ j, Jet (U j) 0) (μ lam : ℝ) :
    sumOp (site δ Z) (mass δ ρ Z ω) (bondScale ι μ) (lam-μ) U =
      exactOp (model ι δ ρ) (bondScale ι μ) (lam-μ) U := by
  funext i x
  have e := finite_error hd hρ eq a d le_rfl μ lam i x
  simpa [sub_eq_zero] using e

-- claim: S12-L5.5@2
/-- Lemma 5.5 with interior restriction and zero extension
as after (29), for the same weighted coordinate symmetry
as finite_consistency. Both displacement and dilatation
are interpolated. The estimate holds independently of
any fixed ratio between mesh width and horizon. -/
theorem finite_local_limit (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (hd : 0 < δ) (hρ : Measurable ρ) (eq : normalized ι ρ)
    (a : Rule ρ Z ω) (d : ∀ j, ContDiff ℝ 4 (U j))
    (b : BddAbove (magnitudes (field4 U))) (μ lam : ℝ) :
    let W := projectedSum (site δ Z) (mass δ ρ Z ω) h (bondScale ι μ) (lam-μ) U -
      navier μ lam U
    (∀ i x, |W i x| ≤ totalCoeff ι μ lam * norm4 U * (Hmax^2 + δ^2)) ∧
    Integrable (squaredField h Ω W) ∧
    gridNorm h Ω W ≤
      (boxConstant ι R H₀*totalCoeff ι μ lam)*norm4 U*(Hmax^2+δ^2) := by
  have q := a.bonds hd hρ eq
  have g := a.angular hd hρ eq
  have hb : 0 ≤ norm4 U := majorant_nonneg b
  unfold quadrature at q
  rw [projectedSum_eq q]
  exact ⟨collocation_local m q g (jets d b) hb μ lam,
    observed_limit m le hp bounded q g (jets d b) hb μ lam⟩

#print axioms finite_consistency
#print axioms finite_local_limit
#print axioms finite_exact

end NonLocalLib.Application.S12.Interpolation
