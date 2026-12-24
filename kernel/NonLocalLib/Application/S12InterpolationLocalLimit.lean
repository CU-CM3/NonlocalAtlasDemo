module

public import NonLocalLib.Application.S12InterpolationNavier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Continuous collocation and the local differential equation

Leng et al., arXiv:2001.00649v2 (2020), Lemma 4.9, p. 20.
This is the bounded interior observation version, with
interior samples extended by zero before reconstruction.
The pointwise estimate holds throughout space.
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

variable {δ R H₀ : ℝ} {ρ : ℝ → ℝ≥0} {Ω : Set (ι → ℝ)} {U : Displacement ι}

def localDefect (ν : Measure (ι → ℝ)) (h : ι → ℝ) (μ lam : ℝ) (U : Displacement ι) :=
  projectedOp ν h (bondScale ι μ) (lam-μ) U - navier μ lam U

theorem observed_limit (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (q : SymmetricBonds ν δ) (a : Angular ν)
    (d : ∀ j, Jet (U j) B) (hb : 0 ≤ B) (μ lam : ℝ) :
    Integrable (squaredField h Ω (localDefect ν h μ lam U)) ∧
    gridNorm h Ω (localDefect ν h μ lam U) ≤
      (boxConstant ι R H₀*totalCoeff ι μ lam)*B*(Hmax^2+δ^2) := by
  have hc := totalCoeff_nonneg ι μ lam
  obtain ⟨fi,est⟩ := reconstruction_L2 (W := localDefect ν h μ lam U) m le hp bounded
    (fun i x _ => collocation_local m q a d hb μ lam i x) (by positivity)
  exact ⟨fi,est.trans_eq (by ring)⟩

-- claim: S12-L4.9@2
/-- Interior-grid form of Lemma 4.9. We allow an arbitrary
bounded observation set inside the fixed radius R and any
positive Cartesian spacings below a fixed cap H₀. -/
theorem interior_local_limit [Nonempty ι] (m : Mesh h Hmax) (le : Hmax ≤ H₀)
    (hp : 0 ≤ H₀) (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (hd : 0 < δ) (hρ : Measurable ρ) (eq : normalized ι ρ)
    (d : ∀ j, ContDiff ℝ 4 (U j)) (b : BddAbove (magnitudes (field4 U)))
    (μ lam : ℝ) :
    let W := localDefect (model ι δ ρ) h μ lam U
    (∀ i x, |W i x| ≤ totalCoeff ι μ lam * norm4 U * (Hmax^2 + δ^2)) ∧
    Integrable (squaredField h Ω W) ∧
    gridNorm h Ω W ≤
      (boxConstant ι R H₀*totalCoeff ι μ lam)*norm4 U*(Hmax^2+δ^2) := by
  have q := model_bonds hd hρ eq
  have a := model_angular hd hρ eq
  have hb : 0 ≤ norm4 U := majorant_nonneg b
  exact ⟨collocation_local m q a (jets d b) hb μ lam,
    observed_limit m le hp bounded q a (jets d b) hb μ lam⟩

#print axioms interior_local_limit

end NonLocalLib.Application.S12.Interpolation
