module

public import NonLocalLib.Application.S12InterpolationPhysical
public import NonLocalLib.Application.S12InterpolationPV
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Bounded observation and uniform RK consistency

Leng et al., arXiv:2001.00649v2 (2020), Lemma 4.7
on pp. 16–19, with the bounded interior restriction and
zero extension used after (29). The printed unrestricted
all-lattice norm is outside this statement. Continuous
operators use the scaled density (2), normalized by (3).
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

def field4 (U : Displacement ι) (p : ι × ι × ι × ι × ι × (ι → ℝ)) :=
  family4 (U p.1) p.2

def norm4 (U : Displacement ι) := supAbs (field4 U)

theorem jets (d : ∀ j, ContDiff ℝ 4 (U j)) (b : BddAbove (magnitudes (field4 U))) :
    ∀ j, Jet (U j) (norm4 U) :=
  fun j => ⟨d j,fun i k l n x => majorant b (j,i,k,l,n,x)⟩

theorem jet_observed (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (q : SymmetricBonds ν δ) (a : Angular ν)
    (d : ∀ j, Jet (U j) B) (hb : 0 ≤ B) (α β : ℝ) :
    Integrable (squaredField h Ω (defect ν h α β U)) ∧
    gridNorm h Ω (defect ν h α β U) ≤
      (boxConstant ι R H₀*coeff ι α β)*B*Hmax^2 := by
  have hc := coeff_nonneg ι α β
  obtain ⟨fi,est⟩ := reconstruction_L2 (W := defect ν h α β U) m le hp bounded
    (fun i x _ => jet_consistency m q a d hb α β i x) (by positivity)
  exact ⟨fi,est.trans_eq (by ring)⟩

-- claim: S12-L4.7@2
/-- Interior-grid form of Lemma 4.7. The coefficients reduce
to (16,2) and (30,3) before the moment factors in dimensions
two and three. Only the supremum of fourth derivatives is
required to be finite. The principal value assertions
justify the original one-sided integrand in (1). -/
theorem interior_consistency [Nonempty ι] (m : Mesh h Hmax) (le : Hmax ≤ H₀)
    (hp : 0 ≤ H₀) (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (hd : 0 < δ) (hρ : Measurable ρ) (eq : normalized ι ρ)
    (d : ∀ j, ContDiff ℝ 4 (U j)) (b : BddAbove (magnitudes (field4 U)))
    (μ lam : ℝ) :
    let ν := model ι δ ρ
    let α := bondScale ι μ
    let β := lam - μ
    (∀ j, Principal ν (U j) ∧ Principal ν (RK h (U j))) ∧
    Integrable (squaredField h Ω (defect ν h α β U)) ∧
    gridNorm h Ω (defect ν h α β U) ≤
      (boxConstant ι R H₀*coeff ι α β)*norm4 U*Hmax^2 := by
  have q := model_bonds hd hρ eq
  have a := model_angular hd hρ eq
  have hb : 0 ≤ norm4 U := majorant_nonneg b
  exact ⟨fun j => rk_principal m q a (jets d b j) hb,
    jet_observed m le hp bounded q a (jets d b) hb _ _⟩

#print axioms interior_consistency

end NonLocalLib.Application.S12.Interpolation
