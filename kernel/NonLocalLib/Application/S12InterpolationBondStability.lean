module

public import NonLocalLib.Application.S12InterpolationResponse
public import NonLocalLib.Application.S12InterpolationCovariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Horizon-uniform coercivity of the bond matrix

Integrating the directional loss against the bond measure
recovers the squared coefficient norm. This argument uses
no fourth-order isotropy or frequency restrictions.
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

omit [DecidableEq ι] in
theorem work_integral (r : Rows ν h U) (x : ι → ℝ) :
    Integrable (rowWork U h x) ν ∧
    (∫ s, rowWork U h x s ∂ν) = ∑ i, U i x * (-bonds ν (project h U) i x) := by
  let g (i : ι) (s : ι → ℝ) := U i x * (-(∑ j, pairRow i j (RK h (U j)) x s))
  have b (i j : ι) (_ : j ∈ Finset.univ) := r.pair i j x
  have a (i : ι) (_ : i ∈ Finset.univ) : Integrable (g i) ν :=
    (integrable_finsetSum _ (b i)).neg.const_mul _
  refine ⟨integrable_finsetSum _ a,?_⟩
  unfold rowWork
  rw [integral_finsetSum _ a]
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw [integral_const_mul,integral_neg,integral_finsetSum _ (b i)]
  rfl

omit [DecidableEq ι] in
theorem total_work_integral (r : Rows ν h U) (S : Finset (ι → ℤ)) :
    Integrable (bondWork U h S) ν ∧
    (∫ s, bondWork U h S s ∂ν) = siteProduct h S U (-bonds ν (project h U)) := by
  have i (k : S) (_ : k ∈ Finset.univ) := (work_integral r (lattice h k)).1
  refine ⟨integrable_finsetSum _ i,?_⟩
  unfold bondWork
  rw [integral_finsetSum _ i]
  exact Finset.sum_congr rfl fun k _ => (work_integral r _).2

theorem bond_stability (m : Mesh h Hmax) (le : Hmax ≤ H₀) (hp : 0 ≤ H₀)
    (hr : 0 ≤ R) (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (q : SymmetricBonds ν δ) (cap : δ ≤ δ₀)
    (a : SiteSet h Ω S) (z : InteriorArray h Ω U) :
    (1/3:ℝ)^Fintype.card ι * siteSquare h S U ≤
      chainConstant ι R H₀ δ₀ * siteProduct h S U (-bonds ν (project h U)) := by
  have r := array_rows m q.toMoment bounded z
  obtain ⟨si,se⟩ := samples_moment q h S U
  obtain ⟨bi,be⟩ := total_work_integral r S
  rw [← se,← be,← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae (si.const_mul _) (bi.const_mul _)
  filter_upwards [q.near] with s hs
  exact directional_floor m le hp hr bounded a z s (hs.trans cap)

#print axioms bond_stability

end NonLocalLib.Application.S12.Interpolation
