module

public import NonLocalLib.Application.S12InterpolationRestore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Local-limit rates for a fixed smooth extension near Ω

Leng et al., arXiv:2001.00649v2 (2020), Theorems 4.10
and 5.6, with explicit exterior-data and load compatibility.
The neighbourhood of Ω uses the max norm, and the radius
exceeds the reach of two RK projections and two physical
horizon steps. Derivative bounds follow by localization.
The constant is uniform over meshes, horizons, normalized
kernels, admissible rules and loads in the stated families.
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

open Metric
open scoped NNReal

variable [Nonempty ι] {μ lam ε : ℝ} {F₀ : Displacement ι}

-- claim: S12-T4.10@2
/-- Theorem 4.10 with the exterior grid values prescribed
by a fixed extension U, C⁴ on the open max-norm ε-neighbourhood
of Ω. The interior load may differ from the local Navier
load by E δ². The unique coefficient solution of (27)
has reconstructed L²(Ω) error bounded by C (Hmax² + δ²),
with independent mesh and horizon refinement. -/
theorem local_limit_rate (hr : 0 ≤ R) (hp : 0 ≤ H₀) (h₀ : 0 < δ₀)
    (hm : 0 < μ) (hl : μ ≤ lam) (he : 0 ≤ E)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (ho : MeasurableSet Ω)
    (reach : 2*δ₀+4*H₀ < ε)
    (d : ∀ j, ContDiffOn ℝ 4 (U j) (thickening ε Ω))
    (pde : LocalProblem Ω μ lam U F₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {h : ι → ℝ} {Hmax δ : ℝ} {ρ : ℝ → ℝ≥0} {F : Displacement ι},
      Mesh h Hmax → Hmax ≤ H₀ → 0 < δ → δ ≤ δ₀ →
      Measurable ρ → normalized ι ρ → CompatibleLoads Ω δ E F F₀ →
      ∃ V, Solved (model ι δ ρ) h Ω (bondScale ι μ) (lam-μ) U F V ∧
        ErrorBound h Ω U V (C*(Hmax^2+δ^2)) := by
  obtain ⟨r,lo,hi⟩ := exists_between reach
  have pr : 0 < r := lt_trans (by positivity) lo
  obtain ⟨W,e,c,z⟩ := smooth_cutoff bounded pr hi d
  obtain ⟨B,M,hb,hM,b,b₂⟩ := cutoff_bounds c z (add_nonneg hr (pr.trans hi).le)
  obtain ⟨C,hc,st⟩ := local_rate (ι := ι) hr hp δ₀ hm hl hb hM he
  refine ⟨C,hc,?_⟩
  intro h Hmax δ ρ F m le hd cap hρ eq load
  obtain ⟨V,s,err⟩ := st m le bounded ho hd cap hρ eq c b b₂
    (local_equation_on pr e pde) load
  exact restore_exterior m le hp hr bounded ho (model_bonds hd hρ eq) hd.le
    (bondScale_pos ι hm) (sub_nonneg.mpr hl) (by linarith only [cap,lo]) e s err

-- claim: S12-T5.6@2
/-- Theorem 5.6 for (28), with the same explicitly prescribed
extension and load compatibility. The fixed ratio M₀ = δ/Hmax
gives Hmax ≤ δ₀/M₀. Every admissible finite rule gives a unique
coefficient solution, satisfying the displayed finite-sum
equations and the same uniform reconstructed L²(Ω) rate. -/
theorem finite_limit_rate {M₀ : ℝ} (hr : 0 ≤ R) (h₀ : 0 < δ₀)
    (hm : 0 < μ) (hl : μ ≤ lam) (he : 0 ≤ E) (ht : 0 < M₀)
    (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R) (ho : MeasurableSet Ω)
    (reach : 2*δ₀+4*(δ₀/M₀) < ε)
    (d : ∀ j, ContDiffOn ℝ 4 (U j) (thickening ε Ω))
    (pde : LocalProblem Ω μ lam U F₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {κ : Type*} [Fintype κ] {Z : κ → ι → ℝ} {ω : κ → ℝ≥0}
      {h : ι → ℝ} {Hmax δ : ℝ} {ρ : ℝ → ℝ≥0} {F : Displacement ι},
      Mesh h Hmax → δ = M₀*Hmax → 0 < δ → δ ≤ δ₀ →
      Measurable ρ → normalized ι ρ → Rule ρ Z ω → CompatibleLoads Ω δ E F F₀ →
      ∃ V, Solved (quadrature δ ρ Z ω) h Ω (bondScale ι μ) (lam-μ) U F V ∧
        (∀ i k, lattice h k ∈ Ω →
          -projectedSum (site δ Z) (mass δ ρ Z ω) h (bondScale ι μ) (lam-μ) V i
            (lattice h k) = F i (lattice h k)) ∧
        ErrorBound h Ω U V (C*(Hmax^2+δ^2)) := by
  obtain ⟨r,lo,hi⟩ := exists_between reach
  have pr : 0 < r := lt_trans (by positivity) lo
  obtain ⟨W,e,c,z⟩ := smooth_cutoff bounded pr hi d
  obtain ⟨B,M,hb,hM,b,b₂⟩ := cutoff_bounds c z (add_nonneg hr (pr.trans hi).le)
  obtain ⟨C,hc,st⟩ := finite_rate (ι := ι) hr h₀ hm hl hb hM he ht
  refine ⟨C,hc,?_⟩
  intro κ _ Z ω h Hmax δ ρ F m tie hd cap hρ eq a load
  obtain ⟨V,s,_,err⟩ := st m tie bounded ho hd cap hρ eq a c b b₂
    (local_equation_on pr e pde) load
  have le : Hmax ≤ δ₀/M₀ := (le_div_iff₀ ht).mpr (by rw [mul_comm,← tie];exact cap)
  have q := a.bonds hd hρ eq
  obtain ⟨Y,v,t⟩ := restore_exterior m le (by positivity) hr bounded ho q hd.le
    (bondScale_pos ι hm) (sub_nonneg.mpr hl) (by linarith only [cap,lo]) e s err
  refine ⟨Y,v,?_,t⟩
  unfold quadrature at q
  rw [projectedSum_eq q]
  exact v.equations

#print axioms local_limit_rate
#print axioms finite_limit_rate

end NonLocalLib.Application.S12.Interpolation
