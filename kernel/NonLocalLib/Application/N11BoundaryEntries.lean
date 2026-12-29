module
public import NonLocalLib.Application.N11Boundary
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N11 · Recovering every stiffness entry of the zero-exterior problem
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical.Triangulation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing
open scoped ContDiff
variable {d : ℕ} {x y : Space d} {t : ℝ}
variable {ι σ : Type*} [Fintype σ] {s C hmin h : ℝ} {φ : ι → Space d → ℝ}
    (m : Triangulation φ (2*s) C hmin h)
    {P : ∀ i, Faces (m.T i) σ} (M : Interfaces P)

def normalizer (d : ℕ) (s : ℝ) : ℝ :=
  (2:ℝ)^(2*s) * s * Real.Gamma (s+(d:ℝ)/2) /
    (Real.pi^((d:ℝ)/2) * Real.Gamma (1-s))

theorem normalizer_pos (hp : 0 < s) (hl : s < 1) : 0 < normalizer d s := by
  have h₁ := Real.Gamma_pos_of_pos (by positivity : 0 < s+(d:ℝ)/2)
  have h₂ := Real.Gamma_pos_of_pos (by linarith : 0 < 1-s)
  unfold normalizer
  positivity

def paperEntry (i j : ι) :=
  normalizer d s / 2 * (∫ x in m.body, ∫ y in m.body, mixed (2*s) (φ i) (φ j) (x,y)) +
  normalizer d s / (2*s) * ∫ x in m.body, φ i x * φ j x * m.flux M x

variable [NeZero d] [Fintype ι]

omit [Fintype σ] in
include m in
theorem finite_mixed (hp : 0 < s) (hl : s < 1) (i j : ι) :
    Integrable (mixed (2*s) (φ i) (φ j)) (volume.prod volume) :=
  mixed_integrable (m.measurable i) (m.measurable j)
    (m.mesh.diagonal (by positivity) (by linarith) i).1
    (m.mesh.diagonal (by positivity) (by linarith) j).1

theorem finite_boundary (hp : 0 < s) (hl : s < 1) (i j : ι) :
    IntegrableOn (fun x => φ i x * φ j x * m.flux M x) m.body volume := by
  have hi := (m.finite_mixed hp hl i j).integrableOn (s:=m.body ×ˢ m.bodyᶜ)
  rw [IntegrableOn,← Measure.prod_restrict] at hi
  refine (hi.integral_prod_left.const_mul (2*s)).congr ?_
  filter_upwards [m.boundary_flux M (by positivity) (by linarith)] with x hx
  change (2*s) * (∫ y in m.bodyᶜ, mixed (2*s) (φ i) (φ j) (x,y)) =
    φ i x * φ j x * m.flux M x
  rw [hx,mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  apply setIntegral_congr_fun m.body_measurable.compl
  intro y hy
  simp [mixed,m.outside i y hy,m.outside j y hy,div_eq_mul_inv]

-- claim: N11-t5@1
/-- The coefficient in front of the inward-normal term is the
normalizing constant divided by 2s. The whole-space coefficient is
half that constant. Boundary nodes need only vanish for s ≥ 1/2. -/
theorem original_entry (hp : 0 < s) (hl : s < 1) (i j : ι) :
    m.paperEntry M i j = entry (2*s) (normalizer d s/2) φ i j := by
  have he := boundary_reduction (c:=normalizer d s/2) m.body_measurable hp
    (m.outside i) (m.outside j) (m.finite_mixed hp hl i j)
    (m.flux M) (m.boundary_flux M (by positivity) (by linarith))
  rw [entry,he,paperEntry]
  ring

#print axioms normalizer_pos
#print axioms finite_mixed
#print axioms finite_boundary
#print axioms original_entry

end NonLocalLib.Application.N11.Critical.Triangulation
