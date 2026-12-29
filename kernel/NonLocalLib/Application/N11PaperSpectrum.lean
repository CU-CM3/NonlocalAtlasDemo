module
public import NonLocalLib.Application.N11BoundaryEntries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N11 · Both spectral intervals for the matrix assembled with the boundary integral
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

variable [Fintype ι]

def paperMatrix : Module.End ℝ (Coeff ι) where
  toFun a := WithLp.toLp 2 (fun i => ∑ j, m.paperEntry M i j * a j)
  map_add' a b := by
    ext i
    simp only [PiLp.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' r a := by
    ext i
    simp only [PiLp.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

def paperRoot : Module.End ℝ (Coeff ι) where
  toFun a := WithLp.toLp 2 (fun i => a i / Real.sqrt (m.paperEntry M i i))
  map_add' a b := by
    ext i
    simp only [PiLp.add_apply,add_div]
  map_smul' r a := by
    ext i
    simp only [PiLp.smul_apply,RingHom.id_apply,smul_eq_mul,mul_div_assoc]

def paperScaled := (m.paperRoot M).comp ((m.paperMatrix M).comp (m.paperRoot M))

variable [NeZero d]

theorem identify (hp : 0 < s) (hl : s < 1) :
    m.paperMatrix M = stiffness (2*s) (normalizer d s/2) φ ∧
    m.paperRoot M = inverseRoot (2*s) (normalizer d s/2) φ := by
  constructor
  · apply LinearMap.ext
    intro v
    change WithLp.toLp 2 (fun i => ∑ j, m.paperEntry M i j * v j) = _
    simp_rw [m.original_entry M hp hl]
    rfl
  apply LinearMap.ext
  intro v
  change WithLp.toLp 2 (fun i => v i / Real.sqrt (m.paperEntry M i i)) = _
  simp_rw [m.original_entry M hp hl]
  rfl

-- claim: N11-t5@1
/-- The two spectral bounds in Theorem 5, using the setup on pages
6–7. The mesh data include local comparability at a free vertex,
supporting faces and identification of common faces. Constants
depend on dimension, order and mesh quality only. This statement
does not include two-sided condition-number asymptotics. -/
theorem paper_spectra [Nonempty ι] (hp : 0 < s) (hs : 2*s < d) (hl : s < 1) :
    let c := normalizer d s / 2
    let b := volumeFactor d C
    let A := supportFactor d C
    let a := 1-2*s/d
    let U := capCost d (2*s) A 1
    let V := meshCost d (2*s)
    let N := (Fintype.card ι:ℝ)^(-(2*s/d))
    0 < c ∧ 0 < b ∧ 0 < U ∧ 0 < V ∧
    (∀ i, 0 < m.paperEntry M i i) ∧
    spectrum ℝ (m.paperMatrix M) ⊆ Icc
      ((c*b^a/V)*N*hmin^((d:ℝ)-2*s)) ((c*(2*((d:ℝ)+1))*U)*h^((d:ℝ)-2*s)) ∧
    spectrum ℝ (m.paperScaled M) ⊆ Icc
      (b^a/(U*V)*N) (2*((d:ℝ)+1)) := by
  have hpos : 0 < normalizer d s / 2 := half_pos (normalizer_pos hp hl)
  obtain ⟨hu,hv,hp₁,hp₂⟩ := m.p1_spectra hp hs hl hpos
  obtain ⟨he,hr⟩ := m.identify M hp hl
  refine ⟨hpos,m.mesh.pos,hu,hv,fun i => ?_,?_,?_⟩
  · rw [m.original_entry M hp hl]
    exact m.mesh.entries_positive (by positivity) hs (by linarith) hpos i
  · rw [he]
    exact hp₁
  rw [paperScaled,he,hr]
  exact hp₂

#print axioms identify
#print axioms paper_spectra

end NonLocalLib.Application.N11.Critical.Triangulation
