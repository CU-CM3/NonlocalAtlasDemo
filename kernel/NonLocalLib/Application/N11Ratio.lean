module
public import NonLocalLib.Application.N11UniformSpectrum
public import NonLocalLib.Kernel.PlaneMesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N11 · Diagonal similarity and spectral ratio upper estimates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical.Triangulation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing
open scoped ContDiff
variable {d : ℕ} {x y : Space d} {t : ℝ}

variable [NeZero d] {s C : ℝ}

section
variable {ι σ : Type*} [Fintype ι] [Nonempty ι] [Fintype σ]
    {hmin h : ℝ} {φ : ι → Space d → ℝ}
    (m : Triangulation φ (2*s) C hmin h)
    {P : ∀ i, Faces (m.T i) σ} (M : Interfaces P)

/-- Row scaling by the actual diagonal of the assembled matrix. -/
def rowScaled : Module.End ℝ (Coeff ι) :=
  (m.paperRoot M).comp ((m.paperRoot M).comp (m.paperMatrix M))

theorem row_formula (hp : 0 < s) (hs : 2*s < d) (hl : s < 1) (v : Coeff ι) (i : ι) :
    m.rowScaled M v i = (∑ j, m.paperEntry M i j * v j) / m.paperEntry M i i := by
  have hi := (m.paper_spectra M hp hs hl).2.2.2.2.1 i
  change ((∑ j, m.paperEntry M i j * v j) / Real.sqrt (m.paperEntry M i i)) /
    Real.sqrt (m.paperEntry M i i) = _
  rw [div_div,← sq,Real.sq_sqrt hi.le]

/-- Similarity by the inverse square root is valid also at eigenvalue
zero. No normality assumption on the row-scaled operator is used. -/
theorem row_spectrum (hp : 0 < s) (hs : 2*s < d) (hl : s < 1) :
    spectrum ℝ (m.rowScaled M) = spectrum ℝ (m.paperScaled M) := by
  have hi := (m.paper_spectra M hp hs hl).2.2.2.2.1
  have hu : IsUnit (m.paperRoot M) := by
    rw [LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    ext i
    have hz := congrArg (fun a : Coeff ι => a i) hv
    change v i / Real.sqrt (m.paperEntry M i i) = 0 at hz
    exact (div_eq_zero_iff.mp hz).resolve_right (Real.sqrt_pos.mpr (hi i)).ne'
  let U := hu.unit
  have he : m.rowScaled M = (U : Module.End ℝ (Coeff ι)) * m.paperScaled M *
      (↑U⁻¹ : Module.End ℝ (Coeff ι)) := by
    change (U : Module.End ℝ (Coeff ι)) * (↑U * m.paperMatrix M) =
      ↑U * (↑U * (m.paperMatrix M * ↑U)) * (↑U⁻¹ : Module.End ℝ (Coeff ι))
    simp only [mul_assoc,Units.mul_inv,mul_one]
  rw [he,spectrum.units_conjugate]

end

/-- The supremum of ratios of real spectral values. For a positive
finite spectrum this is the ratio of its largest and smallest values. -/
def spectralRatio {V : Type*} [AddCommGroup V] [Module ℝ V] (A : Module.End ℝ V) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ spectrum ℝ A, ∃ y ∈ spectrum ℝ A, r = x / y}

theorem bound_ratio {V : Type*} [AddCommGroup V] [Module ℝ V] (A : Module.End ℝ V)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (H : spectrum ℝ A ⊆ Icc a b) :
    spectralRatio A ≤ b/a := by
  let S := {r : ℝ | ∃ x ∈ spectrum ℝ A, ∃ y ∈ spectrum ℝ A, r = x / y}
  change sSup S ≤ _
  by_cases hs : S.Nonempty
  · apply csSup_le hs
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact div_le_div₀ hb.le (H hx).2 ha (H hy).1
  rw [Set.not_nonempty_iff_eq_empty.mp hs,Real.sSup_empty]
  exact div_nonneg hb.le ha.le

-- claim: N11-t5@1
/-- Upper inequalities in the scales of (25) and (26), arXiv v1,
p. 14. A single constant works across the mesh family. The second
bound concerns left scaling. The ratios are spectral and the estimates
do not assert matching lower growth rates or singular value bounds. -/
theorem uniform_ratio_upper (hp : 0 < s) (hs : 2*s < d) (hl : s < 1) (hC : 1 ≤ C) :
    ∃ B > (0:ℝ), ∀ (ι σ : Type) [Fintype ι] [Nonempty ι] [Fintype σ]
      [LinearOrder σ] (hmin h : ℝ) (φ : ι → Space d → ℝ)
      (m : Triangulation φ (2*s) C hmin h)
      (W : ∀ i, Walls (m.T i) σ) (em : Walls.Matching W),
      let N := (Fintype.card ι:ℝ)^(2*s/d)
      spectralRatio (m.paperMatrix em.interfaces) ≤ B*(h/hmin)^((d:ℝ)-2*s)*N ∧
      spectralRatio (m.rowScaled em.interfaces) ≤ B*N := by
  obtain ⟨c,hc,B,hB,H⟩ := uniform_intervals hp hs hl hC
  refine ⟨B/c,div_pos hB hc,?_⟩
  intro ι σ _ _ _ _ hmin h φ m W em N
  obtain ⟨h₁,h₂⟩ := H ι σ hmin h φ m W em
  have hx := m.first
  have hh := hx.trans_le ((m.bounds (m.select (Classical.arbitrary ι))).1.trans
    (m.bounds _).2)
  have hn : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have hr := m.row_spectrum em.interfaces hp hs hl
  rw [← hr] at h₂
  constructor
  · refine (bound_ratio _ (by positivity) (by positivity) h₁).trans_eq ?_
    unfold N
    rw [Real.div_rpow hh.le hx.le,Real.rpow_neg hn.le]
    field_simp
  refine (bound_ratio _ (by positivity) hB h₂).trans_eq ?_
  unfold N
  rw [Real.rpow_neg hn.le]
  field_simp

#print axioms row_formula
#print axioms row_spectrum
#print axioms bound_ratio
#print axioms uniform_ratio_upper

end NonLocalLib.Application.N11.Critical.Triangulation
