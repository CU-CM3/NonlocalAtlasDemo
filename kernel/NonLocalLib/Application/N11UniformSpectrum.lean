module
public import NonLocalLib.Application.N11PaperSpectrum
public import NonLocalLib.Kernel.PlaneMesh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N11 · Uniform constants for both intervals across a mesh family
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

-- claim: N11-t5@1
/-- Single lower and upper constants chosen before all mesh parameters,
including the size of the free vertex set. The two matrices are
assembled from the inward face integral and its own diagonal. The
hypotheses include the local size comparability in the mesh setup. -/
theorem uniform_intervals (hp : 0 < s) (hs : 2*s < d) (hl : s < 1) (hC : 1 ≤ C) :
    ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∀ (ι σ : Type) [Fintype ι] [Nonempty ι] [Fintype σ]
      [LinearOrder σ] (hmin h : ℝ) (φ : ι → Space d → ℝ)
      (m : Triangulation φ (2*s) C hmin h)
      (W : ∀ i, Walls (m.T i) σ) (em : Walls.Matching W),
      let N := (Fintype.card ι:ℝ)^(-(2*s/d))
      spectrum ℝ (m.paperMatrix em.interfaces) ⊆ Icc
        (c*N*hmin^((d:ℝ)-2*s)) (B*h^((d:ℝ)-2*s)) ∧
      spectrum ℝ (m.paperScaled em.interfaces) ⊆ Icc (c*N) B := by
  let u := normalizer d s/2
  let b := volumeFactor d C
  let a := 1-2*s/d
  let U := capCost d (2*s) (supportFactor d C) 1
  let V := meshCost d (2*s)
  let r := 2*((d:ℝ)+1)
  have hu : 0 < u := half_pos (normalizer_pos hp hl)
  have hb : 0 < b := mul_pos (pow_pos (one_div_pos.mpr (zero_lt_one.trans_le hC)) _) (ball_pos d)
  have hU : 0 < U := cap_pos ..
  have hV : 0 < V := meshCost_pos ..
  have hr : 0 < r := by unfold r; positivity
  refine ⟨min (u*b^a/V) (b^a/(U*V)),by positivity,max (u*r*U) r,by positivity,?_⟩
  intro ι σ _ _ _ _ hmin h φ m W em
  obtain ⟨_,_,_,_,_,h₁,h₂⟩ := m.paper_spectra em.interfaces hp hs hl
  constructor
  · apply h₁.trans
    apply Icc_subset_Icc
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))
        (Real.rpow_nonneg m.first.le _)
    have hh := m.first.trans_le ((m.bounds (m.select (Classical.arbitrary ι))).1.trans
      (m.bounds _).2)
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hh.le _)
  apply h₂.trans
  exact Icc_subset_Icc (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity))
    (le_max_right ..)

#print axioms uniform_intervals

end NonLocalLib.Application.N11.Critical.Triangulation
