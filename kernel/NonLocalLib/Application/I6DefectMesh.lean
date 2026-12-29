module
public import NonLocalLib.Application.I6DefectRitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · Graded tensor meshes with a visible horizontal remainder
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
namespace Hats

open NonLocalLib.Kernel.Extension NonLocalLib.Kernel.Energy
open Mesh Coordinates Cylinder
variable [Fintype σ] [CompleteSpace F] {D : Form T B A} (L : Hats D)
    {U : Submodule ℝ F} [FiniteDimensional ℝ U]
    {s Y γ κ : ℝ} {M : ℕ}

/-- This cost can depend on the mesh. A mesh-independent bound requires
a first-order estimate on the exceptional part or its exact inclusion. -/
def gridCost (D : Form T B A) (U : Submodule ℝ F) [FiniteDimensional ℝ U] (κ : ℝ) (M : ℕ) :=
  linearSize (costFactor A) C d N * κ + (M:ℝ)*D.defect U

theorem ritz_scale (P : Fifth.Physical T A ρ) (hh : h ≤ A)
    (hp : BoundaryPicks T) (he : Elliptic D) (hs : L.trial ≤ U)
    (diam : h = κ/(M:ℝ)) (layers : 0 < M) :
    B.Ritz U (gridCost D U κ M / (M:ℝ)) := by
  have hM : (M:ℝ) ≠ 0 := by positivity
  have eq : gridCost D U κ M / (M:ℝ) =
      linearSize (costFactor A) C d N*h + D.defect U := by
    unfold gridCost
    rw [add_div,mul_div_assoc,← diam,mul_div_cancel_left₀ _ hM]
  have hr := (L.defect_ritz P hh hp he hs).1
  have h₁ : 0 ≤ linearSize (costFactor A) C d N * h :=
    mul_nonneg (Real.sqrt_nonneg _) T.positive.le
  have h₂ := D.defect_nn U
  have hk : ritzCost D U ≤ gridCost D U κ M / (M:ℝ) := by
    rw [eq,ritzCost]
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg h₁ h₂,by nlinarith [mul_nonneg h₁ h₂]⟩
  refine ⟨hr.1.trans hk,fun x => ?_⟩
  obtain ⟨v,hv,h⟩ := hr.2 x
  exact ⟨v,hv,h.trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))⟩

theorem defect_mesh (P : Fifth.Physical T A ρ) (hh : h ≤ A)
    (hp : BoundaryPicks T) (he : Elliptic D) (hs : L.trial ≤ U)
    (S : Scale s Y) (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M) :
    Mesh (cylinder B S (D.injective P.factor)) U
      (gridSpace B S (D.injective P.factor) γ M U) γ M (gridCost D U κ M) :=
  ⟨height,grade,layers,L.ritz_scale P hh hp he hs diam layers,
    tensor_grid B S _ grade layers U⟩

#print axioms ritz_scale
#print axioms defect_mesh

end Hats

end NonLocalLib.Application.I6.Graded.Fifth
