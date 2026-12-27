module

public import NonLocalLib.Application.I6GradedShared
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control projection and strong trace at the fully discrete optimum
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}
variable {M k : ℕ} {γ : ℝ}

open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Optimality
namespace Mesh
variable {X F E ι : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    [Countable ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {B : Base (Lp ℝ 2 ν) F} {D : Slab B E s Y}
    {U : Submodule ℝ F} [U.HasOrthogonalProjection] {V : Submodule ℝ E}
    [V.HasOrthogonalProjection] {W : Submodule ℝ (Lp ℝ 2 ν)} [W.HasOrthogonalProjection]
    {L P R T μ : ℝ} {A : ι → Set X} {z w u : Lp ℝ 2 ν}

variable (G : Mesh D U V γ M L)


def cellFactor₀ (μ C : ℝ) := costFactor μ (C * C) * max 1 C

include G

theorem cell_errors (hP : 0 ≤ P) (base : B.Means W (P/(M:ℝ)))
    (hr : B.sob (1-s) z R) (ht : B.sob (1-s) u T) (hμ : 0 < μ)
    (cells : Cells ν A W) (closed : IsClosed (W : Set (Lp ℝ 2 ν)))
    (hz : z ∈ box ν a b) (hw : w ∈ box ν a b ∩ (W : Set (Lp ℝ 2 ν)))
    (first : IsMinOn (NonLocalLib.Kernel.Optimality.cost (state D.J) u μ) (box ν a b) z)
    (second : IsMinOn (NonLocalLib.Kernel.Optimality.cost (discrete D.J V) u μ)
      (box ν a b ∩ (W : Set (Lp ℝ 2 ν))) w) :
    let A₀ := totalFactor s γ L P μ B * (rate Y s 1 M * (R+T))
    let D₀ := cellFactor₀ μ (B.embed s)
    ‖w-z‖ ≤ D₀ * A₀ ∧
      B.sob s (discrete D.J V w - state D.J z) ((B.embed s * D₀+1)*A₀) := by
  have h := ((fractionalControl (state D.J) (symmetric D.J) u hμ ⟨z,hz⟩
    (box_closed ν a b) (box_convex ν a b)).2 z hz).mp first _ (cells.project hz)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := G.common_errors hP base hr ht hμ h
  have hI : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := by
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  have out := I6Discrete.controlAndTrace V D.J (ContinuousLinearMap.id ℝ E) u hμ
    cells closed hz hw first second D.op_norm hI h₁ h₂ h₃ h₄
  refine ⟨out.1,?_⟩
  have hb := out.2
  simp only [ContinuousLinearMap.id_apply,one_mul] at hb
  have st := (D.strong (extension D.J V w - D.J.adjoint z)).mono hb
  rw [map_sub] at st
  exact st

#print axioms cell_errors

end Mesh

end NonLocalLib.Application.I6.Graded
