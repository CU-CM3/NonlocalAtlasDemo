module

public import NonLocalLib.Application.I6GradedVariational
public import NonLocalLib.Application.I6GradedMeans
public import NonLocalLib.Application.I6GradedProjectedOptimum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The adjoint mean-error constant in the fully discrete problem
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
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {B : Base H F}

open NonLocalLib.Kernel.Energy
variable [CompleteSpace H] [CompleteSpace F] [CompleteSpace E]
    {U : Submodule ℝ F} [U.HasOrthogonalProjection] {V : Submodule ℝ E}
    [V.HasOrthogonalProjection] {L : ℝ} {D : Slab B E s Y}

namespace Mesh
variable (G : Mesh D U V γ M L)


variable {W : Submodule ℝ H} [W.HasOrthogonalProjection]
    {P R T μ : ℝ} {z u : H}

def meanFactor (s P : ℝ) (B : Base H F) := P * B.embed s * dataFactor B s

def spaceFactor (s γ L : ℝ) (B : Base H F) := firstFactor s γ L B.c * dataFactor B s

def totalFactor (s γ L P μ : ℝ) (B : Base H F) :=
  (μ⁻¹ + 2) * meanFactor s P B + spaceFactor s γ L B

omit [CompleteSpace H] [CompleteSpace F] in
theorem mean_nonneg (B : Base H F) (s : ℝ) (hp : 0 ≤ P) : 0 ≤ meanFactor s P B :=
  mul_nonneg (mul_nonneg hp (B.embed_pos s).le) (zero_le_one.trans (data_pos B s))

omit [CompleteSpace H] [CompleteSpace F] in
theorem space_nonneg (B : Base H F) (s γ L : ℝ) : 0 ≤ spaceFactor s γ L B :=
  mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans (data_pos B s))

omit [CompleteSpace F] in
theorem adjoint_reg (D : Slab B E s Y) (hr : B.sob (1-s) z R) (ht : B.sob (1-s) u T) :
    B.sob 1 (state D.J (state D.J z-u)) (B.embed s * (dataFactor B s * (R+T))) := by
  have h := D.gain (adjoint_data D hr ht)
  have h' := h.embed_le (show 1 ≤ 1-s+2*s by linarith [D.order.1])
  rw [show 1-s+2*s-1=s by ring] at h'
  exact h'

include G

omit [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] in
theorem adjoint_mean (hP : 0 ≤ P) (base : B.Means W (P/(M:ℝ)))
    (hr : B.sob (1-s) z R) (ht : B.sob (1-s) u T) :
    let p := state D.J (state D.J z-u)
    ‖p - W.starProjection p‖ ≤ meanFactor s P B * (rate Y s 1 M * (R+T)) := by
  apply (base.control (adjoint_reg D hr ht)).trans
  unfold meanFactor rate
  rw [Real.rpow_one]
  have hp := B.embed_pos s
  have hd := zero_le_one.trans (data_pos B s)
  have hn := add_nonneg hr.1 ht.1
  apply (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow G.height D.order.1.le)).trans_eq
  ring

theorem energy_pair (hr : B.sob (1-s) z R) (ht : B.sob (1-s) u T) :
    let A := spaceFactor s γ L B * (rate Y s 1 M * (R+T))
    (∃ v ∈ V, ‖D.J.adjoint z - v‖ ≤ A) ∧
      ∃ v ∈ V, ‖D.J.adjoint (state D.J z-u) - v‖ ≤ A := by
  have h := (le_add_of_nonneg_right (a:=R) ht.1).trans
    (le_mul_of_one_le_left (add_nonneg hr.1 ht.1) (data_pos B s))
  refine ⟨⟨_,extension_mem D.J V z,(G.primal (hr.mono h)).trans_eq ?_⟩,
    ⟨_,extension_mem D.J V _,(G.primal (adjoint_data D hr ht)).trans_eq ?_⟩⟩ <;>
    unfold spaceFactor <;> ring

end Mesh

end NonLocalLib.Application.I6.Graded
