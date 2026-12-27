module

public import NonLocalLib.Application.I6GradedAdjointMeans
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One approximation budget for all four terms in the control estimate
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

include G

theorem common_errors (hP : 0 ≤ P) (base : B.Means W (P/(M:ℝ)))
    (hr : B.sob (1-s) z R) (ht : B.sob (1-s) u T) (hμ : 0 < μ)
    (first : 0 ≤ ⟪μ • z + state D.J (state D.J z-u),W.starProjection z - z⟫) :
    let A := totalFactor s γ L P μ B * (rate Y s 1 M * (R+T))
    (∃ q ∈ W, ‖z-q‖ ≤ A) ∧
    (∃ q ∈ W, ‖state D.J (state D.J z-u)+μ • z-q‖ ≤ A) ∧
    (∃ v ∈ V, ‖D.J.adjoint z - v‖ ≤ A) ∧
      ∃ v ∈ V, ‖D.J.adjoint (state D.J z-u) - v‖ ≤ A := by
  let Y₀ := rate Y s 1 M * (R+T)
  let C := meanFactor s P B * Y₀
  let U₀ := spaceFactor s γ L B * Y₀
  let A := totalFactor s γ L P μ B * Y₀
  have h₀ : 0 ≤ Y₀ := mul_nonneg (rate_nonneg D.height M s 1) (add_nonneg hr.1 ht.1)
  have hc : 0 ≤ C := mul_nonneg (mean_nonneg B s hP) h₀
  have hd : 0 ≤ U₀ := mul_nonneg (space_nonneg B s γ L) h₀
  have eq : A = μ⁻¹*C + 2*C + U₀ := by unfold A totalFactor C U₀; ring
  have hi := mul_nonneg (inv_nonneg.mpr hμ.le) hc
  obtain ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ := projected_pair hμ first (G.adjoint_mean hP base hr ht)
  obtain ⟨⟨v,hv,ev⟩,⟨t,ht',et⟩⟩ := G.energy_pair hr ht
  have hb : U₀ ≤ A := by linarith only [eq,hc,hi]
  have h₁ : μ⁻¹*C ≤ A := by linarith only [eq,hc,hd]
  have h₂ : 2*C ≤ A := by linarith only [eq,hi,hd]
  exact ⟨⟨x,hx,ex.trans h₁⟩,⟨y,hy,ey.trans h₂⟩,⟨v,hv,ev.trans hb⟩,⟨t,ht',et.trans hb⟩⟩

#print axioms common_errors

end Mesh

end NonLocalLib.Application.I6.Graded
