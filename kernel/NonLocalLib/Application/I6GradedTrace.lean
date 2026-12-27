module

public import NonLocalLib.Application.I6GradedTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two right-hand-side trace comparisons on the same grid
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


def state (J : E →L[ℝ] H) := J.comp J.adjoint

def discrete (J : E →L[ℝ] H) (V : Submodule ℝ E) [V.HasOrthogonalProjection] :=
  J.comp (extension J V)

def rateFactor (s γ L c Q : ℝ) := traceFactor s γ L c * Q^(1+s)

include G

-- claim: I6-t5-3@1
/-- Equations (5.8) and (5.9). The first inequality needs no logarithmic
lower condition. The second states explicitly the sufficient lower multiplier
used to absorb the truncation tail. The horizontal elliptic approximation
enters through the base space, not as a graded trace assumption. -/
theorem both_traces {N Q R : ℝ} {n : ℕ} (hN : 0 < N) (hq : 0 ≤ Q)
    (count : N ≤ (Q * M)^(n+1))
    {x u : H} (hx : B.sob (1-s) x R) (hu : fractional B.basis B.e s x u) :
    ‖state D.J x - discrete D.J V x‖ ≤
      rateFactor s γ L B.c Q * countRate Y (2*s) (1+s) N n * R ∧
    ((1+s)/((n:ℝ)+1) * Real.log N ≤ B.c * Y / 2 →
      ‖u - discrete D.J V x‖ ≤
        (Slab.tailFactor s B.c * B.embed (1-s) + rateFactor s γ L B.c Q) *
          countRate Y (2*s) (1+s) N n * R) := by
  have h := G.trace_count hN hq count hx
  refine ⟨h,fun height => ?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub u (D.J (D.J.adjoint x)) (D.J (extension D.J V x))).trans
  exact (add_le_add (D.tail_count hN G.height height hx hu) h).trans_eq
    (by unfold rateFactor; ring)

#print axioms both_traces

end Mesh

end NonLocalLib.Application.I6.Graded
