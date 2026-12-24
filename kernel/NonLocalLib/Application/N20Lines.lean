module

public import NonLocalLib.Application.N20Mesh

/-! Symmetric V-cycle with smoothing in the extension direction. -/

@[expose] public section
noncomputable section
open Real ContinuousLinearMap
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N20.XZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

variable [Nontrivial E] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {J : E →L[ℝ] H} {Z : E → ℝ} {j : ℕ} {D S C I A G V : ℝ}
    {l : List (Block E)}

-- claim: N20-t6-3@2
/-- Theorem 6.3 with explicit dependence on the bound G for the
ratio of the largest vertical step to the horizontal step. This
keeps the square arising in (6.8); it does not prove the linear
dependence discussed in Remark 6.4. -/
theorem lines (hc : Constants D S C I A G V)
    (M : Grid J Z D S C I A G V 0 l j) :
    ‖cycle l‖ ≤ 1 - 1/(1 + j * (2*D*(1+S)^2 +
      2*D^2*(I*A*(3*C*(1+G))^2 + V*(2*S)^2))) :=
  multilevel (convertGrid hc M) hc.degree

#print axioms lines
end NonLocalLib.Application.N20.XZ
