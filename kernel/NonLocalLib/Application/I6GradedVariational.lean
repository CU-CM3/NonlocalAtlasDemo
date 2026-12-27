module

public import NonLocalLib.Application.I6GradedOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primal and adjoint comparison at the variational optimum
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

open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational


def controlFactor (s c μ : ℝ) (B : Base H F) := ((c^2) + dataFactor B s) / μ

omit [CompleteSpace H] in
theorem compare_controls {S T : H →L[ℝ] H} (symS : S.IsSymmetric) (symT : T.IsSymmetric)
    {μ : ℝ} (hμ : 0 < μ) {K : Set H} {z w u : H} (hz : z ∈ K) (hw : w ∈ K)
    (first : Stationary S u μ K z) (second : Stationary T u μ K w)
    {P A C : ℝ} (hP : 0 ≤ P) (hA : 0 ≤ A)
    (bound : ‖T‖ ≤ C) (state : ‖T z - S z‖ ≤ P)
    (adj : ‖T (S z-u) - S (S z-u)‖ ≤ A*P) :
    ‖z-w‖ ≤ (C+A)/μ * P ∧ ‖T w-S z‖ ≤ (C*((C+A)/μ)+1)*P := by
  have h := variationalError S T symS symT u hμ z w hz hw first second state adj
  have low : (‖T‖*P+A*P)/μ ≤ (C+A)/μ * P := by
    rw [div_mul_eq_mul_div,add_mul]
    exact div_le_div_of_nonneg_right
      (add_le_add_left (mul_le_mul_of_nonneg_right bound hP) _) hμ.le
  refine ⟨h.1.trans low,h.2.trans ?_⟩
  have hh : 0 ≤ (‖T‖*P+A*P)/μ := by positivity
  apply (add_le_add_left (mul_le_mul bound low hh ((norm_nonneg T).trans bound)) P).trans_eq
  ring

include G

-- claim: I6-t5-10@1
/-- Variational discretization, (5.15) and (5.16). Both the state
and adjoint consistency rates are deduced on the same tensor grid.
R and T are upper bounds for the two data norms. -/
theorem variational {N Q R T μ : ℝ} {n : ℕ} (hN : 0 < N) (hq : 0 ≤ Q)
    (count : N ≤ (Q * M)^(n+1)) (hμ : 0 < μ)
    {K : Set H} {z w u : H} (hz : z ∈ K) (hw : w ∈ K)
    (first : Stationary (state D.J) u μ K z)
    (second : Stationary (discrete D.J V) u μ K w)
    (hr : B.sob (1-s) z R) (ht : B.sob (1-s) u T) :
    let P := rateFactor s γ L B.c Q * countRate Y (2*s) (1+s) N n * (R+T)
    let C := controlFactor s (B.embed s) μ B
    ‖z-w‖ ≤ C * P ∧
      ‖discrete D.J V w - state D.J z‖ ≤ ((B.embed s)^2 * C + 1) * P := by
  have h := G.trace_count hN hq count (hr.mono (le_add_of_nonneg_right ht.1))
  have h' := G.trace_count hN hq count (adjoint_data D hr ht)
  rw [norm_sub_rev] at h h'
  apply compare_controls (symmetric _) (extension_symmetric D.J V)
    hμ hz hw first second ((norm_nonneg _).trans h) (zero_le_one.trans (data_pos B s))
    (discrete_op D V) h
  exact h'.trans_eq (by ring)

#print axioms variational

end Mesh

end NonLocalLib.Application.I6.Graded
