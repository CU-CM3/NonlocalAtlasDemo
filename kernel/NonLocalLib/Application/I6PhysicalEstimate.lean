module
public import NonLocalLib.Application.I6ProjectedTail
public import NonLocalLib.Application.I6TensorProjected
public import NonLocalLib.Application.I6ProfileGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · state bounds at y = 0 directly from (4.3) and (5.6)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth.Form
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
open H7Continue Reference
variable {d N M : ℕ} {h C A ρ s Y γ K L R : ℝ}
  {ι σ : Type*} [Fintype ι] [DecidableEq ι] {T : Board d h C N ι σ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {B : Base (Lp ℝ 2 (baseVol T)) F}

variable (D : Form T B A)
open Cylinder
local notation "H₀" => Lp ℝ 2 (baseVol T)
local notation "Z₀" => Space F (Lp ℝ 2 (baseVol T)) Y

variable [CompleteSpace F] {S : Scale s Y}
local notation "E₀" => Cylinder.energy B S

open Mesh Coordinates
variable {U : Submodule ℝ F} [FiniteDimensional ℝ U]
    {κ Q A₀ J μ a b R₀ : ℝ} {k : ℕ} [Nonempty ι]
    {r w t u : Lp ℝ 2 (baseVol T)} {y z : Cylinder.energy B S}

omit [CompleteSpace F] [Nonempty ι] [FiniteDimensional ℝ U] in
theorem grid_inverse (P : Fifth.Physical T A₀ ρ) (ha : 1 ≤ A) (hh : h ≤ A)
    (hj : 0 < J) (ball : ∀ i, ∃ x, Metric.closedBall x (h/J) ⊆ piece T i)
    (hu : U ≤ Inverse.polynomialSpace D k) (diam : h = κ/(M:ℝ)) :
    0 < Inverse.coefficient d k A J A / κ ∧
      B.Inverse (U.map B.inc.toLinearMap) (Inverse.coefficient d k A J A / κ * M) := by
  have hκ : 0 < κ := by
    have h0 : 0 < κ/(M:ℝ) := diam ▸ T.positive
    by_contra! hn
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg M))) h0
  exact ⟨div_pos (Inverse.coefficient_pos _ _ ha _ (T.positive.trans_le hh)) hκ,
    scale_inverse (Inverse.space_inverse P ha hj hh ball hu) diam⟩

-- claim: I6-t5-3@1
/-- State estimates (5.8) and (5.9) for the physical equations. The
first-order Ritz approximation on the base and the explicit lower
multiplier for the logarithmic cutoff remain visible. There is no
assumption on the error of the projected dual problem. -/
theorem trace_estimates (P : Fifth.Physical T A₀ ρ) (ha : 1 ≤ A)
    (hsym : D.Symmetric) (hh : h ≤ A) (hj : 0 < J)
    (ball : ∀ i, ∃ x, Metric.closedBall x (h/J) ⊆ piece T i)
    (hp : U ≤ Inverse.polynomialSpace D k) (diam : h = κ/(M:ℝ))
    (height : 1 ≤ Y) (grade : 3 ≤ γ*(2*s)) (layers : 0 < M)
    (hq : 1 ≤ Q) (number : (Fintype.card ι:ℝ) ≤ (Q*M)^d)
    (ritz : B.Ritz U (L/M)) (hr : B.sob (1-s) r R)
    (hu : fractional B.basis B.e s r u) (hy : D.StateEquation S r y)
    (hz : D.DiscreteEquation S (gridSpace B S (D.injective ha) γ M U) r z) :
    let c := projectionFactor s γ L B.c (Inverse.coefficient d k A J A / κ) Q
    let e := countRate Y (2*s) (1+s) (cellNumber ι M) d * B.size (1-s) r
    let v := path (y : Z₀) s 0
    let vₕ := path (z : Z₀) s 0
    ‖v-vₕ‖ ≤ c*e ∧
    ((1+s)/((d:ℝ)+1)*Real.log (cellNumber ι M) ≤ B.c*Y/2 →
      ‖u-vₕ‖ ≤ (Slab.tailFactor s B.c * B.embed (1-s)+c)*e) := by
  have g : Mesh (cylinder B S (D.injective ha)) U
      (gridSpace B S (D.injective ha) γ M U) γ M L :=
    ⟨height,grade,layers,ritz,tensor_grid B S _ grade layers U⟩
  obtain ⟨hk,iv⟩ := D.grid_inverse P ha hh hj ball hp diam
  have ht := g.projected_both hk le_rfl iv (number_pos layers) (zero_le_one.trans hq)
    (number_le hq number) hr.exact_norm.1 hu
  dsimp only
  rw [path_bottom S,path_bottom S,(D.state_iff ha hsym r y).mp hy,
    (D.discrete_iff ha hsym _ r z).mp hz]
  exact ht

#print axioms grid_inverse
#print axioms trace_estimates

end NonLocalLib.Application.I6.Graded.Fifth.Form
