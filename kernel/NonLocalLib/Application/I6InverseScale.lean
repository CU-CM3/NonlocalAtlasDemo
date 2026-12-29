module
public import NonLocalLib.Application.I6InversePieces
public import NonLocalLib.Application.I6BaseProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · physical H¹ inverse estimate with an explicit dimension-only polynomial factor
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth.Inverse
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
open H7Continue Reference
variable {d N M : ℕ} {h C A ρ s Y γ K L R : ℝ}
  {ι σ : Type*} [Fintype ι] [DecidableEq ι] {T : Board d h C N ι σ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {B : Base (Lp ℝ 2 (baseVol T)) F}

open NonLocalLib.Kernel.PolynomialSample Metric
variable {k l : ℕ} {f w : Plane d → ℝ} {g q : Plane d → Plane d}

variable {D : Form T B A} {u v : F}

def coefficient (d k : ℕ) (A C L : ℝ) :=
  Real.sqrt (A * (C^2 * cellCost d k + L^2))

theorem coefficient_pos (d k : ℕ) (ha : 1 ≤ A) (C : ℝ) (hL : 0 < L) :
    0 < coefficient d k A C L :=
  Real.sqrt_pos.mpr (mul_pos (zero_lt_one.trans_le ha)
    (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (cell_nonneg d k)) (sq_pos_of_pos hL)))

theorem scale_algebra {u g e : ℝ} (ha : 1 ≤ A) (hh : 0 < h) (hl : h ≤ L)
    (hc : 0 < C) (he : 0 ≤ e) (hu : u^2 ≤ A * (g^2 + e^2))
    (hg : (h/C)^2 * g^2 ≤ cellCost d k * e^2) :
    u ≤ coefficient d k A C L / h * e := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hh]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) he)
  have hj : h^2 * g^2 ≤ C^2 * cellCost d k * e^2 := by
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hg
    exact hg.trans_eq (by ring)
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hl 2) (sq_nonneg e)
  have hz := mul_le_mul_of_nonneg_left (add_le_add hj hp) (zero_le_one.trans ha)
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg (zero_le_one.trans ha)
    (add_nonneg (mul_nonneg (sq_nonneg _) (cell_nonneg _ _)) (sq_nonneg _)))]
  exact (mul_le_mul_of_nonneg_right hu (sq_nonneg h)).trans
    ((le_of_eq (by ring)).trans (hz.trans_eq (by ring)))

variable {J : ℝ}

theorem Piecewise.energy (hu : Piecewise D k u) {A₀ : ℝ} (P : Physical T A₀ ρ)
    (ha : 1 ≤ A) (hc : 0 < J) (hl : h ≤ L)
    (ball : ∀ i, ∃ z, closedBall z (h/J) ⊆ piece T i) :
    ‖u‖ ≤ coefficient d k A J L / h * ‖B.inc u‖ :=
  scale_algebra ha T.positive hl hc (norm_nonneg _) (D.energy_cost ha u)
    (hu.grad P (div_pos T.positive hc).le ball)

theorem space_inverse {A₀ : ℝ} (P : Physical T A₀ ρ) (ha : 1 ≤ A) (hc : 0 < J)
    (hl : h ≤ L) (ball : ∀ i, ∃ z, closedBall z (h/J) ⊆ piece T i)
    {U : Submodule ℝ F} (hU : U ≤ polynomialSpace D k) :
    B.Inverse (U.map B.inc.toLinearMap) (coefficient d k A J L / h) := by
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨u,rfl,Piecewise.energy (hU hu) P ha hc hl ball⟩

#print axioms coefficient_pos
#print axioms scale_algebra
#print axioms Piecewise.energy
#print axioms space_inverse

end NonLocalLib.Application.I6.Graded.Fifth.Inverse
