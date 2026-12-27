module

public import NonLocalLib.Application.C7InteriorProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Exact identification of the two spatial energy integrals
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7.Interior
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open C7Weighted C7Tripods C7Tails

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open C7Fubini

variable {s r a b : ℝ} {k : E → ℝ} {u v : Fields E E} {Ω Λ : Set E}


def cost (k : E → ℝ) (u : Fields E E) (z : E) := k z * ‖bond z u‖^2
def bulk (s : ℝ) (u : Fields E E) (z : E) := radial s z * ‖diff z u‖^2
def form (k : E → ℝ) (u v : Fields E E) :=
  ∫ z, k z * ⟪bond z u,bond z v⟫
def Admits (k : E → ℝ) (u : Fields E E) : Prop := Integrable (cost k u)
def Supported (Ω : Set E) (u : Fields E E) : Prop := ∀ᵐ x : E, x ∉ Ω → u x = 0

theorem form_diag (k : E → ℝ) (u : Fields E E) : form k u u = ∫ z, cost k u z := by
  simp only [form, real_inner_self_eq_norm_sq,cost]

theorem bulk_meas (s : ℝ) (u : Fields E E) : Measurable (bulk s u) :=
  (show Measurable (radial s : E → ℝ) by unfold radial; fun_prop).mul
    ((diff_cont u).norm.pow 2).measurable

theorem bulk_nn (s : ℝ) (u : Fields E E) (z : E) : 0 ≤ bulk s u z :=
  mul_nonneg (radial_nonneg _ _) (sq_nonneg _)

theorem cost_nn (hk : ∀ z, 0 ≤ k z) (u : Fields E E) (z : E) : 0 ≤ cost k u z :=
  mul_nonneg (hk _) (sq_nonneg _)

theorem sq_int (u : Fields E V) : Integrable (fun x => ‖u x‖^2) ∧
    (∫ x, ‖u x‖^2) = ‖u‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using
    And.intro (L2.integrable_inner (𝕜 := ℝ) u u) (L2.inner_def (𝕜 := ℝ) u u).symm

theorem weighted_sq {w : ℝ} (hw : 0 ≤ w) (u : Fields E V) :
    (∫⁻ x, ENNReal.ofReal (w * ‖u x‖^2)) = ENNReal.ofReal (w * ‖u‖^2) := by
  rw [← (sq_int u).2, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
    ((sq_int u).1.const_mul w) (Eventually.of_forall (fun x => mul_nonneg hw (sq_nonneg _)))]

theorem energy_cost (hk : ∀ z, 0 ≤ k z) (u : Fields E E) :
    energy (coneCost k u) = ∫⁻ z, ENNReal.ofReal (cost k u z) := by
  apply lintegral_congr
  intro z
  unfold cost
  rw [← weighted_sq (hk z)]
  apply lintegral_congr_ae
  filter_upwards [bond_ae z u] with x hx
  simp only [coneCost,hx,Real.norm_eq_abs,sq_abs]

theorem energy_bulk (s : ℝ) (u : Fields E E) :
    energy (full s u) = ∫⁻ z, ENNReal.ofReal (bulk s u z) := by
  apply lintegral_congr
  intro z
  unfold bulk
  rw [← weighted_sq (radial_nonneg s z)]
  apply lintegral_congr_ae
  filter_upwards [diff_ae z u] with x hx
  simp only [full,hx]

theorem energy_form (hk : ∀ z, 0 ≤ k z) (hu : Admits k u) :
    energy (coneCost k u) = ENNReal.ofReal (form k u u) := by
  rw [energy_cost hk, form_diag, ofReal_integral_eq_lintegral_ofReal
    hu (Eventually.of_forall (cost_nn hk _))]

end NonLocalLib.Application.C7.Interior
