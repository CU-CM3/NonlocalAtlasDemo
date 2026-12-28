module

public import NonLocalLib.Application.E7FifthFrontComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · The radial compactly supported profile

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–25.
Envelope preservation at time zero under local regularization and
an explicit mass bound. Taking the infimum over the projection
direction gives the radial bound without differentiating a norm.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] {b C L ρ η t R : ℝ}
    {x : E} {U W : ℝ → E → ℝ}

def cap (L ρ b : ℝ) (x : E) := L*(max (ρ*(b-‖x‖)) 0)^2

theorem cap_nonneg (hL : 0 < L) (ρ b : ℝ) (x : E) : 0 ≤ cap L ρ b x := by
  unfold cap
  positivity

theorem cap_continuous (L ρ b : ℝ) : Continuous (cap L ρ b : E → ℝ) := by
  unfold cap
  fun_prop

theorem cap_zero (hρ : 0 < ρ) (L : ℝ) (hx : b ≤ ‖x‖) : cap L ρ b x = 0 := by
  have h := mul_nonpos_of_nonneg_of_nonpos hρ.le (sub_nonpos.mpr hx)
  rw [cap,max_eq_right h]
  ring

theorem cap_support (hρ : 0 < ρ) (L b : ℝ) :
    Function.support (cap L ρ b : E → ℝ) ⊆ closedBall (0:E) b := by
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun h => hx (cap_zero hρ _ h.le))

theorem cap_initial (hL : 0 < L) (hρ : 0 < ρ)
    (h₀ : ∀ z, U 0 z ≤ cap L ρ b z) (hi : LocalData (U 0) (W 0) η) (x : E) :
    W 0 x ≤ cap L ρ (b+η) x := by
  apply hi
  intro y hy
  apply (h₀ y).trans
  apply mul_le_mul_of_nonneg_left _ hL.le
  apply pow_le_pow_left₀ (le_max_right _ _) _ 2
  refine max_le_max ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ hρ.le
  linarith only [(norm_sub_norm_le _ _).trans hy]

variable [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {s c k δ μ : ℝ}

def initialMass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (L b : ℝ) :=
  volume.real (closedBall (0:E) (b+1)) * L

theorem cap_integrable (hρ : 0 < ρ) (L b : ℝ) : Integrable (cap L ρ b : E → ℝ) := by
  let := FiniteDimensional.proper ℝ E
  exact (integrableOn_iff_integrable_of_support_subset (cap_support hρ _ _)).mp
    ((cap_continuous _ _ _).continuousOn.integrableOn_compact (isCompact_closedBall _ _))

theorem cap_mass (hρ : 0 < ρ) (hη : η ≤ 1) (hW : Smooth s c k δ μ L W)
    (h₀ : ∀ x, W 0 x ≤ cap L ρ (b+η) x) :
    (∫ x, W 0 x) ≤ initialMass E L b := by
  let := FiniteDimensional.proper ℝ E
  have hh (x : E) (hx : x ∉ closedBall (0:E) (b+1)) : W 0 x = 0 := by
    have h : b+1 < ‖x‖ := by simpa [mem_closedBall] using hx
    exact le_antisymm ((h₀ _).trans_eq (cap_zero hρ _ (by linarith only [hη,h])))
      (hW.nonneg 0 le_rfl _)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hh]
  apply (setIntegral_mono_on (hW.space 0 le_rfl).integrableOn
    (integrableOn_const (C:=L) measure_closedBall_lt_top.ne)
    measurableSet_closedBall (fun x _ => hW.bounded 0 le_rfl x)).trans_eq
  rw [setIntegral_const,smul_eq_mul]
  rfl

theorem cap_comparison (hL : 0 < L) (hρ : 0 < ρ) (hη : 0 < η) (hη' : η ≤ 1)
    (hC : Advances E s c k L ρ (initialMass E L b) C) (hW : Smooth s c k δ μ L W)
    (hδ : δ ≤ η) (hμ : μ ≤ η)
    (h₀ : ∀ z, U 0 z ≤ cap L ρ b z) (hi : LocalData (U 0) (W 0) η)
    (ht : 0 ≤ t) (x : E) :
    W t x ≤ cap L ρ (b+η+C*t) x + pad ρ η x * exp (damper E L ρ C*t) := by
  let e := ‖x‖⁻¹ • x
  have he : ‖e‖ ≤ 1 := by
    unfold e
    rw [norm_smul_of_nonneg (by positivity)]
    exact inv_mul_le_one
  have hproj : ⟪e,x⟫ = ‖x‖ := by
    by_cases hx : x = 0
    · simp [e,hx]
    unfold e
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hx)]
  have hb := cap_initial hL hρ h₀ hi
  have hinit (z : E) : W 0 z ≤ parabola L ρ (b+η) C e 0 z := by
    apply (hb z).trans
    unfold cap parabola ray
    rw [mul_zero,add_zero]
    apply mul_le_mul_of_nonneg_left _ hL.le
    apply pow_le_pow_left₀ (le_max_right _ _) _ 2
    exact max_le_max (mul_le_mul_of_nonneg_left
      (sub_le_sub_left ((le_abs_self _).trans (projection he z)) _) hρ.le) le_rfl
  simpa only [parabola,ray,hproj,cap] using
    front_comparison hL hρ hη hC hW (cap_mass hρ hη' hW hb) hδ hμ he hinit ht x

#print axioms cap_comparison

end NonLocalLib.Application.E7Fifth
