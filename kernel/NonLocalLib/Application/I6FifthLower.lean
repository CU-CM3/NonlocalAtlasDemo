module

public import NonLocalLib.Application.I6FifthFraction
public import NonLocalLib.Application.I6FifthLattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The low-order embedding and Sobolev lattice on the physical base
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
variable {τ : Measure (Plane d)}
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable {L δ : ℝ} (O : Ordinary T τ G)

namespace Ordinary
variable (D : Form T B A)

def constant (L A : ℝ) := cutFactor L A * (‖O.trace‖^2 + 1)

theorem constant_nonneg (L : ℝ) (ha : 1 ≤ A) : 0 ≤ O.constant L A :=
  mul_nonneg (cutFactor_pos L ha).le (by positivity)

theorem dyadic_charge (ha : 1 ≤ A) (w : G) (n : ℕ) :
    cutFactor L A * O.penalty (dyadic n) w ≤ dyadic n * (O.constant L A * ‖w‖^2) := by
  obtain ⟨hp,hq⟩ := dyadic_mem n
  have he : ‖O.trace w‖^2 ≤ ‖O.trace‖^2 * ‖w‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (O.trace.le_opNorm _) 2
  have h₀ : (dyadic n)^2 ≤ dyadic n := by nlinarith
  rw [constant,penalty,mul_assoc (cutFactor L A),mul_left_comm (dyadic n)]
  apply mul_le_mul_of_nonneg_left _ (cutFactor_pos L ha).le
  rw [add_mul,one_mul,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left he hp.le)
    (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _))

include D in
theorem approximable (hl : collars T τ L) (ha : 1 ≤ A) (w : G) :
    Approximable B (O.val w) (O.constant L A * ‖w‖^2) := by
  intro n
  obtain ⟨v,hv,he⟩ := O.inside D (hl.2 _ (dyadic_mem n)).some hl.1 (dyadic_mem n).1 ha w
  exact ⟨v,hv.trans (O.dyadic_charge ha w n),he.trans (O.dyadic_charge ha w n)⟩

include D in
-- claim: I6-t5-10@1
/-- For every order strictly between zero and one half the ordinary space embeds with a uniform bound. -/
theorem lower (hl : collars T τ L) (ha : 1 ≤ A) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) (1/2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : G, B.sob t (O.val w) (K*‖w‖) := by
  let a := 1 + 4 * (4:ℝ)^t * O.constant L A * (1-ratio t)⁻¹
  have hc := O.constant_nonneg L ha
  have hr : 0 < 1-ratio t := sub_pos.mpr (ratio_good ht.2).2
  have hp : 0 ≤ a := by unfold a; positivity
  refine ⟨Real.sqrt a,Real.sqrt_nonneg _,fun w => ⟨by positivity, fun S => ?_⟩⟩
  have hb := O.approximable D hl ha w
  apply (spectral_bound hb (mul_nonneg hc (sq_nonneg _)) ht S).trans
  rw [mul_pow,Real.sq_sqrt hp]
  have h₀ : ‖O.val w‖^2 ≤ ‖w‖^2 := by
    rw [O.norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  unfold a
  linarith only [h₀]

variable [IsFiniteMeasure τ] [CompleteSpace G] [CompleteSpace F]

def data (hl : collars T τ L) (ha : 1 ≤ A) :
    letI := O.lattice
    LatticeData B G (Lp ℝ 2 τ) := by
  letI := O.lattice
  exact {
    val := O.val.toLinearMap
    trace := O.trace.toLinearMap
    form := O.form D
    val_sup := fun w v => (O.sup_properties w v).1
    val_inf := fun w v => (O.inf_properties w v).1
    norm_sup := fun w v => (O.sup_properties w v).2.2
    norm_inf := fun w v => (O.inf_properties w v).2.2
    trace_sup := fun w v => (O.sup_properties w v).2.1
    trace_inf := fun w v => (O.inf_properties w v).2.1
    image := O.image D
    zero := O.zero D
    A := ‖B.inc‖^2 + A
    nonneg := add_nonneg (sq_nonneg _) (zero_le_one.trans ha)
    incl := O.incl D ha
    ker := O.kernel D hl ha
    lower := O.lower D hl ha }

#print axioms lower
#print axioms data

end Ordinary

end NonLocalLib.Application.I6.Graded.Fifth
