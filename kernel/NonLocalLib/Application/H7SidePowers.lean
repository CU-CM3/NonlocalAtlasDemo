module

public import NonLocalLib.Application.H7SideBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The spatial exponent after two weighted improvements

On a uniform grid the singular and weighted energy scales to justify are
h^(β/2−1/2) and h^(β/2). Cubing the first gains the second for β ≥ 3/2.
Neither an improved L² error estimate nor a smallness condition on its constant is an input.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.OneSided
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
    {B R W h β δ s α : ℝ} {m : X →ₗ[ℝ] X}
variable {P : Response a i V} {D : Response a.flip i V} {C : ℝ}

theorem cost_nonneg {K : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ K) : 0 ≤ cost B K := by
  unfold cost improve initial
  positivity

theorem rate {K : ℝ} (J : Bounds a i B)
    (L : Accuracy P m (K*h^(β/2-1/2)) (K*h^(β/2)))
    (L' : Accuracy D (LinearMap.id-m) (K*h^(β/2-1/2)) (K*h^(β/2)))
    (hm : Commutator a i m B) (hk : 0 ≤ K)
    (hh : h ∈ Ioc (0:ℝ) 1) (hb : 3/2 ≤ β) (hd : δ ≤ 1/2) :
    Estimate P (cost B K * h^(β-1+δ)) := by
  have hr : h^(β/2-1/2) ∈ Icc (0:ℝ) 1 :=
    ⟨Real.rpow_nonneg hh.1.le _,Real.rpow_le_one hh.1.le hh.2 (by linarith)⟩
  have hc : (h^(β/2-1/2))^3 ≤ h^(β/2) := by
    rw [← Real.rpow_mul_natCast hh.1.le]
    exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by norm_num; linarith)
  apply (balanced J L L' hm hk hr (Real.rpow_nonneg hh.1.le _) hc).weaken
  rw [← Real.rpow_add hh.1]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by linarith))
    (cost_nonneg J.nonneg hk)

#print axioms rate

end NonLocalLib.Application.H7.OneSided
