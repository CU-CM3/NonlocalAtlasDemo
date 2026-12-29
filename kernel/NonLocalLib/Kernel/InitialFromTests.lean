module
public import NonLocalLib.Kernel.TestedVirial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An initial kinetic estimate independent of the velocity data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Trajectory
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T h C R B M N : ℝ} {x v f df : ℝ → H} {P F G : ℝ → ℝ}

theorem initial_from_tests (hT : 0 ≤ T)
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (v t) (Icc 0 T) t)
    (hv : AbsolutelyContinuousOnInterval v 0 T)
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (df t) (Icc 0 T) t)
    (hd : ContinuousOn df (Icc 0 T))
    (hr : ∀ t ∈ Icc 0 T, |⟪f t,x t⟫| ≤ R ∧ |⟪df t,x t⟫| ≤ R)
    (htest : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∃ a : H, HasDerivAt v a t ∧
      -(M*P t) ≤ ⟪a - f t,v t⟫ ∧ -(M*P t) ≤ ⟪a - f t,v t + x t⟫)
    (hp : 0 < h) (hh : h ≤ T) (hM : 0 ≤ M) (hR : 0 ≤ R) (hs : h*M ≤ 1/2)
    (hn : ∀ t ∈ Icc 0 T, 0 ≤ P t) (hi : P 0 ≤ B)
    (hb : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ N)
    (he : ∀ t ∈ Icc 0 T, P t + ‖v t‖^2/2 - ⟪f t,x t⟫ ≤
      P 0 + ‖v 0‖^2/2 - ⟪f 0,x 0⟫ - ∫ r in (0:ℝ)..t, ⟪df r,x r⟫) :
    ‖v 0‖^2/2 ≤ kineticCeiling h T M R N (B+R*T) := by
  obtain ⟨hF,hG,h₁,h₂⟩ := tested_virial hT hx hv hf hd hr htest
  refine virial_bound (K := fun t => ‖v t‖^2/2) hp ⟨hp.le,hh⟩ hM hR hs hF hG hn
    ?_ ?_ ?_ h₁ h₂
  · intro t ht
    have hu : |∫ r in (0:ℝ)..t, ⟪df r,x r⟫| ≤ R*T := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := R) ?_).trans ?_
      swap
      · rw [sub_zero,abs_of_nonneg ht.1]
        exact mul_le_mul_of_nonneg_left ht.2 hR
      intro r hr'
      rw [uIoc_of_le ht.1] at hr'
      rw [Real.norm_eq_abs]
      exact (hr r ⟨hr'.1.le,hr'.2.trans ht.2⟩).2
    unfold netKinetic
    linarith only [hi,he t ht,(abs_le.mp hu).1]
  · intro t ht
    simpa only [netKinetic,sub_sub_cancel] using (hr t ht).1
  intro t ht
  simp only [shiftedKinetic,add_sub_cancel_left]
  exact young_pair hp (x t) (v t) (hb t ht)

#print axioms initial_from_tests

end NonLocalLib.Kernel.Trajectory
