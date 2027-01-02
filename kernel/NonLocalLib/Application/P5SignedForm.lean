module

public import NonLocalLib.Application.P5Mass
public import NonLocalLib.Kernel.SignedPairBound
public import NonLocalLib.Kernel.BondMinimum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P5 · The signed form of §3 and (4.1)

Use the sign of −F in the potential. Both terms of the integral are
absolutely integrable even before restriction to the graph space.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P5

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.BondMinimum

variable {d : ℕ} {Ω U : Set (V d)} {ρ : ℝ → ℝ}

variable {a : ℝ → ℝ}

structure Signed (d : ℕ) (a : ℝ → ℝ) : Prop where
  measurable : Measurable a
  integrable : Integrable (fun z : V d => a ‖z‖) volume

def negativeF (a : ℝ → ℝ) (u v : H Ω) :=
  -(2 * (∫ p, perturbation a u v p ∂both Ω))

theorem split_density (a : ℝ → ℝ) (u v : H Ω) :
    perturbation a u v = mixedDensity a u v - selfDensity a u v := by
  funext p
  rw [perturbation,Pi.sub_apply,mixedDensity,selfDensity,inner_sub_right,mul_sub]

theorem Signed.integrable_pair (ha : Signed d a) (u v : H Ω) :
    Integrable (perturbation a u v) (both Ω) := by
  rw [split_density]
  exact (mixed_control ha.measurable ha.integrable u v).1.sub
    (self_integrable ha.measurable ha.integrable u v)

theorem Signed.decomposition (ha : Signed d a) (u v : H Ω) :
    negativeF a u v = -(2 * ((∫ p, mixedDensity a u v p ∂both Ω) -
      (∫ p, selfDensity a u v p ∂both Ω))) := by
  rw [negativeF,split_density,integral_sub' (mixed_control ha.measurable ha.integrable u v).1
    (self_integrable ha.measurable ha.integrable u v)]

theorem Signed.symm (ha : Signed d a) (u v : H Ω) :
    negativeF a u v = negativeF a v u := by
  have e₁ : (fun p => mixedDensity a u v p.swap) = mixedDensity a v u := by
    funext p
    rw [mixedDensity,mixedDensity,Prod.fst_swap,Prod.snd_swap,norm_sub_rev,real_inner_comm]
  have e₂ : selfDensity a u v = selfDensity a v u := by
    funext p
    rw [selfDensity,selfDensity,real_inner_comm]
  rw [ha.decomposition,ha.decomposition v,← e₁,e₂,integral_prod_swap]

theorem Signed.add (ha : Signed d a) (u v w : H Ω) :
    negativeF a (u+v) w = negativeF a u w + negativeF a v w := by
  have he : (∫ p, perturbation a (u+v) w p ∂both Ω) =
      ∫ p, perturbation a u w p + perturbation a v w p ∂both Ω := by
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add u v)] with p hp
    simp only [perturbation,hp,Pi.add_apply,inner_add_left,mul_add]
  rw [negativeF,negativeF,negativeF,he,integral_add (ha.integrable_pair _ _)
    (ha.integrable_pair _ _)]
  ring

theorem scalar_pair (a : ℝ → ℝ) (t : ℝ) (u v : H Ω) :
    negativeF a (t • u) v = t * negativeF a u v := by
  have he : (∫ p, perturbation a (t • u) v p ∂both Ω) =
      ∫ p, t * perturbation a u v p ∂both Ω := by
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul t u)] with p hp
    simp only [perturbation,hp,Pi.smul_apply,real_inner_smul_left]
    ring
  rw [negativeF,negativeF,he,integral_const_mul]
  ring

theorem Signed.bound (ha : Signed d a) (u v : H Ω) :
    |negativeF a u v| ≤ 4 * total d a * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  obtain ⟨iu,bu⟩ := upper_estimate ha.measurable ha.integrable u
  obtain ⟨iv,bv⟩ := upper_estimate ha.measurable ha.integrable v
  have hs : |∫ p, selfDensity a u v p ∂both Ω| ≤ total d a * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    rw [← Real.norm_eq_abs,mul_add]
    have h := self_integrable ha.measurable ha.integrable u v
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono h.norm (iu.add iv) ?_).trans ?_)
    · intro p
      simp only [selfDensity,Pi.add_apply,upper,Real.norm_eq_abs,abs_mul,← mul_add]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (abs_real_inner_le_norm _ _).trans ?_
      nlinarith [sq_nonneg (‖u p.1‖ - ‖v p.1‖)]
    simp only [Pi.add_apply,integral_add iu iv]
    exact add_le_add bu bv
  rw [ha.decomposition,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := (abs_sub _ _).trans (add_le_add (mixed_control ha.measurable ha.integrable u v).2 hs)
  linarith only [h]

theorem Signed.form (ha : Signed d a) (Ω : Set (V d)) :
    ∃ B : H Ω →L[ℝ] H Ω →L[ℝ] ℝ, ∀ u v, B u v = negativeF a u v :=
  SignedPairBound.continuous_pair _ ha.add (scalar_pair a) ha.symm _ ha.bound

end NonLocalLib.Application.P5
