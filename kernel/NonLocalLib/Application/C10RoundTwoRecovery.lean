module

public import NonLocalLib.Application.C10
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.Fractional NonLocalLib.Kernel.Translation
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

variable {n : ℕ} {s : ℝ}

def recoveryKernel (s : ℝ) (z : Space n) :=
  (‖z‖^(-(n:ℝ)-1+s) : ℝ) • z

theorem recoveryNorm [NeZero n] (hs : s < 1) (z : Space n) :
    ‖recoveryKernel s z‖ = ‖z‖^(-(n:ℝ)+s) := by
  by_cases hz : z = 0
  · have hn : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
    simp [hz,recoveryKernel,Real.zero_rpow (by linarith : -(n:ℝ)+s ≠ 0)]
  rw [recoveryKernel,norm_smul,Real.norm_of_nonneg (by positivity),
    ← Real.rpow_add_one (norm_ne_zero_iff.mpr hz)]
  congr 1
  ring

theorem recoveryIntegrable [NeZero n] (hs : 0 < s) (hs' : s < 1)
    {g : Space n → Space n} (hg : Integrable g) {M : ℝ}
    (hb : ∀ x, ‖g x‖ ≤ M) (x : Space n) :
    Integrable (fun z => ⟪recoveryKernel s z,g (x+z)⟫) := by
  have hh : Integrable (fun z => g (x+z)) := (measurePreserving_add_left volume x).integrable_comp_of_integrable hg
  have hk : Measurable (recoveryKernel (n:=n) s) := by unfold recoveryKernel; fun_prop
  have hm := hk.aestronglyMeasurable.inner (𝕜:=ℝ) hh.aestronglyMeasurable
  have hn : 1 ≤ n := NeZero.one_le

  have hnear : IntegrableOn (fun z : Space n => ‖z‖^(-(n:ℝ)+s)) (ball 0 1) := by
    rw [integrableOn_fun_norm_addHaar volume (f:=fun r => r^(-(n:ℝ)+s))]
    have ht : IntegrableOn (fun r : ℝ => r^(-1+s)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    apply ht.congr_fun _ measurableSet_Ioo
    intro r hr
    dsimp only
    rw [smul_eq_mul,← Real.rpow_natCast,← Real.rpow_add hr.1]
    congr 1
    simp [Space,Nat.cast_sub hn]
    ring
  rw [← integrableOn_univ,← union_compl_self (ball (0:Space n) 1)]
  apply IntegrableOn.union
  · apply (hnear.integrable.mul_const M).mono' hm.restrict
    filter_upwards with z
    apply (norm_inner_le_norm (recoveryKernel s z) (g (x+z))).trans
    rw [recoveryNorm hs']
    exact mul_le_mul_of_nonneg_left (hb _) (by positivity)
  · apply hh.norm.integrableOn.integrable.mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
    have hz' : 1 ≤ ‖z‖ := by simpa using hz
    apply (norm_inner_le_norm (recoveryKernel s z) (g (x+z))).trans
    rw [recoveryNorm hs']
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact (Real.rpow_le_rpow_of_exponent_le hz' (by
      have hh' : (1:ℝ) ≤ n := by exact_mod_cast hn
      linarith : -(n:ℝ)+s ≤ 0)).trans_eq (Real.rpow_zero _)

-- claim: C10-t3-12@1
/-- Theorem 3.12, p. 20, after the inverse-divergence identity (3.17).
For a bounded and integrable fractional gradient, prove absolute convergence
near both singularities and at infinity and change variables to obtain
the difference kernel (3.18). The inverse identity and the mapping
properties giving these bounds for smooth compact data are inputs. -/
theorem recoverDifference [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (f : Space n → ℝ) (hi : Integrable (grad s f)) {M : ℝ}
    (hb : ∀ z, ‖grad s f z‖ ≤ M)
    (hinv : ∀ x, f x = -normalization n (-s) *
      ∫ z, ⟪recoveryKernel s z,grad s f (x+z)⟫) (x y : Space n) :
    f y - f x = normalization n (-s) *
      ∫ z, ⟪recoveryKernel s (z-x) - recoveryKernel s (z-y),grad s f z⟫ := by
  let P := fun x z => ⟪recoveryKernel s (z-x),grad s f z⟫
  have h (a : Space n) : Integrable (P a) := by
    have ht := (measurePreserving_add_right volume (-a)).integrable_comp_of_integrable
      (recoveryIntegrable hs hs' hi hb a)
    simpa only [P,Function.comp_def,sub_eq_add_neg,add_comm a,add_assoc,neg_add_cancel,add_zero]
      using ht
  have he (a : Space n) : f a = -normalization n (-s) * ∫ z, P a z := by
    rw [← integral_add_left_eq_self (P a) a]
    simp only [P,add_sub_cancel_left]
    exact hinv a
  simp_rw [inner_sub_left]
  rw [integral_sub (h x) (h y),he x,he y]
  ring

#print axioms recoverDifference

end NonLocalLib.Application.C10
