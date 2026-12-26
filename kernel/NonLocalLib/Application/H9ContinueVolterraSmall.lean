module

public import NonLocalLib.Application.H9ContinueVolterraBounds
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Decay of the initial increment for weak source data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {p T y s : ℝ}

/-- A bound on the increment after removing the prescribed affine data. -/
def InitialBound (α T : ℝ) (w : ℝ → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ T → t ≤ 1 → ‖w t‖ ≤ C * t^α

variable {u w : ℝ → E}

omit [NormedSpace ℂ E] in
theorem InitialBound.add (hu : InitialBound α T u) (hw : InitialBound α T w) :
    InitialBound α T (fun t => u t + w t) := by
  obtain ⟨C,hC,h₁⟩ := hu
  obtain ⟨D,hD,h₂⟩ := hw
  refine ⟨C+D,add_nonneg hC hD,fun t ht hT h => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h₁ t ht hT h) (h₂ t ht hT h))

omit [NormedSpace ℂ E] in
theorem InitialBound.sum {U : ℕ → ℝ → E} (n : ℕ)
    (h : ∀ i : ℕ, InitialBound α T (U i)) :
    InitialBound α T (fun t => ∑ i ∈ range n, U i t) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun _ _ _ _ => by simp⟩
  | succ n ih => simpa only [sum_range_succ] using ih.add (h n)

variable [CompleteSpace E]

theorem impulse_initial_bound (h : Stable k α cfl β θ) (hm : sectorial M) (hn : 1 ≤ m) :
    InitialBound α T (impulse M m α) := by
  obtain ⟨C,hC,h₁⟩ := continuous_initial h hm m
  refine ⟨C,hC.le,fun t ht _ ht' => ?_⟩
  rw [impulse_exact h hm hn ht,exactPulse]
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hn
  exact (h₁ _ ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge ht ht' (by linarith)) hC.le)

theorem mode_initial_bound (h : Stable k α cfl β θ) (hm : sectorial M) (hn : 1 ≤ m)
    (x : E) : InitialBound α T (fun t => impulse M m α t x) := by
  obtain ⟨C,hC,h₁⟩ := impulse_initial_bound (T := T) h hm hn
  refine ⟨C*‖x‖,mul_nonneg hC (norm_nonneg _),fun t ht hT ht' => ?_⟩
  rw [mul_right_comm]
  exact ((impulse M m α t).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (h₁ t ht hT ht') (norm_nonneg _))

theorem duhamel_initial_bound (h : Stable k α cfl β θ) (hm : sectorial M)
    (hn : 1 ≤ m) {D : ℝ → E} (hD : IntegrableOn D (Ioo 0 T)) :
    InitialBound α T (duhamel (impulse M m α) D) := by
  obtain ⟨C,hC,h₁⟩ := impulse_initial_bound (T := T) h hm hn
  refine ⟨C * (∫ s in Ioo 0 T, ‖D s‖),
    mul_nonneg hC (integral_nonneg fun _ => norm_nonneg _),fun t ht hT ht' => ?_⟩
  have hi : IntegrableOn D (Ioo 0 t) := hD.mono_set (Ioo_subset_Ioo le_rfl hT)
  have he : ‖duhamel (impulse M m α) D t‖ ≤
      ∫ s in Ioo 0 t, C*t^α * ‖D s‖ := by
    apply (norm_integral_le_integral_norm _).trans
    refine integral_mono_ae (duhamel_int (impulse_cont h hm hn) hi).norm
      (hi.norm.const_mul _) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    have hs' := sub_pos.mpr hs.2
    have hle := sub_le_self t hs.1.le
    exact ((impulse M m α (t-s)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((h₁ _ hs' (hle.trans hT) (hle.trans ht')).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs'.le hle h.pos.le) hC)) (norm_nonneg _))
  rw [integral_const_mul] at he
  rw [mul_right_comm]
  exact he.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hD.norm
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ hs =>
      Ioo_subset_Ioo le_rfl hT hs)) (by positivity))

theorem forced_initial_bound (h : Stable k α cfl β θ) (hm : sectorial M)
    (hn : 1 ≤ m) {Y : ℕ → ℝ → E} (hD : IntegrableOn (Y m) (Ioo 0 T)) (Av Ab : E) :
    InitialBound α T (forced M m α Av Ab Y) := by
  have hs := InitialBound.sum (U := fun i t => impulse M (i+1) α t (Y i 0)) (T := T)
    m (fun i => mode_initial_bound h hm (Nat.succ_pos i) _)
  exact (((mode_initial_bound h hm le_rfl Av).add
    (mode_initial_bound h hm (by decide : 1 ≤ 2) Ab)).add hs).add
    (duhamel_initial_bound h hm hn hD)

#print axioms forced_initial_bound

end NonLocalLib.Application.H9Continue
