module

public import NonLocalLib.Application.H9ContinueVolterraSmall
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Recover the initial velocity in the diffusion-wave case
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

variable [CompleteSpace E] {Y : ℕ → ℝ → E} {v Av b Ab : E} {u : ℝ → E}

/-- The linear coefficient in the diffusion-wave equation is the
right-hand derivative of the actual solution at zero. -/
theorem VolterraSolution.initial_velocity (hu : VolterraSolution M α T v b (Y 0) u)
    (h : Stable k α cfl β θ) (hm : sectorial M) (ha : 1 < α) (ha' : α < 2)
    (hT : 0 < T) (hn : 1 ≤ m) (hY : WeakTimeDerivatives Y m T)
    (hD : IntegrableOn (Y m) (Ioo 0 T)) (hv : graph M v Av) (hb : graph M b Ab) :
    HasDerivWithinAt u b (Ici 0) 0 := by
  have he := hu.unique (trajectory_solves h hm hn hY hD hv hb) h hm ha' hT
  obtain ⟨C,hC,hc⟩ := forced_initial_bound h hm hn hD Av Ab
  have hp := sub_pos.mpr ha
  have hl : Tendsto (fun t : ℝ => C*t^(α-1)) (𝓝[≥] (0:ℝ)) (𝓝 0) := by
    have hh := (Real.continuous_rpow_const hp.le).continuousWithinAt (x := (0:ℝ)) (s := Ici 0)
    simpa only [Real.zero_rpow hp.ne',mul_zero] using hh.tendsto.const_mul C
  rw [hasDerivWithinAt_iff_tendsto]
  refine squeeze_zero' (Eventually.of_forall (fun _ => mul_nonneg
    (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))) ?_ hl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hT),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht ht₁ ht₂
  have ht' : 0 ≤ t := ht
  have htT : t ≤ T := le_of_lt ht₁
  have ht1 : t ≤ 1 := le_of_lt ht₂
  rcases ht'.eq_or_lt with rfl|ht'
  · simp [Real.zero_rpow hp.ne']
  rw [he ⟨ht'.le,htT⟩,hu.initial,sub_zero,Real.norm_eq_abs,abs_of_pos ht',trajectory]
  have hx : (t:ℂ) • b = t • b := by rfl
  rw [hx,show v + t • b + forced M m α Av Ab Y t - v - t • b =
      forced M m α Av Ab Y t by abel]
  refine (mul_le_mul_of_nonneg_left (hc t ht' htT ht1) (inv_nonneg.mpr ht'.le)).trans_eq ?_
  rw [Real.rpow_sub_one ht'.ne']
  ring

#print axioms VolterraSolution.initial_velocity

end NonLocalLib.Application.H9Continue
