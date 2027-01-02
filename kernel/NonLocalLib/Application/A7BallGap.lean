module

public import NonLocalLib.Application.A7BallRate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A7 · Identification and simplicity of the first centered mode
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.A7.Threshold

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Semigroup NonLocalLib.Application.A7.Fifth
open RadialMoment Jump.Square
open Real Module

open ProfileFlow RayleighFlow

variable {a c : ℝ} {J : Space → ℝ}

theorem Realizes.gap_eq (hJ : Realizes a c J) : gap J Ω = rate a c := by
  have h₁ := Sixth.rate_floor opened bounded hJ.law.continuous hJ.law.base.nonneg
    hJ.law.base.even 0 origin
  change gap J Ω ≤ degree J Ω 0 at h₁
  rw [hJ.degree_eq origin,show D a 0 = 0 by simp [D,q],mul_zero,add_zero] at h₁
  refine le_antisymm h₁ ?_
  obtain ⟨k,hk,hs⟩ := restricted_rate opened bounded hJ.law.continuous hJ.law.base.even
  obtain ⟨B,hB,_⟩ := square_action k k μ
  have ha := jump_acts k (degree_ae opened hk) hB
  rw [gap,← same_gap opened k hk,← beta_eq k hs B hB]
  have hn : (ratios B zeroAverage).Nonempty :=
    ⟨_,singular hJ.tuned,hJ.tuned.singular_mean,hJ.tuned.singular_ne,rfl⟩
  apply le_csInf hn
  rintro _ ⟨u,hu,hne,rfl⟩
  have he := hJ.shifted hk ha u
  have ht : ⟪u,B u + rate a c • u⟫ ≤ 0 :=
    he.trans_le (mul_nonpos_of_nonneg_of_nonpos hJ.pos.le
      (hJ.tuned.comparison (Lp.memLp u) hu).1)
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at ht
  rw [le_div_iff₀ (by positivity : 0 < ‖u‖^2)]
  linarith

theorem Realizes.excess_eq (hJ : Realizes a c J) {x} (hx : x ∈ Ω) :
    excess J Ω x = c*V*D a x := by
  rw [excess,hJ.degree_eq hx,hJ.gap_eq,add_sub_cancel_left]

theorem Realizes.mode_iff (hJ : Realizes a c J) (u : State) :
    Mode J Ω (excess J Ω) u ↔ defect a (⇑u) =ᵐ[μ] 0 := by
  apply eventually_congr
  filter_upwards [Threshold.inside] with x hx
  rw [hJ.excess_eq hx,hJ.gain_eq _ hx,defect,Pi.zero_apply]
  constructor
  · intro h
    apply mul_left_cancel₀ hJ.pos.ne'
    linarith only [h]
  intro h
  linarith only [congrArg (c * ·) h]

theorem Realizes.singular_mode (hJ : Realizes a c J) :
    Mode J Ω (excess J Ω) (singular hJ.tuned) := by
  rw [hJ.mode_iff]
  have he : ⇑(singular hJ.tuned) =ᵐ[μ] ψ a := hJ.tuned.vector.coeFn_toLp
  filter_upwards [he,hJ.tuned.eigen] with x hx hy
  have hg : K a (⇑(singular hJ.tuned)) x = K a (ψ a) x :=
    integral_congr_ae (he.mono fun y hv => congrArg (raw a x y * ·) hv)
  rw [defect,hg,hy,hx,sub_self,Pi.zero_apply]

theorem Realizes.simple (hJ : Realizes a c J) (u : State)
    (hu : Mode J Ω (excess J Ω) u) : u = component (⇑u) • singular hJ.tuned := by
  have he := hJ.tuned.classify (Lp.memLp u) ((hJ.mode_iff u).mp hu)
  apply Lp.ext
  filter_upwards [he,Lp.coeFn_smul (component (⇑u)) (singular hJ.tuned),
    hJ.tuned.vector.coeFn_toLp] with x hx hy hz
  rw [hy,Pi.smul_apply,smul_eq_mul,hx]
  unfold singular
  rw [hz]

end NonLocalLib.Application.A7.Threshold
