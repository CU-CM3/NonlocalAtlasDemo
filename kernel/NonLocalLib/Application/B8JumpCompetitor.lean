module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import NonLocalLib.Kernel.JumpFormSupport
public import NonLocalLib.Kernel.JumpFormClosure
public import NonLocalLib.Application.B8JumpExponents
public import NonLocalLib.Application.B8JumpPulses
public import NonLocalLib.Kernel.JumpFormMidpoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# B8 · an energy drop on a thin boundary interval
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.B8.Jump

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm

variable {l r x y α c T : ℝ}

theorem obstruction (ha : 1/2 < α) (ha' : α < 1) (hc : 0 < c)
    (K : ℝ) (he : ∀ y ∈ V α c, energy (kernel α c) (pulse 0 1) ≤
      energy (kernel α c) y + K*‖pulse 0 1-y‖) : False := by
  have hα : 0 < α := by linarith
  have hs := scale_pos hc hα ha'
  obtain ⟨hu,hval⟩ := admissible hα ha' hc le_rfl zero_lt_one le_rfl
  rw [sub_zero,Real.one_rpow,mul_one] at hval
  apply impossible (K := 2*K) hs ha
  intro r hr hr'
  obtain ⟨hv,he'⟩ := admissible hα ha' hc hr.le hr' le_rfl
  obtain ⟨hd,hq⟩ := admissible hα ha' hc le_rfl hr hr'.le
  rw [sub_zero] at hq
  rw [← slice hr hr'] at hd hq
  obtain ⟨hm,hm'⟩ := middle_energy hu hv hd
  have ht := he _ hm
  rw [middle_dist,slice hr hr',mass hr,hm',hval,he',hq] at ht
  have hx := mul_le_mul_of_nonneg_left (Real.rpow_le_one (sub_pos.mpr hr').le
    (show 1-r ≤ 1 by linarith) (sub_pos.mpr ha').le) hs.le
  linarith only [hx,ht]

def PositivePath (α T : ℝ) (x : H) (u v : ℝ → H) :=
  u 0 = x ∧ Ascending.Path T u v ∧
    ∀ᵐ t : ℝ, t ∈ Ioo 0 T → Weak (Ioo 0 1) (kernel α (coeff α)) (u t) (v t)

/-- The datum 1 on the unit interval has finite energy, but cannot start
the equation with the positive sign when the order exceeds one half. -/
theorem pulse_failure (ha : 1/2 < α) (ha' : α < 1) :
    pulse 0 1 ∈ V α (coeff α) ∧
      ∀ T : ℝ, 0 < T → ¬ ∃ u v, PositivePath α T (pulse 0 1) u v := by
  have hα : 0 < α := by linarith
  have hc := positive hα ha'
  have hx := (admissible hα ha' hc le_rfl zero_lt_one le_rfl).1
  refine ⟨hx,?_⟩
  rintro T ht ⟨u,v,hu,hp,hw⟩
  have h₀ : u 0 ∈ V α (coeff α) := hu.symm ▸ hx
  have hn := nonneg α hc
  obtain ⟨K,_,hK⟩ := Ascending.necessary ht hp h₀ (lower _ _ (measurable _ _) hn)
    (hw.mono fun t h h' => (h h').supports (measurable _ _) hn)
  rw [hu] at hK
  exact obstruction ha ha' hc K hK

#print axioms pulse_failure

end NonLocalLib.Application.B8.Jump
