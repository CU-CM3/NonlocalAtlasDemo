module

public import NonLocalLib.Kernel.RegionNeumann
public import NonLocalLib.Kernel.PhaseBondLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Monotonicity and domain of the local Neumann operator

Its domain is contained in the gradient test space. This is useful
when passing from positive to zero viscosity.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.RegionField

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase RadialMass

variable {d : ℕ}

variable (D : Region d)

def minusLap (u e : Field D) := ∃ p b, Neumann D u p b ∧ e = -lap D b

theorem constant_law (r : ℝ) : minusLap D (Const (vol D) r) 0 :=
  ⟨0,0,neumann_constant D r,by simp [lap]⟩

theorem local_domain (u e : Field D) (h : minusLap D u e) : ∃ p, (grad D).test u p := by
  obtain ⟨p,_,h₁,_⟩ := h
  exact ⟨p,h₁.1⟩

theorem local_mono : ViscousPhase.MonotoneLaw (minusLap D) := by
  intro u v m n hm hn
  obtain ⟨p,b,hb,rfl⟩ := hm
  obtain ⟨q,c,hc,rfl⟩ := hn
  have h := (grad D).sub hb.1 hc.1
  rw [inner_sub_left,inner_neg_left,inner_neg_left,← hb.2.2 _ _ h,← hc.2.2 _ _ h,
    ← inner_sub_left]
  exact real_inner_self_nonneg

end NonLocalLib.Kernel.RegionField
