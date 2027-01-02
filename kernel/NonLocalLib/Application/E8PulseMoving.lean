module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulsePrepare
public import NonLocalLib.Application.E8PulseContraction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Trajectories near concentrated unit data
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E8.Pulse

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm NonLocalLib.Kernel.MintyStep
open NonLocalLib.Application.B8.Jump NonLocalLib.Application.B7.Flow

variable {α c M T r : ℝ}

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {J : X →L[ℝ] H}

open NonLocalLib.Application.E8.Boundary (clip clip_bound clip_eq clip_lip)
open Real (sinh arsinh)
variable {k : ℕ} {a b : ℝ}

variable {x y p q : X} {u w : ℝ → X} {g f : H}

def UnitData (J : X →L[ℝ] H) (x : X) :=
  ‖x‖ = 1 ∧ ∃ r ∈ Ioo (0:ℝ) 1, ∃ a : ℝ, 0 < a ∧ x = a • probe J r

theorem motion (hj : Realizes α c J) (ht : 0 < T) {ε : ℝ} (he : 0 < ε) :
    ∃ x u, UnitData J x ∧ Solution J T x u ∧
      (∀ z ∈ bounded 1 J, |⟪z,x⟫| ≤ ε) ∧ ‖u T-x‖ ≤ T*ε := by
  obtain ⟨r,hr,hs,h₁,h₂⟩ := small hj.upper c he
  obtain ⟨p,hp,hn⟩ := pulse_norm hj hr
  obtain ⟨a,ha,h₃,h₄⟩ := normalized hr.1 hp
  rw [hn] at h₄
  obtain ⟨hg,k,hk⟩ := pressure a hp
  obtain ⟨u,hu,hb⟩ := evolve hj ht hk hg
  refine ⟨_,u,⟨h₃,r,hr,a,ha,rfl⟩,hu,?_,?_⟩
  · intro z hz
    rw [real_inner_smul_right,abs_mul,abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left (bounded_pair hr.1 hz) ha.le).trans (h₄.trans h₁.le)
  · apply (hb T ⟨ht.le,le_rfl⟩).trans
    apply mul_le_mul_of_nonneg_left _ ht.le
    rw [norm_smul,Real.norm_of_nonneg (Real.arsinh_nonneg_iff.mpr ha.le)]
    refine le_trans (mul_le_mul_of_nonneg_right (logarithm hr ha (h₄.trans hs.le))
      (norm_nonneg p)) ?_
    rw [hn]
    exact h₂.le

#print axioms motion

end NonLocalLib.Application.E8.Pulse
