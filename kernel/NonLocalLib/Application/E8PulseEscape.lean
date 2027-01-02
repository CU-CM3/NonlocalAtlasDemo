module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulseMoving
public import NonLocalLib.Application.E8PulseSeparation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · At positive time the unit data escape every compact set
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

theorem escape (hj : Realizes α c J) (ht : 0 < T) (K : Set X) (hK : IsCompact K) :
    ∃ x u, UnitData J x ∧ Solution J T x u ∧ u T ∉ K := by
  choose x u hx hu h₁ h₂ using fun n => motion hj ht (tiny_pos n)
  by_contra hn
  have h (n : ℕ) : u n T ∈ K := by
    by_contra h'
    exact hn ⟨x n,u n,hx n,hu n,h'⟩
  obtain ⟨y,_,σ,hs,hy⟩ := hK.tendsto_subseq (x := fun n => u n T) h
  have hδ := tiny_tends.comp hs.tendsto_atTop
  have hd : Tendsto (fun n => u (σ n) T-x (σ n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => h₂ (σ n))
    simpa using hδ.const_mul T
  have he : Tendsto (fun n => x (σ n)) atTop (𝓝 y) := by
    simpa only [Function.comp_def,sub_sub_cancel,sub_zero] using hy.sub hd
  have hz : y = 0 := by
    apply separate hj
    intro z h
    have ht' : Tendsto (fun n => |⟪z,x (σ n)⟫|) atTop (𝓝 0) :=
      squeeze_zero (fun _ => abs_nonneg _) (fun n => h₁ (σ n) z h) hδ
    exact abs_eq_zero.mp (tendsto_nhds_unique ((tendsto_const_nhds.inner he).abs) ht')
  have ht' : Tendsto (fun n => ‖x (σ n)‖) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (.of_forall fun n => (hx (σ n)).1.symm)
  have hall := tendsto_nhds_unique he.norm ht'
  rw [hz,norm_zero] at hall
  exact zero_ne_one hall

#print axioms escape

end NonLocalLib.Application.E8.Pulse
