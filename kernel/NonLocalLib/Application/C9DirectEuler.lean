module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectAttainment
public import NonLocalLib.Application.C9DirectDirections
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · The Euler identity in all zero-exterior directions
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.C9.Direct

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open NonLocalLib.Application.C10 (grad normalization)
open NonLocalLib.Application.C10.Inversion hiding riesz
open NonLocalLib.Application.C10.Average
open scoped ContDiff
open Dirichlet Rotation Scale

variable {n : ℕ} {s p q : ℝ}
local notation "X" => Space n
variable {f : Space n → ℝ} {Ω : Set (Space n)}

variable [Fact (1 ≤ ENNReal.ofReal p)]

variable [NeZero n]


open PowerMinimum

variable {F : Space n → Space n → ℝ} {g φ : Space n → ℝ}
    {Q : Space n → Space n → Space n}


theorem euler (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : allowed Ω s p g) (hF : Density volume p F) (hd : spatialDerivative F Q)
    (hφ : BesselRange s φ (ENNReal.ofReal p))
    {z : Graph n p} (hz : winner Ω s φ F g z) : solves Ω s Q g z := by
  obtain ⟨w,hw⟩ := datum hs hl hp hφ
  obtain ⟨L,hL⟩ := load_exists hs hl hp ho hb hg
  unfold represents at hL
  obtain ⟨u,rfl⟩ := (closure_eq hs hl hp).le hz.1.1
  have hu := (match_data hs hl hp hw u).mp hz.1
  intro y hy hzero
  obtain ⟨v,rfl⟩ := (closure_eq hs hl hp).le hy
  rw [← state_eq hs hl hp] at hzero
  let G := field n hs hl hp
  have hmin (t : ℝ) : PowerMinimum.energy F G L u ≤ PowerMinimum.energy F G L (u+t • v) := by
    have hv := (match_data hs hl hp hw _).mpr (along_class hs hu hzero t)
    unfold G
    rw [energy_eq hl hp (g:=g) (Ω:=Ω) hL,energy_eq hl hp (g:=g) (Ω:=Ω) hL]
    exact hz.2.2 _ hv
  have h := stationary hF (zero_lt_one.trans hp) (B:=fun x z => innerSL ℝ (Q x z)) hd
    (field n hs hl hp) L u v hmin
  simp only [innerSL_apply_apply,field_eq,hL,state_eq hs hl hp] at h
  exact h

end NonLocalLib.Application.C9.Direct
