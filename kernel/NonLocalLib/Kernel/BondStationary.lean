module

public import NonLocalLib.Kernel.BondMinimum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Euler equation at a minimum, with only directional derivatives
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.BondMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

variable {S : X →L[ℝ] Y} {ψ : X → ℝ} {c L θ : ℝ}

theorem variation {u v : X} {D : ℝ} {b : StrongDual ℝ X}
    (hm : ∀ y, potential S ψ b u ≤ potential S ψ b y)
    (hd : HasDerivAt (fun t : ℝ => ψ (u + t • v)) D 0) :
    ⟪S u,S v⟫ + D = b v := by
  let g (t : ℝ) := u + t • v
  have h : HasDerivAt g v 0 := by
    simpa only [one_smul,id_eq] using
      (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u)
  have hS := S.hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  have hb := b.hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  have ht := (((hS.norm_sq).div_const 2).add hd).sub hb
  have hmin : IsLocalMin (fun t : ℝ => potential S ψ b (g t)) 0 := by
    have hg : g 0 = u := by simp [g]
    exact Eventually.of_forall fun t => by
      change potential S ψ b (g 0) ≤ potential S ψ b (g t)
      rw [hg]
      exact hm (g t)
  have he := hmin.hasDerivAt_eq_zero ht
  simp only [Function.comp_apply,g,zero_smul,add_zero] at he
  linarith only [he]

end NonLocalLib.Kernel.BondMinimum
