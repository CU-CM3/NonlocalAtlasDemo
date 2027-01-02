module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectDirections
public import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · The pure power satisfies the differentiable density hypotheses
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




open PowerMinimum

variable {F : Space n → Space n → ℝ} {g φ : Space n → ℝ}
    {Q : Space n → Space n → Space n}


def purePower (p : ℝ) (_ : X) (z : X) := ‖z‖ ^ p

def flux (p : ℝ) (_ : X) (z : X) : X := (p * ‖z‖ ^ (p-2)) • z

theorem pure_density (n : ℕ) (hp : 1 < p) :
    Density volume p (purePower (n:=n) p) := by
  constructor
  · unfold Function.uncurry purePower
    fun_prop
  · refine ae_of_all _ fun x => ⟨convex_univ,?_⟩
    intro u hu v hv a b ha hb h
    have he := (convexOn_norm convex_univ).2 hu hv ha hb h
    exact (Real.rpow_le_rpow (norm_nonneg _) he (zero_lt_one.trans hp).le).trans
      ((convexOn_rpow hp.le).2 (norm_nonneg u) (norm_nonneg v) ha hb h)
  · exact ⟨1,1,0,0,one_pos,one_pos,integrable_zero _ _ _,integrable_zero _ _ _,
      ae_of_all _ fun x z => by simp [purePower]⟩

theorem pure_diff (n : ℕ) (hp : 1 < p) :
    spatialDerivative (purePower (n:=n) p) (flux p) ∧
    ∀ x : Space n, ContDiff ℝ 1 (purePower p x) := by
  refine ⟨ae_of_all _ fun x z => ?_,fun _ => contDiff_norm_rpow hp⟩
  unfold flux
  rw [map_smul]
  exact hasFDerivAt_norm_rpow z hp

theorem flux_norm (hp : 1 < p) (x z : X) : ‖flux p x z‖ = p * ‖z‖ ^ (p-1) := by
  by_cases h : z = 0
  · simp [flux,h,Real.zero_rpow (sub_pos.mpr hp).ne']
  have := zero_lt_one.trans hp
  rw [flux,norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc,
    ← Real.rpow_add_one (norm_ne_zero_iff.mpr h),show p-2+1=p-1 by ring]

end NonLocalLib.Application.C9.Direct
