module

public import NonLocalLib.Application.N3EnergySmooth
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · The mixed source depends only on the interior data

The reflected density is supported on x + y ≤ δ for positive
x,y. Hence when δ ≤ 1 the extension of the prescribed local
right hand side beyond (0,1) is immaterial. In particular the
equation −u″ = f need only hold on the open interval.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {δ a : ℝ} {q : ℝ → ℝ≥0} {k f g v : ℝ → ℝ}

theorem load_eqOn (p : Radial q δ) (hd : δ ≤ 1) (e : EqOn f g J) :
    EqOn (load δ q a f) (load δ q a g) J := by
  intro x hx
  have r : reflected δ q f x = reflected δ q g x := by
    funext y
    by_cases hy : y ∈ Ioc (0:ℝ) (1+δ)
    · simp only [reflected,indicator_of_mem hy]
      by_cases h : x+y ≤ δ
      · have yj : y ∈ J := ⟨hy.1,by linarith only [hx.1,h,hd]⟩
        rw [e hx, e yj]
      · simp [p.supported _ (not_le.mp h)]
    simp only [reflected,indicator_of_notMem hy]
  simp only [load, e hx, r]

theorem weak_load_iff (e : EqOn f g J) :
    WeakEquation δ k v f ↔ WeakEquation δ k v g := by
  have ae : f =ᵐ[μ] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact e hx
  exact (weak_graph_iff (show f =ᵐ[μ] f from EventuallyEq.rfl)).trans (weak_graph_iff ae).symm

#print axioms load_eqOn
#print axioms weak_load_iff

end NonLocalLib.Application.N3.Mixed
