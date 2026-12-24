module

public import NonLocalLib.Application.N3EnergyMoments
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Interior continuity of the right-hand side

The source f uses the smooth extension from (26) or (28).
There is no assumption of continuity for the nonlocal
solution. This argument works for arbitrary slopes a.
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

variable {q : ℝ → ℝ≥0} {r x a δ : ℝ} {f : ℝ → ℝ}

theorem load_continuous (p : Radial q δ) (mono : AntitoneOn q (Ioi 0))
    (hd : 0 < δ) (c : ContinuousOn f (body δ)) (a : ℝ) :
    ContinuousOn (load δ q a f) J := by
  intro x hx
  let r := x/2
  have hr : 0 < r := half_pos hx.1
  have small : r < x := half_lt_self hx.1
  have ci : ContinuousAt f x :=
    (c.mono (Ioo_subset_Ico_self.trans (left_subset hd))).continuousAt (isOpen_Ioo.mem_nhds hx)
  have i : IntegrableOn (fun y => y^2) (body δ) := (continuous_pow 2).integrableOn_Icc
  have j : IntegrableOn (fun y => y^2*f y) (body δ) :=
    ((continuous_pow 2).continuousOn.mul c).integrableOn_compact isCompact_Icc
  have l : IntegrableOn (fun _ => (1:ℝ)) (body δ) := integrableOn_const measure_Icc_lt_top.ne
  have m : IntegrableOn (fun y => y) (Icc (-δ) 0) := continuous_id.integrableOn_Icc
  have n : IntegrableOn (fun _ => (1:ℝ)) (Icc (-δ) 0) := integrableOn_const measure_Icc_lt_top.ne
  have a₀ := (averaged_continuous p mono hr i).comp continuous_neg
  have a₁ := (averaged_continuous p mono hr j).comp continuous_neg
  have a₂ := (averaged_continuous p mono hr l).comp continuous_neg
  have a₃ := (averaged_continuous p mono hr (c.integrableOn_compact isCompact_Icc)).comp continuous_neg
  have a₄ := averaged_continuous p mono hr m
  have a₅ := averaged_continuous p mono hr n
  have h₁ := (a₀.continuousAt.mul ci).add a₁.continuousAt
  have h₂ := ((a₂.continuousAt.mul ci).add a₃.continuousAt).mul (continuousAt_id.pow 2)
  have h₃ := (a₄.continuousAt (x := x)).sub (a₅.continuousAt.mul continuousAt_id)
  apply ContinuousAt.continuousWithinAt
  apply ((ci.sub ((h₁.sub h₂).div_const 2)).add
    ((continuousAt_const (y := 2*a)).mul h₃)).congr
  filter_upwards [Ioi_mem_nhds small] with y hy
  exact (congrArg₂ (·+·)
    (congrArg (f y - ·) (reflected_averages p mono hr (le_of_lt hy) c))
    (flux_averages p mono hr (le_of_lt hy) a)).symm

#print axioms load_continuous

end NonLocalLib.Application.N3.Mixed
