module

public import NonLocalLib.Application.N3EnergyDistribution
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Mean-zero Neumann weak solutions on the interval

Tao, Tian and Du (2017), (17)–(18), pp. 286–288.
The local space consists of mean-zero L² classes whose
distributional derivative belongs to L². The tests have
unrestricted boundary traces. Passing to the solver by
zero extension preserves exactly the weak equation.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Energy
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel
open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Neumann NonLocalLib.Kernel.Isotropic
open scoped Classical ContDiff RealInnerProductSpace

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J
local notation "X" => Lp ℝ 2 (volume : Measure ℝ)
local notation "Y" => Lp ℝ 2 μ

variable {u f : Y} {v d : ℝ → ℝ}

/-- The local weak equation in S₀. Only x in Ω enters each
pairing, and every test in S₀ is admitted. -/
def LocalEquation (f u : Y) : Prop :=
  (∫ x in J, u x) = 0 ∧
    ∃ d, Gradient u d ∧ ∀ v e, MemLp v 2 μ → Gradient v e → (∫ x in J, v x) = 0 →
      (∫ x in J, d x * e x) = ∫ x in J, f x * v x

theorem sobolev_mem (h : Sobolev v d) : MemLp v 2 μ := by
  obtain ⟨c,hc⟩ := h.representative
  have cont := primitive_cont (h.derivative.integrable (by norm_num))
  have i : MemLp (fun x => c+primitive d x) 2 μ := continuous_sq (continuous_const.add cont)
  exact i.ae_eq (EventuallyEq.symm hc)

theorem sobolev_change {w : ℝ → ℝ} (h : Sobolev v d) (eq : v =ᵐ[μ] w) :
    Sobolev w d := by
  obtain ⟨c,hc⟩ := h.representative
  exact ⟨h.derivative,c,eq.symm.trans hc⟩

theorem local_iff : LocalEquation f u ↔ LocalSolution f (cut u) := by
  constructor
  · rintro ⟨z,d,h,eq⟩
    refine ⟨cut_square _,cut_zero _,(integral_congr_ae (cut_ae _)).trans z,
      d,sobolev_change (h.sobolev (Lp.memLp u)) (cut_ae _).symm,?_⟩
    exact fun v e s => eq v e (sobolev_mem s) (gradient_of_primitive s)
  · intro a
    obtain ⟨d,h,eq⟩ := a.weak
    refine ⟨(integral_congr_ae (cut_ae _)).symm.trans a.zero,d,
      gradient_of_primitive (sobolev_change h (cut_ae _)),?_⟩
    exact fun v e i s => eq v e (s.sobolev i)

theorem LocalEquation.unique (a : LocalEquation f u) {w : Y} (b : LocalEquation f w) :
    u = w :=
  extend_isometry.injective ((local_iff.mp a).unique (local_iff.mp b))

#print axioms local_iff
#print axioms LocalEquation.unique

end NonLocalLib.Application.N3.Energy
