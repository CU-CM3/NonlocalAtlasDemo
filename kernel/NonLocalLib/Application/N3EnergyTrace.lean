module

public import NonLocalLib.Application.N3EnergyLocal
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Natural boundary traces in the Neumann problem

Tao, Tian and Du (2017), (17), pp. 286–288. For every
compatible L² load we construct the unique weak solution.
It has a C¹ representative with zero derivatives at both
endpoints and distributional second derivative equal to −f.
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

variable {f u : Y}

theorem local_unique (f : Y) (zero : (∫ x in J, f x) = 0) :
    ∃! u, LocalEquation f u := by
  have a := local_solution (Lp.memLp f) zero
  let u := onBar a.square.asLp
  have eq : ⇑u =ᵐ[μ] localInverse f := (onBar_ae _).trans
    (a.square.coe_asLp.filter_mono (ae_mono Measure.restrict_le_self))
  have h : LocalEquation f u := by
    obtain ⟨d,s,w⟩ := a.weak
    refine ⟨(integral_congr_ae eq).trans a.zero,d,
      gradient_of_primitive (sobolev_change s eq.symm),?_⟩
    exact fun v e i g => w v e (g.sobolev i)
  exact ⟨u,h,fun _ b => b.unique h⟩

theorem trace_left (f : Y) : flux f 0 = 0 := by
  have e : Iio (0:ℝ) ∩ J = ∅ := by
    ext x
    exact ⟨fun h => (h.2.1.not_ge (le_of_lt h.1)).elim,fun h => h.elim⟩
  rw [flux,primitive,Measure.restrict_restrict measurableSet_Iio,e]
  simp

theorem trace_right (zero : (∫ x in J, f x) = 0) : flux f 1 = 0 := by
  have e : Iio (1:ℝ) ∩ J = J := inter_eq_self_of_subset_right fun _ hx => hx.2
  rw [flux,primitive,Measure.restrict_restrict measurableSet_Iio,e,zero,neg_zero]

/-- A representative of u satisfying the natural traces. Its
continuous slope is the negative integral of the load. -/
theorem LocalEquation.traces (a : LocalEquation f u)
    (zero : (∫ x in J, f x) = 0) :
    ∃ U D : ℝ → ℝ, ⇑u =ᵐ[μ] U ∧ (∀ x, HasDerivAt U (D x) x) ∧ Continuous D ∧
      Gradient u D ∧ Gradient D (fun x => -f x) ∧ D 0 = 0 ∧ D 1 = 0 := by
  have b := local_solution (Lp.memLp f) zero
  have eq : ⇑u =ᵐ[μ] localInverse f := by
    have h : extend u = b.square.asLp := (local_iff.mp a).unique b
    refine (extend_on u).symm.trans ?_
    rw [h]
    exact b.square.coe_asLp.filter_mono (ae_mono Measure.restrict_le_self)
  have hc : Continuous (flux f) :=
    (primitive_cont ((Lp.memLp f).integrable (by norm_num))).neg
  have s : Sobolev u (flux f) := sobolev_change (centered_primitive (continuous_sq hc)) eq.symm
  have dd : Sobolev (flux f) (fun x => -f x) := by
    refine ⟨(Lp.memLp f).neg,0,?_⟩
    filter_upwards with x
    rw [zero_add,flux,primitive,primitive,integral_neg]
  obtain ⟨c,hc'⟩ := s.representative
  refine ⟨fun x => c + ∫ y in (0:ℝ)..x, flux f y,flux f,?_,?_,hc,
    gradient_of_primitive s,gradient_of_primitive dd,trace_left f,trace_right zero⟩
  · filter_upwards [hc',ae_restrict_mem measurableSet_Ioo] with x hx hx'
    exact hx.trans (congrArg (c+·) (primitive_eq _ hx'))
  · intro x
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add c

#print axioms local_unique
#print axioms LocalEquation.traces

end NonLocalLib.Application.N3.Energy
