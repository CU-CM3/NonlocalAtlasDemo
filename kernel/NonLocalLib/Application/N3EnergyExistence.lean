module

public import NonLocalLib.Application.N3EnergyCollar
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Solvability of the mixed energy problem

Tao, Tian and Du (2017), pp. 289–292. We invert the bond
form with a right volume constraint, transfer from the
ambient L² data to the physical interval and identify all
solutions up to null sets. The load may be arbitrary in L².
For the actual corrected load we derive this membership.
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

open NonLocalLib.Kernel.BondGraph

variable {k F G v f : ℝ → ℝ} {δ a : ℝ}

theorem weak_graph_iff (eq : G =ᵐ[μ] F) :
    WeakEquation δ k v F ↔ Weak (body δ) L False k δ G v := by
  have e (η : ℝ → ℝ) : (∫ x in L, G x * η x) = ∫ x in J, η x * F x := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ico]
    refine integral_congr_ae ?_
    filter_upwards [eq] with x hx
    exact (congrArg (· * η x) hx).trans (mul_comm _ _)
  exact ⟨fun h => ⟨zero_test_iff.mp h.toZeroTest,fun η t =>
      (h.equation η (zero_test_iff.mpr t)).trans (e η).symm⟩,
    fun h => ⟨zero_test_iff.mpr h.toAdmissible,fun η t =>
      (h.equation η (zero_test_iff.mp t)).trans (e η)⟩⟩

theorem mixed_solver (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (hd : δ ∈ Ioc (0:ℝ) 1) (i : MemLp F 2 μ) :
    ∃ v, WeakEquation δ k v F ∧ ∀ w, WeakEquation δ k w F → w =ᵐ[volume] v := by
  obtain ⟨C,hC,pc⟩ := collar_poincare p mono hd
  obtain ⟨A,_,solve⟩ := BondGraph.inverse (body_meas _) measurableSet_Ico
    measure_Ico_lt_top.ne p hd.1 hC.le pc
  have ext : MemLp ((J).indicator F) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr i
  let g := ext.toLp _
  have eq : ⇑g =ᵐ[μ] F := by
    filter_upwards [ext.coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with x hx hi
    exact hx.trans (indicator_of_mem hi _)
  obtain ⟨⟨u,b,e⟩,unique⟩ := solve g
  refine ⟨u,(weak_graph_iff eq).mpr b,fun w h => ?_⟩
  exact (unique w ((weak_graph_iff eq).mp h)).symm.trans e

theorem mixed_load_L2 (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (hd : δ ∈ Ioc (0:ℝ) 1) (first : a = 0 ∨ MomentOne (kernel k δ))
    (cont : ContinuousOn f (body δ)) :
    MemLp (load δ (kernel k δ) a f) 2 μ := by
  have q := kernel_radial p hd.1
  have c := load_continuous q (kernel_antitone p hd.1 mono) hd.1 cont a
  obtain ⟨C,hC⟩ := load_bounded q hd.1 first cont
  refine MemLp.of_bound (c.aestronglyMeasurable measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (Real.norm_eq_abs _).le.trans (hC x hx)

#print axioms mixed_solver
#print axioms mixed_load_L2

end NonLocalLib.Application.N3.Mixed
