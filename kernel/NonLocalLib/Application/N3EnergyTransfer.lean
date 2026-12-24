module

public import NonLocalLib.Application.N3EnergyEquation
public import NonLocalLib.Application.N3Horizon
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Transport of the nonlocal weak equation

Tao, Tian and Du (2017), (8), (10) and (16). We transfer
the equation in physical L²(Ω) to the zero extension used in
the convergence proof. Neither the test space nor the bond
integral gains interactions with the exterior.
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

variable {δ : ℝ} {k F : ℝ → ℝ} {f u : Y}

theorem member_restrict (p : Profile ℝ k) (hd : 0 < δ) {v : ℝ → ℝ}
    (t : Trial k δ v) :
    Member k δ (onBar t.square.asLp) ∧ ⇑(onBar t.square.asLp) =ᵐ[μ] v := by
  have eq : ⇑(onBar t.square.asLp) =ᵐ[μ] v :=
    (onBar_ae _).trans (t.square.coe_asLp.filter_mono (ae_mono Measure.restrict_le_self))
  have h := (finite_iff_bonds p hd t.square).mp t.finite
  exact ⟨⟨(bonds_congr eq).mpr h,(integral_congr_ae eq).trans t.zero⟩,eq⟩

theorem equation_iff (p : Profile ℝ k) (hd : 0 < δ) (load : ⇑f =ᵐ[μ] F) :
    Equation k δ f u ↔ Solution k δ F (cut u) := by
  constructor
  · rintro ⟨hu,w⟩
    refine ⟨(trial_cut p hd u).mpr hu,fun v t => ?_⟩
    obtain ⟨hv,ev⟩ := member_restrict p hd t
    rw [form_ae (cut_ae _) ev.symm,w _ hv]
    exact integral_congr_ae (load.mul ev)
  · intro a
    refine ⟨(trial_cut p hd _).mp a.toTrial,fun v hv => ?_⟩
    have e := a.weak _ ((trial_cut p hd v).mpr hv)
    rw [form_ae (cut_ae _) (cut_ae _)] at e
    exact e.trans (integral_congr_ae (load.symm.mul (cut_ae v)))

theorem nonlocal_unique (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (hd : 0 < δ) (f : Y) : ∃! u, Equation k δ f u := by
  obtain ⟨_,_,R,_,A,all⟩ := well_posed p mono hd
  exact ⟨R (A f),(all f).1,(all f).2.1⟩

/-- The corrected right-hand side of (15) on the physical
interval. The total function is only used at positive δ. -/
def corrected (k : ℝ → ℝ) (δ : ℝ) (f : Y) : Y :=
  if h : MemLp (ReflectedLoad.corrected k δ f) 2 μ then h.toLp _ else 0

theorem corrected_ae (p : Profile ℝ k) (hd : 0 < δ) (f : Y) :
    ⇑(corrected k δ f) =ᵐ[μ] ReflectedLoad.corrected k δ f := by
  have i := ReflectedLoad.mem p hd (Lp.stronglyMeasurable f).measurable (Lp.memLp f)
  rw [corrected,dite_eq_left i]
  exact i.coeFn_toLp

theorem corrected_zero (p : Profile ℝ k) (hd : 0 < δ)
    (zero : (∫ x in J, f x) = 0) : (∫ x in J, corrected k δ f x) = 0 :=
  (integral_congr_ae (corrected_ae p hd f)).trans
    ((ReflectedLoad.preserves p hd (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).trans zero)

#print axioms equation_iff
#print axioms nonlocal_unique
#print axioms corrected_zero

end NonLocalLib.Application.N3.Energy
