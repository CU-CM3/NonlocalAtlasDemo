module

public import NonLocalLib.Application.N3EnergyAdmissible
public import NonLocalLib.Application.N3EnergyDisplacement
public import NonLocalLib.Application.N3EnergySplit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Testing the short-displacement equation twice

The identical short bonds of a test and its translate
cancel up to a term controlled by the second moment of
the short part of the kernel. No pointwise equation at
the nonlocal solution is used.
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

variable {x R h ε M B δ r : ℝ} {k v η H G P : ℝ → ℝ}

theorem shift_pair (w : Window x R) (hη : Supported η x R) (hh : |h| ≤ R)
    (i : Integrable (fun y => move h η y * H y) μ) :
    Integrable (fun y => η y * H (y+h)) μ ∧
      (∫ y in J, move h η y * H y) = ∫ y in J, η y * H (y+h) := by
  let T (y : ℝ) := move h η y * H y
  have z (y : ℝ) (hy : y ∉ J) : T y = 0 := by
    have a : 2*R ≤ |y-x| := le_of_not_gt fun l =>
      hy (w.interior y (by linarith [w.radius]))
    unfold T
    rw [hη.move hh y a,zero_mul]
  have z' (y : ℝ) (hy : y ∉ J) : η y * H (y+h) = 0 := by
    have a : R ≤ |y-x| := le_of_not_gt fun l =>
      hy (w.interior y (by linarith [w.radius]))
    rw [hη y a,zero_mul]
  have j : Integrable T := by
    have e : (J).indicator T = T := by
      funext y
      by_cases hy : y ∈ J
      · exact indicator_of_mem hy _
      rw [indicator_of_notMem hy,z _ hy]
    have j : IntegrableOn T J volume := i
    have l := j.integrable_indicator measurableSet_Ioo
    rw [e] at l
    exact l
  have d : (fun y => η y * H (y+h)) = fun y => T (y+h) := by
    funext y
    simp [T,move]
  constructor
  · rw [d]
    exact (j.comp_add_right h).integrableOn
  change (∫ y in J, T y) = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero z,
    setIntegral_eq_integral_of_forall_compl_eq_zero z',d,integral_add_right_eq_self]

theorem translated_comparison (a : Setup v x R ε B M)
    (p : Profile ℝ k) (hd : δ ∈ Ioc (0:ℝ) 1) (law : NearLaw δ k v G P r)
    (hv : EnergyField δ k v) (hh : |h| ≤ R) (hr : r ≤ R)
    (e : η = probe v x ε B h) :
    Integrable (fun y => η y * reduced v G P y) μ ∧
    Integrable (fun y => η y * reduced v G P (y+h)) μ ∧
    (∫ y in J, η y * reduced v G P y) +
      (-(2*B) * ∫ y in J, η y) * nearMass (kernel k δ) r ≤
      ∫ y in J, η y * reduced v G P (y+h) := by
  have he : ZeroTest δ k η := by
    have z := a.admissible p hd hv (b := 0) (by rw [abs_zero];exact a.radius.le) hh
    have t : move 0 (probe v x ε B h) = η := by funext y;simp [move,e]
    rw [t] at z
    exact z
  have he' : ZeroTest δ k (move h η) := by
    rw [e]
    exact a.admissible p hd hv hh hh
  have sup : Supported η x R := e.symm ▸ a.support h
  have q := kernel_radial p hd.1
  obtain ⟨i,b⟩ := law.equation _ he
  obtain ⟨j,c⟩ := law.equation _ he'
  obtain ⟨l,t⟩ := shift_pair a.toWindow sup hh j
  refine ⟨i,l,?_⟩
  rw [← b,← t,← c]
  have f := (bond_formula p hd.1 hv he.toEnergyField).1
  have g := (bond_formula p hd.1 hv he'.toEnergyField).1
  unfold nearMass
  rw [← integral_const_mul,← integral_add f.integrableOn
    (q.horizon.finite.integrableOn.const_mul _)]
  apply integral_mono_ae (f.integrableOn.add (q.horizon.finite.integrableOn.const_mul _)) g.integrableOn
  filter_upwards [q.horizon.range.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem measurableSet_Iio] with s hs hsr
  exact short_gap a.toWindow hd sup e hh hs ((le_of_lt hsr).trans hr) hv.square he he'

#print axioms translated_comparison

end NonLocalLib.Application.N3.Mixed
