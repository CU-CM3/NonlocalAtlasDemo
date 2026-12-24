module

public import NonLocalLib.Application.N3EnergyOrdinary
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Finite-mass profiles and ordinary solutions

Tao, Tian and Du (2017), pp. 289–292. Under the common
choice of an integrable unit profile discussed on p. 291,
a finite row at each interior point already supplies all
the integrability needed in the strict comparison.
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

variable {δ : ℝ} {k v : ℝ → ℝ}

theorem mass_even (p : Profile ℝ k)
    (m : IntegrableOn k (Icc (0:ℝ) 1)) :
    Integrable (fun t => k |t|) := by
  let G := (Icc (0:ℝ) 1).indicator k
  have i : Integrable G := m.integrable_indicator measurableSet_Icc
  have pos (x : ℝ) (hx : 0 < x) : G x = k x := by
    by_cases h : x ≤ 1
    · simp [G,h,hx.le]
    simp [G,h,p.cutoff _ (lt_of_not_ge h)]
  have neg (x : ℝ) (hx : x < 0) : G x = 0 := by simp [G,hx.not_ge]
  refine (i.add i.comp_neg).congr ?_
  have n : ∀ᵐ y ∂volume, y ≠ (0:ℝ) := by simp [ae_iff]
  filter_upwards [n] with s hs
  change G s + G (-s) = k |s|
  rcases hs.lt_or_gt with h|h
  · rw [neg _ h,pos _ (neg_pos.mpr h),abs_of_neg h,zero_add]
  rw [pos _ h,neg _ (neg_neg_of_pos h),abs_of_pos h,add_zero]

theorem mass_scale (p : Profile ℝ k) (hd : 0 < δ)
    (m : IntegrableOn k (Icc (0:ℝ) 1)) :
    MassFinite (kernel k δ) := by
  unfold MassFinite
  refine (((mass_even p m).comp_div hd.ne').div_const (δ^3)).congr ?_
  filter_upwards with t
  rw [kernel_eq p hd (abs_nonneg _),abs_div,abs_of_pos hd]

theorem mass_first {q : ℝ → ℝ≥0} (p : Radial q δ) (_hd : 0 < δ)
    (m : MassFinite q) : MomentOne q := by
  have i : Integrable (fun s : ℝ => (q |s| : ℝ)) := m
  have j := p.measurable
  have b : Measurable (fun s : ℝ => (q |s| : ℝ) * |s|) := by fun_prop
  refine (i.mul_const δ).mono' b.aestronglyMeasurable ?_
  filter_upwards with t
  change ‖(q |t| : ℝ) * |t|‖ ≤ (q |t| : ℝ) * δ
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (q |t| : ℝ) * |t|)]
  rcases le_or_gt |t| δ with h|h
  · exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [p.supported _ h]
  simp

theorem mass_absolute (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1)) (hd : 0 < δ)
    (m : IntegrableOn k (Icc (0:ℝ) 1)) (rows : FiniteRows δ (kernel k δ) v) :
    MomentOne (kernel k δ) ∧ Absolute (kernel k δ) v := by
  have q := kernel_radial p hd
  have i := mass_scale p hd m
  have vi := finite_rows_l1 q hd (kernel_antitone p hd mono) rows
  exact ⟨mass_first q hd i,absolute_of_mass q i vi⟩

#print axioms mass_absolute

end NonLocalLib.Application.N3.Mixed
