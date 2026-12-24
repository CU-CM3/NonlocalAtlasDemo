module

public import NonLocalLib.Application.N3EnergyForcing
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · The physical load and the paired source

Tao, Tian and Du (2017), (25), (29)–(31). The translated
reflected integral equals the integrated displacement
correction at every interior point, including profiles of
infinite first moment in the homogeneous problem.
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

variable {δ a x s M : ℝ} {k : ℝ → ℝ≥0} {f : ℝ → ℝ}

theorem affine_jump_load (p : Radial k δ) (hd : 0 < δ) (hx : x ∈ J)
    (h : a = 0 ∨ MomentOne k) :
    Integrable (HalfRow.jump (fun t => a*t) x) (increments k) ∧
    (∫ s, HalfRow.jump (fun t => a*t) x s ∂increments k) = flux δ k a x := by
  rcases h with rfl|hi
  · have hz : HalfRow.jump (fun t => 0*t) x = fun _ => (0:ℝ) := by
      funext t
      simp [HalfRow.jump]
    rw [hz,integral_zero]
    exact ⟨integrable_zero _ _ _,by simp [flux]⟩
  obtain ⟨_,i,e⟩ := affine_response p hi hd hx a
  obtain ⟨j,h⟩ := spatial_jump p hx i
  exact ⟨j,h.trans e⟩

theorem forcing_measurable (a : ℝ) (m : Measurable f) :
    Measurable (fun t : ℝ × ℝ => forcing a f t.1 t.2) := by
  simp only [forcing,correction,jump_affine]
  have h : MeasurableSet {t : ℝ × ℝ | t.2 ≤ t.1} := measurableSet_le measurable_snd measurable_fst
  exact Measurable.add (Measurable.sub (by fun_prop) (Measurable.ite h measurable_const
    (by fun_prop))) (Measurable.ite h measurable_const (by fun_prop))

theorem load_integral (p : Radial k δ) (hd : 0 < δ) (hx : x ∈ J)
    (h : a = 0 ∨ MomentOne k) (m : Measurable f) (b : ∀ y, |f y| ≤ M) :
    Integrable (forcing a f x) (increments k) ∧
    (∫ s, forcing a f x s ∂increments k) = load δ k a f x := by
  have i : Integrable (correction f x) (increments k) := by
    have j : Measurable (correction f x) := by
      unfold correction
      exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
        (by fun_prop)
    apply (p.horizon.finite.const_mul M).mono' j.aestronglyMeasurable
    filter_upwards [p.horizon.range] with t ht
    rw [Real.norm_eq_abs]
    exact correction_bound b hx.1.le ht.1
  obtain ⟨j,e⟩ := affine_jump_load p hd hx h
  have l := p.horizon.finite.mul_const (f x)
  refine ⟨(l.sub i).add j,?_⟩
  unfold forcing load
  have t : Integrable (fun s => s^2*f x - correction f x s) (increments k) := l.sub i
  rw [integral_add t j,integral_sub l i,integral_mul_const,p.horizon.unit,
    one_mul,reflection_eq p hx,e]

theorem load_restrict (δ : ℝ) (k : ℝ → ℝ≥0) (f : ℝ → ℝ) (a : ℝ) (hx : x ∈ body δ) :
    load δ k a (restrictBody δ f) x = load δ k a f x := by
  have e : reflected δ k (restrictBody δ f) x = reflected δ k f x := by
    funext y
    by_cases hy : y ∈ Ioc 0 (1+δ)
    · rw [reflected,reflected,indicator_of_mem hy,indicator_of_mem hy,
        restrict_val f hx,restrict_val f (Ioc_subset_Icc_self hy)]
    · simp [reflected,hy]
  rw [load,load,e,restrict_val f hx]

theorem forcing_restrict (f : ℝ → ℝ) (a : ℝ) (hx : x ∈ body δ) (hs : s ∈ Icc 0 δ) :
    forcing a (restrictBody δ f) x s = forcing a f x s := by
  simp only [forcing,correction,restrict_val _ hx]
  split
  · rfl
  next h =>
    have hy : s-x ∈ body δ := ⟨by linarith,by linarith [hx.1,hs.2]⟩
    rw [restrict_val _ hy]

#print axioms load_integral

end NonLocalLib.Application.N3.Mixed
