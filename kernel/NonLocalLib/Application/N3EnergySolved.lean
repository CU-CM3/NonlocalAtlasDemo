module

public import NonLocalLib.Application.N3EnergyLoadTransfer
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · A common representative for all mixed weak solutions

Tao, Tian and Du (2017), §3.2–3.3. Inverting the mixed form
first gives a solution class. The regularity and comparison
arguments then give a unique continuous version on (0,1)
with a prescribed exterior extension, and an actual
supremum bound. No solution or regularity of a nonlocal
state is an input to this result.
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

variable {δ a A : ℝ} {k u du F f g : ℝ → ℝ}

theorem common_solution (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (hd : δ ∈ Ioc (0:ℝ) 1) (first : a = 0 ∨ MomentOne (kernel k δ))
    (hA : 0 ≤ A) (r : FluxData A a u du f g)
    (zero : ∀ x ∈ Icc (1:ℝ) 2, u x = 0)
    (eq : EqOn F (load δ (kernel k δ) a f) J) :
    ∃! V, WeakEquation δ k V F ∧
      (∀ v, WeakEquation δ k v F → InteriorVersion δ k v F V) ∧
      sSup ((fun x => |V x-u x|) '' J) ≤ 8*(12*A+1)*δ^2 := by
  have c : ContinuousOn f (body δ) :=
    fun x hx => (r.load x (body_subset hd.2 hx)).continuousAt.continuousWithinAt
  obtain ⟨w,sw,uniq⟩ := mixed_solver p mono hd (mixed_load_L2 p mono hd first c)
  obtain ⟨V,⟨h,est⟩,_⟩ := mixed_representative p mono hd first hA r zero sw
  have s := (weak_load_iff eq).mpr h.toWeakEquation
  have version (v : ℝ → ℝ) (sv : WeakEquation δ k v F) : InteriorVersion δ k v F V := by
    have e := uniq v ((weak_load_iff eq).mp sv)
    refine ⟨s,(e.filter_mono (ae_mono Measure.restrict_le_self)).trans h.agrees,
      h.cont,h.exterior,fun x hx => ?_⟩
    exact (h.limit x hx).congr' (e.symm.filter_mono inf_le_right)
  exact ⟨V,⟨s,version,est⟩,fun _ j => (j.2.1 V s).ext (version V s)⟩

theorem smooth_solution (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (first : a = 0 ∨ IntegrableOn (fun t => k t*t) (Icc (0:ℝ) 1))
    (smooth : ∀ x ∈ Icc (0:ℝ) 2, ContDiffAt ℝ 4 u x)
    (localEq : ∀ x ∈ J, -deriv (deriv u) x = f x)
    (slope : deriv u 0 = a) (zero : ∀ x ∈ Icc (1:ℝ) 2, u x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioc (0:ℝ) 1,
      ∃! V, WeakEquation δ k V (load δ (kernel k δ) a f) ∧
        (∀ v, WeakEquation δ k v (load δ (kernel k δ) a f) →
          InteriorVersion δ k v (load δ (kernel k δ) a f) V) ∧
        sSup ((fun x => |V x-u x|) '' J) ≤ C*δ^2 := by
  obtain ⟨A,hA,r⟩ := smooth_data smooth slope
  refine ⟨8*(12*A+1),by positivity,fun δ hd => ?_⟩
  have m := first.imp_right (kernel_moment p hd.1)
  have e : EqOn f (sourceOf u) J := fun x hx => (localEq x hx).symm
  exact common_solution p mono hd m hA r zero (load_eqOn (kernel_radial p hd.1) hd.2 e)

#print axioms smooth_solution

end NonLocalLib.Application.N3.Mixed
