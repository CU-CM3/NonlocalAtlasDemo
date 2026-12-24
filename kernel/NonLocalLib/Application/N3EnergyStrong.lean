module

public import NonLocalLib.Application.N3EnergyWeak
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · From essential bounds to the actual supremum

Tao, Tian and Du (2017), p. 290 on continuity, and
Theorems 3.10–3.11 on pp. 291–292. A continuous representative
inside Ω turns the essential bound into a pointwise one. No
extension across the endpoints is assumed for that solution.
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

variable {δ a A C : ℝ} {k v u du f g : ℝ → ℝ}

theorem lift_bound {b : ℝ → ℝ} (cont : ContinuousOn b J) (h : ∀ᵐ x ∂μ, b x ≤ C) :
    ∀ x ∈ J, b x ≤ C := by
  intro x hx
  by_contra! bad
  have inside := isOpen_Ioo.mem_nhds hx
  have upper : {y | C < b y} ∈ 𝓝 x :=
    (cont.continuousAt inside).eventually (Ioi_mem_nhds bad)
  have pos := (volume : Measure ℝ).measure_pos_of_mem_nhds (inter_mem inside upper)
  obtain ⟨y,hy,e⟩ := ((frequently_ae_mem_iff.mpr pos.ne').and_eventually
    ((ae_restrict_iff' measurableSet_Ioo).mp h)).exists
  exact (e hy.1).not_gt hy.2

theorem weak_sup (p : Profile ℝ k) (hd : δ ∈ Ioc (0:ℝ) 1)
    (first : a = 0 ∨ MomentOne (kernel k δ)) (hA : 0 ≤ A)
    (r : FluxData A a u du f g) (hu : ∀ x ∈ Icc (1:ℝ) 2, u x = 0)
    (sol : WeakEquation δ k v (load δ (kernel k δ) a f)) (hc : ContinuousOn v J) :
    sSup ((fun x => |v x-u x|) '' J) ≤ 8*(12*A+1)*δ^2 := by
  have c : ContinuousOn u J :=
    fun x hx => (r.first x (interior_sub hx)).continuousAt.continuousWithinAt
  have h := lift_bound (hc.sub c).abs (weak_error p hd first hA r hu sol)
  apply csSup_le ((nonempty_Ioo.mpr zero_lt_one).image _)
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

#print axioms weak_sup

end NonLocalLib.Application.N3.Mixed
