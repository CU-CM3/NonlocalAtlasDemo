module

public import NonLocalLib.Application.N3EnergySolved
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Uniform second order for the two mixed problems

Tao, Tian and Du (2017), pp. 289–292, Theorems 3.10–3.11.
The scalar profile includes its normalization constant.
The smooth zero extension stipulated on p. 289 is expressed
by C⁴ regularity at each point of [0,2] and vanishing on
[1,2], sufficient for all horizons up to one. The local
equation is imposed only on (0,1). For each horizon we
construct the energy solution and its canonical version
continuous on the open interval. The supremum is the
ordinary supremum there, without a boundary condition
on the representative at x = 0. Exterior values of V,
including the unused point x = 0, are set to zero.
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

variable {a : ℝ} {k u f : ℝ → ℝ}

-- claim: N3-t3-10@1
/-- Theorem 3.10, pp. 289–291, with (25) interpreted weakly
and (26) classically. The signed slope is zero. No finite
kernel mass or first moment is required. Every weak solution
has this same interior continuous version and its actual
supremum error is uniformly second order. -/
theorem mixed_smooth_limit (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (smooth : ∀ x ∈ Icc (0:ℝ) 2, ContDiffAt ℝ 4 u x)
    (localEq : ∀ x ∈ J, -deriv (deriv u) x = f x)
    (slope : deriv u 0 = 0) (zero : ∀ x ∈ Icc (1:ℝ) 2, u x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioc (0:ℝ) 1,
      ∃! V, WeakEquation δ k V (leftLoad δ k f) ∧
        (∀ v, WeakEquation δ k v (leftLoad δ k f) →
          InteriorVersion δ k v (leftLoad δ k f) V) ∧
        sSup ((fun x => |V x-u x|) '' J) ≤ C*δ^2 := by
  simpa only [load_zero] using
    smooth_solution p mono (Or.inl rfl) smooth localEq slope zero

-- claim: N3-t3-11@1
/-- Theorem 3.11, pp. 291–292. We follow the equations
displayed as (28) and (30), using the flux term in (31)
and the moment in (29). This resolves the shifted equation
references in the theorem text. For the weak nonlocal
equation we obtain the common continuous representative
and its actual supremum error for every prescribed slope,
in particular the nonzero slopes in the paper. -/
theorem flux_smooth_limit (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (first : IntegrableOn (fun t => k t*t) (Icc (0:ℝ) 1))
    (smooth : ∀ x ∈ Icc (0:ℝ) 2, ContDiffAt ℝ 4 u x)
    (localEq : ∀ x ∈ J, -deriv (deriv u) x = f x)
    (slope : deriv u 0 = a) (zero : ∀ x ∈ Icc (1:ℝ) 2, u x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioc (0:ℝ) 1,
      ∃! V, WeakEquation δ k V (load δ (kernel k δ) a f) ∧
        (∀ v, WeakEquation δ k v (load δ (kernel k δ) a f) →
          InteriorVersion δ k v (load δ (kernel k δ) a f) V) ∧
        sSup ((fun x => |V x-u x|) '' J) ≤ C*δ^2 := by
  exact smooth_solution p mono (Or.inr first) smooth localEq slope zero

#print axioms mixed_smooth_limit
#print axioms flux_smooth_limit

end NonLocalLib.Application.N3.Mixed
