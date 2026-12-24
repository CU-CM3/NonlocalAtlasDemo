module

public import NonLocalLib.Application.N3EnergyMass
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Pointwise limits for integrable profiles

Tao, Tian and Du (2017), Theorems 3.10 and 3.11, pp. 291–292.
For the integrable profiles discussed just below (29), the
pointwise equations alone suffice. There is no weak formulation,
measurability, boundedness or continuity hypothesis on the
nonlocal solution beyond its ordinary integral equations.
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

variable {A a : ℝ} {k u du f g : ℝ → ℝ}

-- claim: N3-t3-10@1
/-- The ordinary pointwise equation alone suffices for a monotone
profile with finite kernel mass. The bound is uniform in the horizon
with no a priori bound on the nonlocal solution. This case excludes
profiles of infinite mass. -/
theorem finite_mixed_limit (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (mass : IntegrableOn k (Icc (0:ℝ) 1))
    (hA : 0 ≤ A) (r : ClassicalData A u du f g) (hu : ∀ x ∈ Icc (1:ℝ) 2, u x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioc (0:ℝ) 1, ∀ v : ℝ → ℝ,
      MixedEquation δ (kernel k δ) v f J → (∀ y ∈ Icc 1 (1+δ), v y = 0) →
      sSup ((fun x => |v x-u x|) '' J) ≤ C*δ^2 := by
  refine ⟨8*(12*A+1),by positivity,fun δ hd v sol hv => ?_⟩
  obtain ⟨i,b⟩ := mass_absolute p mono hd.1 mass sol.finite
  apply ordinary_sup p hd i hA (zero_data r) hu sol.finite b _ hv
  rw [load_zero]
  exact sol.equation

-- claim: N3-t3-11@1
/-- Pointwise equation with nonzero endpoint flux and kernel mass
finite. This gives the quadratic error bound without requiring the
nonlocal solution to be initially continuous or bounded. Finite first
moment alone is weaker than the assumption used here. -/
theorem finite_flux_limit (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (mass : IntegrableOn k (Icc (0:ℝ) 1))
    (hA : 0 ≤ A) (r : FluxData A a u du f g) (hu : ∀ x ∈ Icc (1:ℝ) 2, u x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioc (0:ℝ) 1, ∀ v : ℝ → ℝ,
      FluxEquation δ (kernel k δ) a v f → (∀ y ∈ Icc 1 (1+δ), v y = 0) →
      sSup ((fun x => |v x-u x|) '' J) ≤ C*δ^2 := by
  refine ⟨8*(12*A+1),by positivity,fun δ hd v sol hv => ?_⟩
  obtain ⟨i,b⟩ := mass_absolute p mono hd.1 mass sol.finite
  exact ordinary_sup p hd i hA r hu sol.finite b sol.equation hv

#print axioms finite_mixed_limit
#print axioms finite_flux_limit

end NonLocalLib.Application.N3.Mixed
