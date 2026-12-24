module

public import NonLocalLib.Application.N3EnergyPoint
public import NonLocalLib.Application.N3EnergyStrong
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Mixed convergence for the physical weak problem

Tao, Tian and Du (2017), Theorems 3.10 and 3.11, pp. 291–292.
The weak solution is represented by a function inside the bar,
extended by zero outside [0,1). For the pointwise supremum one
may use either the continuous interior representative invoked
on p. 290 or any representative satisfying the interior rows.
For a bare L² class the result is the almost-everywhere bound
weak_error. There is no monotonicity requirement for this proof.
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

variable {δ A a : ℝ} {k v u du f g : ℝ → ℝ}

/-- Either choice fixes the representative sufficiently for
the actual supremum. PairedRows accepts ordinary Lebesgue
rows by ordinary_rows, as well as paired singular kernels. -/
def Representative (δ : ℝ) (k v F : ℝ → ℝ) : Prop :=
  ContinuousOn v J ∨ PairedRows δ k v F

theorem representative_sup (p : Profile ℝ k) (hd : δ ∈ Ioc (0:ℝ) 1)
    (first : a = 0 ∨ MomentOne (kernel k δ)) (hA : 0 ≤ A)
    (r : FluxData A a u du f g) (zero : ∀ x ∈ Icc (1:ℝ) 2, u x = 0)
    (sol : WeakEquation δ k v (load δ (kernel k δ) a f))
    (rep : Representative δ k v (load δ (kernel k δ) a f)) :
    sSup ((fun x => |v x-u x|) '' J) ≤ 8*(12*A+1)*δ^2 := by
  rcases rep with c|rows
  · exact weak_sup p hd first hA r zero sol c
  exact pointwise_sup p hd first hA r zero sol rows

/-- The physical load (25), written independently of (31). -/
def leftLoad (δ : ℝ) (k : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  f x - ∫ y, reflected δ (kernel k δ) f x y

theorem load_zero (δ : ℝ) (k f : ℝ → ℝ) :
    load δ (kernel k δ) 0 f = leftLoad δ k f := by
  funext y
  simp [load,flux,leftLoad]

theorem zero_data (r : ClassicalData A u du f g) : FluxData A 0 u du f g :=
  ⟨r.du,r.dv,r.df,r.neumann,r.bounded,r.modulus⟩

-- claim: N3-t3-10@1
/-- Theorem 3.10 under the energy interpretation of (25).
The local equation (26) uses the smooth zero extension from
p. 289. The normalized profile may have infinite first moment
or infinite total mass. The constant and horizon threshold
are uniform in the choice of representative and solution. -/
theorem weak_mixed_limit (p : Profile ℝ k) (hA : 0 ≤ A)
    (r : ClassicalData A u du f g) (zero : ∀ x ∈ Icc (1:ℝ) 2, u x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioc (0:ℝ) 1, ∀ v : ℝ → ℝ,
      WeakEquation δ k v (leftLoad δ k f) → Representative δ k v (leftLoad δ k f) →
      sSup ((fun x => |v x-u x|) '' J) ≤ C*δ^2 := by
  refine ⟨8*(12*A+1),by positivity,fun δ hd v => ?_⟩
  rw [← load_zero]
  exact representative_sup p hd (Or.inl rfl) hA (zero_data r) zero

-- claim: N3-t3-11@1
/-- Theorem 3.11 under the energy interpretation of (30).
The load includes (31) and the profile satisfies exactly
the positive first moment (29). The local equation is (28).
The comparison includes nonzero prescribed derivatives a. -/
theorem weak_flux_limit (p : Profile ℝ k)
    (first : IntegrableOn (fun s => k s*s) (Icc (0:ℝ) 1))
    (hA : 0 ≤ A) (r : FluxData A a u du f g)
    (zero : ∀ x ∈ Icc (1:ℝ) 2, u x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioc (0:ℝ) 1, ∀ v : ℝ → ℝ,
      WeakEquation δ k v (load δ (kernel k δ) a f) →
      Representative δ k v (load δ (kernel k δ) a f) →
      sSup ((fun x => |v x-u x|) '' J) ≤ C*δ^2 := by
  refine ⟨8*(12*A+1),by positivity,fun δ hd v => ?_⟩
  exact representative_sup p hd (Or.inr (kernel_moment p hd.1 first)) hA r zero

#print axioms weak_mixed_limit
#print axioms weak_flux_limit

end NonLocalLib.Application.N3.Mixed
