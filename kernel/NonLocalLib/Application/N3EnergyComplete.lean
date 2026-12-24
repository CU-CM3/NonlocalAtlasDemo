module

public import NonLocalLib.Application.N3EnergyVersion
public import NonLocalLib.Application.N3EnergyLoadBound
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Uniform convergence of the mixed energy solutions

Tao, Tian and Du, Applied Mathematics and Computation 305
(2017), pp. 289–292. For every weak solution we construct
the unique continuous representative on Ω and establish
the actual supremum estimate on that representative.
No boundedness or continuity of the given solution is
postulated. The local smooth zero extension from p. 289
is quantified by bounds on f′ and its Lipschitz constant.
These are estimates for the continuum equations.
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

variable {k v u du f g : ℝ → ℝ} {δ A a : ℝ}

theorem mixed_representative (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (hd : δ ∈ Ioc (0:ℝ) 1) (first : a = 0 ∨ MomentOne (kernel k δ))
    (hA : 0 ≤ A) (r : FluxData A a u du f g)
    (zero : ∀ x ∈ Icc (1:ℝ) 2, u x = 0)
    (sol : WeakEquation δ k v (load δ (kernel k δ) a f)) :
    ∃! V : ℝ → ℝ, InteriorVersion δ k v (load δ (kernel k δ) a f) V ∧
      sSup ((fun x => |V x-u x|) '' J) ≤ 8*(12*A+1)*δ^2 := by
  have q := kernel_radial p hd.1
  have fc : ContinuousOn f (body δ) :=
    fun y hy => (r.load y (body_subset hd.2 hy)).continuousAt.continuousWithinAt
  have uc : ContinuousOn u (Icc 0 2) :=
    fun y hy => (r.first y hy).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn uc
  have b : ∀ᵐ x ∂μ, |v x| ≤ 8*(12*A+1)*δ^2 + max M 0 := by
    filter_upwards [weak_error p hd first hA r zero sol,ae_restrict_mem measurableSet_Ioo]
      with x hx hy
    have hu : |u x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x (interior_sub hy)
    have t := (abs_add_le (v x-u x) (u x)).trans (add_le_add hx (hu.trans (le_max_left M 0)))
    rw [sub_add_cancel] at t
    exact t
  obtain ⟨V,h,_⟩ := weak_continuous p mono hd sol
    (load_continuous q (kernel_antitone p hd.1 mono) hd.1 fc a)
    (load_bounded q hd.1 first fc) b (by positivity)
  exact ⟨V,⟨h,weak_sup p hd first hA r zero h.toWeakEquation h.cont⟩,
    fun _ j => j.1.ext h⟩

-- claim: N3-t3-10@1
/-- Theorem 3.10, variational formulation of (25)–(26).
Uniform second order through all positive horizons up to one.
The actual supremum is taken on the continuous representative
constructed from each weak solution by its interior limits
modulo null sets. Neither kernel mass nor first moment needs
to be finite. No equation at either endpoint is imposed. -/
theorem mixed_energy_limit (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (hA : 0 ≤ A) (r : ClassicalData A u du f g)
    (zero : ∀ x ∈ Icc (1:ℝ) 2, u x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioc (0:ℝ) 1, ∀ v : ℝ → ℝ,
      WeakEquation δ k v (leftLoad δ k f) →
      ∃! V : ℝ → ℝ, InteriorVersion δ k v (leftLoad δ k f) V ∧
        sSup ((fun x => |V x-u x|) '' J) ≤ C*δ^2 := by
  refine ⟨8*(12*A+1),by positivity,fun δ hd v => ?_⟩
  rw [← load_zero]
  exact mixed_representative p mono hd (Or.inl rfl) hA (zero_data r) zero

-- claim: N3-t3-11@1
/-- Theorem 3.11, variational formulation of (28) and (30).
The load includes exactly the additional affine flux in (31).
Condition (29) is the positive first moment of the unit
profile with its normalization included. The estimate holds
for every slope a and every energy solution after taking its
unique interior continuous representative. -/
theorem flux_energy_limit (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (first : IntegrableOn (fun s => k s*s) (Icc (0:ℝ) 1))
    (hA : 0 ≤ A) (r : FluxData A a u du f g)
    (zero : ∀ x ∈ Icc (1:ℝ) 2, u x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioc (0:ℝ) 1, ∀ v : ℝ → ℝ,
      WeakEquation δ k v (load δ (kernel k δ) a f) →
      ∃! V : ℝ → ℝ, InteriorVersion δ k v (load δ (kernel k δ) a f) V ∧
        sSup ((fun x => |V x-u x|) '' J) ≤ C*δ^2 := by
  refine ⟨8*(12*A+1),by positivity,fun δ hd v => ?_⟩
  exact mixed_representative p mono hd (Or.inr (kernel_moment p hd.1 first)) hA r zero

#print axioms mixed_energy_limit
#print axioms flux_energy_limit

end NonLocalLib.Application.N3.Mixed
