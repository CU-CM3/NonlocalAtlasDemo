module

public import NonLocalLib.Application.N3EnergyInhomogeneous
public import NonLocalLib.Application.N3EnergyScale
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · The mixed limits for the normalized profile (6)

Tao, Tian and Du (2017), pp. 289–292. The comparison uses only
the equations on the open interval. For the inhomogeneous case,
the equations are numbered (28) and (30), with finite moment (29)
and load (31). The local data and the profile are fixed before
choosing the horizon or nonlocal solution.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.Isotropic

variable {A a : ℝ} {k u du f g : ℝ → ℝ}

-- claim: N3-t3-10@1
/-- Theorem 3.10, pointwise formulation of (25)–(26).
Assume bounded continuity inside Ω and ordinary pointwise
rows. The smooth local extension is quantified through the
first derivative of the load. Neither integrability of the
kernel nor condition (29) is imposed. -/
theorem profile_mixed (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (hA : 0 ≤ A) (r : ClassicalData A u du f g)
    (zero : ∀ y ∈ Icc (1:ℝ) 2, u y = 0) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ δ ∈ Ioo (0:ℝ) d,
      ∀ v : ℝ → ℝ, MixedEquation δ (kernel k δ) v f J → ContinuousOn v J →
      (∃ B : ℝ, ∀ x ∈ J, |v x| ≤ B) → (∀ y ∈ Icc 1 (1+δ), v y = 0) →
      sSup ((fun x => |v x-u x|) '' J) ≤ C*δ^2 := by
  obtain ⟨d,C,hd,hC,h⟩ := mixed_convergence hA r zero
  exact ⟨d,C,hd,hC,fun δ hδ =>
    h δ hδ _ (kernel_radial p hδ.1) (kernel_antitone p hδ.1 mono)⟩

-- claim: N3-t3-11@1
/-- Theorem 3.11 for (28) and (30), including the additional
term (31). The first moment is required on the positive unit
interval in (29). This holds for arbitrary prescribed slope a
and bounded continuous pointwise solutions inside Ω,
without continuity across the right constraint layer. -/
theorem profile_flux (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (first : IntegrableOn (fun s => k s*s) (Icc (0:ℝ) 1))
    (hA : 0 ≤ A) (r : FluxData A a u du f g)
    (zero : ∀ y ∈ Icc (1:ℝ) 2, u y = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ ∈ Ioc (0:ℝ) 1,
      ∀ v : ℝ → ℝ, FluxEquation δ (kernel k δ) a v f → ContinuousOn v J →
      (∃ B : ℝ, ∀ x ∈ J, |v x| ≤ B) → (∀ y ∈ Icc 1 (1+δ), v y = 0) →
      sSup ((fun x => |v x-u x|) '' J) ≤ C*δ^2 := by
  refine ⟨8*(12*A+1),by positivity,fun δ hd v => ?_⟩
  exact flux_convergence hA r zero hd (kernel_radial p hd.1)
    (kernel_antitone p hd.1 mono) (kernel_moment p hd.1 first)

#print axioms profile_mixed
#print axioms profile_flux

end NonLocalLib.Application.N3.Mixed
