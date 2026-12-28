module

public import NonLocalLib.Application.E7FifthGlobal32
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Estimates for the smooth full-pressure approximations

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 9–11.
The regularization is the full Riesz operator of (3.13) on p. 10.
This component concerns Theorem 3.2 on p. 11. The construction of
solutions and removal of the kernel mollifier are separate.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

open Entropy E6Continue.Spectral Dissipation
variable {V : ℝ → E → ℝ} {G₀ : ℝ → E → E} {W₀ : ℝ → Waves E}

-- claim: E7-t3-2@1
/-- Estimates in Theorem 3.2 for smooth full-pressure regularizations.
The hypothesis records the evolution, independent integration by
parts identities and regularity on finite strips. No existence theorem
or weak compactness statement is claimed here. -/
theorem theorem32_estimates (hs : Orders E s) (hd : 0 < δ) (hm : 0 < μ)
    (hu : Regularized s δ μ U V G₀ W₀) :
    IntegrableOn (waveTotal s W₀) (Ioi (0:ℝ)) ∧
    ∀ T > (0:ℝ), (∫ x, U T x) = (∫ x, U 0 x) ∧
      (∀ L ≥ (0:ℝ), (∀ᵐ x, U 0 x ≤ L) → ∀ᵐ x, U T x ≤ L) ∧
      Integrable (localDensity μ U G₀) ((clock T).prod volume) ∧
      δ * (∫ t in Ioc (0:ℝ) T, ∫ x, ‖G₀ t x‖^2 / (U t x+μ)) +
        (∫ t in Ioc (0:ℝ) T, waveTotal s W₀ t) + printed μ (U T) = printed μ (U 0) := by
  refine ⟨hu.whole hs hd hm,?_⟩
  intro T hT
  obtain ⟨_,h⟩ := hu T hT
  refine ⟨h.mass,fun _ hL h₀ => h.maximum hs hd hm hL h₀,h.gradient_int hm hs hd,?_⟩
  rw [h.printed_eq hm ⟨hT.le,le_rfl⟩,h.printed_eq hm ⟨le_rfl,hT.le⟩]
  exact h.energy hs hd hm

#print axioms theorem32_estimates

end NonLocalLib.Application.E7Fifth
