module

public import NonLocalLib.Application.H4FifthDirichlet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Projected Dirichlet inversion and summation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real Modes
namespace Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b z : ℝ} {ρ u v p : ℝ → ℝ} {y : ℝ → E}

theorem advance_map (hy : Continuous y) (L : E →L[ℝ] ℝ) (a z : ℝ) :
    L (advance a y z) = advance a (fun r => L (y r)) z :=
  (L.intervalIntegral_comp_comm (hy.intervalIntegrable _ _)).symm

theorem flux_map (hy : Continuous y) (L : E →L[ℝ] ℝ) (a b : ℝ)
    (hρ : Continuous ρ) (z : ℝ) :
    L (flux a b ρ y z) = flux a b ρ (fun r => L (y r)) z := by
  have hi : IntervalIntegrable (fun r => ρ r • advance a y r) volume a b :=
    (hρ.smul (advance_cont hy a)).intervalIntegrable _ _
  rw [flux,map_sub,advance_map hy,shift,map_smul,← L.intervalIntegral_comp_comm hi]
  simp only [map_smul,advance_map hy,flux,shift]

theorem potential_map (hy : Continuous y) (L : E →L[ℝ] ℝ) (a b : ℝ)
    (hρ : Continuous ρ) (z : ℝ) :
    L (potential a b ρ y z) = potential a b ρ (fun r => L (y r)) z := by
  have hc : Continuous (fun r => ρ r • flux a b ρ y r) := hρ.smul (flux_cont hy a b ρ)
  rw [potential,advance_map hc]
  simp only [potential,map_smul,flux_map hy L a b hρ]

theorem project {x y : ℝ → V} (hab : a < b) (hρ : Continuous ρ) (hp : ∀ z, 0 < ρ z)
    (hy : Continuous y)
    (he : ∀ n, ∃ p, System a b ρ (fun z => x z n) (fun z => y z n) p) (hz : z ∈ Icc a b) :
    total (x z) = potential a b ρ (fun r => total (y r)) z := by
  have hv : x z = potential a b ρ y z := by
    apply lp.ext
    funext n
    obtain ⟨p,hp'⟩ := he n
    change x z n = proj n (potential a b ρ y z)
    rw [potential_map hy (proj n) _ _ hρ]
    exact hp'.reconstruct hab hρ hp hz
  rw [hv,potential_map hy total _ _ hρ]

#print axioms project

end Interval

end NonLocalLib.Application.H4.Fifth
