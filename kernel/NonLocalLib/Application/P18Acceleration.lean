module
public import NonLocalLib.Application.P18ReactionLimit
public import NonLocalLib.Kernel.InteriorDense
public import NonLocalLib.Kernel.ContinuousWork
public import NonLocalLib.Kernel.ForceTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Force control on a dense set, without an assumed velocity bound
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondPassage
open NonLocalLib.Kernel.FractureScale NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P18P19.BondFlow
variable {U S : Set (Body 2)} {φ : Body 2 → ℝ} {G : Body 2 → Body 2} {q : Body 2}
variable {f p J : ℝ → ℝ} {a b K C M B ε T ρ t : ℝ} {δ : ℕ → ℝ}
variable {u v g : SliceField U ℝ} {z : ℕ → SliceField U ℝ}
variable {load : ℝ → SliceField U ℝ}
  {u₀ v₀ : SliceField U ℝ} {D : ℕ → Set (Body 2)}
  {X V A R : ℕ → ℝ → SliceField U ℝ}
variable {Y Ψ dΨ d₂Ψ : ℝ → SliceField U ℝ} {Φ : ℝ → Body 2 → ℝ}
  {Γ : ℝ → Body 2 → Body 2}
open NonLocalLib.Kernel.TimeProbes

theorem disk_acceleration (hq : ‖q‖ = 1) (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hd : ∀ n, 0 < δ n)
    (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T))
    (hm : ∀ n, Motion ρ T load (physicalEnergy U (D n) J f (δ n))
      (X n) (V n) (A n) (R n))
    (he : ∀ n, ∀ t ∈ Icc 0 T, stored U J f (δ n) (X n t) ≤ B) :
    TestedBound T A (innerTests U ℝ) := by
  refine testedAcceleration hρ hload hm ?_
  rintro ψ ⟨φ,hφ,hk,hs,hψ⟩
  obtain ⟨L,hL⟩ := (grad_compact hk).exists_bound_of_continuous (grad_cont hφ)
  refine ⟨4*a*(2*B) + 2*(∫ y, insideCost U L y ∂(bondMeasure 2 1 J).prod volume),?_⟩
  intro n t ht
  exact physical_probe_bound H hj hJ hU hb hd (fun i => he i t ht)
    (fun i => (hm i).gradient t ht) hφ hs hψ hq hL n

#print axioms disk_acceleration

end NonLocalLib.Application.P18.ScalarSections
