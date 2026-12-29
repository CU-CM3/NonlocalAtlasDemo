module
public import NonLocalLib.Application.P18InitialTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · The force limit with the time convention of (2.9)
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

-- claim: P18-t4-4@1
/-- Theorem 4.4 in the disk variables (1.9)–(1.13). All origins may be
used, in particular D n = univ, or only those in the body. Take any
convergent sequence at time t as in Theorem 3.1, with gradient (2.4)
and finite elastic term. This includes (4.40) as printed and the test
step in (4.46), without a neutral-set assumption or any prescribed rate.
The force identity is only imposed for t > 0. For zero radial mass both sides vanish. -/
theorem disk_pairing (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hv : Convex ℝ U)
    (h₀ : PlanarData U (zeroOutside u₀) a b J)
    (hT' : 0 < T) (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T))
    (hD : ∀ n, U ⊆ D n) (hd : ∀ n, 0 < δ n)
    (hS : ∀ n, MeasurableSet (D n))
    (hm : ∀ n, Evolution ρ T load (D n) J p (δ n) (X n) (V n) (A n))
    (hi : ∀ n, X n 0 = u₀) (hi' : ∀ n, V n 0 = v₀)
    (ht : Tendsto δ atTop (𝓝 0))
    (hT : t ∈ Icc 0 T) (hx : Tendsto (fun n => X n t) atTop (𝓝 v))
    (hg : radialMass 2 J ≠ 0 → MemLp G 2 (volume.restrict U)) (hmean : meanGradient U v G)
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U) (hq : ‖q‖ = 1) :
    pairLimit U J p a δ (fun n => X n t) G φ q (fun _ => 1) ∧
    pairLimit U J p a δ (fun n => X n t) G φ q radius := by
  by_cases h : radialMass 2 J = 0
  · exact ⟨zero_mass_pair hj hJ h _ _ _ _ _ _ _ _,zero_mass_pair hj hJ h _ _ _ _ _ _ _ _⟩
  exact antiplane_pairing H hj hJ hU hb hv h₀ hρ hload hD hd
    (fun n => (hm n).motion hT' hload hU (hS n) H hj hJ (hd n)) hi hi'
    ht hT hx (hg h) hmean hφ hk hs hq

#print axioms disk_pairing

end NonLocalLib.Application.P18.ScalarSections
