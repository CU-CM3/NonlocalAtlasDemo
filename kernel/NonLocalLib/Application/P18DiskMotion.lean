module
public import NonLocalLib.Application.P18DiskGradient
public import NonLocalLib.Application.P18AntiplanePairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · The degenerate influence in the disk equation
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

theorem zero_mass_pair (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (h : radialMass 2 J = 0) (δ : ℕ → ℝ) (z : ℕ → SliceField U ℝ)
    (p : ℝ → ℝ) (a : ℝ) (G : Body 2 → Body 2) (φ : Body 2 → ℝ) (q : Body 2)
    (L : Body 2 → ℝ) : pairLimit U J p a δ z G φ q L := by
  have hw := zero_weight hj (fun _ h => hJ _ ⟨h.1,h.2.le⟩) h.le
  rw [pairLimit,h,mul_zero,mul_zero,zero_mul]
  refine tendsto_const_nhds.congr' (.of_forall fun n => ?_)
  symm
  dsimp only [tested]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  apply integral_eq_zero_of_ae
  filter_upwards [hw] with ξ hξ
  rw [mul_comm ‖ξ‖,hξ,zero_mul,zero_mul]
  rfl

#print axioms zero_mass_pair

end NonLocalLib.Application.P18.ScalarSections
