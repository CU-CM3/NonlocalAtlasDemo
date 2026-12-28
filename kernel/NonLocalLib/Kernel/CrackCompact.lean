module

public import NonLocalLib.Kernel.CrackNet
public import NonLocalLib.Kernel.CrackExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # L² compactness directly from the physical scalar bond energy -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FractureScale
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U A : Set (Body d)} {w : Body d → ℝ}
variable {f J : ℝ → ℝ} {a b ε M c K R C : ℝ}


/-- For each fixed time the essential bound only has to hold across
the sequence at that time. The influence may vanish on a set with
interior. Only its radial moment must be positive. -/
theorem spatial [NeZero d] (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {δ : ℕ → ℝ} {u : ℕ → SliceField U ℝ}
    (hM : 0 ≤ M) (hm : ∀ n, ∀ᵐ x ∂volume.restrict U, ‖u n x‖ ≤ M)
    (hp : 0 < radialMass d J) (hj : Measurable J)
    (hn : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ J t) (H : Potential f a b)
    (hR : 0 ≤ R) (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hu : ∀ n, (transverse d).potential U 1 J f (δ n) (zeroOutside (u n)) ≤ ENNReal.ofReal R) :
    IsCompact (closure (range u)) := by
  have hw (n : ℕ) : Field U (zeroOutside (u n)) M := field_of_bound hU hb hM (hm n)
  obtain ⟨P,hP⟩ := scale_shift hw hp hj hn H hR hd hdl hu
  apply finite_samples (regular_space hU.measurableSet hb) hw u
    (fun i j => field_dist (hw i) (hw j)) (P := P * volume.real (ball (0:Body d) 1))
  intro s hs
  filter_upwards [hP s hs.1] with n hz
  exact scatter_from_shift hs.1 (hw n) hz

#print axioms spatial
end NonLocalLib.Kernel.FractureScale
