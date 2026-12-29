module
public import NonLocalLib.Application.P19SBDLower
public import NonLocalLib.Kernel.BondBasis
public import NonLocalLib.Kernel.DisintegrateCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Selecting all the directions needed in (6.148)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit Module
open NonLocalLib.Application.P19Slicing
variable {d k : ℕ} {q : Body d} {C K a β : ℝ} {W : ℝ → ℝ} {c : ℝ≥0∞}
variable {D : Set (Body d)} {u : Body d → Body d}
variable {U : Set (Body d)} {f : ℝ → ℝ} {δ : ℕ → ℝ} {M : ℝ}
variable {w : Body d → Body d} {z : ℕ → Body d → Body d} {ι : Type*} [Fintype ι]

/-- The longitudinal restrictions have bounded values, special variation
and a common integrable majorant for their bulk and jump costs. -/
def Controlled (U : Set (Body d)) (w : Body d → Body d) (a β : ℝ) (e : Body d) : Prop :=
  ∃ H : Body d → ℝ≥0∞, Measurable H ∧ (∫⁻ y in NonLocalLib.Kernel.SliceLimit.slab e, H y) < ∞ ∧
    ∀ᵐ y ∂volume.restrict (NonLocalLib.Kernel.SliceLimit.slab e),
      let D := (fun t : ℝ => y+t•e) ⁻¹' U
      let g := fun t : ℝ => ⟪w (y+t•e),e⟫
      (FiniteSBV D g ∧ MemLp g ∞ (volume.restrict D)) ∧ griffith D a β g ≤ H y

-- claim: P19-t6-4@2
/-- When the radial moment is positive, the bound on bonds yields one
basis with simultaneous control along all pair sums, including diagonals.
This selection does not assume that the limit is SBD. -/
theorem controlled_basis [NeZero d] (hq : ‖q‖ = 1)
    (hK : 0 ≤ K) (hj : Measurable W) (hJ : ∀ t ∈ Ico (0:ℝ) 1, W t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 β))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hz : ∀ n, Measurable (z n))
    (hu : MemLp w 2 (volume.restrict U))
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0))
    (hM : 0 ≤ M) (hzM : ∀ n, ∀ᵐ x ∂volume.restrict U, ‖z n x‖ ≤ M)
    (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ W t)
    (hrm : 0 < radialMass d W)
    (hL : liminf (fun n => (longitudinal hq).potential U (normalization d) W f (δ n) (z n)) atTop < ∞) :
    ∃ B : Module.Basis (Fin d) ℝ (Body d),
      ∀ i j, B i + B j ≠ 0 ∧ Controlled U w a β (direction q (B i+B j)) := by
  obtain ⟨hs,hupp⟩ := integrated_lines hq hK hj hJ hc hf ha hr ht hU hb hd hdl hw hz hu hv
    hM hzM hL
  have hm := separate_cost (direction_meas q) hL hs hupp
  have hn : 0 < normalization d := inv_pos.mpr (by
    rw [omega_eq (finrank_euclideanSpace_fin ..)]
    exact omega_pos d)
  exact bond_basis (P := Controlled U w a β) q hn hj hp hrm hm

#print axioms controlled_basis

end NonLocalLib.Application.P19.IntegralGeometry
