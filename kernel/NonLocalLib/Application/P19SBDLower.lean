module
public import NonLocalLib.Application.P19ElasticBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The lower bound with SBD membership separated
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

-- claim: P19-t6-4@2
/-- Spatial lower bound (6.31) with SBD membership of the limit
supplied separately. Both terms follow from the peridynamic sequence
itself. The input energy allows bonds leaving the body, with exterior
data supplied by z. No line bounds are hypotheses. -/
theorem sbd_lower (s : Deformation k U w) (B : OrthonormalBasis ι ℝ (Body d))
    (hdim : d = k+1) (hk : 0 < k) (hq : ‖q‖ = 1)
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
    (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ W t) :
    fractureEnergy s B a β W ≤
      liminf (fun n => (longitudinal hq).potential U (normalization d) W f (δ n) (z n)) atTop := by
  by_cases hL : liminf (fun n => (longitudinal hq).potential U (normalization d) W f (δ n) (z n)) atTop < ∞
  · obtain ⟨hs,hupp⟩ := integrated_lines hq hK hj hJ hc hf ha hr ht hU hb hd hdl hw hz hu hv
        hM hzM hL
    exact elastic_surface B s hdim hk hq hj hp hJ ha.le (extended hc hf ha hr ht).cap.le
        (hs.mono fun _ h => h.1) hupp
  rw [not_lt_top_iff.mp hL]
  exact le_top

#print axioms sbd_lower

end NonLocalLib.Application.P19.IntegralGeometry
