module
public import NonLocalLib.Application.P18WholeEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Uniformly bounded limit evolutions for the whole-neighborhood convention
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.FractureScale
variable {U : Set (Body 2)}
variable {f J : ℝ → ℝ} {a b K : ℝ}
open NonLocalLib.Kernel.Trajectory
variable {ρ T : ℝ} {load : ℝ → SliceField U ℝ}
open NonLocalLib.Application.P18Translations NonLocalLib.Kernel.Slicing

-- claim: P18-t3-1@2
/-- Theorem 3.1 with the normalization below (2.23) expressly required.
This version uses the zero-extended trajectory in full planar L². The
mean first-order condition is (2.4). The jump set is defined by (2.3)
and every jump lies on one of countably many rectifiable arcs.
Both terms of (3.2) are finite with the material constants of (2.8).
The bound precedes the quantifier over horizon sequences. -/
theorem normalized_limit
    (hK : 0 ≤ K) (hj : Measurable J)
    (hn : Sections.fraction J (ball (0:Body 2) 1) = 1)
    (hJ : ∀ t ∈ Icc (0:ℝ) 1, J t ∈ Icc 0 K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hconv : Convex ℝ U) (hT : 0 ≤ T) (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T))
    (u₀ v₀ : SliceField U ℝ)
    (h₀ : PlanarData U (zeroOutside u₀) a b J) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℕ → ℝ), (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
    ∀ (u v A g : ℕ → ℝ → SliceField U ℝ),
    (∀ n, Motion ρ T load (stored U J f (δ n)) (u n) (v n) (A n) (g n)) →
    (∀ n, u n 0 = u₀) → (∀ n, v n 0 = v₀) →
    (∀ t ∈ Icc 0 T, ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ᵐ y ∂volume.restrict U, ‖u n t y‖ ≤ M) →
    ∃ (x : ℝ → SliceField U ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ ContinuousOn x (Icc 0 T) ∧ TendstoUniformlyOn (u ∘ φ) x atTop (Icc 0 T) ∧
      x 0 = u₀ ∧ ContinuousOn (whole hU ∘ x) (Icc 0 T) ∧
      TendstoUniformlyOn (fun n => whole hU ∘ u (φ n)) (whole hU ∘ x) atTop (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, fractureState U (whole hU (x t)) a b J C := by
  have hrm := (neighborhood_iff (fun t h => (hJ t h).1)).mp hn
  obtain ⟨C,hC,h⟩ := antiplane_limit hK hj hrm (fun t h => hJ t (Ico_subset_Icc_self h))
    hc hf ha hr ht hU hb hconv hρ hload u₀ v₀ h₀
  refine ⟨C,hC,?_⟩
  intro δ hd hdl u v A g hm hu hv hbound
  obtain ⟨x,φ,hφ,hx,hux,ht'⟩ := h δ hd hdl u v A g hm hu hv hbound
  have h0 := hux.tendsto_at (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩)
  have he : x 0 = u₀ := tendsto_nhds_unique h0
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hu (φ n)).symm))
  obtain ⟨hc',hx'⟩ := whole_time hU hx hux
  exact ⟨x,φ,hφ,hx,hux,he,hc',hx',fun t h => whole_energy hU (ht' t h)⟩

#print axioms normalized_limit

end NonLocalLib.Application.P18.ScalarSections
