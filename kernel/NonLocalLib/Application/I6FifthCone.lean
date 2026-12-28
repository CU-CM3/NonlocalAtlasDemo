module

public import NonLocalLib.Application.I6FifthDilation
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cone measure and its homogeneity
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

namespace Hub
variable (P : Hub T)

open scoped Pointwise

def surface := (baseVol T).map P.site

instance surface_finite : IsFiniteMeasure P.surface := by unfold surface; infer_instance

theorem support [NeZero d] : ∀ᵐ z ∂P.surface, z ∈ frontier (body T) := by
  apply (ae_map_iff P.site_meas.aemeasurable isClosed_frontier.measurableSet).mpr
  have hn : ∀ᵐ z ∂baseVol T, z ≠ P.o := by
    unfold baseVol
    apply ae_restrict_of_ae
    simp [ae_iff]
  exact hn.mono fun _ h => P.site_mem h

theorem inside_ae [NeZero d] : ∀ᵐ z ∂P.surface, z ∈ body T :=
  P.support.mono fun _ hz => (compact_body T).isClosed.frontier_subset hz

theorem scaled {r : ℝ} (hr : 0 < r) (s : Set (Plane d)) :
    volume (P.expand r '' s) = ENNReal.ofReal (r^d) * volume s := by
  have he : P.expand r '' s = P.o +ᵥ (r • ((-P.o) +ᵥ s)) := by
    change P.expand r '' s = (fun x => P.o + x) '' ((fun x => r • x) ''
      ((fun x => -P.o + x) '' s))
    simp only [image_image]
    congr 1
    funext x
    simp [expand,sub_eq_neg_add]
  rw [he,measure_vadd,Measure.addHaar_smul_of_nonneg _ hr.le,measure_vadd,
    finrank_euclideanSpace_fin]

theorem smaller {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) (s : Set (Plane d)) :
    P.joint ⁻¹' (s ×ˢ Iic r) ∩ body T = P.expand r '' (P.site ⁻¹' s ∩ body T) := by
  ext x
  change (P.site x ∈ s ∧ P.radius x ≤ r) ∧ x ∈ body T ↔ _
  constructor
  · rintro ⟨⟨hs,hx⟩,_⟩
    refine ⟨P.expand r⁻¹ x,⟨?_,?_⟩,?_⟩
    · rw [mem_preimage,P.site_expand (inv_pos.mpr hr)]
      exact hs
    · rw [← P.mem,P.radius_expand (inv_nonneg.mpr hr.le),inv_mul_le_iff₀ hr,mul_one]
      exact hx
    rw [P.chain,mul_inv_cancel₀ hr.ne',P.expand_one]
  rintro ⟨z,⟨hs,hz⟩,rfl⟩
  have he : P.radius (P.expand r z) ≤ r := by
    rw [P.radius_expand hr.le]
    exact mul_le_of_le_one_right hr.le ((P.mem z).mpr hz)
  exact ⟨⟨by rw [P.site_expand hr]; exact hs,he⟩,(P.mem _).mp (he.trans hu)⟩

#print axioms support
#print axioms scaled
#print axioms smaller

end Hub

end NonLocalLib.Application.I6.Graded.Fifth
