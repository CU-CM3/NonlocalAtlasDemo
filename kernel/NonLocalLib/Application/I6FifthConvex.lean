module

public import NonLocalLib.Application.I6FifthSegments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructing a uniform family of straight boundary strips in every convex body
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

variable {δ K L : ℝ} [NeZero d]

theorem segment_length (hδ : 0 < δ) (hl : diam (body T) / 2 ≤ L) :
    ∀ᵐ z ∂P.segments δ, ‖z.2‖ ≤ L * δ := by
  refine (ae_map_iff (P.ray_cont δ).measurable.aemeasurable
    (isClosed_le continuous_snd.norm continuous_const).measurableSet).mpr ?_
  filter_upwards [P.inside_ae] with x hx
  change ‖(-(δ/2)) • (x-P.o)‖ ≤ _
  rw [norm_smul,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ δ/2),← dist_eq_norm]
  have h := dist_le_diam_of_mem (compact_body T).isBounded hx (interior_subset P.inside)
  linarith only [mul_le_mul_of_nonneg_right (show dist x P.o / 2 ≤ L by
    linarith only [h,hl]) hδ.le]

def collar (hδ : δ ∈ Ioc (0:ℝ) 1) (b : Band P K δ) (hl : diam (body T) / 2 ≤ L)
    (h₀ : 1 ≤ L) (h₁ : 2/floorWt d ≤ L) (h₂ : d*K/2 ≤ L) :
    Collar T P.surface L δ where
  cut := b.p
  interior_cut := b.inner
  size := b.size
  rays := P.segments δ
  length := P.segment_length hδ.1 hl
  entry g hg hp := by
    obtain ⟨hi,he⟩ := P.starts hg δ
    exact ⟨hi,he.le.trans (le_mul_of_one_le_left (integral_nonneg hp) h₀)⟩
  bulk _ hg hp := P.bulk hg hp hδ h₁
  cover _ hg hp := P.cover hg hp hδ b h₂

-- claim: I6-t5-10@1
/-- A single cone measure and a single spatial constant work at every
relative thickness, without any smoothness of the boundary. -/
theorem strips : ∃ L, Strips T P.surface L := by
  obtain ⟨K,_,hb⟩ := P.bands
  let L := max (max 1 (diam (body T)/2)) (max (2/floorWt d) (d*K/2))
  have hl : diam (body T)/2 ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have h₀ : 1 ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have h₁ : 2/floorWt d ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : d*K/2 ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,P.support,⟨h₀,fun δ hδ => ?_⟩,?_⟩
  · obtain ⟨b⟩ := hb δ hδ.1
    exact ⟨P.collar hδ b hl h₀ h₁ h₂⟩
  obtain ⟨b⟩ := hb 1 zero_lt_one
  refine ⟨P.collar ⟨zero_lt_one,le_rfl⟩ b hl h₀ h₁ h₂,fun g hg hp => ?_⟩
  change _ ≤ L * ∫ z, g z.1 ∂P.segments 1
  rw [(P.starts hg 1).2]
  exact le_mul_of_one_le_left (integral_nonneg hp) h₀

#print axioms strips

end Hub

end NonLocalLib.Application.I6.Graded.Fifth
