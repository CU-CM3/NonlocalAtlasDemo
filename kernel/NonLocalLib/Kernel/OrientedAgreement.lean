module
public import NonLocalLib.Kernel.TransverseGraph
public import NonLocalLib.Kernel.ProjectionAgreement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recover both sectional limits from ambient half-ball traces on countably many oriented charts
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}
variable {L K σ δ : ℝ} {P : Set E}
variable {F : Type*} [NormedAddCommGroup F] {u : E → F} {c : F}

variable {N : E → E} {k : ℕ}

def Agreement (D J : Set E) (N : E → E) (u : E → F) (g : F → ℝ) (e : E) (σ : ℝ) : Prop :=
  ∀ᵐ z : Screen e ∂volume, ∀ t ∈ chord J e z, point e z t ∈ D →
    ‖N (point e z t)‖ = 1 ∧ ⟪N (point e z t),e⟫ ≠ 0 ∧ AgreesAt u g e σ z t

theorem Tangent.agree (h : Tangent J N) (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1)
    (hσ : σ = 1 ∨ σ = -1) (g : F → ℝ) (hl : ∀ a b, |g a - g b| ≤ ‖a-b‖)
    (ho : IsOpen D) (hi : IntegrableOn u D) : Agreement D J N u g e σ := by
  let C := criticalSet J N e
  have hm : MeasurableSet C := h.critical_borel e
  have hc := (h.restrict (show C ⊆ J from fun _ hx => hx.1) hm).critical hd he
    (fun _ hx => hx.2)
  have ha : ∀ᵐ z : Screen e ∂volume, z ∉ screenMap e '' C := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using hc
  have hq := h.restrict (show J \ C ⊆ J from sdiff_subset) (h.borel.diff hm)
  have ht : ∀ x ∈ J \ C, ⟪N x,e⟫ ≠ 0 := fun _ hx hz => hx.2 ⟨hx.1,hz⟩
  obtain ⟨S,_,_,hs,hu⟩ := hq.disjoint_patches he ht one_lt_two
  have hh (i : ℕ) : ∀ᵐ z : Screen e ∂volume, ∀ t : ℝ, point e z t ∈ S i →
      point e z t ∈ D → AgreesAt u g e σ z t := by
    obtain ⟨_,hL,hg⟩ := graph_of_patch he (hs i)
    exact graph_agreement he hg hL hσ g hl ho hi
  filter_upwards [ha,ae_all_iff.mpr hh] with z hz hb t h' hx
  have hv : point e z t ∈ J \ C := ⟨h',fun h0 => hz ⟨_,h0,screen_point ..⟩⟩
  refine ⟨h.unit _ h',ht _ hv,?_⟩
  rw [← hu] at hv
  obtain ⟨i,hh'⟩ := mem_iUnion.mp hv
  exact hb i t hh' hx

theorem Oriented.agree (h : Oriented k J N) (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1)
    (hσ : σ = 1 ∨ σ = -1) (g : F → ℝ) (hl : ∀ a b, |g a - g b| ≤ ‖a-b‖)
    (ho : IsOpen D) (hi : IntegrableOn u D) : Agreement D J N u g e σ := by
  obtain ⟨S,hS,_,hs,h0⟩ := h.pieces
  have ha := same_lines hd he hs h0
  unfold sameLines at ha
  have hh (i) := (hS i).agree hd he hσ g hl ho hi
  unfold Agreement at hh ⊢
  filter_upwards [ha,ae_all_iff.mpr hh] with z hz hb t ht hx
  rw [← hz,chord,preimage_iUnion] at ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  exact hb i t hi hx

#print axioms Tangent.agree
#print axioms Oriented.agree

end NonLocalLib.Kernel.Slicing
