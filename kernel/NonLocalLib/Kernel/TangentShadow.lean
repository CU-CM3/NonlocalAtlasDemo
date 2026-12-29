module
public import NonLocalLib.Kernel.TangentCover
public import NonLocalLib.Kernel.TiltedPlane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The critical part projects to a null set in every direction
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

theorem Tangent.critical_bound (h : Tangent J N) (hd : finrank ℝ E = k+1)
    (he : ‖e‖ = 1) (ht : ∀ x ∈ J, ⟪N x,e⟫ = 0) {δ : ℝ} (hδ : 0 < δ) :
    volume (screenMap e '' J) ≤ ENNReal.ofReal δ * 3^k * surface k E J := by
  let P (T : Set E) := ∀ S ⊆ T,
    volume (screenMap e '' S) ≤ ENNReal.ofReal δ * 3^k * surface k E S
  have h0 : P ∅ := fun S hs => by simp [subset_empty_iff.mp hs]
  have hp : ∀ x ∈ J, ∃ U, IsOpen U ∧ x ∈ U ∧ P (U ∩ J) := by
    intro x hx
    obtain ⟨U,ho,hu,hf⟩ := h.flat x hx _ hδ
    obtain ⟨v,hv,hz,ha,hb⟩ := tilt hδ (h.unit x hx) he (ht x hx)
    refine ⟨U,ho,hu,?_⟩
    intro S hs
    have hl : LipschitzOnWith 3 (hit e v 0) S := by
      apply tilted_lipschitz he hz
      intro y hy z hZ
      apply hb
      rw [← dist_eq_norm]
      exact hf y (hs hy) z (hs hZ)
    have hs' := surface_image hl k
    rw [shadow_mass hd hv he hz 0,mul_assoc]
    norm_num at hs'
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal ha) hs'
  obtain ⟨C,hm,hp,hb,hu⟩ := borel_partition h.borel h0
    (fun h h' S hS => h' S (hS.trans h)) hp
  rw [← hu,image_iUnion,measure_iUnion hp hm,← ENNReal.tsum_mul_left]
  exact (measure_iUnion_le _).trans (tsum_le_tsum fun i => hb i _ (Subset.refl _))

theorem Tangent.finite_critical (h : Tangent J N) (hd : finrank ℝ E = k+1)
    (he : ‖e‖ = 1) (ht : ∀ x ∈ J, ⟪N x,e⟫ = 0) (hf : surface k E J < ∞) :
    volume (screenMap e '' J) = 0 := by
  have ha : Tendsto ENNReal.ofReal (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (ENNReal.continuous_ofReal.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)).tendsto
  have hb := ENNReal.Tendsto.mul_const (b:=(3:ℝ≥0∞)^k) ha
    (Or.inr (ENNReal.pow_ne_top (by norm_num)))
  have hc := ENNReal.Tendsto.mul_const (b:=surface k E J) hb (Or.inr hf.ne)
  rw [zero_mul,zero_mul] at hc
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto hc
    (eventually_mem_nhdsWithin.mono fun _ hδ => h.critical_bound hd he ht hδ))

theorem Tangent.critical (h : Tangent J N) (hd : finrank ℝ E = k+1)
    (he : ‖e‖ = 1) (ht : ∀ x ∈ J, ⟪N x,e⟫ = 0) :
    volume (screenMap e '' J) = 0 := by
  obtain ⟨C,hm,_,hf,hu⟩ := h.finite_pieces hd
  rw [← hu,image_iUnion]
  apply measure_iUnion_null
  intro i
  have hs : C i ⊆ J := hu ▸ subset_iUnion C i
  exact (h.restrict hs (hm i)).finite_critical hd he (fun x hx => ht x (hs hx)) (hf i)

#print axioms Tangent.critical_bound
#print axioms Tangent.finite_critical
#print axioms Tangent.critical

end NonLocalLib.Kernel.Slicing
