module
public import NonLocalLib.Kernel.BondCosine
public import NonLocalLib.Kernel.VectorDetection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exceptional bond vectors have zero mass
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.SliceLimit
variable {d k : ℕ} {q n : Body d} {C K : ℝ} {W : ℝ → ℝ}
variable {J : Set (Body d)} {N b : Body d → Body d}

theorem bond_ac (d : ℕ) (C : ℝ) (W : ℝ → ℝ) :
    bondMeasure d C W ≪ (volume : Measure (Body d)) :=
  (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

theorem bond_visible (C : ℝ) (W : ℝ → ℝ) (q : Body d) (hn : n ≠ 0) :
    ∀ᵐ ξ ∂bondMeasure d C W, ⟪n,direction q ξ⟫ ≠ 0 := by
  have hm : ∀ᵐ ξ : Body d ∂volume, ⟪‖n‖⁻¹ • n,ξ⟫ ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using null_level (normalized_norm hn) 0
  filter_upwards [(bond_ac d C W).ae_le hm] with ξ hξ
  have hx : ξ ≠ 0 := fun hh => hξ (by simp [hh])
  rw [direction,ite_eq_right hx,real_inner_smul_right]
  rw [real_inner_smul_left] at hξ
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx)) (right_ne_zero_of_mul hξ)

theorem Covered.seen (h : Covered k J) (hd : d = k+1) (C : ℝ) (W : ℝ → ℝ)
    [SFinite (bondMeasure d C W)] (hq : ‖q‖ = 1)
    (hb : Measurable b) (hn : ∀ x ∈ J, b x ≠ 0) :
    ∀ᵐ ξ ∂bondMeasure d C W, sameLines J (visible J b (direction q ξ)) (direction q ξ) := by
  have he : finrank ℝ (Body d) = k+1 := (finrank_euclideanSpace_fin ..).trans hd
  let := h.sfinite he
  have hm : MeasurableSet {p : Body d × Body d | ⟪b p.1,direction q p.2⟫ ≠ 0} := by
    have hi : Continuous (fun p : Body d × Body d => ⟪p.1,p.2⟫) := by fun_prop
    exact (measurableSet_eq_fun (hi.measurable.comp
      ((hb.comp measurable_fst).prodMk ((direction_meas q).comp measurable_snd)))
        measurable_const).compl
  have ht : ∀ᵐ x ∂(surface k (Body d)).restrict J,
      ∀ᵐ ξ ∂bondMeasure d C W, ⟪b x,direction q ξ⟫ ≠ 0 := by
    filter_upwards [ae_restrict_mem h.borel] with x hx
    exact bond_visible C W q (hn x hx)
  have hs : ∀ᵐ ξ ∂bondMeasure d C W,
      ∀ᵐ x ∂(surface k (Body d)).restrict J, ⟪b x,direction q ξ⟫ ≠ 0 :=
    (Measure.ae_ae_comm (p:=fun x ξ => ⟪b x,direction q ξ⟫ ≠ 0) hm).mp ht
  filter_upwards [hs] with ξ hξ
  refine same_lines he (dir_unit hq ξ) (fun _ hx => hx.1) ?_
  rw [ae_restrict_iff' h.borel,ae_iff] at hξ
  apply measure_mono_null _ hξ
  intro x hx f
  exact hx.2 ⟨hx.1,f hx.1⟩

#print axioms bond_ac
#print axioms bond_visible
#print axioms Covered.seen

end NonLocalLib.Kernel.Slicing
