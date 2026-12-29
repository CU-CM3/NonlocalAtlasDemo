module
public import NonLocalLib.Kernel.ChartCover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular level sets furnish tangent charts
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

variable {f : E → ℝ} {G : E → E} {a : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem normalized_norm {x : E} (h : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem regular_level (hm : MeasurableSet J) (ha : ∀ x ∈ J, f x = a)
    (hg : ContinuousOn G J) (hn : ∀ x ∈ J, G x ≠ 0)
    (hf : ∀ x ∈ J, HasStrictFDerivAt f (innerSL ℝ (G x)) x) :
    Tangent J (fun x => ‖G x‖⁻¹ • G x) := by
  refine ⟨hm,fun x hx => normalized_norm (hn x hx),
    (hg.norm.inv₀ (fun x hx => norm_ne_zero_iff.mpr (hn x hx))).smul hg,?_⟩
  intro x hx δ hd
  have hgx := norm_pos_iff.mpr (hn x hx)
  obtain ⟨U,hu,V,hv,hb⟩ := mem_nhds_prod_iff.mp
    ((hf x hx).isLittleO.bound (mul_pos hgx hd))
  obtain ⟨W,hW,ho,hw⟩ := _root_.mem_nhds_iff.mp (inter_mem hu hv)
  refine ⟨W,ho,hw,?_⟩
  intro y hy z hz
  have hh := hb (show (y,z) ∈ U ×ˢ V from ⟨(hW hy.1).1,(hW hz.1).2⟩)
  change ‖f y - f z - ⟪G x,y-z⟫‖ ≤ ‖G x‖ * δ * ‖y-z‖ at hh
  rw [ha y hy.2,ha z hz.2,sub_self,zero_sub,norm_neg,Real.norm_eq_abs,mul_assoc] at hh
  rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr hgx),dist_eq_norm]
  exact (inv_mul_le_iff₀ hgx).mpr hh

omit [FiniteDimensional ℝ E] in
theorem covered_levels (hm : MeasurableSet J) {C : ℕ → Set E}
    (hb : ∀ i, MeasurableSet (C i))
    (hc : ∀ i, ∃ (g : E → ℝ) (b : ℝ) (v : E → E),
      (∀ x ∈ C i, g x = b) ∧ ContinuousOn v (C i) ∧ (∀ x ∈ C i, v x ≠ 0) ∧
      ∀ x ∈ C i, HasStrictFDerivAt g (innerSL ℝ (v x)) x)
    (h0 : surface k E (J \ ⋃ i, C i) = 0) : Covered k J := by
  choose g b v h₁ h₂ h₃ h₄ using hc
  exact ⟨hm,C,fun i x => ‖v i x‖⁻¹ • v i x,fun i =>
    regular_level (hb i) (h₁ i) (h₂ i) (h₃ i) (h₄ i),h0⟩

#print axioms normalized_norm
#print axioms regular_level
#print axioms covered_levels

end NonLocalLib.Kernel.Slicing
