module
public import NonLocalLib.Kernel.ReadingScale
public import NonLocalLib.Kernel.TestTube
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform amplitude bound at all smaller scales of each interior tube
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

variable {a b t : ℝ} {v : E → ℝ} {G : Screen e → ℝ} {z : Screen e}

variable {w : E → ℝ}
theorem line_budget (he : ‖e‖ = 1) (F : SectionField D w e)
    (hi : Integrable v volume) (hv : ∀ x ∈ D, w x = v x) (a b : ℝ) :
    ∀ᵐ z ∂volume, ∃ K : ℝ, 0 ≤ K ∧ ∃ s : ℝ, 0 < s ∧
      ∀ S, S ≤ s → closedBall z S ⊆ tube D e a b →
        ∀ c R : ℝ, 0 < R → closedBall c R ⊆ Ioo a b →
          ∀ r, ∀ hr : 0 < r, 3*r ≤ S → ∀ y ∈ closedBall z (2*r),
            |smoothScreen (fun u => reading (readLine e v u) c R) hr y| ≤ K * R := by
  let G := fun z : Screen e => 2 * F.majorant z + (b-a)⁻¹ * ∫ t, ‖v (point e z t)‖
  have hG : Integrable G volume :=
    (F.finite.const_mul 2).add ((split_integrable he hi.norm).integral_prod_right.const_mul _)
  filter_upwards [density_large hG] with z hz
  obtain ⟨K,hK,s,hs,h⟩ := hz
  refine ⟨rate (Screen e) K * hatMass,mul_nonneg (rate_nonneg _ hK) hatMass_pos.le,
    s,hs,fun S hS hs' c R hR ht r hr hr' y hy => ?_⟩
  have hc := ht (mem_closedBall_self hR.le)
  have hab := hc.1.trans hc.2
  rw [mul_assoc,mul_comm hatMass R]
  refine mass_to_pulse hG hr (h _ (by positivity) (hr'.trans hS)) hy
    (mul_nonneg hR.le hatMass_pos.le) ?_
  filter_upwards [F.law,(split_integrable he hi).prod_left_ae] with x hx hi' hx'
  have hU := hs' (closedBall_subset_closedBall hr' hx')
  have hq : Icc a b ⊆ chord D e x := fun t h' => hU t h'
  have hv' : ∀ᵐ t ∂volume, t ∈ Icc a b → (w ∘ point e x) t = (v ∘ point e x) t :=
    Eventually.of_forall fun t h' => hv _ (hU t h')
  rw [Real.norm_eq_abs]
  exact reading_estimate hR ht (section_envelope hx.1 hq hab hi' hv' hx.2)

#print axioms line_budget

end NonLocalLib.Kernel.Slicing
