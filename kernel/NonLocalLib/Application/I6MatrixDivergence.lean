module
public import NonLocalLib.Application.I6RowLoad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · The full matrix divergence on the actual second-order graph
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
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
namespace Form.Entries

variable {D : Form T B A} (M : D.Entries)

theorem weighted_direction (v : F) (i j : Fin d) :
    ∃ z : Lp (Plane d) 2 (baseVol T), ∀ᵐ x ∂baseVol T,
      z x = M.a i j x • directionalFlux T (frame d i) (frame d j) (D.grad v) x := by
  let w := directionalFlux T (frame d i) (frame d j) (D.grad v)
  have hi : MemLp (fun x => M.a i j x • w x) 2 (baseVol T) := by
    apply (Lp.memLp w).of_le_mul (c := M.R₀)
      ((M.lip i j).continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
    filter_upwards [ae_restrict_mem (compact_body T).measurableSet] with x hx
    change ‖M.a i j x • w x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (M.bound i j x hx) (norm_nonneg _)
  exact ⟨hi.toLp _,hi.coeFn_toLp⟩

theorem contract (v : F) (z : Fin d → Fin d → Lp (Plane d) 2 (baseVol T))
    (hz : ∀ i j, ∀ᵐ x ∂baseVol T,
      z i j x = M.a i j x • directionalFlux T (frame d i) (frame d j) (D.grad v) x)
    (w : F) : ⟪D.act v,D.grad w⟫ = ∑ i, ∑ j, ⟪z i j,D.grad w⟫ := by
  have h (i j : Fin d) : ∀ᵐ x ∂baseVol T,
      ⟪z i j x,D.grad w x⟫ = M.a i j x * (D.grad v x j * D.grad w x i) := by
    filter_upwards [hz i j,directional_ae T (frame d i) (frame d j) (D.grad v)] with x he hf
    rw [he,hf,real_inner_smul_left,real_inner_smul_left,comp_frame,comp_frame]
  simp_rw [L2.inner_def]
  have hi (i j : Fin d) : Integrable (fun x => ⟪z i j x,D.grad w x⟫) (baseVol T) :=
    L2.integrable_inner _ _
  have h₁ (i : Fin d) : Integrable (fun x => ∑ j, ⟪z i j x,D.grad w x⟫) (baseVol T) :=
    integrable_finsetSum _ (fun j _ => hi i j)
  have he (i : Fin d) :
      (∑ j, ∫ x, ⟪z i j x,D.grad w x⟫ ∂baseVol T) =
        ∫ x, ∑ j, ⟪z i j x,D.grad w x⟫ ∂baseVol T :=
    (integral_finsetSum _ (fun j _ => hi i j)).symm
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => h₁ i)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i),D.act_ae v,
    ae_restrict_mem (compact_body T).measurableSet] with x hx he hm
  rw [he,M.matchOn x hm]
  simp_rw [hx]

#print axioms weighted_direction
#print axioms contract

end Form.Entries

end NonLocalLib.Application.I6.Graded.Fifth
