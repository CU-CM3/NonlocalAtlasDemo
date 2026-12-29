module
public import NonLocalLib.Application.P19BondPanels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Chaining the saturated longitudinal potential across the boundary
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Horizon
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel NonLocalLib.Kernel.Observation
open scoped Classical
variable {n : ℕ} {R δ t K a β : ℝ}
local notation "X" => Space n
variable {D : Set (Space n)} {u : Space n → Space n} {J f : ℝ → ℝ}
variable {μ : Measure (Space n)} [IsFiniteMeasure μ] {m : ℕ}

theorem fee_chain (hd : 0 < δ) (hf : Cohesive f) (hp : 0 < m) (u : X → X) (ξ x : X) :
    fee (m*δ) f u ξ x ≤
      ∑ i ∈ Finset.range m, fee δ f u ξ (x + (i*δ) • ξ) := by
  by_cases hξ : ξ = 0
  · simp [hξ,fee,bondCost,hf.zero]
  let g (i : ℕ) := along u ξ (x + (i*δ) • ξ)
  have step (i : ℕ) : fee δ f u ξ (x + (i*δ) • ξ) =
      f ((g (i+1) - g i)^2 / (δ * ‖ξ‖)) := by
    simp only [fee,bondCost,axial,jump,inner_sub_left,g,along,direction,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_smul,add_assoc]
  simp_rw [step]
  have hi := hf.law.chain g hp (mul_pos hd (norm_pos_iff.mpr hξ))
  have h₀ : g 0 = along u ξ x := by simp [g]
  rw [h₀, ← mul_assoc] at hi
  simpa only [fee,bondCost,axial,jump,inner_sub_left,g,along,direction,Cohesive.law] using hi

theorem body_chain [IsFiniteMeasure (volume.restrict D)]
    (hD : MeasurableSet D) (hm : Measurable u) (hz : ZeroOff D u)
    (hd : 0 < δ) (hf : Cohesive f) (hp : 0 < m) (ξ : X) :
    bodyInt D (fee (m*δ) f u) ξ ≤
      m * (bodyInt D (fee δ f u) ξ + bodyInt D (fee δ f u) (-ξ)) := by
  obtain ⟨hi,hh⟩ := whole_fee hD hm hz hd hf ξ
  let g (i : ℕ) (x : X) := fee δ f u ξ (x + (i*δ) • ξ)
  have hg (i) : Integrable (g i) := hi.comp_add_right _
  have he (i) : (∫ x, g i x) = ∫ x, fee δ f u ξ x :=
    integral_add_right_eq_self (fee δ f u ξ) _
  have hf' := fee_nn (mul_pos (Nat.cast_pos.mpr hp) hd) hf u ξ
  have hi' := (whole_fee hD hm hz (mul_pos (Nat.cast_pos.mpr hp) hd) hf ξ).1
  refine (integral_mono_measure Measure.restrict_le_self (.of_forall hf') hi').trans
    ((integral_mono_of_nonneg (.of_forall hf') (integrable_finsetSum (Finset.range m)
      (fun i _ => hg i)) (ae_of_all _ (fee_chain hd hf hp u ξ))).trans ?_)
  rw [integral_finsetSum _ (fun i _ => hg i)]
  simp only [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)

#print axioms fee_chain
#print axioms body_chain

end NonLocalLib.Application.P19.Horizon
