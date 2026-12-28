module

public import NonLocalLib.Kernel.DiscardedStrain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Passing a bond force to a test limit

The coefficient at zero belongs to the derivative of the energy. It is
left explicit, including any factor produced by the chain rule.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondLimit

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

variable
    {F V W : ℕ → Lp ℝ 2 μ} {s : ℕ → X → ℝ} {D : ℕ → Set X}
    {B C : ℝ}

theorem forceProjection {a : ℝ → ℝ} {M : ℝ}
    (hc : ContinuousWithinAt a (Ici 0) 0) (ha : ∀ r ≥ 0, |a r| ≤ M)
    (hb : 0 ≤ B) (hd : ∀ n, MeasurableSet (D n))
    (tiny : Tendsto (fun n => μ.real (D n)) atTop (𝓝 0))
    (norms : ∀ n, ‖V n‖^2 + ‖F n‖^2 ≤ C)
    (scale : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ᵐ x ∂μ, s n x ∈ Icc 0 δ)
    (test : ∀ n, ∀ᵐ x ∂μ, |W n x| ≤ B)
    (law : ∀ n, ∀ᵐ x ∂μ, (x ∈ D n → V n x = 0) ∧
      (x ∉ D n → F n x = a (s n x*(V n x)^2)*V n x))
    {L : ℝ} (lim : Tendsto (fun n => ⟪V n,W n⟫) atTop (𝓝 L)) :
    Tendsto (fun n => ⟪F n,W n⟫) atTop (𝓝 (a 0 * L)) := by
  have err : Tendsto (fun n => ⟪F n,W n⟫ - a 0 * ⟪V n,W n⟫) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    let Q := μ.real univ + C
    have small : Tendsto (fun t : ℝ => t*Q*B) (𝓝[>] 0) (𝓝 0) := by
      have z : Tendsto (fun t : ℝ => t*Q*B) (𝓝 0) (𝓝 0) := by
        simpa using (((tendsto_id (x := 𝓝 (0:ℝ))).mul_const Q).mul_const B)
      exact z.mono_left nhdsWithin_le_nhds
    obtain ⟨τ,hτ,good⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (small.eventually (gt_mem_nhds he))).exists
    have ep : 0 < τ := hτ
    have big : τ * Q * B < ε := good
    obtain ⟨δ,dp,k⟩ := smallStrain hc ha ep
    have A : Tendsto (fun n => (τ*Q + μ.real (D n)*τ⁻¹)*B) atTop (𝓝 (τ*Q*B)) := by
      simpa using (((tiny.mul_const τ⁻¹).const_add (τ*Q)).mul_const B)
    refine ((scale δ dp).and (A.eventually (gt_mem_nhds big))).mono ?_
    rintro n ⟨sn,hn⟩
    simp only [Real.dist_eq,sub_zero]
    have zz := strainError (F := F n) (V := V n) (W := W n) (s := s n)
      (a := a) ep (hd n) k sn (test n) (law n)
    have le : μ.real univ + ‖V n‖^2 + ‖F n‖^2 ≤ Q := by unfold Q; linarith only [norms n]
    have right : (τ*Q + μ.real (D n)*τ⁻¹)*B < ε := hn
    exact zz.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left le ep.le) le_rfl) hb) right)
  simpa using err.add (lim.const_mul (a 0))

#print axioms forceProjection
end NonLocalLib.Kernel.BondLimit
