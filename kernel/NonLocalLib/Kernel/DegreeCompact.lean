module

public import NonLocalLib.Kernel.DegreeTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Compactness after degree normalization -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open MeasureTheory Filter Topology Set CellAverage

open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : ℕ → Measure X} [∀ n, IsProbabilityMeasure (ν n)]
    {η : ℝ → ℝ} {d p : ℕ} {ε : ℕ → ℝ}

variable {q : ℕ → X → ℝ} {Q : X → ℝ} {F : ℕ → (X → ℝ) → ℝ}
    {S : Sampling μ ν ε}

omit [SecondCountableTopology X] in
theorem SampleCompact.normalized (H : SampleCompact 2 S F)
    (D : DegreeLimit μ (fun n => q n ∘ S.move n) Q) (hq : ∀ n, Measurable (q n)) :
    SampleCompact 2 S (fun n u => F n (down (q n) u)) := by
  intro ψ hψ v hv M hM
  let z := fun n => down (q (ψ n)) (v n)
  have hz (n : ℕ) : MemLp (z n) (↑(2:ℕ)) (ν (ψ n)) := by
    simpa using S.finite_mem (ψ n) (z n)
  obtain ⟨C,_,_,ht⟩ := D.invRoot.bound
  have hc : ∀ᶠ n in atTop,
      (∫ x, ‖z n x‖^2 ∂ν (ψ n)) ≤ max M (C^2*M) ∧ F (ψ n) (z n) ≤ max M (C^2*M) := by
    filter_upwards [hM,hψ.tendsto_atTop.eventually ht] with n hn he
    refine ⟨le_trans ?_ (le_max_right _ _),hn.2.trans (le_max_left _ _)⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn.1 (sq_nonneg C))
    rw [← Transport.norm_preserved (S.push _) (hz n),
      ← Transport.norm_preserved (S.push _) (hv n),← integral_const_mul]
    apply integral_mono_ae ((hz n).comp_measurePreserving
      (S.push _)).integrable_norm_pow' (((hv n).comp_measurePreserving
      (S.push _)).integrable_norm_pow'.const_mul _)
    filter_upwards [he] with x hx
    simp only [z,down,Function.comp_apply,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)
  obtain ⟨φ,u,hφ,hu,he⟩ := H ψ hψ z hz _ hc
  have hu' : MemLp u 2 μ := by simpa using hu
  have hv' (n : ℕ) : MemLp (z (φ n) ∘ S.move (ψ (φ n))) 2 μ := by
    simpa using (hz (φ n)).comp_measurePreserving (S.push _)
  have hs := (D.root.pick (hψ.comp hφ)).strong hu' hv' he
  refine ⟨φ,up Q u,hφ,?_,hs.congr' ?_⟩
  · unfold up
    simpa only [Nat.cast_ofNat,Function.comp_apply] using D.root.limit_mem hu'
  filter_upwards [(hψ.comp hφ).tendsto_atTop.eventually (S.positive D hq)] with n hn
  apply integral_congr_ae
  filter_upwards [(S.push _).quasiMeasurePreserving.ae hn] with x hx
  simp only [Function.comp_apply] at hx
  simp only [Function.comp_apply,z,down,up,mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hx).ne']

#print axioms SampleCompact.normalized
end NonLocalLib.Kernel.RadialGraph
