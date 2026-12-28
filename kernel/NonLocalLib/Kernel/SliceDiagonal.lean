module

public import NonLocalLib.Kernel.SliceProfile
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # One global energy subsequence before passing to almost every slice -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}

variable {F E : ℕ → ι → ℝ≥0∞}

theorem summable_extraction (hF : ∀ n, Measurable (F n))
    (ht : Tendsto (fun n => ∫⁻ i, F n i ∂μ) atTop (𝓝 0)) :
    ∃ p : ℕ → ℕ, Tendsto p atTop atTop ∧
    ∀ᵐ i ∂μ, Tendsto (fun n => F (p n) i) atTop (𝓝 0) := by
  let r : ℕ → ℝ≥0∞ := fun k => ((2 : ℝ≥0∞)⁻¹)^k
  have h (k : ℕ) : ∃ n : ℕ, k ≤ n ∧ (∫⁻ i, F n i ∂μ) < r k :=
    ((eventually_ge_atTop k).and (ht.eventually (gt_mem_nhds
      (show 0 < r k by exact pos_iff_ne_zero.mpr (pow_ne_zero k (by norm_num)))))).exists
  choose p hp hb using h
  have hm : Measurable (fun i => ∑' k, F (p k) i) :=
    Measurable.tsum (fun k => hF (p k))
  have hi : (∫⁻ i, ∑' k, F (p k) i ∂μ) < ∞ := by
    rw [lintegral_tsum (fun k => (hF (p k)).aemeasurable)]
    refine (tsum_le_tsum (fun k => (hb k).le)).trans_lt ?_
    unfold r
    rw [ENNReal.tsum_geometric]
    norm_num
  exact ⟨p,tendsto_atTop_mono hp tendsto_id,
    (ae_lt_top hm hi.ne).mono fun i hx => ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne⟩

theorem sliced_diagonal (hF : ∀ n, Measurable (F n)) (hE : ∀ n, Measurable (E n))
    (ht : Tendsto (fun n => ∫⁻ i, F n i ∂μ) atTop (𝓝 0)) :
    ∃ p : ℕ → ℕ, Tendsto p atTop atTop ∧
    (∀ᵐ i ∂μ, Tendsto (fun n => F (p n) i) atTop (𝓝 0)) ∧
    (∫⁻ i, liminf (fun n => E (p n) i) atTop ∂μ) ≤
      liminf (fun n => ∫⁻ i, E n i ∂μ) atTop := by
  obtain ⟨q,hq,hs⟩ := exists_seq_tendsto_liminf (f := atTop) (u := fun n => ∫⁻ i, E n i ∂μ)
  obtain ⟨p,hp,h⟩ := summable_extraction (F := F ∘ q) (fun n => hF _) (ht.comp hs)
  exact ⟨q ∘ p,hs.comp hp,h,(lintegral_liminf_le (fun n => hE ((q ∘ p) n))).trans_eq
    (hq.comp hp).liminf_eq⟩

#print axioms summable_extraction
#print axioms sliced_diagonal
end NonLocalLib.Kernel.SliceLimit
