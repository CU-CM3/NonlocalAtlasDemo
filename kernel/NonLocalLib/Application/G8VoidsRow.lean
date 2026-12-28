module

public import NonLocalLib.Application.G8VoidsPull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The mean square estimate at a label with finite or infinite penalization
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Voids
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {E ι : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    [Fintype ι] {z : ℕ → E} {L : ι → E} {g : ι → ℝ} {η : ℝ → ℝ}
    {μ : Measure E} {T : E → E} {u : E → ℝ}
    {d n : ℕ} {r : ℝ} {w : E → ℝ≥0∞} {M ζ : ℝ≥0∞} {x : E}

def scaleRatio (n : ℕ) (r : ℝ) (ζ : ℝ≥0∞) : ℝ≥0∞ :=
  (n:ℝ≥0∞) * ENNReal.ofReal r ^ 2 / ζ

theorem normalized {S N R : ℝ≥0∞} (hn : N ≠ 0) (hn' : N ≠ ⊤)
    (hr : R ≠ 0) (hr' : R ≠ ⊤) (hm : M ≠ ⊤) (hz : ζ ≠ 0)
    (hb : ζ*S ≤ M*(N^2*R^(d+2))) :
    (S/N)/R^d ≤ M*(N*R^2/ζ) := by
  have hf : M*(N^2*R^(d+2)) ≠ ⊤ := by finiteness
  have hs : S ≤ M*(N^2*R^(d+2))/ζ := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hz) (Or.inr hf),mul_comm]
    exact hb
  rw [ENNReal.div_le_iff (pow_ne_zero d hr) (by finiteness),ENNReal.div_le_iff hn hn']
  apply hs.trans_eq
  rw [pow_add,show N^2 = N*N from sq N]
  simp only [ENNReal.div_eq_inv_mul]
  ac_rfl

theorem fixed_label (hr : 0 < r) (hn : 0 < n) (hη : ∀ t ∈ Icc (0:ℝ) 1, 1 ≤ η t)
    (ht : MeasurePreserving T μ (empirical z n)) (hd : ∀ᵐ y ∂μ, dist (T y) y ≤ r/2)
    (hm : M ≠ ⊤) (hz : ζ ≠ 0) (he : graph z L n d η r w u ≤ M)
    (i : ι) (hw : w (L i) = ζ) (hu : u (L i) = g i) :
    (∫⁻ y in ball (L i) (r/2), mismatch u (g i) (T y) ∂μ) / ENNReal.ofReal r ^ d ≤
      M * scaleRatio n r ζ := by
  have hn' : (n:ℝ≥0∞) ≠ 0 := by positivity
  have hr' : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  rw [graph,ENNReal.div_le_iff (by positivity) (by finiteness)] at he
  apply (ENNReal.div_le_div_right (local_pull ht _ hd _) _).trans
  exact normalized hn' (ENNReal.natCast_ne_top _) hr' ENNReal.ofReal_ne_top hm hz
    ((label_row hr hη i hw hu n z).trans he)

#print axioms fixed_label

end NonLocalLib.Application.G8.Voids
