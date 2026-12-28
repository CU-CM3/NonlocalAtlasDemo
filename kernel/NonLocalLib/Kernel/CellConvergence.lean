module

public import NonLocalLib.Kernel.CellDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Transport cell averages send convergent continuum data to convergent samples -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.CellAverage
open MeasureTheory Filter Topology Set

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]
    {p : ℕ} {u : X → ℝ} {v : ℕ → X → ℝ}
    {S : ℕ → Finset X} {T : ℕ → X → X}

theorem sampled_limit (hp : 1 ≤ p) (hu : MemLp u p μ) (hv : ∀ n, MemLp (v n) p μ)
    (he : Tendsto (fun n => error μ p (v n) u) atTop (𝓝 0))
    {ν : ℕ → Measure X} [∀ n, IsFiniteMeasure (ν n)]
    (ht : ∀ n, MeasurePreserving (T n) μ (ν n)) (hs : ∀ n x, T n x ∈ S n)
    (move : ∀ᵐ x ∂μ, Tendsto (fun n => T n x) atTop (𝓝 x)) :
    Tendsto (fun n => error μ p (sample μ (S n) (T n) (v n) ∘ T n) u)
      atTop (𝓝 0) := by
  let K := (2:ℝ)^p
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (K^2 * (4+2*K))
  have hk : 0 < K := by unfold K; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hx : MemLp u (ENNReal.ofReal (p:ℝ)) μ := by simpa using hu
  obtain ⟨g,hg,hg'⟩ := hx.exists_boundedContinuous_integral_rpow_sub_le
    (by exact_mod_cast hp : 0 < (p:ℝ)) hd
  simp only [Real.rpow_natCast] at hg
  rw [ENNReal.ofReal_natCast] at hg'
  change error μ p u g ≤ δ at hg
  have ht' := test_limit hp g (fun n => (ht n).measurable) move
  filter_upwards [he.eventually (gt_mem_nhds hd),ht'.eventually (gt_mem_nhds hd)]
    with n h₁ h₂
  let f := sample μ (S n) (T n) (v n) ∘ T n
  let a := g ∘ T n
  have hf : MemLp f p μ :=
    (sample_mem (μ := μ) (ν n) p (v n) (S n) (T n)).comp_measurePreserving (ht n)
  have ha : MemLp a p μ := test_mem p g (ht n).measurable
  have hj : error μ p f a ≤ error μ p (v n) a := by
    simpa only [error,f,a,Function.comp_apply,one_mul] using
      weighted hp (hv n) (ht n).measurable (hs n) (fun _ => 1) g (fun _ => zero_le_one)
  have h₃ : error μ p a u ≤ K*(δ+δ) :=
    (error_bound ha hg' hu).trans (mul_le_mul_of_nonneg_left
      (add_le_add h₂.le (reverse.trans_le hg)) hk.le)
  have h₄ : error μ p f a ≤ K*(δ+K*(δ+δ)) :=
    hj.trans ((error_bound (hv n) hu ha).trans
      (mul_le_mul_of_nonneg_left (add_le_add h₁.le (reverse.trans_le h₃)) hk.le))
  change dist (error μ p f u) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg error_pos]
  refine lt_of_le_of_lt ((error_bound hf ha hu).trans
    (mul_le_mul_of_nonneg_left (add_le_add h₄ h₃) hk.le)) ?_
  have hδ : K^2*(4+2*K)*δ = ε := by unfold δ; field_simp
  change K * _ < ε
  rw [← hδ]
  linarith only [mul_pos (sq_pos_of_pos hk) hd]

#print axioms sampled_limit
end NonLocalLib.Kernel.CellAverage
