module

public import NonLocalLib.Kernel.DegreeMultipliers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Triangular arrays of bounded multipliers in strong L² convergence -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open MeasureTheory Filter Topology Set CellAverage

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : ℕ → X → ℝ} {w : X → ℝ} {g : ℝ → ℝ}

variable {v : ℕ → X → ℝ} {u : X → ℝ}

omit [IsFiniteMeasure μ] in
theorem Multipliers.limit_mem (h : Multipliers μ W w) (hu : MemLp u 2 μ) :
    MemLp (fun x => w x*u x) 2 μ := by
  obtain ⟨_,_,hl,_⟩ := h.bound
  exact times_mem hu h.fixed hl

omit [IsFiniteMeasure μ] in
theorem Multipliers.pick (h : Multipliers μ W w) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Multipliers μ (W ∘ φ) w := by
  obtain ⟨C,hC,hl,ht⟩ := h.bound
  exact ⟨fun n => h.current _,h.fixed,h.limits.mono fun _ hn => hn.comp hφ.tendsto_atTop,
    C,hC,hl,hφ.tendsto_atTop.eventually ht⟩

theorem Multipliers.test (h : Multipliers μ W w) (hu : MemLp u 2 μ) :
    Tendsto (fun n => error μ 2 (fun x => W n x * u x) (fun x => w x * u x)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hl,ht⟩ := h.bound
  have hp : MemLp u (↑(2:ℕ)) μ := by simpa using hu
  have hi := hp.integrable_norm_pow'
  have he := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := atTop) (F := fun n x => ‖W n x*u x - w x*u x‖^2) (f := fun _ => (0:ℝ))
    (fun x => (2*C)^2 * ‖u x‖^2)
    (by
      filter_upwards [ht] with n hn
      have hw' : MemLp (fun x => W n x*u x) (↑(2:ℕ)) μ := by
        simpa using times_mem hu (h.current n) hn
      have hz' : MemLp (fun x => w x*u x) (↑(2:ℕ)) μ := by simpa using h.limit_mem hu
      exact (hw'.sub hz').integrable_norm_pow'.aestronglyMeasurable)
    (by
      filter_upwards [ht] with n hn
      filter_upwards [hn,hl] with x hx hy
      rw [Real.norm_of_nonneg (sq_nonneg _),← sub_mul,norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_sub_le (W n x) (w x)]) 2)
        (sq_nonneg _))
    (hi.const_mul _)
    (by
      filter_upwards [h.limits] with x hx
      simpa using (((hx.mul_const (u x)).sub_const (w x*u x)).norm.pow 2))
  simpa only [error,integral_zero] using he

theorem Multipliers.strong (h : Multipliers μ W w) (hu : MemLp u 2 μ)
    (hv : ∀ n, MemLp (v n) 2 μ) (ht : Tendsto (fun n => error μ 2 (v n) u) atTop (𝓝 0)) :
    Tendsto (fun n => error μ 2 (fun x => W n x*v n x) (fun x => w x*u x)) atTop (𝓝 0) := by
  obtain ⟨C,hC,_,hb⟩ := h.bound
  have hz := (((ht.const_mul (C^2)).add (h.test hu))).const_mul ((2:ℝ)^2)
  rw [mul_zero,zero_add,mul_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _ => error_pos) ?_
  filter_upwards [hb] with n hn
  have ha : MemLp (fun x => W n x*v n x) (↑(2:ℕ)) μ := by
    simpa using times_mem (hv n) (h.current n) hn
  have hd : MemLp (fun x => W n x*u x) (↑(2:ℕ)) μ := by
    simpa using times_mem hu (h.current n) hn
  have hu' : MemLp u (↑(2:ℕ)) μ := by simpa using hu
  have hv' : MemLp (v n) (↑(2:ℕ)) μ := by simpa using hv n
  refine (error_bound (p := 2) ha hd (by simpa using h.limit_mem hu)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine add_le_add ?_ le_rfl
  unfold error
  rw [← integral_const_mul]
  apply integral_mono_ae (ha.sub hd).integrable_norm_pow'
    ((hv'.sub hu').integrable_norm_pow'.const_mul _)
  filter_upwards [hn] with x hx
  simp only [Pi.sub_apply,← mul_sub,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)

#print axioms Multipliers.test
#print axioms Multipliers.strong
end NonLocalLib.Kernel.RadialGraph
