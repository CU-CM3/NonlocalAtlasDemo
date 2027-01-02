module

public import NonLocalLib.Application.P2EnergyTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 · A zero-energy trace in terms of velocity and strain

A strictly positive lower density bound controls the whole velocity
field. Nonnegativity is used only for the integrated strain energy.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Energy

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.EdgeKernel NonLocalLib.Kernel.Interaction Function

open NonLocalLib.Application.P2.Body NonLocalLib.Kernel.PairEnergy

variable {μ : Measure Vec3} [IsFiniteMeasure μ]

namespace Path

variable {p : Path μ} {t : ℝ}

variable {m M : ℝ} (h : p.Regular)
include h

theorem strong_trace (hm : 0 < m) (hr : ∀ᵐ x ∂μ, p.ρ x ∈ Icc m M)
    (hw : ∀ s > 0, 0 ≤ p.Φ s) :
    Tendsto p.total (𝓝[>] (0:ℝ)) (𝓝 0) ↔
    Tendsto p.V (𝓝[>] (0:ℝ)) (𝓝 0) ∧ Tendsto p.Φ (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hrgt : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have hb (s) (hs : 0 < s) :
      0 ≤ p.K s ∧ m/2 * ‖p.V s‖ ^ 2 ≤ p.K s ∧ p.K s ≤ M/2 * ‖p.V s‖ ^ 2 := by
    have h' := energy_bounds h hs.le hr
    exact ⟨le_trans (by positivity) h'.1,h'⟩
  have he (s) (hs : 0 < s) : p.total s = p.K s + p.Φ s := split h hs.le
  constructor
  · intro hl
    have hx : Tendsto (fun s => ‖p.V s‖ ^ 2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have ht := hl.div_const (m/2)
      rw [zero_div] at ht
      apply squeeze_zero' (.of_forall fun _ => sq_nonneg _) _ ht
      filter_upwards [hrgt] with s hs
      rw [le_div_iff₀ (half_pos hm),mul_comm,he s hs]
      exact (hb s hs).2.1.trans (le_add_of_nonneg_right (hw s hs))
    refine ⟨?_,squeeze_zero' (hrgt.mono hw) ?_ hl⟩
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa [Real.sqrt_sq] using hx.sqrt
    filter_upwards [hrgt] with s hs
    rw [he s hs]
    exact le_add_of_nonneg_left (hb s hs).1
  rintro ⟨hv,hΦ⟩
  have ht := (hv.norm.pow 2).const_mul (M/2)
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at ht
  have hk : Tendsto p.K (𝓝[>] (0:ℝ)) (𝓝 0) :=
    squeeze_zero' (hrgt.mono fun s hs => (hb s hs).1)
      (hrgt.mono fun s hs => (hb s hs).2.2) ht
  have hl := hk.add hΦ
  rw [zero_add] at hl
  exact hl.congr' (hrgt.mono fun s hs => (he s hs).symm)

theorem work_iff (ht : 0 < t) (hi : IntervalIntegrable p.external volume 0 t)
    (hk : p.K 0 = 0) (hw : p.Φ 0 = 0) (hm : 0 < m)
    (hr : ∀ᵐ x ∂μ, p.ρ x ∈ Icc m M) (hn : ∀ s > 0, 0 ≤ p.Φ s) :
    p.Balance t ↔ Tendsto p.V (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto p.Φ (𝓝[>] (0:ℝ)) (𝓝 0) :=
  (zero_data h ht hi hk hw).trans (strong_trace h hm hr hn)

end Path

end NonLocalLib.Application.P2.Energy
