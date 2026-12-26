module

public import NonLocalLib.Application.G8ContinueTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decay of the L² mass at a zero trace
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {z : E} {r : ℝ}
open Real NonLocalLib.Kernel.Campanato
variable [Nontrivial E] {Ω : Set E} {u v γ : E → ℝ} {G H : E → E →L[ℝ] ℝ}
  {s a L R : ℝ}


def decayC (μ : Measure E) (a L : ℝ) :=
  2 * capacity E L + 2 * unit μ * traceC μ a L ^ 2

theorem zero_mass (Z : Label μ Ω γ z a L R) (U : Weighted μ Ω γ u G)
    (ha : (finrank ℝ E : ℝ) < a+2) (ht : trace μ u z = 0)
    (hr : 0 < r) (hR : r ≤ R) :
    (∫ x in ball z r, u x^2 ∂μ) ≤ decayC μ a L * r^(a+2) * energy μ Ω γ G := by
  let := finite μ z r
  let c := mean μ z r u
  have hu := restrict_square U.value (Z.subset hR)
  have hv : MemLp (fun x => u x - c) 2 (μ.restrict (ball z r)) := hu.sub (memLp_const c)
  have hc := (to_trace Z U ha hr hR).2
  rw [ht, dist_zero_right,Real.norm_eq_abs] at hc
  have hm := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs, mul_pow,mul_pow,Real.sq_sqrt U.energy_nonneg,
    ← Real.rpow_mul_natCast hr.le,show order E a * ↑(2:ℕ) = a+2-finrank ℝ E by
      unfold order; push_cast; ring,Real.rpow_sub hr,Real.rpow_natCast] at hm
  have hmul : μ.real (ball z r) * c^2 ≤
      unit μ * traceC μ a L ^ 2 * r^(a+2) * energy μ Ω γ G := by
    apply (mul_le_mul_of_nonneg_left hm measureReal_nonneg).trans_eq
    rw [volume_formula μ z hr]
    field_simp
  calc
    _ ≤ ∫ x in ball z r, 2 * (u x - c)^2 + 2 * c^2 ∂μ := by
      apply integral_mono hu.integrable_sq
        ((hv.integrable_sq.const_mul _).add (integrable_const _))
      intro x
      change u x ^2 ≤ 2 * (u x-c)^2 + 2*c^2
      linarith [sq_nonneg (u x - 2*c)]
    _ ≤ _ := by
      rw [integral_add (hv.integrable_sq.const_mul 2) (integrable_const _),
        integral_const_mul,setIntegral_const,smul_eq_mul]
      have he := weighted_oscillation Z U hr hR
      unfold c at *
      unfold decayC
      linarith

def power (a : ℝ) (x : E) := (‖x‖ ^ a)⁻¹
def shell (a r : ℝ) (x : E) := (max r ‖x‖ ^ a)⁻¹

theorem origin (μ : Measure E) [μ.IsAddHaarMeasure] (ha : 0 ≤ a) (hR : 0 < R) :
    Label μ (ball (0:E) R) (power a) 0 a 1 R := by
  refine ⟨hR,one_pos,Subset.rfl,?_⟩
  intro r hr _
  have hn : ∀ᵐ x ∂μ, x ≠ (0:E) := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_of_ae hn,ae_restrict_mem measurableSet_ball] with x hx hm
  have hp := rpow_pos_of_pos (norm_pos_iff.mpr hx) a
  change 1 ≤ (1:ℝ)*r^a * (‖x‖ ^ a)⁻¹
  rw [one_mul, ←div_eq_mul_inv,le_div_iff₀ hp,one_mul]
  exact rpow_le_rpow (norm_nonneg _) (by simpa [mem_ball] using (mem_ball.mp hm).le) ha

omit [BorelSpace E] [MeasurableSpace E] [Nontrivial E] [FiniteDimensional ℝ E]
    [NormedSpace ℝ E] in
theorem shell_cont (a : ℝ) (hr : 0 < r) : Continuous (shell (E := E) a r) := by
  have h : Continuous (fun x : E => max r ‖x‖) := continuous_const.max continuous_norm
  have hp (x : E) : 0 < max r ‖x‖ := lt_of_lt_of_le hr (le_max_left _ _)
  exact (h.rpow_const (p := a) fun x => Or.inl (hp x).ne').inv₀
    fun x => (rpow_pos_of_pos (hp x) _).ne'

omit [BorelSpace E] [MeasurableSpace E] [Nontrivial E] [FiniteDimensional ℝ E]
    [NormedSpace ℝ E] in
theorem shell_pos (x : E) (a : ℝ) (hr : 0 < r) : 0 < shell a r x :=
  inv_pos.mpr (rpow_pos_of_pos (lt_of_lt_of_le hr (le_max_left _ _)) _)

omit [BorelSpace E] [MeasurableSpace E] [Nontrivial E] [FiniteDimensional ℝ E]
    [NormedSpace ℝ E] in
theorem shell_le (x : E) (ha : 0 ≤ a) (hr : 0 < r) : shell a r x ≤ (r ^ a)⁻¹ :=
  inv_anti₀ (rpow_pos_of_pos hr a)
    (rpow_le_rpow hr.le (le_max_left _ _) ha)

omit [BorelSpace E] [MeasurableSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
theorem shell_scale (x : E) (a r : ℝ) (hr : 0 < r) (hs : 0 < s) :
    shell a r x = s ^ a * shell a (s*r) (s • x) := by
  have hx : 0 < max r ‖x‖ := by positivity
  have hp := rpow_pos_of_pos hs a
  have hq := rpow_pos_of_pos hx a
  unfold shell
  rw [norm_smul, Real.norm_eq_abs,abs_of_pos hs,←mul_max_of_nonneg _ _ hs.le,
    mul_rpow hs.le hx.le]
  field_simp

end NonLocalLib.Application.G8.Balls
