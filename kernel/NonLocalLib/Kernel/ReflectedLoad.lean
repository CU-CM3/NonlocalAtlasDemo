module

public import NonLocalLib.Kernel.Schur
public import NonLocalLib.Kernel.Isotropic
public import NonLocalLib.Kernel.BondScale
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reflected corrections at the endpoints of a unit interval

The kernel need not have a finite first moment. On either side, the
factor y−x is dominated by the distance to the reflected endpoint.
The resulting second moment controls each row and its transpose.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace NonLocalLib.Kernel.ReflectedLoad

open Isotropic BondScale Schur

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J

def weight (k : ℝ → ℝ) (h r : ℝ) := scaled 1 k h |r|

def reflected (k : ℝ → ℝ) (h c x y : ℝ) :=
  weight k h (x + y - 2 * c) * (x + y - 2 * c) * (y - x)

def moment (k : ℝ → ℝ) (h r : ℝ) := weight k h r * r ^ 2

def majorant (k : ℝ → ℝ) (h c x y : ℝ) := moment k h (x + y - 2 * c)

def collar (h c : ℝ) := {x | |x - c| ≤ h}

def part (k : ℝ → ℝ) (h c : ℝ) (f : ℝ → ℝ) := correction μ (reflected k h c) f

variable {k : ℝ → ℝ} {h c : ℝ} {f : ℝ → ℝ}

theorem normalized (p : Profile ℝ k) (hh : 0 < h) :
    (∫ r, moment k h r) = 1 := by
  let F (r : ℝ) := k ‖r‖ * ‖r‖ ^ 2
  have eq (r : ℝ) : moment k h r = F (h⁻¹ • r) / h := by
    unfold moment weight scaled F
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hh).le,
      Real.norm_eq_abs, ← div_eq_inv_mul, div_pow, sq_abs]
    field_simp
    ring
  simp_rw [eq]
  rw [integral_div, Measure.integral_comp_inv_smul_of_nonneg volume F hh.le,
    Module.finrank_self, pow_one, smul_eq_mul]
  have norm : (∫ r, F r) = 1 := by simpa only [Module.finrank_self, Nat.cast_one, F] using p.normalized
  rw [norm, mul_one, div_self hh.ne']

private theorem distances {x y : ℝ} (hc : c = 0 ∨ c = 1) (hx : x ∈ J) (hy : y ∈ J) :
    |y - x| ≤ |x + y - 2 * c| ∧ |x - c| ≤ |x + y - 2 * c| := by
  rcases hc with rfl | rfl
  · rw [abs_of_nonneg (show 0 ≤ x + y - 2 * 0 by linarith only [hx.1, hy.1])]
    constructor <;> rw [abs_le] <;> constructor <;> linarith only [hx.1, hy.1]
  · rw [abs_of_nonpos (show x + y - 2 * 1 ≤ 0 by linarith only [hx.2, hy.2])]
    constructor <;> rw [abs_le] <;> constructor <;> linarith only [hx.2, hy.2]

theorem envelope (p : Profile ℝ k) (hh : 0 < h) (hc : c = 0 ∨ c = 1) :
    Envelope μ (reflected k h c) (majorant k h c) (collar h c) := by
  have wk : Measurable (weight k h) := by
    unfold weight scaled
    have := p.measurable
    fun_prop
  have hi (r : ℝ) : 0 ≤ weight k h r :=
    div_nonneg (p.nonneg _ (div_nonneg (abs_nonneg _) hh.le)) (by positivity)
  have pos (x y : ℝ) : 0 ≤ majorant k h c x y :=
    mul_nonneg (hi _) (sq_nonneg _)
  refine ⟨measurableSet_le (by fun_prop) measurable_const, ?_, ?_, ?_, ?_, pos, ?_, ?_⟩
  · unfold reflected Function.uncurry
    fun_prop
  · unfold majorant moment Function.uncurry
    fun_prop
  · intro x y
    unfold majorant
    rw [add_comm x y]
  · intro x y
    unfold reflected
    rw [add_comm x y]
    ring
  · apply (Measure.ae_prod_iff_ae_ae (measurableSet_le
      (show Measurable (fun z : ℝ × ℝ => |reflected k h c z.1 z.2|) by
        unfold reflected; fun_prop)
      (show Measurable (fun z : ℝ × ℝ => majorant k h c z.1 z.2) by
        unfold majorant moment; fun_prop))).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    unfold reflected majorant moment
    rw [abs_mul, abs_mul, abs_of_nonneg (hi _)]
    apply le_trans (mul_le_mul_of_nonneg_left (distances hc hx hy).1
      (mul_nonneg (hi _) (abs_nonneg _)))
    rw [mul_assoc, ← sq, sq_abs]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have shifted : (∫ y, majorant k h c x y) = 1 := by
      unfold majorant
      rw [integral_add_left_eq_self (fun y => moment k h (y - 2 * c)) x,
        integral_sub_right_eq_self (moment k h) (2 * c), normalized p hh]
    have integr : Integrable (majorant k h c x) := by
      by_contra bad
      rw [integral_undef bad] at shifted
      exact zero_ne_one shifted
    refine ⟨integr.integrableOn, ?_⟩
    by_cases active : x ∈ collar h c
    · rw [indicator_of_mem active]
      exact (setIntegral_le_integral integr (Eventually.of_forall (pos x))).trans_eq shifted
    · rw [indicator_of_notMem active]
      apply le_of_eq
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have far : h < |x - c| := lt_of_not_ge active
      have outside := far.trans_le (distances hc hx hy).2
      simp [majorant, moment, weight, scaled, p.cutoff _ ((one_lt_div hh).mpr outside)]


/-- Body force corrected by integrating the sum of the two signed reflections. -/
def corrected (k : ℝ → ℝ) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  f x - 1 / 2 * ∫ y in J, (weight k h (x + y) * (y ^ 2 - x ^ 2) +
    weight k h (x + y - 2) * (x + y - 2) * (y - x)) * (f x + f y)

theorem part_bound (p : Profile ℝ k) (hh : 0 < h) (hc : c = 0 ∨ c = 1)
    (m : Measurable f) (i : MemLp f 2 μ) :
    MemLp (part k h c f) 2 μ ∧
    (∫ x in J, part k h c f x) = 0 ∧
    (∫ x in J, part k h c f x ^ 2) ≤ 4 * (∫ x in collar h c, f x ^ 2 ∂μ) ∧
    ∀ᵐ x ∂μ, Integrable (fun y => reflected k h c x y * (f x + f y)) μ := by
  obtain ⟨meas, finite, rest⟩ := (envelope p hh hc).estimate m
    ((memLp_two_iff_integrable_sq m.aestronglyMeasurable).mp i)
  exact ⟨(memLp_two_iff_integrable_sq meas.aestronglyMeasurable).mpr finite, rest⟩

theorem ae_parts (p : Profile ℝ k) (hh : 0 < h) (m : Measurable f) (i : MemLp f 2 μ) :
    corrected k h f =ᵐ[μ] f - (1 / 2 : ℝ) • (part k h 0 f + part k h 1 f) := by
  filter_upwards [(part_bound p hh (.inl rfl) m i).2.2.2,
    (part_bound p hh (.inr rfl) m i).2.2.2] with x l r
  change corrected k h f x = f x - 1 / 2 * (part k h 0 f x + part k h 1 f x)
  unfold corrected part correction
  rw [← integral_add l r]
  congr 2
  apply integral_congr_ae
  filter_upwards with y
  unfold reflected
  rw [mul_zero, sub_zero, mul_one]
  ring

theorem mem (p : Profile ℝ k) (hh : 0 < h) (m : Measurable f) (i : MemLp f 2 μ) :
    MemLp (corrected k h f) 2 μ := by
  have l := (part_bound p hh (.inl rfl) m i).1
  have r := (part_bound p hh (.inr rfl) m i).1
  exact (i.sub ((l.add r).const_smul (1 / 2 : ℝ))).ae_eq (ae_parts p hh m i).symm

theorem preserves (p : Profile ℝ k) (hh : 0 < h) (m : Measurable f) (i : MemLp f 2 μ) :
    (∫ x in J, corrected k h f x) = ∫ x in J, f x := by
  obtain ⟨l, lzero, _⟩ := part_bound p hh (.inl rfl) m i
  obtain ⟨r, rzero, _⟩ := part_bound p hh (.inr rfl) m i
  have il := l.integrable (by norm_num)
  have ir := r.integrable (by norm_num)
  rw [integral_congr_ae (ae_parts p hh m i)]
  change (∫ x in J, f x - 1 / 2 * (part k h 0 f x + part k h 1 f x)) = _
  have both : Integrable (fun x => part k h 0 f x + part k h 1 f x) μ := il.add ir
  rw [integral_sub (i.integrable (by norm_num)) (both.const_mul _),
    integral_const_mul, integral_add il ir, lzero, rzero]
  ring

private theorem collar_vanishes (m : Measurable f) (i : MemLp f 2 μ)
    (hc : c = 0 ∨ c = 1) {δ : ℕ → ℝ} (lim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in collar (δ n) c, f x ^ 2 ∂μ) atTop (𝓝 0) := by
  let G (n : ℕ) := (collar (δ n) c).indicator (fun x => f x ^ 2)
  have a (n : ℕ) : MeasurableSet (collar (δ n) c) := measurableSet_le (by fun_prop) measurable_const
  have finite := (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mp i
  have bound (n : ℕ) : ∀ᵐ x ∂μ, ‖G n x‖ ≤ f x ^ 2 := by
    filter_upwards with x
    unfold G
    by_cases hx : x ∈ collar (δ n) c
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
    · rw [indicator_of_notMem hx, norm_zero]; exact sq_nonneg _
  have zero : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have far : 0 < |x - c| := abs_pos.mpr (sub_ne_zero.mpr (by
      rcases hc with rfl | rfl
      · exact hx.1.ne'
      · exact hx.2.ne))
    apply tendsto_const_nhds.congr'
    filter_upwards [lim.eventually (gt_mem_nhds far)] with n hn
    exact (indicator_of_notMem (show x ∉ collar (δ n) c from not_le.mpr hn) _).symm
  have h := tendsto_integral_of_dominated_convergence (F := G) (f := fun _ => 0)
    (fun x => f x ^ 2) (fun n => (finite.indicator (a n)).aestronglyMeasurable) finite bound zero
  simpa only [G, integral_indicator (a _), integral_zero] using h

theorem part_limit (p : Profile ℝ k) (hc : c = 0 ∨ c = 1)
    (m : Measurable f) (i : MemLp f 2 μ) {δ : ℕ → ℝ}
    (pos : ∀ n, 0 < δ n) (lim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => (part_bound p (pos n) hc m i).1.toLp _) atTop (𝓝 0) := by
  let g (n : ℕ) := (part_bound p (pos n) hc m i).1.toLp _
  have sq_limit : Tendsto (fun n => ‖g n‖ ^ 2) atTop (𝓝 0) := by
    have upper := (collar_vanishes m i hc lim).const_mul (4 : ℝ)
    rw [mul_zero] at upper
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
      (fun _ => sq_nonneg _)
    intro n
    have eq : ‖g n‖ ^ 2 = ∫ x in J, part k (δ n) c f x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(part_bound p (pos n) hc m i).1.coeFn_toLp] with x hx
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      exact congrArg (· ^ 2) hx
    exact eq.le.trans (part_bound p (pos n) hc m i).2.2.1
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, g] using sq_limit.sqrt

/-- Strong continuity of the corrected load at horizon zero in the
actual L² space of the interval. No finite first moment is used. -/
theorem strong (p : Profile ℝ k) (m : Measurable f) (i : MemLp f 2 μ) {δ : ℕ → ℝ}
    (pos : ∀ n, 0 < δ n) (lim : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => (mem p (pos n) m i).toLp _) atTop (𝓝 (i.toLp f)) := by
  have l := part_limit p (.inl rfl) m i pos lim
  have r := part_limit p (.inr rfl) m i pos lim
  have h := (tendsto_const_nhds (x := i.toLp f)).sub
    ((l.add r).const_smul (1 / 2 : ℝ))
  rw [add_zero, smul_zero, sub_zero] at h
  apply h.congr'
  filter_upwards with n
  have a := (part_bound p (pos n) (.inl rfl) m i).1
  have b := (part_bound p (pos n) (.inr rfl) m i).1
  exact (MemLp.toLp_congr (mem p (pos n) m i) (i.sub ((a.add b).const_smul (1 / 2 : ℝ)))
    (ae_parts p (pos n) m i)).symm

end NonLocalLib.Kernel.ReflectedLoad
