module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small-scale mass from radial potentials

The density `f x` is any nonnegative nondecreasing function of the
radius. For a Wolff potential take a positive power of the ball mass.
The real exponent b includes the factor dt/t. No sign condition on b
or dimension-dependent endpoint convention is required.
-/

@[expose] public section
noncomputable section
open Filter Topology Set MeasureTheory
namespace NonLocalLib.Kernel.RadialPotential

variable {X : Type*} {b r : ℝ} {f : X → ℝ → ℝ}

def potential (b : ℝ) (f : X → ℝ → ℝ) (r : ℝ) (x : X) :=
  ∫ t in (0 : ℝ)..r, f x t * t ^ b

def density (b : ℝ) (f : X → ℝ → ℝ) (r : ℝ) (x : X) :=
  r * (f x r * r ^ b)

/-- Uniform one-sided decay on the full set of centers. -/
def Small (g : ℝ → X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, g r x < ε

theorem scaled {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r => c * r) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).const_mul c
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos hc hr

private theorem shell_lower (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc r (2*r)) :
    min 1 ((2 : ℝ)^b) * r^b ≤ t^b := by
  rcases le_total 0 b with hb | hb
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hr.le b)).trans
      (by rw [one_mul]; exact Real.rpow_le_rpow hr.le ht.1 hb)
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hr.le b)).trans ?_
    rw [← Real.mul_rpow (by norm_num) hr.le]
    exact Real.rpow_le_rpow_of_nonpos (hr.trans_le ht.1) ht.2 hb

/-- Control mass at r by the potential up to 2r, using just the
interval [r,2r]. The comparison works for all real powers. -/
theorem shell (x : X) (hr : 0 < r)
    (hf : ∀ t, 0 ≤ t → 0 ≤ f x t) (hm : MonotoneOn (f x) (Ioi 0))
    (h : IntervalIntegrable (fun t => f x t * t ^ b) volume 0 (2*r)) :
    min 1 ((2 : ℝ)^b) * density b f r x ≤ potential b f (2*r) x := by
  have h2 : r ≤ 2*r := by linarith
  have h0 := hr.le.trans h2
  have h₁ : IntervalIntegrable (fun t => f x t * t ^ b) volume 0 r := by
    apply h.mono_set
    rw [uIcc_of_le hr.le, uIcc_of_le h0]
    exact Icc_subset_Icc le_rfl h2
  have h₂ : IntervalIntegrable (fun t => f x t * t ^ b) volume r (2*r) := by
    apply h.mono_set
    rw [uIcc_of_le h2, uIcc_of_le h0]
    exact Icc_subset_Icc hr.le le_rfl
  have hleft := intervalIntegral.integral_nonneg (μ := volume)
    (f := fun t => f x t * t ^ b) hr.le fun t ht =>
      mul_nonneg (hf t ht.1) (Real.rpow_nonneg ht.1 _)
  unfold potential
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  refine le_add_of_nonneg_of_le hleft ?_
  calc
    _ = ∫ _t in r..2*r, f x r * (min 1 ((2 : ℝ)^b) * r^b) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      unfold density
      ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on h2 intervalIntegrable_const h₂
      intro t ht
      exact mul_le_mul (hm hr (hr.trans_le ht.1) ht.1) (shell_lower hr ht)
        (by positivity) (hf _ (hr.le.trans ht.1))

theorem mass_small (hf : ∀ x t, 0 ≤ t → 0 ≤ f x t)
    (hm : ∀ x, MonotoneOn (f x) (Ioi 0))
    (hi : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x,
      IntervalIntegrable (fun t => f x t * t ^ b) volume 0 r)
    (h : Small (potential b f)) : Small (density b f) := by
  intro ε hε
  have hc : 0 < min 1 ((2 : ℝ)^b) := by positivity
  have h2 := scaled (c := 2) (by norm_num)
  filter_upwards [self_mem_nhdsWithin, h2.eventually hi,
    h2.eventually (h _ (mul_pos hc hε))] with r hr hri he x
  exact lt_of_mul_lt_mul_left
    (lt_of_le_of_lt (shell x hr (hf x) (hm x) (hri x)) (he x)) hc.le

end NonLocalLib.Kernel.RadialPotential
