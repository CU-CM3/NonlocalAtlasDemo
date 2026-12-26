module

public import NonLocalLib.Application.F5ContinueTangentFlat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, Theorem 6.8, exact rescaling of every prior slab

The balls are open, as in the paper. Each radius can have its own
normal. The condition is automatic on scales past the original ball.
The base problem is the fractional perimeter in Definition 2.1.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Blowup
open MeasureTheory Set Filter Topology Metric
open NonLocalLib.Application.F5Density
open scoped RealInnerProductSpace ENNReal Pointwise

variable {n k l : ℕ} {s α r : ℝ} {E : Set (Space n)}
local notation "X" => Space n

def slab (E : Set X) (e : X) (r b : ℝ) : Prop :=
  ‖e‖ = 1 ∧ ∀ x ∈ edge E, ‖x‖ < r → |⟪e,x⟫| ≤ b

def amplitude (α : ℝ) (k : ℕ) := ((2:ℝ)^(-α)) ^ k

def radius (k : ℕ) := ((2:ℝ)^k)⁻¹

def width (α : ℝ) (k : ℕ) := radius k * amplitude α k

def atScale (E : Set X) (α : ℝ) (k : ℕ) :=
  ∃ e, slab E e (radius k) (width α k)

def finiteFlat (E : Set X) (α : ℝ) (k : ℕ) := ∀ i ≤ k, atScale E α i

/-- Slabs about the origin after the kth dilation, including the full
history of larger balls. -/
structure Rescaled (E : Set X) (s α : ℝ) (k : ℕ) : Prop where
  measurable : MeasurableSet E
  min : Minimal s (ball 0 (2^k)) E
  atZero : (0:X) ∈ edge E
  bounds : ∀ l : ℕ, ∃ e, slab E e (2^l)
    (amplitude α k * ((2:ℝ)^l)^(1+α))

theorem amp_pos (α : ℝ) (k : ℕ) : 0 < amplitude α k := by unfold amplitude; positivity

theorem amp_vanish (ha : 0 < α) : Tendsto (amplitude α) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) ha)

theorem width_eq (α : ℝ) (k : ℕ) : width α k = (2:ℝ)^(-(k:ℝ)*(1+α)) := by
  rw [width,radius,amplitude,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast 2 k,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_add (by norm_num)]
  ring_nf

theorem width_step (α : ℝ) (k : ℕ) :
    (2:ℝ)^k * width α (k+1) = amplitude α k * ((2:ℝ)^(-α)/2) := by
  unfold width amplitude radius
  rw [pow_succ,pow_succ]
  field_simp

theorem width_algebra (h : l ≤ k) (α : ℝ) :
    (2:ℝ)^k * width α (k-l) = amplitude α k * ((2:ℝ)^l)^(1+α) := by
  rw [width_eq,amplitude,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast 2 k,← Real.rpow_natCast 2 l, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num),Nat.cast_sub h]
  ring_nf

theorem radius_algebra (h : l ≤ k) :
    (2:ℝ)^k * radius (k-l) = (2:ℝ)^l := by
  rw [radius,← div_eq_mul_inv,div_eq_iff (by positivity),← pow_add,Nat.add_sub_of_le h]

theorem automatic (ha : 0 < α) (h : k ≤ l) :
    (2:ℝ)^l ≤ amplitude α k * ((2:ℝ)^l)^(1+α) := by
  rw [amplitude,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast 2 l,← Real.rpow_mul (by norm_num),← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr h) ha.le])

theorem enlarged_slab (ha : 0 < α) (hf : finiteFlat E α k) (l : ℕ) :
    ∃ e, slab (((2:ℝ)^k) • E) e (2^l) (amplitude α k * ((2:ℝ)^l)^(1+α)) := by
  rcases le_total l k with h|h
  · obtain ⟨e,he,ht⟩ := hf (k-l) (Nat.sub_le _ _)
    refine ⟨e,he,?_⟩
    intro x hx hz
    have hp : 0 < (2:ℝ)^k := by positivity
    rw [edge_dilate hp,mem_smul_set_iff_inv_smul_mem₀ hp.ne'] at hx
    have h₀ : ‖((2:ℝ)^k)⁻¹ • x‖ < radius (k-l) := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_lt_iff₀ hp,radius_algebra h]
      exact hz
    have hh := ht _ hx h₀
    rwa [real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,
      width_algebra h] at hh
  obtain ⟨e,he,_⟩ := hf 0 (Nat.zero_le _)
  refine ⟨e,he,fun x _ hx => (abs_real_inner_le_norm _ _).trans ?_⟩
  rw [he,one_mul]
  exact hx.le.trans (automatic ha h)

theorem rescale_history (ha : 0 < α) (he : MeasurableSet E)
    (hm : Minimal s (ball 0 1) E) (h0 : (0:X) ∈ edge E) (hf : finiteFlat E α k) :
    Rescaled (((2:ℝ)^k) • E) s α k := by
  have hp : 0 < (2:ℝ)^k := by positivity
  refine ⟨measurable_dilate hp he,?_,?_,enlarged_slab ha hf⟩
  · rw [← dilate_unit hp]
    exact dilate_min hp measurableSet_ball he hm
  rw [edge_dilate hp]
  simpa using (smul_mem_smul_set (a:=(2:ℝ)^k) h0)

theorem Rescaled.center (h : Rescaled E s α k) : ∃ e, slab E e 1 (amplitude α k) := by
  simpa using h.bounds 0

def halfImproved (E : Set X) (α : ℝ) (k : ℕ) :=
  ∃ e, slab E e (1/2) (amplitude α k * ((2:ℝ)^(-α)/2))

theorem unscale (h : halfImproved (((2:ℝ)^k) • E) α k) :
    atScale E α (k+1) := by
  obtain ⟨e,he,ht⟩ := h
  refine ⟨e,he,?_⟩
  intro x hx hz
  have hp : 0 < (2:ℝ)^k := by positivity
  have h₁ : (2:ℝ)^k • x ∈ edge (((2:ℝ)^k) • E) := by
    rw [edge_dilate hp]; exact smul_mem_smul_set hx
  have h₂ : ‖(2:ℝ)^k • x‖ < 1/2 := by
    rw [norm_smul,Real.norm_of_nonneg hp.le]
    refine (mul_lt_mul_of_pos_left hz hp).trans_eq ?_
    rw [radius,pow_succ]; field_simp
  have h₃ := ht _ h₁ h₂
  rw [real_inner_smul_right,abs_mul,abs_of_pos hp,← width_step] at h₃
  exact (mul_le_mul_iff_right₀ hp).mp h₃

end NonLocalLib.Application.F5.Blowup
