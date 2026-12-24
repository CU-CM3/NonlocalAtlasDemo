module

public import NonLocalLib.Application.F5Vertical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-!
# F5 · integrating the vertical displacement

The vertical marginal of the (n+1)-dimensional kernel is a finite
positive multiple of the n-dimensional kernel. Its first moment gives
the end error on a long cylinder. A horizontal diagonal is null for
the outer product integration.
-/

namespace NonLocalLib.Application.F5Marginal

open MeasureTheory Set Filter Topology NonLocalLib.Application.F5 NonLocalLib.Application.F5Vertical
open scoped ENNReal Classical

variable {n : ℕ} [NeZero n] {s L r : ℝ}

def weight (n : ℕ) (s r : ℝ) := ENNReal.ofReal (r ^ (-(n:ℝ)-s))

def vert (n : ℕ) (s r h : ℝ) := ENNReal.ofReal
  ((r^2+h^2) ^ (-((n:ℝ)+1+s)/2))

def density (n : ℕ) (s : ℝ) (z : ℝ) :=
  ENNReal.ofReal ((1+z^2) ^ (-((n:ℝ)+1+s)/2))

def mass (n : ℕ) (s : ℝ) := ∫⁻ z, density n s z

def moment (n : ℕ) (s : ℝ) :=
  ∫⁻ z, density n s z * ENNReal.ofReal (2*(1+|z|))

omit [NeZero n] in
theorem density_meas (n : ℕ) (s : ℝ) : Measurable (density n s) := by
  unfold density
  fun_prop

omit [NeZero n] in
theorem mass_pos (n : ℕ) (s : ℝ) : 0 < mass n s := by
  rw [mass, lintegral_pos_iff_support (density_meas n s)]
  have he : Function.support (density n s) = univ := by
    ext z
    exact iff_of_true (show density n s z ≠ 0 from (ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos (by positivity) _)).ne') (mem_univ _)
  rw [he]
  exact isOpen_univ.measure_pos volume univ_nonempty

omit [NeZero n] in
theorem mass_finite (n : ℕ) (hs : 0 < s) : mass n s ≠ ∞ := by
  have h : Integrable (fun z : ℝ => ((1:ℝ) + ‖z‖^2) ^ (-((n:ℝ)+1+s)/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
  unfold mass density
  simp only [Real.norm_eq_abs,sq_abs] at h
  exact ne_top_of_le_ne_top h.hasFiniteIntegral.ne (lintegral_ofReal_le_lintegral_eNorm _)

theorem moment_finite (hs : 0 < s) : moment n s ≠ ∞ := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have h : Integrable (fun z : ℝ => ((1:ℝ) + ‖z‖^2) ^ (-((n:ℝ)+s)/2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simp; linarith)
  simp only [Real.norm_eq_abs,sq_abs] at h
  refine ne_top_of_le_ne_top (h.const_mul 4).hasFiniteIntegral.ne ?_
  refine lintegral_mono fun z => ?_
  dsimp only
  rw [Real.eNorm_eq_ofReal (by positivity),density,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  let a := 1+z^2
  have ha : 0 < a := by unfold a; positivity
  have h₁ : 1+|z| ≤ 2*Real.sqrt a := by
    have hh : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr (by unfold a; nlinarith)
    have hg : |z| ≤ Real.sqrt a := by
      rw [Real.le_sqrt (abs_nonneg _) ha.le,sq_abs]
      unfold a
      linarith
    linarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2))
    (Real.rpow_nonneg ha.le _)).trans_eq ?_
  rw [Real.sqrt_eq_rpow,show -((n:ℝ)+s)/2 = -((n:ℝ)+1+s)/2 + 1/2 by ring,
    Real.rpow_add ha]
  unfold a
  ring

omit [NeZero n] in
private theorem scale (hr : 0 < r) (F : ℝ → ℝ≥0∞) :
    (∫⁻ h, F h) = ENNReal.ofReal r * ∫⁻ z, F (r*z) := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.smul (isUnit_iff_ne_zero.2 hr.ne').unit).toMeasurableEquiv
  have hm : Measure.map e volume = ENNReal.ofReal r⁻¹ • (volume : Measure ℝ) := by
    change Measure.map (fun x : ℝ => r • x) volume = _
    rw [Measure.map_addHaar_smul volume hr.ne',Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr hr)]
  change _ = _ * ∫⁻ z, F (e z)
  rw [← lintegral_map_equiv F e,hm,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_mul hr.le,mul_inv_cancel₀ hr.ne',ENNReal.ofReal_one,one_mul]

omit [NeZero n] in
theorem scaled (n : ℕ) (s : ℝ) (hr : 0 < r) (z : ℝ) :
    ENNReal.ofReal r * vert n s r (r*z) = weight n s r * density n s z := by
  rw [vert,weight,density,← ENNReal.ofReal_mul hr.le,
    ← ENNReal.ofReal_mul (by positivity),show r^2+(r*z)^2 = r^2*(1+z^2) by ring,
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul hr.le,
    ← mul_assoc, mul_comm r, ← Real.rpow_add_one hr.ne',
    show ((2:ℕ):ℝ) * (-((n:ℝ)+1+s)/2) + 1 = -(n:ℝ)-s by norm_num; ring]

omit [NeZero n] in
theorem marginal (n : ℕ) (s : ℝ) (hr : 0 < r) :
    (∫⁻ h, vert n s r h) = weight n s r * mass n s := by
  rw [scale hr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    mass, ← lintegral_const_mul' _ _ (show weight n s r ≠ ∞ from ENNReal.ofReal_ne_top)]
  exact lintegral_congr (scaled n s hr)

omit [NeZero n] in
theorem ends (n : ℕ) (s : ℝ) (hr : 0 < r) (hl : 0 < L) :
    (∫⁻ h, vert n s r h * ENNReal.ofReal (2*min L |h|)) ≤
      weight n s r * ENNReal.ofReal (min L r) * moment n s := by
  rw [scale hr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, moment,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (show weight n s r ≠ ∞ from ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top)]
  refine lintegral_mono fun z => ?_
  dsimp only
  rw [← mul_assoc,scaled n s hr, mul_assoc, mul_assoc, mul_left_comm (ENNReal.ofReal (min L r)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ min L r)]
  refine mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) _
  rw [abs_mul,abs_of_pos hr]
  rcases le_total L r with h|h
  · rw [min_eq_left h]
    nlinarith [min_le_left L (r*|z|),mul_nonneg hl.le (abs_nonneg z)]
  rw [min_eq_right h]
  nlinarith [min_le_right L (r*|z|)]

local notation "R" => Space n
local notation "ν" => Measure.prod (volume : Measure R) (volume : Measure R)
variable {B E F : Set (Space n)} {C : Set (Space n × ℝ)}

def row (s : ℝ) (B : Set R) (L : ℝ) (C : Set (R × ℝ)) (p : R × R) :=
  ∫⁻ h, vert n s ‖p.1-p.2‖ h * ENNReal.ofReal (spent B L C p h)

def perimeterUp (s : ℝ) (B : Set R) (L : ℝ) (C : Set (R × ℝ)) :=
  ∫⁻ p, row s B L C p ∂ν

def increment (s : ℝ) (B : Set R) (f : R → ℝ) (p : R × R) :=
  weight n s ‖p.1-p.2‖ * ENNReal.ofReal (rise B f p)

def error (s L : ℝ) (B : Set R) (p : R × R) :=
  weight n s ‖p.1-p.2‖ * ENNReal.ofReal (min L ‖p.1-p.2‖) *
    ENNReal.ofReal (bit {q | touches B q} p)

omit [NeZero n] in
theorem factorization (s : ℝ) (B E : Set R) (p : R × R) :
    pairs s B E p = weight n s ‖p.1-p.2‖ * ENNReal.ofReal (jump B E p) := by
  unfold jump touches
  by_cases ht : p.1 ∈ B ∨ p.2 ∈ B <;> by_cases hx : p.1 ∈ E <;> by_cases hy : p.2 ∈ E <;>
    simp [pairs,indicator,bit_eq,ht,hx,hy,weight]

omit [NeZero n] in
theorem row_between (s : ℝ) (B E : Set R) (hl : 0 < L) {p : R × R} (hp : p.1 ≠ p.2) :
    mass n s * (ENNReal.ofReal L * pairs s B E p) ≤ row s B L (column E) p ∧
    row s B L (column E) p ≤ mass n s * (ENNReal.ofReal (2*L) * pairs s B E p) := by
  have hr := norm_sub_pos_iff.mpr hp
  have eq (a : ℝ) (ha : 0 < a) : mass n s * (ENNReal.ofReal a * pairs s B E p) =
      ∫⁻ h, vert n s ‖p.1-p.2‖ h * ENNReal.ofReal (a * jump B E p) := by
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,marginal _ _ hr,
      factorization,ENNReal.ofReal_mul ha.le]
    ac_rfl
  rw [eq L hl, eq (2*L) (by positivity)]
  exact ⟨lintegral_mono fun h => mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (base_lower hl B E p h)) _,
    lintegral_mono fun h => mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (base_upper hl B E p h)) _⟩

omit [NeZero n] in
theorem row_compare (s : ℝ) (hl : 0 < L) (hc : MeasurableSet C)
    (ext : ∀ p ∉ box B L, p ∈ C ↔ p.1 ∈ E) {p : R × R} (hp : p.1 ≠ p.2) :
    row s B L (column E) p + mass n s * increment s B (profile L E C) p ≤
      row s B L C p + mass n s * (ENNReal.ofReal (2*L) * pairs s B E p) := by
  have hr := norm_sub_pos_iff.mpr hp
  let k := vert n s ‖p.1-p.2‖
  have hm : Measurable k := by unfold k vert; fun_prop
  have eq (a : ℝ) : (∫⁻ h, k h * ENNReal.ofReal a) =
      mass n s * (weight n s ‖p.1-p.2‖ * ENNReal.ofReal a) := by
    unfold k
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,marginal _ _ hr]
    ac_rfl
  have ha (a : ℝ) : Measurable (fun h => k h * ENNReal.ofReal a) := hm.mul measurable_const
  have hb : mass n s * (ENNReal.ofReal (2*L) * pairs s B E p) =
      ∫⁻ h, k h * ENNReal.ofReal (2*L*jump B E p) := by
    rw [eq, factorization, ENNReal.ofReal_mul (by positivity : 0 ≤ 2*L)]
    ac_rfl
  rw [hb, increment, ← eq (rise B (profile L E C) p)]
  unfold row
  rw [← lintegral_add_right _ (ha (rise B (profile L E C) p)),
    ← lintegral_add_right _ (ha (2*L*jump B E p))]
  refine lintegral_mono fun h => ?_
  unfold k
  rw [← mul_add, ← mul_add,← ENNReal.ofReal_add (spent_nn _ _ _ _ _) (rise_nn _ _ _),
    ← ENNReal.ofReal_add (spent_nn _ _ _ _ _) (mul_nonneg (by positivity) (jump_nn _ _ _))]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (comparison hl hc ext p h)) _

omit [NeZero n] in
theorem row_reverse (s : ℝ) (B : Set R) (hl : 0 < L) (he : MeasurableSet E)
    (hf : MeasurableSet F) {p : R × R} (hp : p.1 ≠ p.2) :
    row s B L (trial L E F) p ≤
      mass n s * (ENNReal.ofReal L * pairs s B F p) + moment n s * error s L B p := by
  have hr := norm_sub_pos_iff.mpr hp
  let k := vert n s ‖p.1-p.2‖
  let b := bit {q | touches B q} p
  have ha : Measurable (fun h => k h * ENNReal.ofReal (L * jump B F p)) := by
    unfold k vert
    fun_prop
  refine le_trans (b := (∫⁻ h, k h * ENNReal.ofReal (L * jump B F p)) +
      ∫⁻ h, (k h * ENNReal.ofReal (2 * min L |h|)) * ENNReal.ofReal b) ?_ ?_
  · unfold row
    rw [← lintegral_add_left ha]
    refine lintegral_mono fun h => ?_
    rw [mul_assoc, ← mul_add, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * min L |h|),
      ← ENNReal.ofReal_add (mul_nonneg hl.le (jump_nn _ _ _))
        (mul_nonneg (by positivity) (bit_nn _ _))]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (reverse_cost hl B he hf p h)) _
  unfold k b
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,marginal _ _ hr,
    factorization, ENNReal.ofReal_mul hl.le,error]
  refine add_le_add (le_of_eq (by ac_rfl)) ((mul_le_mul_left (ends n s hr hl) _).trans_eq ?_)
  ac_rfl

#print axioms row_compare
#print axioms row_reverse

end NonLocalLib.Application.F5Marginal
