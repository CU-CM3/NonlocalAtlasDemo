module

public import NonLocalLib.Application.N14PanelLimit
public import NonLocalLib.Application.N14BarrierDensity
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N14 · Actual infinite rows for the two quadratures

Huang–Oberman §2.2–§3.2, (2.8), (2.11), Definition 3.2.
We group distances 2k+1 and 2k+2. The physical density at distance jh
times the mesh spacing and the integrated normalized basis gives the
coefficient on one side. For j = 1 there is the additional singular
correction from (2.8). The Bool q selects quadratic (true) or linear
(false). The Bool b selects an even (true) or odd (false) distance.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N14.Quadrature

open Real Set Filter Topology

def index (k : ℕ) (b : Bool) : ℕ := 2*k + if b then 2 else 1

def loc (h : ℝ) (k : ℕ) (b : Bool) := (index k b : ℝ) * h

theorem pos_index (k : ℕ) (b : Bool) : 0 < (index k b : ℝ) := by
  unfold index
  split <;> positivity

theorem tendsto_index (b : Bool) : Tendsto (fun k : ℕ => (index k b : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro k
  exact_mod_cast (show k ≤ index k b by unfold index; omega)

def coeff (q : Bool) (a : ℝ) (k : ℕ) (b : Bool) :=
  if b then evenCoeff q (index k b) (1+a)
  else if k = 0 then first q (1+a) + 1/(2-a)
  else oddCoeff q (index k b) (1+a)

def mass (q b : Bool) := if b then evenMass q else oddMass q

theorem coeff_limit (q b : Bool) (a : ℝ) :
    Tendsto (fun k => coeff q a k b) atTop (𝓝 (mass q b)) := by
  cases b
  · refine ((odd_limit q (1+a)).comp (tendsto_index false)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp [Function.comp, coeff, hk.ne']
  · exact (even_limit q (1+a)).comp (tendsto_index true)

theorem coeff_nonneg (q : Bool) {a : ℝ} (ha : 0 < a) (hb : a < 2)
    (k : ℕ) (b : Bool) : 0 ≤ coeff q a k b := by
  cases b
  · simp only [coeff, Bool.false_eq_true, ↓reduceIte]
    split
    · exact add_nonneg (first_nonneg q (by linarith))
        (div_nonneg zero_le_one (by linarith))
    · apply odd_nonneg q _ (by linarith) (by linarith)
      simp only [index, Bool.false_eq_true, ↓reduceIte]
      exact_mod_cast (show 2*k+1 = 3 ∨ 4 ≤ 2*k+1 by omega)
  · apply even_nonneg
    simp [index]

def sample (q : Bool) (a h : ℝ) (k : ℕ) (b : Bool) :=
  loc h k b ^ (-(1+a)) * coeff q a k b

theorem sample_nonneg (q : Bool) {a h : ℝ} (ha : 0 < a) (hb : a < 2) (hh : 0 < h)
    (k : ℕ) (b : Bool) : 0 ≤ sample q a h k b :=
  mul_nonneg (Real.rpow_nonneg (mul_nonneg (pos_index k b).le hh.le) _)
    (coeff_nonneg q ha hb k b)

theorem sample_sum (q b : Bool) {a h : ℝ} (ha : 0 < a) (hb : a < 2) (hh : 0 < h) :
    Summable fun k => sample q a h k b := by
  have cv : Summable (fun k : ℕ => (k:ℝ)^(-(1+a))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine Summable.of_norm_bounded_eventually
    (cv.mul_right (h^(-(1+a)) * (mass q b + 1))) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (coeff_limit q b a).eventually (gt_mem_nhds (lt_add_one _))] with k hk hc
  rw [Real.norm_eq_abs, abs_of_nonneg (sample_nonneg q ha hb hh k b)]
  have hi : (k:ℝ) ≤ index k b := by
    exact_mod_cast (show k ≤ index k b by unfold index; omega)
  unfold sample loc
  rw [Real.mul_rpow (pos_index k b).le hh.le, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hk) hi (by linarith)) (by positivity))
    (le_of_lt hc) (coeff_nonneg q ha hb k b) (by positivity)

/-- The full row includes both signs of each positive distance. -/
abbrev J := ℕ × Bool × Bool

def weight (q : Bool) (a h : ℝ) (j : J) : ℝ := factor a * h * sample q a h j.1 j.2.1

def shift (i : ℤ) (j : J) : ℤ :=
  if j.2.2 then i + index j.1 j.2.1 else i - index j.1 j.2.1

theorem weight_nonneg (q : Bool) {a h : ℝ} (ha : 0 < a) (hb : a < 2) (hh : 0 < h)
    (j : J) : 0 ≤ weight q a h j :=
  mul_nonneg (mul_pos (factor_pos ha hb) hh).le (sample_nonneg q ha hb hh _ _)

theorem weight_sum (q : Bool) {a h : ℝ} (ha : 0 < a) (hb : a < 2) (hh : 0 < h) :
    Summable (weight q a h) := by
  apply (summable_prod_of_nonneg (show 0 ≤ weight q a h from weight_nonneg q ha hb hh)).mpr
  refine ⟨fun k => hasSum_fintype _ |>.summable, ?_⟩
  simp only [tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, weight]
  have e := (sample_sum q true ha hb hh).mul_left (factor a*h)
  have o := (sample_sum q false ha hb hh).mul_left (factor a*h)
  exact (e.add e).add (o.add o)

end NonLocalLib.Application.N14.Quadrature
