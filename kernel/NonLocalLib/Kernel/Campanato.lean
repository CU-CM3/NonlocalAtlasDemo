module

public import NonLocalLib.Kernel.Oscillation
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A local Campanato embedding on a family of probability measures

Normalized ball measures are the intended instance. Doubling enters
only through domination of each small probability measure by a fixed
multiple of a larger one whose center can be displaced. The resulting
function agrees with every existing dyadic differentiation limit.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Campanato

open MeasureTheory Real Filter Topology Oscillation

def radius (R : ℝ) (n : ℕ) := R * (1/2 : ℝ)^n
def ratio (β : ℝ) := (1/2 : ℝ)^β
def factor (D β : ℝ) := (2 * D / (1 - ratio β) + D) * 4^β

variable {R β D : ℝ}

theorem positive (hR : 0 < R) (n : ℕ) : 0 < radius R n := by unfold radius; positivity

theorem bounded (hR : 0 < R) (n : ℕ) : radius R n ≤ R := by
  exact mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num))

theorem half (R : ℝ) (n : ℕ) : radius R (n+1) = radius R n / 2 := by
  rw [radius,radius,pow_succ]
  ring

theorem vanishes (hR : 0 < R) : Tendsto (radius R) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (positive hR)⟩
  change Tendsto (fun n : ℕ => R * (1/2 : ℝ)^n) atTop (𝓝 0)
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul R

theorem exponent (hR : 0 < R) (n : ℕ) :
    radius R n ^ β = R^β * ratio β ^ n := by
  rw [radius,mul_rpow hR.le (by positivity),ratio,
    ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),mul_comm (n:ℝ),
    rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]

theorem nearby (hR : 0 < R) {r : ℝ} (hr : 0 < r) (hr' : r ≤ R / 2) :
    ∃ n : ℕ, r ≤ radius R n / 2 ∧ radius R n ≤ 4*r := by
  obtain ⟨n,h1,h2⟩ := exists_nat_pow_near_of_lt_one (show 0 < 2*r/R by positivity)
    ((div_le_one hR).mpr (by linarith)) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  rw [pow_succ, lt_div_iff₀ hR] at h1
  rw [div_le_iff₀ hR] at h2
  exact ⟨n,by unfold radius; linarith, by unfold radius; linarith⟩

variable {Z : Type*} [MetricSpace Z]

theorem dyadic (hR : 0 < R) (hβ : 0 < β) (hD : 0 ≤ D)
    (A : Z → ℕ → ℝ)
    (step : ∀ x y n, dist x y ≤ radius R n / 2 →
      dist (A x n) (A y (n+1)) ≤ D * radius R n ^ β) :
    ∃ v : Z → ℝ, (∀ x, Tendsto (A x) atTop (𝓝 (v x))) ∧
      ∀ x y, dist x y ≤ R/2 → dist (v x) (v y) ≤ factor D β * dist x y ^ β := by
  have hq : ratio β < 1 := rpow_lt_one (by norm_num) (by norm_num) hβ
  have hq' := sub_pos.mpr hq
  have hseq (x : Z) (n : ℕ) : dist (A x n) (A x (n+1)) ≤ D * R^β * ratio β^n := by
    rw [mul_assoc,← exponent hR]
    exact step x x n (by rw [dist_self]; exact half_pos (positive hR n) |>.le)
  choose v hv using (fun x => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (ratio β) (D*R^β) hq (hseq x)))
  have ht (x : Z) (n : ℕ) : dist (A x n) (v x) ≤ D * radius R n ^ β / (1 - ratio β) := by
    rw [exponent hR,← mul_assoc]
    exact dist_le_of_le_geometric_of_tendsto (ratio β) (D*R^β) hq (hseq x) (hv x) n
  refine ⟨v,hv,?_⟩
  intro x y hxy
  by_cases he : x = y
  · simp [he,Real.zero_rpow hβ.ne']
  obtain ⟨n,hn,hn'⟩ := nearby hR (dist_pos.mpr he) hxy
  have small := (positive hR (n+1)).le
  have mono : radius R (n+1) ^ β ≤ radius R n ^ β :=
    rpow_le_rpow small (by rw [half]; linarith [positive hR n]) hβ.le
  have hy := (ht y (n+1)).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left mono hD) hq'.le)
  have hx := ht x n
  rw [dist_comm] at hx
  calc
    _ ≤ dist (v x) (A x n) + dist (A x n) (A y (n+1)) + dist (A y (n+1)) (v y) :=
      (dist_triangle _ _ _).trans (add_le_add_left (dist_triangle _ _ _) _)
    _ ≤ (2 * D / (1 - ratio β) + D) * radius R n ^ β := by
      apply (add_le_add (add_le_add hx (step x y n hn)) hy).trans_eq
      ring
    _ ≤ (2 * D / (1 - ratio β) + D) * (4 * dist x y) ^ β :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow (positive hR n).le hn' hβ.le) (by positivity)
    _ = _ := by rw [mul_rpow (by norm_num : (0:ℝ) ≤ 4) dist_nonneg,factor,mul_assoc]

variable {X : Type*} [MeasurableSpace X] {p K C : ℝ}
    {u : X → ℝ} {μ : Z → ℝ → Measure X}

structure Neighborhoods (μ : Z → ℝ → Measure X) (u : X → ℝ) (p C R : ℝ) : Prop where
  probability : ∀ x r, 0 < r → r ≤ R → IsProbabilityMeasure (μ x r)
  doubling : ∀ x y r, 0 < r → r ≤ R → dist x y ≤ r/2 →
    μ y (r/2) ≤ ENNReal.ofReal C • μ x r
  first : ∀ x r, 0 < r → r ≤ R → Integrable u (μ x r)
  finite : ∀ x r, 0 < r → r ≤ R →
    Integrable (fun t => |u t - ∫ w, u w ∂μ x r|^p) (μ x r)

theorem representative (hR : 0 < R) (hβ : 0 < β) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hp : 1 ≤ p) (b : Neighborhoods μ u p C R)
    (bound : ∀ x r, 0 < r → r ≤ R → moment u p (μ x r) ≤ K * r^(β*p)) :
    ∃ v : Z → ℝ, (∀ x, Tendsto (fun n => ∫ t, u t ∂μ x (radius R n)) atTop (𝓝 (v x))) ∧
      ∀ x y, dist x y ≤ R/2 →
        dist (v x) (v y) ≤ factor ((C*K)^p⁻¹) β * dist x y ^ β := by
  apply dyadic hR hβ (by positivity)
  intro x y n hxy
  have hr := positive hR n
  have hr' := bounded hR n
  have hs := half_pos hr
  have hs' := (half_le_self hr.le).trans hr'
  let _ := b.probability y _ hs hs'
  rw [dist_comm,half]
  exact decay hp hC (b.doubling x y _ hr hr' hxy) (b.first y _ hs hs')
    (b.finite x _ hr hr') hK hr.le (bound x _ hr hr')

end NonLocalLib.Kernel.Campanato
