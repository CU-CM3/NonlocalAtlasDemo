module

public import NonLocalLib.Application.N15Regularity
public import NonLocalLib.Application.N15Grading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace NonLocalLib.Application.N15.Fractional
open NonLocalLib.Application.N15.Shell

variable {n : ℕ} {s ε C R : ℝ} {Ω : Set (Space n)} {u v f : Space n → ℝ}
    {W : Set (Space n → ℝ)} {δ : Space n → ℝ} {g : Space n → ℝ → ℝ}


variable {ι : Type*} [Fintype ι] {w : Space n → ℝ} {D : Space n → Space n}
    {h L β : ℝ}

variable {d t : ι → ℝ} {η κ α γ N a b : ℝ}

lemma patch_rate (hs : s ∈ Ioo (1/2:ℝ) 1)
    (hu : Exact Ω s f u) (hv : Discrete Ω s f v W) (hw : w ∈ W)
    (hh : 0 < h) (small : h < 1) (choice : ε = |log h|⁻¹) (limit : ε ≤ 1/8)
    (ha : α = 1/2-ε) (hg : 0 < γ) (grade : γ*(1-α)=1)
    (mesh : ∀ i, Mesh h α γ (d i) (t i))
    (P : Localized Ω s u w (fun i => gradedSize α (d i) (t i)) L)
    (hk : 0 < κ) (kn : κ ≤ 2*η) (kf : κ ≤ 1/2)
    (H : Polar (volume.restrict Ω) (pairs n) δ (weightedDensity δ D (s-2*ε) α)
      (profile δ (s-2*ε) α g) ε C R)
    (hG : Holder g δ C (-2-2*η) (2*s+2*η) (2*s-2) 0 (volume.restrict Ω))
    (overlap : ∑ i, P.Q i ≤ ∫ z, weightedDensity δ D (s-2*ε) α z ∂pairs n) :
    energyNorm Ω s (u-v) ≤ (L*exp 4*(2*√(C*R)/√κ))*h*√|log h| := by
  have neg := log_neg hh small
  have he : 0 < ε := by rw [choice]; exact inv_pos.mpr (abs_pos.mpr neg.ne)
  have j := gain H he hk (by linarith : κ ≤ 2*η+4*ε)
    (by linarith only [kf,limit,hs.1] : κ ≤ 2*s-4*ε)
    hG (by rw [ha]; unfold exponent; ring) (by ring)
    (by rw [ha]; unfold exponent; ring) (by ring)
  have width (i : ι) := (mesh_bound hh he (by linarith) ha grade (mesh i)).trans
    (graded_log hh small choice ha hg grade)
  apply (local_sum ⟨by linarith only [hs.1],hs.2⟩ hu hv hw P width (by positivity)
    (by positivity) (overlap.trans (sqrt_le_iff.mp j.2).2)).trans_eq
  rw [choice,sqrt_mul hk.le,sqrt_inv]
  have nz : √|log h| ≠ 0 := (sqrt_pos.mpr (abs_pos.mpr neg.ne)).ne'
  have kz := (sqrt_pos.mpr hk).ne'
  field_simp

-- claim: N15-result-1@2
/-- A positive increment margin η makes the radial denominator
uniform in ε. This is the additional hypothesis used to obtain
a square root of the logarithm, rather than the full logarithm. -/
theorem graded_rate (hs : s ∈ Ioo (1/2:ℝ) 1)
    (hu : Exact Ω s f u) (hv : Discrete Ω s f v W) (hw : w ∈ W)
    (hh : 0 < h) (small : h < 1) (choice : ε = |log h|⁻¹) (limit : ε ≤ 1/8)
    (ha : α = 1/2-ε) (hg : 0 < γ) (grade : γ*(1-α)=1)
    (mesh : ∀ i, Mesh h α γ (d i) (t i))
    (P : Localized Ω s u w (fun i => gradedSize α (d i) (t i)) L)
    (hk : 0 < κ) (kn : κ ≤ 2*η) (kf : κ ≤ 1/2)
    (H : Polar (volume.restrict Ω) (pairs n) δ (weightedDensity δ D (s-2*ε) α)
      (profile δ (s-2*ε) α g) ε C R)
    (hG : Holder g δ C (-2-2*η) (2*s+2*η) (2*s-2) 0 (volume.restrict Ω))
    (overlap : ∑ i, P.Q i ≤ ∫ z, weightedDensity δ D (s-2*ε) α z ∂pairs n)
    (hn : 0 < n) (a₀ : 0 < a) (hN : 0 < N) (large : 1 ≤ log N)
    (lower : a * N ^ (-(n : ℝ)⁻¹) ≤ h) (upper : h ≤ b * N ^ (-(n : ℝ)⁻¹)) :
    energyNorm Ω s (u-v) ≤ (L*exp 4*(2*√(C*R)/√κ)*b*
        √((n:ℝ)⁻¹ + |log a|))* N ^ (-(n : ℝ)⁻¹) * √(log N) := by
  have bound := patch_rate hs hu hv hw hh small choice limit ha hg grade
    mesh P hk kn kf H hG overlap
  have m : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have r := Real.log_le_log (mul_pos a₀ (Real.rpow_pos_of_pos hN _)) lower
  rw [Real.log_mul a₀.ne' (Real.rpow_pos_of_pos hN _).ne',Real.log_rpow hN] at r
  have e : |log h| ≤ ((n:ℝ)⁻¹ + |log a|)*log N := by
    rw [abs_of_neg (log_neg hh small)]
    linarith only [r,neg_le_abs (log a),
      mul_le_mul_of_nonneg_left large (abs_nonneg (log a))]
  have w' := Real.sqrt_le_sqrt e
  rw [Real.sqrt_mul (by positivity)] at w'
  have lp := P.positive
  have cp : 0 ≤ L*exp 4*(2*√(C*R)/√κ) := by positivity
  apply (bound.trans (mul_le_mul (mul_le_mul_of_nonneg_left upper cp) w'
    (sqrt_nonneg _) (mul_nonneg cp (hh.le.trans upper)))).trans_eq
  ring

#print axioms graded_rate
end NonLocalLib.Application.N15.Fractional
