module

public import NonLocalLib.Application.F5ScaleCompress
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A dimension-dependent lower bound for the central portion
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol


theorem center_volume (hu : ‖e‖=1) (hx : |⟪e,x⟫-c| ≤ d)
    (hr : 0 < r) (hd : 0 < d) (hp : 0 < ρ) (hd' : d ≤ ρ*r) :
    d/(4*(ρ*r)) * ((ρ*r)^n * unitBall n) ≤ (vol).real (centerBand x e r c d ρ) := by
  let a := d/(4*(ρ*r))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    linarith
  let m := x + (c - ⟪e,x⟫) • e
  have hm : ⟪e,m⟫ = c := by
    unfold m
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
    ring
  have hm' : dist m x ≤ d := by
    unfold m
    rwa [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,hu,mul_one,abs_sub_comm]
  let D := centerBand x e r c d ρ
  have hv : vol (recenter m D) = vol D := measure_preimage_add _ _ _
  have hf : vol (recenter m D) ≠ ∞ := hv.trans_ne (center_finite _ _ _ _ _ _)
  have hh : squash e a '' ball (0:X) (ρ*r) ⊆ recenter m D := by
    rintro _ ⟨z,hz,rfl⟩
    rw [mem_ball_zero_iff] at hz
    have h₀ := (squash_bound hu ha.le ha' z).trans_lt hz
    change m + squash e a z ∈ centerBand x e r c d ρ
    constructor
    · have eq : dist (m+squash e a z) m = ‖squash e a z‖ := by simp [dist_eq_norm]
      apply mem_ball.mpr
      linarith only [dist_triangle (m+squash e a z) m x,eq,h₀,hm',hd']
    change |⟪e,m+squash e a z⟫-c| ≤ d/4
    rw [inner_add_right,hm,add_sub_cancel_left,squash_inner hu,abs_mul,abs_of_pos ha]
    have h₁ := abs_real_inner_le_norm e z
    rw [hu,one_mul] at h₁
    apply (mul_le_mul_of_nonneg_left (h₁.trans hz.le) ha.le).trans_eq
    unfold a
    field_simp
  have h := measureReal_mono hh hf
  rw [squash_volume hu ha.le (by positivity),Measure.real,hv] at h
  exact h

theorem gain_size (hr : 0 < r) (hp : 0 < ρ) (d s : ℝ) (n : ℕ) :
    d/(4*(ρ*r)) * ((ρ*r)^n*unitBall n) * (4*ρ*r)^power n s =
      (unitBall n/4 * (4:ℝ)^power n s * ρ^(-1-s)) * d * r^(-1-s) := by
  have h : (ρ*r)^n * (ρ*r)^power n s = (ρ*r)*(ρ^(-1-s)*r^(-1-s)) := by
    rw [← Real.rpow_natCast (ρ*r) n,← Real.rpow_add (by positivity),
      ← Real.mul_rpow hp.le hr.le,mul_comm (ρ*r) ((ρ*r)^(-1-s)),
      ← Real.rpow_add_one (by positivity : ρ*r≠0),power,
      show (n:ℝ)+(-(n:ℝ)-s) = -1-s+1 by ring]
  rw [mul_assoc (4:ℝ) ρ r,Real.mul_rpow (by norm_num : (0:ℝ)≤4) (by positivity)]
  field_simp
  linarith only [congrArg (fun z : ℝ => z * (d * unitBall n)) h]

end NonLocalLib.Application.F5.FlatScale
