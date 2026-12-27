module

public import NonLocalLib.Application.N16GainCharge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Uniform control of one-sided tests of all finite lengths
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}

open scoped SchwartzMap ContDiff

variable {n : ℕ}
local notation "X" => C9.Space n
variable {x y z v ξ ζ : C9.Space n}


variable {U V F G : C9.Space n → ℂ} {Ω : Set (C9.Space n)}

theorem charge_total (hs : 0 < s) (ha : 0 < σ) (hb : σ < 1/2) (hv : ‖v‖ ≤ 1)
    (hu : Reg s U) (N : ℕ) :
    total (s-σ) (trial σ v N U) ≤
      charge σ * (total s U + energy s U (trial σ v N U)) := by
  have ht := trial_reg hu σ v N
  have hi := energy_int hs.le hu ht
  unfold total energy
  rw [← integral_add hu.finite hi,← integral_const_mul]
  apply integral_mono ((ht.lower (sub_le_self s ha.le)).finite)
    ((hu.finite.add hi).const_mul _)
  intro x
  simp only [Pi.add_apply,mass,paired,trial,norm_mul,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (charge_le ha hb s hv N x) (sq_nonneg ‖U x‖)]

theorem uniform (hs : 0 < s) (ha : 0 < σ) (hb : σ < 1/2) (hv : ‖v‖ ≤ 1)
    (hu : Reg s U) (hc : 0 < C)
    (h : ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, energy s U (trial σ v N U) ≤
      δ⁻¹ * B + δ * C * total (s-σ) (trial σ v N U)) :
    ∃ M : ℝ, ∀ N, energy s U (trial σ v N U) ≤ M := by
  let δ := 1/(2*C*charge σ)
  have hq := charge_pos ha hb
  have hd : 0 < δ := by unfold δ;positivity
  have he : δ * C * charge σ = 1/2 := by
    unfold δ; field_simp
  refine ⟨2*δ⁻¹*B + total s U,fun N => ?_⟩
  have hh := mul_le_mul_of_nonneg_left (charge_total hs ha hb hv hu N) (mul_nonneg hd.le hc.le)
  rw [← mul_assoc,he] at hh
  linarith only [hh,h δ hd N]

def Direction (s σ : ℝ) (v : X) (U : X → ℂ) : Prop :=
  Integrable (fun x => |⟪v,x⟫|^(2*σ) * (P s x * ‖U x‖^2))

def part (s σ : ℝ) (v : X) (U : X → ℂ) (N : ℕ) (x : X) :=
  P s x * pair (U x) (trial σ v N U x)

theorem part_nn (s σ : ℝ) (v : X) (U : X → ℂ) (N : ℕ) (x : X) :
    0 ≤ part s σ v U N x := by
  rw [part,t_pair]
  exact mul_nonneg (P_nn _ _) (mul_nonneg (re_nn _ _ _) (sq_nonneg _))

theorem dominate (hσ : 0 < σ) (hs : 0 ≤ s) (v : X) (U : X → ℂ) (x : X) :
    ∀ᶠ N in atTop, |⟪v,x⟫|^(2*σ) * (P s x * ‖U x‖^2) ≤
      mass s U x + part s σ v U N x := by
  obtain ⟨k,hk⟩ := wave_detect (show 0 < 2*σ by positivity) ⟪v,x⟫
  filter_upwards [eventually_ge_atTop k] with N hN
  rw [mass,mul_pow,part,t_pair]
  have he := mul_le_mul_of_nonneg_right (hk N hN) (mul_nonneg (P_nn s x) (sq_nonneg ‖U x‖))
  unfold D
  linarith only [he,mul_le_mul_of_nonneg_right (P_control hs x)
    (sq_nonneg ‖U x‖)]

end NonLocalLib.Application.N16.Gain
