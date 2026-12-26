module

public import NonLocalLib.Application.F5SlabCharge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, a scale-independent threshold for phase volume and area
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

theorem thin_belt (n : ℕ) (hc : 0 < c) :
    ∃ δ ∈ Ioo (0:ℝ) 1, ∀ (x e : Space n), ‖e‖ = 1 → ∀ r > (0:ℝ),
      volume.real (belt x e r (3*δ)) < c*r^n := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((2:ℝ)^n*unitVolume n/c)
  have hp : (0:ℝ)<k := (div_pos (mul_pos (by positivity) (unitVolume_pos n)) hc).trans hk
  let δ := 1/(9*(k:ℝ)+2)
  have hd : 0 < δ := by unfold δ; positivity
  have hl : δ < 1 := (div_lt_one (by positivity : (0:ℝ) < 9*(k:ℝ)+2)).mpr (by linarith)
  refine ⟨δ,⟨hd,hl⟩,fun x e hu r hr => ?_⟩
  have hs : (k:ℝ)*(3*(3*δ)) ≤ 1 := by
    unfold δ
    field_simp
    linarith
  have hh := belt_volume hu hr (show 0 < 3*δ by positivity) hs x
  rw [mul_pow] at hh
  apply (mul_lt_mul_iff_right₀ hp).mp
  linarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hk) (pow_pos hr n)]

theorem charge_formula (x e : X) (δ M : ℝ) (hr : 0 < r) :
    r * (∫ y, charge x e r δ M y) = 2*M*volume.real (belt x e r (3*δ)) := by
  unfold charge
  rw [integral_indicator (belt_meas _ _ _ _),setIntegral_const,smul_eq_mul]
  field_simp

theorem thin_choice (n : ℕ) (hM : 0 < M) (hL : 0 < L) (hε : 0 < ε) :
    ∃ δ ∈ Ioo (0:ℝ) 1, ∀ x e : Space n, ‖e‖ = 1 → ∀ r > (0:ℝ),
      volume.real (belt x e r δ) < lowerVolume n L*r^n ∧
      r * (∫ y, charge x e r δ M y) ≤ ε*r^n := by
  let c := min (lowerVolume n L) (ε/(2*M))
  obtain ⟨δ,hd,hh⟩ := thin_belt n (show 0 < c from lt_min (lowerVolume_pos _ hL)
    (div_pos hε (by positivity)))
  refine ⟨δ,hd,fun x e hu r hr => ?_⟩
  have h := hh x e hu r hr
  have h₁ := mul_le_mul_of_nonneg_right (show c ≤ lowerVolume n L from min_le_left _ _)
    (pow_pos hr n).le
  have h₂ := (le_div_iff₀' (by positivity : 0 < 2*M)).mp (show c ≤ ε/(2*M) from min_le_right _ _)
  have hs : belt x e r δ ⊆ belt x e r (3*δ) := fun y hy => ⟨hy.1,
    (show |height x e y| ≤ δ*r from hy.2).trans (by linarith [mul_pos hd.1 hr])⟩
  refine ⟨(measureReal_mono hs (belt_fin _ _ _ _)).trans_lt (h.trans_le h₁),?_⟩
  rw [charge_formula _ _ _ _ hr]
  linarith [mul_lt_mul_of_pos_left h (show 0 < 2*M by positivity),
    mul_le_mul_of_nonneg_right h₂ (pow_pos hr n).le]

#print axioms thin_choice

end NonLocalLib.Application.F5.ClassicalArea
