module

public import NonLocalLib.Application.N15
public import NonLocalLib.Application.N15EnergyError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace NonLocalLib.Application.N15.Fractional

variable {n : ℕ} {s ε C R : ℝ} {Ω : Set (Space n)} {u v f : Space n → ℝ}
    {W : Set (Space n → ℝ)}

variable {w : Space n → ℝ}

theorem best (hs : s ∈ Ioo (0:ℝ) 1) (hu : Exact Ω s f u) (hv : Discrete Ω s f v W)
    (hw : w ∈ W) : energyNorm Ω s (u-v) ≤ energyNorm Ω s (u-w) := by
  have hv' := hv.conforming _ hv.member
  have hw' := hv.conforming _ hw
  have e := hu.member.sub hv'
  have b := hw'.sub hv'
  have ort : form Ω s (w-v) (u-v) = 0 := by
    rw [form_sub_left hw' hv' e,orthogonality hu hv w hw,
      orthogonality hu hv v hv.member,sub_zero]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [energy_sq _ hs,Real.sq_sqrt (form_nonneg _ hs _),show u-w = (u-v)-(w-v) by rw [sub_sub_sub_cancel_right],
    form_sub_left e b (e.sub b),form_symm _ _ (u-v) (u-v-(w-v)),
    form_sub_left e b e,form_symm _ _ (w-v) (u-v-(w-v)),form_sub_left e b b,
    form_symm _ _ (u-v) (w-v),ort]
  linarith only [form_nonneg Ω hs (w-v)]

variable {ι : Type*} [Fintype ι] {L K : ℝ}

/-- L is the localization constant. Q collects patch seminorms, A is
the squared local error, T the local approximation scale. -/
structure Localized (Ω : Set (Space n)) (s : ℝ) (u w : Space n → ℝ)
    (T : ι → ℝ) (L : ℝ) where
  A : ι → ℝ
  Q : ι → ℝ
  loc : energyNorm Ω s (u-w)^2 ≤ L^2 * ∑ i, A i
  localCost : ∀ i, A i ≤ (T i)^2 * Q i
  weight : ∀ i, 0 ≤ Q i
  scale : ∀ i, 0 ≤ T i
  positive : 0 ≤ L

theorem local_sum {B : ℝ} {T : ι → ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (hu : Exact Ω s f u) (hv : Discrete Ω s f v W) (hw : w ∈ W)
    (P : Localized Ω s u w T L)
    (width : ∀ i, T i ≤ K) (hk : 0 ≤ K)
    (hb : 0 ≤ B) (overlap : ∑ i, P.Q i ≤ B^2) :
    energyNorm Ω s (u-v) ≤ L*K*B := by
  apply (best hs hu hv hw).trans
  have lp := P.positive
  apply le_of_sq_le_sq _ (by positivity)
  apply P.loc.trans
  have a (i : ι) := (P.localCost i).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (P.scale i) (width i) 2) (P.weight i))
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => a i)
  rw [← Finset.mul_sum] at b
  apply (mul_le_mul_of_nonneg_left (b.trans
    (mul_le_mul_of_nonneg_left overlap (sq_nonneg _))) (sq_nonneg L)).trans_eq
  ring

end NonLocalLib.Application.N15.Fractional
