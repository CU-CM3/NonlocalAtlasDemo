module

public import NonLocalLib.Application.N11NodalPower
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 · Lower estimate for the unscaled finite element energy

The exponent on the selected simplex volume is 1−2s/d, so a volume
lower bound proportional to hmin^d produces hmin^(d−2s). The factor
depending on the number of degrees of freedom comes from a finite sum.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical

open MeasureTheory Real Filter Finset
open scoped ENNReal Classical

variable {d : ℕ} {t p : ℝ} {u : Space d → ℝ} {ι : Type*} [Fintype ι]

structure Patch (ι : Type*) [Fintype ι] (d : ℕ) where
  node : ι → Space d
  cells : ι → Set (Space d)
  meas : ∀ i, MeasurableSet (cells i)
  finite : ∀ i, volume (cells i) ≠ ⊤
  overlap : ∀ᵐ x ∂volume, #{i | x ∈ cells i} ≤ d+1
  midpoint : ∀ i, ∀ x ∈ cells i, half (node i) x ∈ cells i

def Patch.values (m : Patch ι d) (u : Space d → ℝ) (a : ι → ℝ) :=
  ∀ i, ∀ x ∈ m.cells i, 2 * u (half (m.node i) x) = u x + a i

def Patch.weight (m : Patch ι d) (t : ℝ) (i : ι) :=
  volume.real (m.cells i)^(1-t/d)

def meshCost (d : ℕ) (t : ℝ) :=
  (nodalCost d (power d t) * ((d+1:ℕ):ℝ))^(1-t/d) * cost d t (power d t)

theorem meshCost_pos (d : ℕ) (t : ℝ) : 0 < meshCost d t := by
  unfold meshCost nodalCost
  exact mul_pos (by positivity) (cost_pos ..)

variable (m : Patch ι d) {a : ι → ℝ}

theorem Patch.power_sum (hp : 0 < p) (hi : Integrable (fun x => |u x|^p) volume)
    (hu : m.values u a) :
    (∑ i, volume.real (m.cells i) * |a i|^p) ≤
      nodalCost d p * ((d+1:ℕ):ℝ) * moment p u := by
  calc
    _ ≤ ∑ i, nodalCost d p * ∫ x in m.cells i, |u x|^p := sum_le_sum fun i _ =>
      one_node hp hi (m.node i) (m.meas i) (m.finite i)
        (fun x hx => ⟨m.midpoint i x hx,hu i x hx⟩)
    _ ≤ _ := by
      rw [← mul_sum,mul_assoc]
      exact mul_le_mul_of_nonneg_left (patch_sum _ _ m.meas m.overlap hi)
        (by unfold nodalCost; positivity)

-- claim: N11-t5@1
/-- The weighted lower Rayleigh estimate in Theorem 5. One incident
simplex is selected for each unknown. The hypotheses are the midpoint
identity of the affine interpolant, overlap of the selected cells,
critical integrability, and finite energy of the zero extension.
The exponent 2s/d on the number of nodes is derived here. -/
theorem Patch.weighted (ht : 0 < t) (hsub : t < d) (hu : m.values u a)
    (hi : Integrable (fun x => |u x|^(power d t)) volume)
    (hj : Integrable (loss t u) (volume.prod volume)) :
    (∑ i, m.weight t i * (a i)^2) ≤
      (Fintype.card ι:ℝ)^(t/d) * (meshCost d t * energy t u) := by
  obtain ⟨hα,hp,he⟩ := power_info ht hsub
  let p := power d t
  let α := 1-t/d
  let f (i : ι) := volume.real (m.cells i) * |a i|^p
  have hf (i : ι) : 0 ≤ f i := by unfold f; positivity
  have hv : p * α = 2 := div_mul_cancel₀ _ hα.ne'
  have eq (i) : m.weight t i * (a i)^2 = f i ^ α := by
    unfold f
    rw [mul_rpow (by positivity) (by positivity),← rpow_mul (abs_nonneg _),hv,rpow_two,sq_abs]
    rfl
  have h1 : α ≤ 1 := sub_le_self _ (by positivity)
  have hs := concave_card hα h1 f hf
  rw [show 1-(1-t/d)=t/d by ring] at hs
  simp_rw [eq]
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have gm := rpow_le_rpow (sum_nonneg fun i _ => hf i) (m.power_sum hp hi hu) hα.le
  refine gm.trans ?_
  rw [mul_rpow (by unfold nodalCost; positivity) (moment_pos ..),meshCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left (critical_norm ht hsub hi hj)
    (by unfold nodalCost; positivity)

theorem Patch.unscaled (ht : 0 < t) (hsub : t < d) (hu : m.values u a)
    (hi : Integrable (fun x => |u x|^(power d t)) volume)
    (hj : Integrable (loss t u) (volume.prod volume))
    {hmin b : ℝ} (hh : 0 ≤ hmin) (hb : 0 ≤ b)
    (size : ∀ i, b*hmin^d ≤ volume.real (m.cells i)) :
    b^(1-t/d)*hmin^((d:ℝ)-t)*(∑ i, a i ^ 2) ≤
      (Fintype.card ι:ℝ)^(t/d) * (meshCost d t * energy t u) := by
  refine le_trans ?_ (m.weighted ht hsub hu hi hj)
  rw [mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h := rpow_le_rpow (by positivity) (size i) (power_info ht hsub).1.le
  have hd := ht.trans hsub
  rw [mul_rpow hb (by positivity),← rpow_natCast_mul hh,
    show (d:ℝ)*(1-t/d)=d-t by field_simp] at h
  exact h

namespace Patch
#print axioms weighted
#print axioms unscaled
end Patch

end NonLocalLib.Application.N11.Critical
