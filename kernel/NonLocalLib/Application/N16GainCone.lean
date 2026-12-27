module

public import NonLocalLib.Application.N16GainDetection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · From one-sided translations in an open set to every direction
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

theorem dir_nn (s σ : ℝ) (v : X) (U : X → ℂ) (x : X) :
    0 ≤ |⟪v,x⟫|^(2*σ) * (P s x * ‖U x‖^2) :=
  mul_nonneg (by positivity) (mul_nonneg (P_nn _ _) (sq_nonneg _))

theorem Direction.sub (ha : 0 < σ) (hb : σ < 1/2) (hu : Measurable U)
    {w : X} (hv : Direction s σ v U) (hw : Direction s σ w U) : Direction s σ (v-w) U := by
  have hm : Measurable (fun x => |⟪v-w,x⟫|^(2*σ) * (P s x * ‖U x‖^2)) := by
    have hp := P_meas (n := n) s
    fun_prop
  unfold Direction at *
  apply (hv.add hw).mono' hm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (dir_nn _ _ _ _ _),inner_sub_left,Pi.add_apply,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (P_nn _ _) (sq_nonneg _))
  exact (rpow_le_rpow (abs_nonneg _) (abs_sub _ _) (by positivity : 0 ≤ 2*σ)).trans
    (rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) (by positivity) (by linarith))

theorem Direction.scale (hv : Direction s σ v U) (a : ℝ) : Direction s σ (a • v) U := by
  unfold Direction at *
  simp only [real_inner_smul_left,abs_mul,mul_rpow (abs_nonneg a) (abs_nonneg _),mul_assoc]
  exact hv.const_mul _

theorem directions (ha : 0 < σ) (hb : σ < 1/2) (hu : Measurable U)
    {S : Set X} (ho : IsOpen S) (hne : S.Nonempty)
    (h : ∀ v ∈ S, Direction s σ v U) (w : X) : Direction s σ w U := by
  obtain ⟨v,hv⟩ := hne
  have ht : Continuous (fun t : ℝ => v+t • w) := by fun_prop
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), v+t • w ∈ S :=
    (ht.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (ho.mem_nhds (by simpa using hv : v+(0:ℝ) • w ∈ S))
  obtain ⟨t,ht,ht'⟩ := (he.and self_mem_nhdsWithin).exists
  have h₀ := Direction.sub ha hb hu (h _ ht) (h _ hv)
  rw [add_sub_cancel_left] at h₀
  simpa only [inv_smul_smul₀ (show 0 < t from ht').ne'] using h₀.scale t⁻¹

end NonLocalLib.Application.N16.Gain
