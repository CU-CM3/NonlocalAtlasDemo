module

public import NonLocalLib.Application.T2Stencil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# T2 · Fixed positive horizon

The apparent factor 1 / s(h) disappears against a translation
increment. Compare each rounded jump to the exact one, and then
use continuity at time zero for the Euler time error.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Upwind
open Set MeasureTheory Filter Topology NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.Semigroup
open scoped Interval

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {δ B : ℝ} {v d : X}

lemma difference (hv : Tangent v d) (s t : ℝ) : ‖shift t v - shift s v‖ ≤ ‖d‖ * |t-s| := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := orbit v) (f' := fun z => shift z d) (a := s) (b := t)
    (fun z _ => hv z) ((continuous_shift d).intervalIntegrable s t)
  have z (x) (_ : x ∈ Ι s t) : ‖shift x d‖ ≤ ‖d‖ := ((shift x).norm_map d).le
  rw [← show _ = shift t v - shift s v from e]
  simpa only [mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const z

namespace Stencil
variable (M : Stencil μ δ)

omit [IsFiniteMeasure μ] in
lemma bin_difference (hv : Tangent v d) :
    ∀ᵐ h ∂μ, ‖M.inc v h - (shift h v - v)‖ ≤ 2*‖d‖*M.dx := by
  filter_upwards [M.grid,M.tags] with h hg ht
  have b := difference hv 0 (M.tag h)
  rw [shift_zero,sub_zero,abs_of_pos ht.1] at b
  have e : M.inc v h - (shift h v - v) =
      (M.q h - 1) • (shift (M.tag h) v-v) + (shift (M.tag h) v - shift h v) := by
    unfold inc
    module
  have c : |M.q h - 1| * M.tag h = |M.tag h-h| := by
    calc
      _ = |(M.q h - 1) * M.tag h| := by rw [abs_mul,abs_of_pos ht.1]
      _ = _ := by rw [sub_mul,one_mul,ht.2.2.2.2,abs_sub_comm]
  have n : ‖(M.q h - 1) • (shift (M.tag h) v-v)‖ ≤ ‖d‖ * M.dx := by
    rw [norm_smul,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left b (abs_nonneg _)).trans
    rw [mul_left_comm,c]
    exact mul_le_mul_of_nonneg_left hg.2.2 (norm_nonneg _)
  rw [e]
  apply (norm_add_le _ _).trans
  have j := (difference hv h (M.tag h)).trans
    (mul_le_mul_of_nonneg_left hg.2.2 (norm_nonneg d))
  linarith only [n,j]

theorem spatial (hv : Tangent v d) :
    ‖M.op v - generator μ v‖ ≤ (mass μ * 2 * ‖d‖) * M.dx := by
  have j : Integrable (fun h => shift h v - v) μ := (shift_int μ v).sub (integrable_const v)
  rw [op,generator_apply,← integral_sub (M.inc_int v) j]
  apply (norm_integral_le_of_norm_le (integrable_const _) (M.bin_difference hv)).trans
  rw [integral_const,smul_eq_mul,mass]
  exact le_of_eq (by ring)

lemma temporal (μ : Measure ℝ) [IsFiniteMeasure μ] (v : X) (hB : 0 < B) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Icc 0 r,
      ‖prop (generator μ) s v - v - s • generator μ v‖ ≤ B*s := by
  let F := evolve (generator μ) v
  let H := fun t => generator μ (F t)
  have hf : Continuous F :=
    continuous_iff_continuousAt.mpr fun t => (derivative _ _ t).continuousAt
  have hc : Continuous H := (generator μ).continuous.comp hf
  obtain ⟨r,hr,b⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) B hB
  refine ⟨r/2,half_pos hr,?_⟩
  intro s hs
  have hi : (∫ t in (0:ℝ)..s, H t) = F s - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => derivative _ _ t)
      (hc.intervalIntegrable 0 s)
  have eq : (∫ t in (0:ℝ)..s, H t - H 0) = prop (generator μ) s v - v - s • generator μ v := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
      hi,intervalIntegral.integral_const,sub_zero]
    simp only [H,F,initial]
    rfl
  have bd (t) (ht : t ∈ Ι (0:ℝ) s) : ‖H t-H 0‖ ≤ B := by
    rw [uIoc_of_le hs.1] at ht
    rw [← dist_eq_norm]
    refine (b ?_).le
    rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact ht.2.trans_lt (hs.2.trans_lt (half_lt_self hr))
  rw [← eq]
  simpa only [sub_zero,abs_of_nonneg hs.1,mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const bd

theorem fixed_step (μ : Measure ℝ) [IsFiniteMeasure μ] (δ : ℝ)
    (hv : Tangent v d) (hB : 0 < B) :
    ∃ r : ℝ, 0 < r ∧ ∀ M : Stencil μ δ, M.dx ≤ r → M.dt ≤ r →
      ‖M.step v - prop (generator μ) M.dt v‖ ≤ M.dt * (2*B) := by
  obtain ⟨s,hs,b⟩ := temporal μ v hB
  let C := mass μ * 2 * ‖d‖
  have hC : 0 ≤ C := by unfold C mass; positivity
  refine ⟨min (B/(1+C)) s,lt_min (by positivity) hs,?_⟩
  intro A h₁ h₂
  have p : ‖A.op v - generator μ v‖ ≤ B :=
    (A.spatial hv).trans (show C * A.dx ≤ B by
      have e := (le_div_iff₀ (show 0 < 1+C by positivity)).mp (le_min_iff.mp h₁).1
      linarith only [e,A.space])
  have e : A.step v - prop (generator μ) A.dt v =
      A.dt • (A.op v - generator μ v) -
      (prop (generator μ) A.dt v - v - A.dt • generator μ v) := by
    unfold step
    module
  rw [e]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg A.time.le]
  linarith only [mul_le_mul_of_nonneg_left p A.time.le,b A.dt ⟨A.time.le,(le_min_iff.mp h₂).2⟩]

end Stencil
end NonLocalLib.Application.T2.Upwind
