module

public import NonLocalLib.Application.T2Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# T2 · Upwind Euler step on reconstructed L¹ data

Integrate over h against the rate measure ω(h) dh/h. Send h to
the positive grid offset s(h). A bin contributes the kernel mass
on that bin divided by its offset, exactly the weights in (3.2).
The hypotheses allow the shortened last bin to be merged into the
preceding one and the entire horizon to lie inside the first cell.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Upwind
open Set MeasureTheory Filter Topology

structure Stencil (μ : Measure ℝ) (δ : ℝ) where
  rate : Rate μ δ
  dx : ℝ
  dt : ℝ
  tag : ℝ → ℝ
  space : 0 < dx
  time : 0 < dt
  meas : Measurable tag
  grid : ∀ᵐ h ∂μ, (∃ i : ℕ, tag h = i * dx) ∧ dx ≤ tag h ∧ |tag h-h| ≤ dx
  cfl : dt * (∫ h, h / tag h ∂μ) ≤ 1

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {δ : ℝ}
namespace Stencil
variable (M : Stencil μ δ)

def q (h : ℝ) := h / M.tag h

omit [IsFiniteMeasure μ] in
lemma tags : ∀ᵐ h ∂μ, 0 < M.tag h ∧ M.tag h ≤ δ + M.dx ∧
    0 ≤ M.q h ∧ M.q h ≤ 2 ∧ M.q h * M.tag h = h := by
  filter_upwards [M.rate.support,M.grid] with h hp hg
  have hz : 0 < M.tag h := M.space.trans_le hg.2.1
  obtain ⟨a,b⟩ := abs_le.mp hg.2.2
  exact ⟨hz,by linarith [hp.2],div_nonneg hp.1 hz.le,
    (div_le_iff₀ hz).mpr (by linarith [hg.2.1]),div_mul_cancel₀ _ hz.ne'⟩

lemma q_int : Integrable M.q μ := by
  refine (integrable_const (μ := μ) (2:ℝ)).mono'
    (measurable_id.div M.meas).aestronglyMeasurable ?_
  filter_upwards [M.tags] with h hh
  rw [Real.norm_of_nonneg hh.2.2.1]
  exact hh.2.2.2.1

def piece (u : X) (h : ℝ) := M.q h • shift (M.tag h) u

omit [IsFiniteMeasure μ] in
lemma norm_piece (u : X) : ∀ᵐ h ∂μ, ‖M.piece u h‖ = M.q h * ‖u‖ := by
  filter_upwards [M.tags] with h hh
  rw [piece,norm_smul,Real.norm_of_nonneg hh.2.2.1,LinearIsometry.norm_map]

lemma piece_int (u : X) : Integrable (M.piece u) μ := by
  have j : AEStronglyMeasurable (M.piece u) μ :=
    M.q_int.aestronglyMeasurable.smul
      ((continuous_shift u).stronglyMeasurable.comp_measurable M.meas).aestronglyMeasurable
  exact (M.q_int.mul_const ‖u‖).mono' j
    ((M.norm_piece u).mono fun _ e => e.le)

def inc (u : X) (h : ℝ) := M.q h • (shift (M.tag h) u - u)

lemma inc_int (u : X) : Integrable (M.inc u) μ := by
  refine ((M.piece_int u).sub (M.q_int.smul_const u)).congr ?_
  filter_upwards with h
  simp only [Pi.sub_apply,inc,smul_sub,piece]

def op (u : X) := ∫ h, M.inc u h ∂μ
def step (u : X) := u + M.dt • M.op u

lemma split_step (u : X) :
    M.step u = (1-M.dt*(∫ h, M.q h ∂μ)) • u + M.dt • ∫ h, M.piece u h ∂μ := by
  have b : M.op u = (∫ h, M.piece u h ∂μ) - (∫ h, M.q h ∂μ) • u := by
    rw [← integral_smul_const,← integral_sub (M.piece_int u) (M.q_int.smul_const u)]
    simp only [op,inc,smul_sub,piece]
  rw [step,b]
  module

lemma stable (u : X) : ‖M.step u‖ ≤ ‖u‖ := by
  have n : ‖∫ h, M.piece u h ∂μ‖ ≤ (∫ h, M.q h ∂μ) * ‖u‖ := by
    apply le_trans (norm_integral_le_integral_norm _)
    rw [integral_congr_ae (M.norm_piece u),integral_mul_const]
  have m : 0 ≤ 1-M.dt*(∫ h, M.q h ∂μ) := sub_nonneg.mpr M.cfl
  rw [M.split_step]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg m,Real.norm_of_nonneg M.time.le]
  linarith only [mul_le_mul_of_nonneg_left n M.time.le]

lemma nonexpansive (u v : X) : ‖M.step u-M.step v‖ ≤ ‖u-v‖ := by
  have q : M.op (u-v) = M.op u - M.op v := by
    rw [op,op,op,← integral_sub (M.inc_int u) (M.inc_int v)]
    apply integral_congr_ae
    filter_upwards with h
    simp only [inc,map_sub,smul_sub]
    abel
  have e := M.stable (u-v)
  rw [step,q,smul_sub] at e
  rw [step,step,add_sub_add_comm]
  exact e

lemma equivariant (T : X →L[ℝ] X)
    (comm : ∀ z w, shift z (T w) = T (shift z w)) (u : X) :
    M.step (T u) = T (M.step u) := by
  rw [step,step,map_add,map_smul,op,op,← T.integral_comp_comm (M.inc_int u)]
  simp only [inc,comm,map_smul,map_sub]

end Stencil
end NonLocalLib.Application.T2.Upwind
