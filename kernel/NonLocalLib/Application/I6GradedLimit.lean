module

public import NonLocalLib.Application.I6GradedSlab
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of the single-mode test without any regularity hypothesis on the minimizer
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}
variable {M k : ℕ} {γ : ℝ}
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {B : Base H F}

namespace Slab
variable (D : Slab B E s Y)


def probe (i : ℕ) (γ : ℝ) (M : ℕ) :=
  D.lift γ M (B.assembly {i} (fun _ => trial s (B.e i) Y γ M))

theorem probe_trace (i : ℕ) (hg : 0 < γ) (hM : 0 < M) :
    D.J (D.probe i γ M) = trial s (B.e i) Y γ M 0 • B.basis i := by
  unfold probe
  rw [D.bottom hg hM _ (B.assembly_top (fun _ _ => trial_top hM _ _ _ _)),B.assembly_trace]
  simp [Base.load]

theorem probe_cost (i : ℕ) (hg : 0 < γ) (hM : 0 < M) :
    ‖D.probe i γ M‖^2 = energySum s (B.e i) Y γ M (trial s (B.e i) Y γ M) / constant s := by
  unfold probe
  rw [D.norm hg hM _ (B.assembly_top (fun _ _ => trial_top hM _ _ _ _)),
    B.assembly_energy D.order,Finset.sum_singleton]

theorem probe_bound [CompleteSpace H] [CompleteSpace E] (i : ℕ)
    (hg : 3 ≤ γ*(2*s)) (hM : 0 < M) :
    ‖D.probe i γ M - D.J.adjoint (B.basis i)‖^2 ≤ verticalFactor s γ * (Y^(2*s)/(M:ℝ)^2) := by
  have hγ := zero_lt_one.trans (grade_lower D.order hg)
  rw [norm_sub_rev,norm_sub_sq_real,D.J.adjoint_inner_left,D.probe_trace i hγ hM,
    D.probe_cost i hγ hM,real_inner_smul_right,real_inner_self_eq_norm_sq,
    B.basis.orthonormal.norm_eq_one,one_pow,mul_one]
  apply le_trans _ (trial_error D.order (B.e_pos i) D.height hg hM)
  unfold defect
  linarith only [D.norm_single i]

theorem inv_limit (C Y s : ℝ) :
    Tendsto (fun M : ℕ => C * (Y^(2*s)/(M:ℝ)^2)) atTop (𝓝 0) := by
  have h : Tendsto (fun M : ℕ => (M:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  simpa only [mul_zero] using (tendsto_const_nhds (x:=C)).mul
    ((tendsto_const_nhds (x:=Y^(2*s))).div_atTop h)

theorem probe_limit [CompleteSpace H] [CompleteSpace E] (i : ℕ)
    (hg : 3 ≤ γ*(2*s)) :
    Tendsto (D.probe i γ) atTop (𝓝 (D.J.adjoint (B.basis i))) := by
  have h := squeeze_zero' (f:=fun M => ‖D.probe i γ M - D.J.adjoint (B.basis i)‖^2)
    (Eventually.of_forall fun _ => sq_nonneg _)
    ((eventually_gt_atTop 0).mono fun _ hM => D.probe_bound i hg hM)
    (inv_limit (verticalFactor s γ) Y s)
  have hh := (Real.continuous_sqrt.tendsto _).comp h
  simp only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at hh
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hh

end Slab

end NonLocalLib.Application.I6.Graded
