module

public import NonLocalLib.Application.I6GradedClamp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy growth of the pointwise box projection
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

open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
variable {X F E G T : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G]
    [AddCommGroup T] [Module ℝ T] [Lattice T]
    {B : Base (Lp ℝ 2 ν) F}

namespace LatticeData
variable (L : LatticeData B G T) {lo hi : G} {μ : ℝ}


def allowance (L : LatticeData B G T) (lo hi : G) (μ : ℝ) :=
  2*L.A * (‖lo‖^2 + ‖hi‖^2 + ‖clamp lo hi 0‖^2 + L.A*(μ⁻¹)^2)

theorem budget (lo hi : G) (μ : ℝ) (g : F) :
    L.A * ‖clamp lo hi (L.form ((-μ⁻¹) • g)) - clamp lo hi 0‖^2 ≤
      L.allowance lo hi μ + L.allowance lo hi μ * ‖g‖^2 := by
  let U := L.form ((-μ⁻¹) • g)
  have h₁ := L.incl ((-μ⁻¹) • g)
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,neg_sq] at h₁
  have hc : ‖clamp lo hi U‖^2 ≤ ‖lo‖^2 + L.A*((μ⁻¹)^2 * ‖g‖^2) + ‖hi‖^2 :=
    (L.norm_inf _ _).trans (add_le_add_left
      ((L.norm_sup _ _).trans (add_le_add_right h₁ _)) _)
  let v := clamp lo hi 0
  have h₂ : ‖clamp lo hi U - v‖^2 ≤ 2*(‖clamp lo hi U‖^2 + ‖v‖^2) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    nlinarith only [sq_nonneg (‖clamp lo hi U‖-‖v‖)]
  have ha := L.nonneg
  have hn := mul_nonneg (show 0 ≤ 2*L.A*(‖lo‖^2+‖hi‖^2+‖v‖^2) by positivity)
    (sq_nonneg ‖g‖)
  apply (mul_le_mul_of_nonneg_left (h₂.trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hc _) (by norm_num))) ha).trans
  unfold allowance
  unfold v at *
  linarith only [hn, (by positivity : 0 ≤ 2*L.A*L.A*(μ⁻¹)^2)]

theorem clips (hab : ∀ᵐ x ∂ν, L.val lo x ≤ L.val hi x) (hm : 0 < μ) :
    B.Clips (boxOf ν (L.val lo) (L.val hi)) μ
      (L.val (clamp lo hi 0)) (L.allowance lo hi μ) := by
  have ha := L.nonneg
  refine ⟨by unfold allowance; positivity,fun g => ?_⟩
  have ht : L.trace (clamp lo hi (L.form ((-μ⁻¹) • g)) - clamp lo hi 0) = 0 := by
    rw [map_sub,L.clamp_trace,sub_self]
  obtain ⟨d,hd,h⟩ := L.ker _ ht
  refine ⟨d,h.trans (L.budget lo hi μ g),?_⟩
  rw [← L.image,hd,map_sub,add_comm,sub_add_cancel]
  exact ⟨L.feasible hab μ g,fun _ hv => L.optimal hm g hv⟩

#print axioms clips

end LatticeData

end NonLocalLib.Application.I6.Graded
