module
public import NonLocalLib.Kernel.ShortBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An initial kinetic bound from a displacement virial
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Trajectory
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T h C R B M N : ℝ} {x v f df : ℝ → H} {P F G : ℝ → ℝ}

theorem young_pair (hh : 0 < h) (x v : H) (hx : ‖x‖ ≤ N) :
    |⟪v,x⟫| ≤ h/2 * (‖v‖^2/2) + N^2/h := by
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) v x)
    (le_trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) ?_)
  rw [← sub_le_iff_le_add',le_div_iff₀ hh]
  nlinarith [sq_nonneg (h*‖v‖-2*N)]

def kineticCeiling (h T M R N D : ℝ) :=
  let Y := 2*(D+T*R)
  (D + h/2 * (D+2*R) + 2*(N^2/h) + h*(2*Y + 6*R + M*Y)) / h

/-- K is kinetic energy, F is K net of the load pairing, G adds
the displacement-velocity pairing. The endpoint values of the latter
cost strictly less than the integrated kinetic lower bound. -/
theorem virial_bound {D : ℝ} {K : ℝ → ℝ}
    (hp : 0 < h) (hh : h ∈ Icc 0 T) (hM : 0 ≤ M) (hR : 0 ≤ R) (ht : h*M ≤ 1/2)
    (hF : AbsolutelyContinuousOnInterval F 0 T) (hG : AbsolutelyContinuousOnInterval G 0 T)
    (hn : ∀ t ∈ Icc 0 T, 0 ≤ P t)
    (hb : ∀ t ∈ Icc 0 T, P t + F t ≤ F 0 + D)
    (hf : ∀ t ∈ Icc 0 T, |K t - F t| ≤ R)
    (hg : ∀ t ∈ Icc 0 T, |G t - F t| ≤ h/2*K t + N^2/h)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), -(M * P t) - R ≤ deriv F t)
    (hd' : ∀ᵐ t ∂volume.restrict (Icc 0 T), 2*K t - M*P t - 2*R ≤ deriv G t) :
    K 0 ≤ kineticCeiling h T M R N D := by
  let Y := 2*(D+T*R)
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hh.1.trans hh.2⟩
  have hY := short_budget hh hM hR ht hF hn hb hd
  have hf₀ := abs_le.mp (hf 0 h0)
  have hu : K h ≤ K 0 + (D+2*R) := by linarith [abs_le.mp (hf h hh),hb h hh,hn h hh]
  have hl : h*(2*K 0 - (2*Y + 6*R + M*Y)) ≤ G h - G 0 := by
    apply ac_growth hG hh
    have hs : Icc 0 h ⊆ Icc 0 T := Icc_subset_Icc_right hh.2
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hd',
      ae_restrict_mem measurableSet_Icc] with t ht' hst
    have hlow : F 0 - Y ≤ F t := (hY t hst).2
    have hP : M*P t ≤ M*Y := mul_le_mul_of_nonneg_left (hY t hst).1 hM
    linarith [abs_le.mp (hf t (hs hst))]
  have hb' : G h - G 0 ≤ D + h*K 0 + h/2*(D+2*R) + 2*(N^2/h) := by
    have hu' := mul_le_mul_of_nonneg_left hu hp.le
    linarith [abs_le.mp (hg h hh),abs_le.mp (hg 0 h0),hb h hh,hn h hh]
  change K 0 ≤ (D + h/2 * (D+2*R) + 2*(N^2/h) + h*(2*Y+6*R+M*Y)) / h
  rw [le_div_iff₀ hp]
  linarith only [hl,hb']

#print axioms young_pair
#print axioms virial_bound

end NonLocalLib.Kernel.Trajectory
