module

public import NonLocalLib.Kernel.SliceQuadrature
public import NonLocalLib.Kernel.SliceRemainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Distributional balance for a finite bond chain -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ} {L : ℝ}
variable (q : Test D)
variable (Y : Packet D f u M A B L a b ε) {K : ℝ}

theorem Packet.estimate (hd : D ⊆ Ioo A B) (hD : IsOpen D)
    (hu : Integrable (D.indicator u)) (hk : 0 < K)
    (hK : ∀ x ∈ Icc A (B+1), |q.φ x| ≤ K ∧ |q.d x| ≤ K)
    (hh : ∀ x, q.φ x ≠ 0 → Icc (x-Y.W.P.h) (x+Y.W.P.h) ⊆ D)
    {C : ℝ} (hc : ‖Y.W.P.vector Y.g‖^2 ≤ C) :
    |-(∫ x in D, u x*q.d x) - (⟪Y.W.P.vector Y.g,q.field⟫ + Y.jumps q)| ≤
      K*((2+(B+1-A))*ε) + K*ε*((B+1-A)+C) + ε*(L+ε)*K := by
  have h₁ := (interval_pair q Y.W.P hu hd hD.measurableSet Y.W.w hK).trans
    (mul_le_mul_of_nonneg_left Y.W.close hk.le)
  have hvol : 0 ≤ B+1-A := by linarith [Y.W.P.lt]
  have h₂ := (elastic_pair q Y.W.P Y.g hk hK).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left Y.W.small hk.le) (add_le_add le_rfl hc)
    (add_nonneg hvol (sq_nonneg _)) (mul_nonneg hk.le (Y.W.P.pos.le.trans Y.W.small)))
  have h₃ := Y.remainder q hk hK
  rw [← Y.W.parts q hd hh] at h₃
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

theorem balance (hd : D ⊆ Ioo A B) (hD : IsOpen D) (hu : Integrable (D.indicator u))
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (V : ∀ n, Packet D f u M A B L a b (e n))
    {C : ℝ} (hc : ∀ n, ‖(V n).W.P.vector (V n).g‖^2 ≤ C) :
    Tendsto (fun n => ⟪(V n).W.P.vector (V n).g,q.field⟫ + (V n).jumps q)
      atTop (𝓝 (-(∫ x in D, u x*q.d x))) := by
  obtain ⟨K,hk,hK⟩ := q.bound A B
  obtain ⟨δ,hδ,hq⟩ := q.margin hD
  have h₀ : Tendsto (fun n => K*((2+(B+1-A))*e n) + K*e n*((B+1-A)+C) + e n*(L+e n)*K)
      atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul,add_zero] using
      (((he.const_mul (2+(B+1-A))).const_mul K).add
        ((he.const_mul K).mul_const ((B+1-A)+C))).add ((he.mul (he.const_add L)).mul_const K)
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₀
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [he.eventually (gt_mem_nhds hδ)] with n hn
  rw [dist_comm,Real.dist_eq]
  exact (V n).estimate q hd hD hu hk hK
    (fun x hx => hq x hx _ ((V n).W.small.trans hn.le)) (hc n)

#print axioms Packet.estimate
#print axioms balance
end NonLocalLib.Kernel.SliceLimit
