module

public import NonLocalLib.Application.H7ContinueProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Spatial error between two L1 grids

Both estimates are uniform in the number of time steps, including
the first. The only approximation input is the stationary energy
estimate in Conforming.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Finset

variable {H E G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {S : H →L[ℝ] H} {ι : E →ₗᵢ[ℝ] H} {grad : H → G} {A : E →ₗ[ℝ] E}
  {P J : H →ₗ[ℝ] E} {C h α τ T β : ℝ} {n N : ℕ} {x Ax : H}
  {u dw : ℝ → H} {uh du : ℝ → E} {X Z : ℕ → H} {v : ℕ → E} {d : ℕ → ℝ}


def spaceK (α C : ℝ) := 42 * C^2 * (W α 0)^2 / Gamma (1-α)

theorem spaceK_nonneg (ha : 0 < α) (ha' : α < 1) (C : ℝ) :
    0 ≤ spaceK α C := by
  have hg := Gamma_pos_of_pos (sub_pos.mpr ha')
  have hw := pos_W ha ha' 0
  unfold spaceK
  positivity

variable [FiniteDimensional ℝ E] [CompleteSpace H]

theorem Conforming.smooth_grid (g : Conforming S ι grad A P J C h)
    (a : IdealGrid α β S x X Z) (s : Scheme α β n A v)
    (hx : S Ax = x) (hv : v 0 = J Ax) (hn : 0 < n) :
    ‖X n-ι (v n)‖ ≤ 43 * C^2 * h^2 * ‖Ax‖ := by
  have he : Envelope n (fun _ => ‖Ax‖) Z := ⟨fun _ _ _ => le_rfl,
    fun i _ => (a.smooth_load hx i).1,fun i _ => (a.smooth_load hx i).2⟩
  have hb := g.grid_bound a s hn he
  rw [sum_const,card_range,nsmul_eq_mul] at hb
  have hi : ‖P x-v 0‖ ≤ C^2 * h^2 * ‖Ax‖ := by
    rw [← hx,hv]
    exact g.defect_bound _
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ))).mp
  linarith only [hb,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n)]

theorem Conforming.rough_grid (g : Conforming S ι grad A P J C h)
    (a : IdealGrid α (factor α τ) S x X Z) (s : Scheme α (factor α τ) n A v)
    (hv : v 0 = P x) (hn : 0 < n) (hτ : 0 < τ) :
    ‖X n-ι (v n)‖ ≤ spaceK α C * (h^2 * (τ*n)^(-α)) * ‖x‖ := by
  let M := W α 0 / factor α τ
  let D := fun j : ℕ => M * (↑(j+1:ℕ):ℝ)^(-α) * ‖x‖
  have hm : 0 ≤ M := div_nonneg (pos_W a.order a.subunit _).le a.pos.le
  have he : Envelope n D Z := by
    refine ⟨?_,fun j _ => (a.rough_load j).1,fun j _ => (a.rough_load j).2⟩
    intro i j hij
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (by positivity : (0:ℝ) < ↑(i+1:ℕ))
        (by exact_mod_cast Nat.succ_le_succ hij : (↑(i+1:ℕ):ℝ) ≤ ↑(j+1:ℕ))
        (neg_nonpos.mpr a.order.le)) hm) (norm_nonneg x)
  have hb := g.grid_bound a s hn he
  rw [hv,sub_self,norm_zero,mul_zero,zero_add] at hb
  have hs (i : ℕ) (_ : i ∈ range n) : D i ≤ M * W α i * ‖x‖ := by
    unfold D
    rw [Nat.cast_succ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (lower_W a.order a.subunit i) hm) (norm_nonneg x)
  have ht := sum_le_sum hs
  conv_rhs at ht => rw [← sum_mul,← Finset.mul_sum,sum_W a.subunit]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ))).mp
  refine (hb.trans (mul_le_mul_of_nonneg_left ht (by positivity))).trans_eq ?_
  unfold spaceK M factor
  rw [rpow_neg (by positivity : 0 ≤ (n:ℝ)),
    rpow_neg (by positivity : 0 ≤ τ*(n:ℝ)),mul_rpow hτ.le (Nat.cast_nonneg _)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms Conforming.smooth_grid
#print axioms Conforming.rough_grid

end NonLocalLib.Application.H7Continue
