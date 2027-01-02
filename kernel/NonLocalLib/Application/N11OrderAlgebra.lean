module

public import NonLocalLib.Application.N11TrialMass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — collecting mesh-independent constants in the reverse estimates

Only the packing bound, plateau size and a bound on the global diameter
ratio enter these rearrangements.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Triangulation

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {d : ℕ} {t hmin h Q N P S V U M B G X K e : ℝ}

theorem count_power (ht : 0 < t) (hs : t < d) (hn : 0 < N) (hl : 0 < hmin)
    (hb : 0 < B) (hc : N * (B*hmin^d) ≤ V) :
    N^(t/d) * hmin^t ≤ (V/B)^(t/d) := by
  have hd := ht.trans hs
  have he : N*hmin^d ≤ V/B := by
    rw [le_div_iff₀ hb]
    rwa [mul_assoc,mul_comm _ B]
  have hg := rpow_le_rpow (by positivity) he (by positivity : 0 ≤ t/d)
  rw [mul_rpow hn.le (by positivity),← rpow_natCast_mul hl.le,
    show (d:ℝ)*(t/d)=t by field_simp] at hg
  exact hg

theorem diameter_test (hl : 0 < hmin) (hx : 0 < h) (hq : h ≤ Q*hmin)
    (hS : 0 < S) (hG : 0 < G) (hM : 0 < M) (hU : 0 < U) (hk : 0 ≤ K)
    (hn : 0 ≤ X) (hm : P ≤ S*h^d*X)
    (htest : G*hmin^((d:ℝ)-t)*X ≤ M * (K*e)) (he : e ≤ U) :
    G*P/(S*Q^d*M*U) ≤ K * hmin^t := by
  have hQ : 0 < Q := pos_of_mul_pos_left (hx.trans_le hq) hl.le
  have h₁ : G*P ≤ G*(S*(Q*hmin)^d*X) := by
    apply mul_le_mul_of_nonneg_left _ hG.le
    exact hm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hq d) hS.le) hn)
  have h₂ := htest.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hk) hM.le)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ S*Q^d*hmin^t)
  rw [div_le_iff₀ (by positivity : 0 < S*Q^d*M*U)]
  refine h₁.trans (le_trans (le_of_eq ?_) (h₃.trans_eq ?_))
  · rw [mul_pow,rpow_sub hl,rpow_natCast]
    field_simp
  ring

theorem count_test (hl : 0 < hmin) (hw : 0 < V) (hP : 0 < P)
    (hv : N^(t/d)*hmin^t ≤ V) (hp : P ≤ K*hmin^t) :
    P/V*N^(t/d) ≤ K := by
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hl t)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hv (div_pos hP hw).le).trans
    ((div_mul_cancel₀ P hw.ne').le.trans hp)

#print axioms count_power
#print axioms diameter_test
#print axioms count_test

end NonLocalLib.Application.N11.Critical.Triangulation
