module

public import NonLocalLib.Application.S14
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S14 · projection energy in the two kernel regimes

The scalar entries Q, H and K are respectively the squared flux
error and the two residual pairings integrated against s² γ(s).
All three enter (4.14) with the factor two. The Grönwall prefactor
is displayed so that no dependence on a kernel is hidden.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S14.Projection
open NonLocalLib.Kernel Set Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Balance (T : ℝ) (e : ℝ → E) (Q H K : ℝ → ℝ) : Prop where
  projected : e 0 = 0
  trajectory : ContinuousOn e (Icc 0 T)
  flux : ∀ t ∈ Ioo 0 T, 0 ≤ Q t
  energy : ∀ t ∈ Ioo 0 T, ∃ v, HasDerivAt e v t ∧
    inner ℝ (e t) v = -2*Q t + 2*H t + 2*K t

variable {T C P r h : ℝ} {e : ℝ → E} {Q H K : ℝ → ℝ}

def factor (T C P : ℝ) := P + √(4*C*exp (2*T))

theorem estimate (ht : 0 ≤ T) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (b : Balance T e Q H K)
    (hH : ∀ t ∈ Ioo 0 T, H t ≤ C*r^2 + Q t/2)
    (hK : ∀ t ∈ Ioo 0 T, K t ≤ C*r^2 + ‖e t‖^2/2)
    (a : E) (ha : ‖a‖ ≤ P*r) : ‖a+e T‖ ≤ factor T C P * r := by
  have d : ‖e T‖^2 + 4*C*r^2 ≤ (‖e 0‖^2 + 4*C*r^2) * exp (2*T) :=
    Evolution.integratingFactor ht (fun t => ‖e t‖^2 + 4*C*r^2) (fun t => 2*t)
      ((b.trajectory.norm.pow 2).add continuousOn_const)
      (continuousOn_const.mul continuousOn_id) (mul_zero _) (by
        intro t h
        obtain ⟨v,hv,eq⟩ := b.energy t h
        refine ⟨_,2,hv.norm_sq.add_const _,?_,?_⟩
        · simpa using (hasDerivAt_id' t).const_mul 2
        · linarith only [b.flux t h,hH t h,hK t h,eq])
  rw [b.projected,norm_zero] at d
  have u : ‖e T‖ ≤ √(4*C*exp (2*T)) * r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [d,mul_nonneg hC (sq_nonneg r)]
  unfold factor
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add ha u)

/-- Estimate a translation pairing by Cauchy and Young before
integration. The role of y can be played by either test error. -/
theorem young (x y : E) (s : ℝ) :
    s * inner ℝ x y ≤ ‖x‖^2/2 + s^2*‖y‖^2/2 := by
  have m := norm_sub_sq_real x (s • y)
  rw [real_inner_smul_right,norm_smul, mul_pow,Real.norm_eq_abs,sq_abs] at m
  linarith only [m,sq_nonneg ‖x-s • y‖]

-- claim: S14-result-2@1
/-- Theorem 4.1, fixed horizon. Under (4.14) and the two
integrated squared-translation bounds on p. 133 the projection
and discrete parts give order k+1 at time T. The constant C
in those bounds can depend on δ and γ. The mesh-specific
projection estimates remain separate inputs. -/
theorem fixed (ht : 0 ≤ T) (hh : 0 < h) (hC : 0 ≤ C) (k : ℕ)
    (b : Balance T e Q H K)
    (F G : ℝ → ℝ)
    (left : ∀ t ∈ Ioo 0 T, H t ≤ F t/2 + Q t/2 ∧ F t ≤ 2*C*h^(2*k+2))
    (right : ∀ t ∈ Ioo 0 T, K t ≤ G t + ‖e t‖^2/4 ∧ G t ≤ C*h^(2*k+2))
    (a : E) (ha : ‖a‖ ≤ P*h^(k+1)) :
    ‖a+e T‖ ≤ factor T C P * h^(k+1) := by
  have pow : (h^(k+1))^2 = h^(2*k+2) := by rw [← pow_mul]; ring_nf
  refine estimate ht (by positivity) hC b ?_ ?_ a ha
  · intro t i
    rw [pow]
    linarith only [(left t i).1,(left t i).2]
  · intro t i
    rw [pow]
    linarith only [(right t i).1,(right t i).2,sq_nonneg ‖e t‖]

def rate (k : ℕ) (h : ℝ) := if k = 0 then √h else h^k
def power (k : ℕ) := if k = 0 then 1 else 2*k

-- claim: S14-result-3@2
/-- Theorem 4.2, estimate (4.23). A single constant works for
every mesh and kernel satisfying the residual bounds with the
same C and P. The uniform-grid, degree-zero case gives √h,
and positive degree gives hᵏ. The analytic proofs of (4.21),
(4.22) and their degree-zero counterparts remain inputs. -/
theorem uniform (ht : 0 ≤ T) (hC : 0 ≤ C) (P : ℝ) :
    ∀ (h : ℝ) (k : ℕ) (e : ℝ → E) (Q H K : ℝ → ℝ) (a : E), 0 < h →
    Balance T e Q H K →
    (∀ t ∈ Ioo 0 T, H t ≤ C*h^(power k) + Q t/2) →
    (∀ t ∈ Ioo 0 T, K t ≤ C*h^(power k) + ‖e t‖^2/2) →
    ‖a‖ ≤ P*rate k h → ‖a+e T‖ ≤ factor T C P * rate k h := by
  intro h k e Q H K a hh b hH hK ha
  have hpow : rate k h ^ 2 = h^(power k) := by
    unfold rate power
    split
    · rw [Real.sq_sqrt hh.le,pow_one]
    · rw [←pow_mul,Nat.mul_comm]
  have hr : 0 ≤ rate k h := by unfold rate; split <;> positivity
  refine estimate ht hr hC b ?_ ?_ a ha
  · rw [hpow]
    exact hH
  · rw [hpow]
    exact hK

#print axioms fixed
#print axioms uniform
end NonLocalLib.Application.S14.Projection
