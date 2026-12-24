module

public import NonLocalLib.Kernel.Barrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Comparison for nonlocal pressure

Caffarelli and Vázquez, Theorems 4.2 and 6.1, PDF pp. 13–17 and
26–27. The weak-solution passages and the pressure estimates are
separate analytic tasks. No comparison principle for arbitrary
solutions is assumed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7
open NonLocalLib.Kernel Real Barrier Contact Set

variable {X : Type*} [TopologicalSpace X] {K : Set X} {u : X → ℝ → ℝ}
    {r F : X → ℝ} {C T A δ P Q L : ℝ}

def profile (A : ℝ) (r : X → ℝ) (x : X) := A * exp (-r x)

-- claim: E7-t4-2@1
/-- Exponential comparison on a compact spatial cylinder in the
normalization a = L = 1. Use (4.8) with η = C and remove the
strict perturbation. At contact the inputs are the regularized
equation (4.9), radial derivative and Laplacian estimates, pressure
bounds P,Q, and a regularization parameter at most the contact value.
Deriving these bounds and passing to weak solutions are separate. -/
theorem exponential (hk : IsCompact K) (hc : Continuous (Function.uncurry u))
    (hr : Continuous r) (hA : 0 < A) (hd : 0 ≤ δ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (speed : δ + P + 2*Q < C) (initial : ∀ x ∈ K, u x 0 ≤ profile A r x)
    (pressure : ∀ ε : ℝ, 0 < ε → ∀ x ∈ K, ∀ t ∈ Ioc 0 T,
      At K (excess (profile A r) C ε u) x t →
      ∃ d l p q μ : ℝ, HasDerivAt (u x) d t ∧ 0 ≤ μ ∧ μ ≤ u x t ∧
        l ≤ wave (profile A r) C x t ∧ -P ≤ p ∧ q ≤ Q ∧
        d = δ*l - wave (profile A r) C x t * p + (u x t + μ)*q) :
    ∀ x ∈ K, ∀ t ∈ Icc 0 T, u x t ≤ A * exp (C*t-r x) := by
  have hf : Continuous (profile A r) := continuous_const.mul hr.neg.rexp
  have h : ∀ x ∈ K, ∀ t ∈ Icc 0 T, u x t ≤ wave (profile A r) C x t := by
    apply upper hk hc hf initial
    intro ε he x hx t ht first
    obtain ⟨d,l,p,q,μ,dt,h0,hμ,hl,hp,hq,eq⟩ := pressure ε he x hx t ht first
    have e : u x t = wave (fun y => profile A r y + ε) C x t :=
      (sub_eq_zero.mp first.1).symm
    have hw : 0 < wave (profile A r) C x t := by unfold wave profile; positivity
    have hu : wave (profile A r) C x t < u x t := by
      rw [e]
      exact mul_lt_mul_of_pos_right (lt_add_of_pos_right _ he) (exp_pos _)
    have hp' := mul_le_mul_of_nonneg_left hp hw.le
    have hq' := mul_le_mul_of_nonneg_left hq (add_nonneg (hw.trans hu).le h0)
    refine ⟨d,dt,?_⟩
    linarith only [eq,hp',hq',mul_le_mul_of_nonneg_left (hl.trans hu.le) hd,
      mul_le_mul_of_nonneg_left hu.le hP,mul_le_mul_of_nonneg_left hμ hQ,
      mul_lt_mul_of_pos_right speed (hw.trans hu)]
  intro x hx t ht
  apply (h x hx t ht).trans_eq
  rw [wave,profile,sub_eq_add_neg,exp_add]
  ring

#print axioms exponential

-- claim: E7-t6-1@1
/-- Persistence for a continuous approximant on a compact ball. A
positive initial bump is propagated up to T. At possible contacts
require a positive solution value, a nonnegative product of radial
derivatives and a lower pressure Laplacian bound. These inputs are
not inferred from equality at one point. Passing a uniform bound to
a weak solution requires an appropriate representative. -/
theorem persistence (hk : IsCompact K) (hc : Continuous (Function.uncurry u))
    (hf : Continuous F) (speed : L < C) (initial : ∀ x ∈ K, F x < u x 0)
    (pressure : ∀ x ∈ K, ∀ t ∈ Ioc 0 T, At K (margin u F C) x t →
      ∃ d a b q : ℝ, HasDerivAt (u x) d t ∧ 0 < u x t ∧ a ≤ 0 ∧ b ≤ 0 ∧
        -L ≤ q ∧ a*b + u x t*q ≤ d) :
    ∀ x ∈ K, 0 < F x → ∀ t ∈ Icc 0 T, 0 < u x t := by
  have h : ∀ x ∈ K, ∀ t ∈ Icc 0 T, wave F (-C) x t < u x t := by
    apply lower hk hc hf initial
    intro x hx t ht first
    obtain ⟨d,a,b,q,dt,hu,ha,hb,hq,hd⟩ := pressure x hx t ht first
    refine ⟨d,dt,?_⟩
    linarith only [mul_nonneg_of_nonpos_of_nonpos ha hb,hd,
      mul_lt_mul_of_pos_right speed hu,mul_le_mul_of_nonneg_left hq hu.le]
  exact fun x hx hx' t ht => (mul_pos hx' (exp_pos _)).trans (h x hx t ht)

#print axioms persistence

end NonLocalLib.Application.E7
