module

public import NonLocalLib.Application.E7FifthRepresentative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Exponential barriers for the constructed solutions

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–20.
Theorems 4.2 and 4.4 refer to the solutions constructed by regularization.
Here that scope is explicit in FromRegularized. The proof uses (3.15)
in the far integral, so the speed works on all finite intervals even
for s ≥ 1/2. The Riesz constants c and k are c₁/2 and c₂ in (4.12)
and (4.14), fixed by dimension and order. This does not prove existence
of approximants or that arbitrary distributional solutions are limits.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

theorem classical (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hk : 0 < k) (ha : 0 < a)
    (hA : 0 < A) (hC : Speed E s c k a A L C) (hU : Smooth s c k δ 0 L U)
    (h₀ : ∀ z, U 0 z ≤ A * exp (-a*‖z‖)) (ht : 0 ≤ t) (x : E) :
    U t x ≤ A * exp (C*t - a*‖x‖) := by
  let F := fun η : ℝ => exp (C*t) * (A * exp (-a*‖x‖) + η*(1+‖x‖^2))
  have hF : Continuous F := by unfold F; fun_prop
  have h : U t x ≤ F 0 := by
    refine ge_of_tendsto (hF.continuousAt.continuousWithinAt (s:=Ioi 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact comparison hs hc hk ha hA (by linarith only [hA]) hη
      (show 0 < η from hη).le hC hU h₀ ht x
  apply h.trans_eq
  unfold F
  rw [sub_eq_add_neg,exp_add,neg_mul]
  ring

theorem tail (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hk : 0 < k) (ha : 0 < a)
    (hA : 0 < A) (hC : Speed E s c k a A L C) (hU : FromRegularized s c k L U)
    (h₀ : ∀ z, U 0 z ≤ A * exp (-a*‖z‖)) (ht : 0 < t) (x : E) :
    precise (U t) x ≤ A * exp (C*t - a*‖x‖) := by
  exact precise_le (g:=fun z => A * exp (C*t - a*‖z‖))
    (exponential_ae hs hc hk ha hA hC hU h₀ ht) (by fun_prop) (by intro; positivity) x

-- claim: E7-t4-2@1
/-- Theorem 4.2, (4.6). One speed, independent of the final time and
the solution. The same representative works for every majorant. -/
theorem theorem42 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hs : s ∈ Ioo (0:ℝ) (1/2)) (hc : 0 < c) (hk : 0 < k)
    (ha : 0 < a) (hA : 0 < A) (L : ℝ) :
    ∃ C > (0:ℝ), ∀ U : ℝ → E → ℝ, FromRegularized s c k L U →
      (∀ z, U 0 z ≤ A * exp (-a*‖z‖)) → ∀ t > 0,
      precise (U t) =ᵐ[volume] U t ∧
      ∀ x, precise (U t) x ≤ A * exp (C*t - a*‖x‖) := by
  obtain ⟨C,hC⟩ := speed E hc hk ha s A L
  exact ⟨C,hC.pos,fun _ hU h₀ _ ht => ⟨precise_ae _,tail
    ⟨hs.1,hs.2.trans (by norm_num)⟩ hc hk ha hA hC hU h₀ ht⟩⟩

-- claim: E7-t4-4@1
/-- Theorem 4.4, (4.16). Both the local constant-speed and the global
increasing-speed assertion. In the Riesz setting of (3.1) this range
has n ≥ 2. The kernel estimates themselves work in any positive dimension. -/
theorem theorem44 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hs : s ∈ Ico (1/2:ℝ) 1) (hc : 0 < c) (hk : 0 < k)
    (ha : 0 < a) (hA : 0 < A) (L : ℝ) :
    ∃ C > (0:ℝ), ∃ D : ℝ → ℝ, StrictMono D ∧ (∀ t ≥ 0, 0 < D t) ∧
      ∀ U : ℝ → E → ℝ, FromRegularized s c k L U →
      (∀ z, U 0 z ≤ A * exp (-a*‖z‖)) → ∀ t > 0,
      precise (U t) =ᵐ[volume] U t ∧ ∀ x,
        precise (U t) x ≤ A * exp (C*t - a*‖x‖) ∧
        precise (U t) x ≤ A * exp (D t*t - a*‖x‖) := by
  obtain ⟨C,hC⟩ := speed E hc hk ha s A L
  refine ⟨C,hC.pos,fun t => t+C,strictMono_id.add_const _,
    fun _ ht => add_pos_of_nonneg_of_pos ht hC.pos,?_⟩
  intro U hU h₀ t ht
  refine ⟨precise_ae _,fun x => ?_⟩
  have h := tail ⟨lt_of_lt_of_le (by norm_num) hs.1,hs.2⟩ hc hk ha hA hC hU h₀ ht x
  exact ⟨h,h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith only [sq_nonneg t])) hA.le)⟩

#print axioms classical
#print axioms theorem42
#print axioms theorem44

end NonLocalLib.Application.E7Fifth
