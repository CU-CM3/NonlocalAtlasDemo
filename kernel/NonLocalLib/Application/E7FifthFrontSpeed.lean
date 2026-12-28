module

public import NonLocalLib.Application.E7FifthFrontSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Choosing a propagation speed

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–25.
A speed is chosen from the kernel bounds before any solution is
specified. The additional damping coefficient covers the regularizing
Laplacian uniformly when δ is smaller than the floor.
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

variable {R l : ℝ} {S : Set E} {W : ℝ → E → ℝ}

variable {v g p q h w H ρ σ ℓ m : ℝ} {G : E → ℝ}

def diffusionCost (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (L ρ : ℝ) :=
  2 * (finrank ℝ E:ℝ) * (4*L*ρ+2*L*ρ^2)

structure Advances (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (s c k L ρ M C : ℝ) : Prop where
  pos : 0 < C
  estimate : ∀ u : E → ℝ, ∀ x H G μ,
    μ ∈ Icc (0:ℝ) (u x) → Front L H ρ u x G →
    Integrable u → (∫ y, u y) ≤ M →
    Integrable (pressureTerm s c k μ u x G) →
    (∫ y, pressureTerm s c k μ u x G y) ≤ ρ*C*H

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem front_trace {J : Fin (finrank ℝ E) → ℝ}
    (hL : 0 < L) (hρ : 0 < ρ) (hv : 0 < u x) (f : Front L H ρ u x G)
    (hJ : Diagonal u x J) : (∑ i, J i) ≤ diffusionCost E L ρ := by
  let d := (4*L*ρ+2*L*ρ^2)/u x
  have he : d*u x = 4*L*ρ+2*L*ρ^2 := div_mul_cancel₀ _ hv.ne'
  have h : Contact d 1 u x G := by
    refine ⟨?_,?_,?_⟩
    · intro y
      rw [he]
      linarith only [f.grad y,mul_le_mul_of_nonneg_right f.ceiling
        (by positivity : 0 ≤ ρ*‖y‖),show 0 ≤ L*ρ^2*‖y‖ by positivity]
    · intro y _
      rw [he]
      linarith only [f.plus y,show 0 ≤ L*ρ*‖y‖^2 by positivity]
    intro y _
    rw [he]
    linarith only [f.minus y,show 0 ≤ L*ρ*‖y‖^2 by positivity]
  apply (trace_bound zero_lt_one h hJ).trans_eq
  rw [mul_assoc _ d,he]
  rfl

def frontConstant (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (s c k : ℝ) :=
  1 + |smallConstant E s c k|

theorem low_speed (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hs : s ∈ Ioo (0:ℝ) (1/2)) (hc : 0 < c) (hk : 0 < k)
    (hL : 0 < L) (hρ : 0 < ρ) (M : ℝ) :
    Advances E s c k L ρ M (frontConstant E s c k * L * ρ^(1-2*s)) := by
  refine ⟨by unfold frontConstant; positivity,?_⟩
  intro u x H G μ hμ f _ _ hi
  apply (low_cost hs hc hk hL hρ hμ f hi).trans
  have hH := (f.nonneg x).trans f.height
  have hc' : smallConstant E s c k ≤ frontConstant E s c k :=
    (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  apply le_trans (b:=ρ^(2-2*s)*frontConstant E s c k*L*H)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc' (by positivity)) hL.le) hH
  rw [show 2-2*s = 1+(1-2*s) by ring, Real.rpow_add hρ, Real.rpow_one]
  exact le_of_eq (by ring)

theorem general_speed (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hk : 0 < k)
    (hL : 0 < L) (hρ : 0 < ρ) (M : ℝ) :
    ∃ C, Advances E s c k L ρ M C := by
  let B := largeBudget E s c k L ρ M
  refine ⟨(1+|B|)/ρ,by positivity,?_⟩
  intro u x H G μ hμ f hu hM hi
  apply (high_cost hs hc hk hL hρ hμ f hu hM hi).trans
  rw [mul_div_cancel₀ _ hρ.ne']
  exact mul_le_mul_of_nonneg_right ((le_abs_self B).trans
    (le_add_of_nonneg_left zero_le_one)) ((f.nonneg x).trans f.height)

#print axioms front_trace
#print axioms low_speed
#print axioms general_speed

end NonLocalLib.Application.E7Fifth
