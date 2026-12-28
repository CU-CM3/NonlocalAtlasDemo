module

public import NonLocalLib.Application.E7FifthFrontKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · The pressure cost after spatial scaling

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–25.
For small orders the outer integral is dimension-dependent and
independent of the initial mass. In the full range we can instead
use any uniform mass bound and the pointwise height control.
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

def smallConstant (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (s c k : ℝ) :=
  pairCost c k * ∫ z : E, gain 2 (order E s) z + gain 1 (order E s-1) z

def largeBudget (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (s c k L ρ M : ℝ) :=
  ρ^(2-2*s)*pairCost c k*L*(∫ z : E, gain 2 (order E s) z) +
    ρ^(order E s)*(2*(k+c))*(2*M)

theorem order_cancel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hρ : 0 < ρ) (s : ℝ) :
    ρ^(order E s) * (ρ^finrank ℝ E)⁻¹ = ρ^(2-2*s) := by
  rw [← Real.rpow_natCast,← Real.rpow_neg hρ.le,← Real.rpow_add hρ]
  congr 1
  unfold order
  ring

theorem low_cost (hs : s ∈ Ioo (0:ℝ) (1/2)) (hc : 0 < c) (hk : 0 < k) (hL : 0 < L)
    (hρ : 0 < ρ) (hμ : μ ∈ Icc (0:ℝ) (u x)) (f : Front L H ρ u x G)
    (hi : Integrable (pressureTerm s c k μ u x G)) :
    (∫ y, pressureTerm s c k μ u x G y) ≤ ρ^(2-2*s)*smallConstant E s c k*L*H := by
  let α := order E s
  have hα : (finrank ℝ E:ℝ) < α-1 := by unfold α order; linarith [hs.2]
  have hα' : α < (finrank ℝ E:ℝ)+2 := by unfold α order; linarith [hs.1]
  have h₁ : Integrable (gain 2 α : E → ℝ) := gain_int volume (by linarith only [hα]) hα'
  have h₂ : Integrable (gain 1 (α-1) : E → ℝ) := gain_int volume hα (by linarith only [hα'])
  let F := fun z : E => gain 2 α z + gain 1 (α-1) z
  have hF : Integrable F := h₁.add h₂
  have h := (hF.comp_smul hρ.ne').const_mul (ρ^α*H*pairCost c k*L)
  refine (integral_mono hi h (fun y => low_radial hc hk hL hρ hμ f y s)).trans_eq ?_
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume F ρ (hR:=hρ.le),
    smul_eq_mul,← order_cancel E hρ s]
  unfold smallConstant F α
  ring

theorem high_cost (hs : s ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hk : 0 < k) (hL : 0 < L)
    (hρ : 0 < ρ) (hμ : μ ∈ Icc (0:ℝ) (u x)) (f : Front L H ρ u x G)
    (hu : Integrable u) (hm : (∫ x, u x) ≤ M)
    (hi : Integrable (pressureTerm s c k μ u x G)) :
    (∫ y, pressureTerm s c k μ u x G y) ≤ largeBudget E s c k L ρ M * H := by
  let α := order E s
  have hα : (finrank ℝ E:ℝ) < α := by unfold α order; linarith [hs.2]
  have hα' : α < (finrank ℝ E:ℝ)+2 := by unfold α order; linarith [hs.1]
  have hdim : 1 ≤ (finrank ℝ E:ℝ) := by exact_mod_cast finrank_pos (R:=ℝ) (M:=E)
  have h₁ := ((gain_int volume hα hα' : Integrable (gain 2 α : E → ℝ)).comp_smul
    hρ.ne').const_mul (ρ^α*H*pairCost c k*L)
  have h₂ : Integrable (fun y => ρ^α*H*(2*(k+c))*(u (x+y)+u (x-y))) :=
    ((hu.comp_add_left x).add (hu.comp_sub_left x)).const_mul (ρ^α*H*(2*(k+c)))
  refine (integral_mono hi (h₁.add h₂) (fun y => high_radial hc hk hL hρ hμ f y
    (hdim.trans hα.le))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (gain 2 α) ρ (hR:=hρ.le),smul_eq_mul,
    integral_add (hu.comp_add_left x) (hu.comp_sub_left x),integral_add_left_eq_self,
    integral_sub_left_eq_self,largeBudget,← order_cancel E hρ s]
  have hH := (f.nonneg x).trans f.height
  unfold α
  linarith only [mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ ρ^(order E s)*H*(2*(k+c)))]

#print axioms low_cost
#print axioms high_cost

end NonLocalLib.Application.E7Fifth
