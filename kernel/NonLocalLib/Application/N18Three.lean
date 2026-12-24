module

public import NonLocalLib.Application.N18Nodes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass scalar quadrature guarantees through the two resolvents. -/

@[expose] public section
noncomputable section
open Real Set NonLocalLib.Kernel.Resolvent
namespace NonLocalLib.Application.N18Bounds.Quadrature
open NonLocalLib.Application.N18

def rectangleBound (N : ℕ) (β μ R₁ R₂ : ℝ) :=
  (2+R₁*π)/(2*N*β) + μ*(2+R₂*π)/(2*N*(1-β))
def gaussianBound (N r : ℕ) (β μ C : ℝ) :=
  C * (1/(2*β) + μ/(2*(1-β))) / (N:ℝ)^(2*r)
def sincBound (N : ℕ) (β μ D : ℝ) :=
  let l := k N
  D / (2*sinh (π^2/(4*l))) * exp (-(π^2)/(4*l)) +
    1/(2*β)*exp (-(2*β)/l) + μ/(2-2*β)*exp (-(2-2*β)/l)

variable {ι J E : Type*} [Fintype ι] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {v : OrthonormalBasis ι ℝ E} {μ : ι → ℝ}
  {R S : ℝ → E →L[ℝ] E} {T : E →L[ℝ] E} {β m B : ℝ}

/-- A scalar estimate, uniform over the inverse spectrum, before
normalization. The quadrature analysis is separate. -/
def Guarantee (q : Nodes J) (β m B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ a : ℝ, 0 < a → a ≤ m →
    |constant β * a^β - q.scalarRule a⁻¹| ≤ B

lemma lift_rule (d : Diagonal v μ β R S T) (hs : β ∈ Ioo (0:ℝ) 1)
    (hm : ∀ i, μ i ≤ m) {q : Nodes J} (hq : Guarantee q β m B) :
    ‖T - q.operator β R S‖ ≤ B / constant β := by
  have hc := constant_pos hs
  refine transfer v T _ μ (fun a => (constant β)⁻¹ * q.scalarRule a⁻¹) β _
    (div_nonneg hq.1 hc.le) d.power (fun i => q.action β _ R S _ (d.positive i)
      (fun t h => d.first i t h) (fun t h => d.second i t h)) ?_
  intro i

  rw [show (μ i)^β - (constant β)⁻¹ * q.scalarRule (μ i)⁻¹ =
    (constant β * (μ i)^β - q.scalarRule (μ i)⁻¹) / constant β by field_simp,
    abs_div, abs_of_pos hc]
  exact div_le_div_of_nonneg_right (hq.2 _ (d.positive i) (hm i)) hc.le

-- claim: N18-t3-5@2
/-- Theorem 3.5 with equation (37) governing the exponential nodes.
Given the scalar guarantees of the three rules, expand each weighted
operator sum on the basis and derive all three operator norm inequalities.
The inputs are scalar, with no matrix or dimension-dependent loss. -/
theorem three (d : Diagonal v μ β R S T) (hs : β ∈ Ioo (0:ℝ) 1)
    (hm : ∀ i, μ i ≤ m) {N M r : ℕ} (_hN : 0 < N) (_hr : 0 < r)
    (x y₀ : Fin N → ℝ) (hp : ∀ j, 0 < x j ∧ 0 < y₀ j)
    (g : Gaussian M N r) {R₁ R₂ C D : ℝ}
    (qr : Guarantee (rectangle β x y₀ hp) β m (rectangleBound N β m R₁ R₂))
    (qg : Guarantee g β m (gaussianBound N r β m C))
    (qe : Guarantee (exponential N β) β m (sincBound N β m D)) :
    ‖T - (rectangle β x y₀ hp).operator β R S‖ ≤ rectangleBound N β m R₁ R₂ / constant β ∧
    ‖T - g.operator β R S‖ ≤ gaussianBound N r β m C / constant β ∧
    ‖T - (exponential N β).operator β R S‖ ≤ sincBound N β m D / constant β ∧
    ∀ lam, (exponential N β).scalarRule lam =
      ∑ j : Fin (2*N+1), k N * exp (2*β*y N j) / (1+exp (2*y N j)*lam) :=
  ⟨lift_rule d hs hm qr,lift_rule d hs hm qg,lift_rule d hs hm qe,matching N β⟩

#print axioms three
end NonLocalLib.Application.N18Bounds.Quadrature
