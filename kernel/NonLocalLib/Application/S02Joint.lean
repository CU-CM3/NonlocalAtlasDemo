module

public import NonLocalLib.Application.S02Decay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S02 · Two errors along arbitrary joint paths

The continuous solution satisfies the periodic local equation in
Fourier coordinates. The two discrete equations act on actual
trigonometric polynomials. The analytic estimate is derived from
a holomorphic periodic extension on either side of the equation.
-/

@[expose] public section
noncomputable section
open Set Real Filter Topology
open NonLocalLib.Kernel NonLocalLib.Kernel.Symbol

namespace NonLocalLib.Application.S02

attribute [local instance] period_pos

variable {ρ : ℝ → ℝ} {u f : Periodic}

def resolves (N : ℝ) (s : Finset ℤ) :=
  (0:ℤ) ∉ s ∧ ∀ n : ℤ, n ≠ 0 → |(n : ℝ)| ≤ N → n ∈ s

-- claim: S02-remark-2@1
/-- Remark 2. Physical period norm and exact Galerkin equations.
The first estimate assumes only a square-integrable mean-zero load.
A periodic holomorphic extension of u or f to a strip of positive
width yields the exponential estimate. The same fixed solution is
obtained for any joint sequence. -/
theorem jointEstimate (H : Normalized ρ) (hρ : AntitoneOn ρ (Ioc (0:ℝ) 1))
    (h : LocalBalance u f) :
    (∀ δ N : ℝ, 0 < δ → 0 < N → ∀ s : Finset ℤ, resolves N s →
      (∃ a b, finiteEquations ρ δ s (coeff f) a b) ∧
      (∀ a b, finiteEquations ρ δ s (coeff f) a b →
        physicalNorm (load s a - u) ≤ (δ ^ 2 / 2 + 1 / N ^ 2) * physicalNorm f)) ∧
    (∀ r F, Strip.Extension u r F ∨ Strip.Extension f r F →
      ∃ c B : ℝ, 0 < c ∧ 0 ≤ B ∧
      ∀ δ N : ℝ, 0 < δ → ∀ s : Finset ℤ, resolves N s →
      ∀ a b, finiteEquations ρ δ s (coeff f) a b →
        physicalNorm (load s a - u) ≤ δ ^ 2 / 2 * physicalNorm f + exp (-c * N) * B) ∧
    (∀ (d N : ℕ → ℝ) (s : ℕ → Finset ℤ) (a b : ℕ → ℤ → ℂ),
      Tendsto d atTop (𝓝 0) → (∀ i, 0 < d i) → Tendsto N atTop atTop →
      (∀ i, resolves (N i) (s i)) →
      (∀ i, finiteEquations ρ (d i) (s i) (coeff f) (a i) (b i)) →
      Tendsto (fun i => load (s i) (a i)) atTop (𝓝 u)) := by
  refine ⟨?_,?_,?_⟩
  · intro δ N hd hN s hs
    obtain ⟨ex,unique,_⟩ := finite_inverse H hρ hd s hs.1
    refine ⟨ex _,fun a b hab => ?_⟩
    rw [(unique _ _ _ hab).1,physicalNorm,physicalNorm,mul_left_comm (_+_)]
    exact mul_le_mul_of_nonneg_left (quadraticCutoff H hρ hd hs.1 h hN hs.2) (by positivity)
  · intro r F ext
    obtain ⟨c,B,hc,hB,rate⟩ := Strip.analyticRate h ext
    refine ⟨c,√(2 * π)*B,hc,by positivity,?_⟩
    intro δ N hd s hs a b hab
    obtain ⟨_,unique,loss⟩ := finite_inverse H hρ hd s hs.1
    rw [(unique _ _ _ hab).1]
    have tri := norm_sub_le_norm_sub_add_norm_sub
      (nonlocalSolution ρ δ s (coeff f)) (localSolution s (coeff f)) u
    apply le_trans (mul_le_mul_of_nonneg_left tri (Real.sqrt_nonneg _))
    rw [mul_add,mul_left_comm (exp _)]
    exact add_le_add (loss f) (mul_le_mul_of_nonneg_left (rate N s hs.1 hs.2) (by positivity))
  · intro d N s a b hd hp hN hs eq
    have conv := spectralPath H hρ h d N s hd (Eventually.of_forall hp) hN
      (Eventually.of_forall fun i => (hs i).1) (Eventually.of_forall fun i => (hs i).2)
    exact conv.congr' (Eventually.of_forall fun i =>
      ((finite_inverse H hρ (hp i) (s i) (hs i).1).2.1 _ _ _ (eq i)).1.symm)

#print axioms jointEstimate

end NonLocalLib.Application.S02
