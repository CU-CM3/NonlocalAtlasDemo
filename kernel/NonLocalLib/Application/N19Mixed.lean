module

public import NonLocalLib.Application.N19Vertical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The horizontal, mixed and pure vertical components of the Hessian.
Each horizontal projection is evaluated after differentiating the solution. -/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N19.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {b : HilbertBasis ℕ ℝ H}

open NonLocalLib.Kernel.Extension

variable {s k y β δ : ℝ} {e : ℕ → ℝ} {U : ℝ → H} {f : H}

def mixed (b : HilbertBasis ℕ ℝ H) (e : ℕ → ℝ) (s : ℝ) (U : ℝ → H)
    (n : ℕ) (y : ℝ) :=
  y^(1-2*s) * ((e n * ⟪b n,U y⟫)^2 + e n * ⟪b n,deriv U y⟫^2)

def sobolev (b : HilbertBasis ℕ ℝ H) (e : ℕ → ℝ) (r : ℝ) (f : H) :=
  ∑' n, e n^r * ⟪b n,f⟫^2

lemma integralMode (hs : s ∈ Ioo (0:ℝ) 1) (he : ∀ n, 0 < e n)
    (hu : Resolves b e s f U) (n : ℕ) :
    IntegrableOn (mixed b e s U n) (Ioi 0) ∧
    (∫ y in Ioi 0, mixed b e s U n y) = horizontal s e (coord b f) n := by
  let c := inverse s e (coord b f) n ^ 2 * e n
  have eq : mixed b e s U n =ᵐ[volume.restrict (Ioi 0)]
      fun y => c * density s (e n) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mixed,hu n t ht,(first hs he hu ht).2]
    dsimp only [c,inverse,coord,density]
    ring
  exact ⟨((energy hs (he n)).1.const_mul c).congr eq.symm,
    (integral_congr_ae eq).trans (integral_const_mul _ _)⟩

lemma mixed_total (hs : s ∈ Ioo (0:ℝ) 1) (he : ∀ n, 0 < e n)
    (hu : Resolves b e s f U) (hf : NonLocalLib.Kernel.Extension.Finite (1-s) e (coord b f)) :
    HasSum (fun n => ∫ y in Ioi 0, mixed b e s U n y) (constant s * sobolev b e (1-s) f) := by
  obtain ⟨sm,h⟩ := energy_sum hs he hf
  rw [show (fun n => ∫ y in Ioi 0, mixed b e s U n y) = horizontal s e (coord b f) from
    funext fun n => (integralMode hs he hu n).2]
  exact h ▸ sm.hasSum

lemma half_mode (hs : s ∈ Ioo (0:ℝ) 1) (he : ∀ n, 0 < e n)
    (hu : Resolves b e s f U) (half : s = 1/2) (n : ℕ) :
    ∀ᵐ y ∂volume.restrict (Ioi 0),
      ⟪b n,deriv (deriv U) y⟫^2 ≤ mixed b e s U n y := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h : ⟪b n,deriv (deriv U) t⟫ = e n * ⟪b n,U t⟫ := by
    rw [(second hs he hu ht).2,second_formula hs (he n) ht,
      show 2*s-1=0 by rw [half]; norm_num,zero_mul,zero_mul,sub_zero,hu n t ht]
    ring
  rw [h,mixed,show 1-2*s=0 by rw [half]; norm_num,Real.rpow_zero,one_mul]
  exact le_add_of_nonneg_right (mul_nonneg (he n).le (sq_nonneg _))

end NonLocalLib.Application.N19.Spectral
