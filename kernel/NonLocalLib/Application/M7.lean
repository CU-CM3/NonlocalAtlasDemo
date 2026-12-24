module

public import NonLocalLib.Kernel.Obstacle
public import NonLocalLib.Kernel.ACGrowth
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# M7 · Nonlocal Cahn–Hilliard dynamics with the double obstacle

Burkovska and Gunzburger, arXiv:2004.14379v2 (2021), pp. 14, 16, 20–21.
The obstacle inequality used here is the one with unconstrained box
tests, after the mass multiplier has been included in the chemical potential.
-/

public section
namespace NonLocalLib.Application.M7
open MeasureTheory Set NonLocalLib.Kernel NonLocalLib.Kernel.Obstacle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

-- claim: M7-result-4@1
/-- Equation (3.13). At zero gap the load is the chemical potential plus
the kernel convolution. For an integrable measurable load, derive the exact
three-case rule from the integral box inequality, including the freedom at zero.
Deriving the inequality from the mass-constrained problem is separate. -/
theorem discreteSign {g u : X → ℝ} (hg : Measurable g) (hi : Integrable g μ)
    (hu : Measurable u) (box : ∀ᵐ x ∂μ, u x ∈ Icc (-1 : ℝ) 1) (vi : Weak μ g u) :
    (∀ᵐ x ∂μ, (0 < g x → u x = 1) ∧ (g x < 0 → u x = -1) ∧
      (g x = 0 → u x ∈ Icc (-1 : ℝ) 1)) ∧
    (∀ r : ℝ, Selects 0 r ↔ r ∈ Icc (-1 : ℝ) 1) := by
  refine ⟨?_, at_zero⟩
  filter_upwards [(weak_iff hg hi hu box).mp vi] with x hx
  exact ⟨hx.2.1, hx.2.2, fun _ => hx.1⟩

#print axioms discreteSign

-- claim: M7-result-1@2
/-- Theorem 4.3, (4.10). With a null zero set on almost every time slice,
the weak box inequality forces pure phases for product-almost-every point.
Joint measurability, the slice inequalities and their L¹ bounds are inputs.
This does not assert a jump across any prescribed surface. -/
theorem sharpSeparation {Time : Type*} [MeasurableSpace Time] (ν : Measure Time)
    [SFinite μ] (u g : Time × X → ℝ) (hu : Measurable u) (hg : Measurable g)
    (slices : ∀ᵐ t ∂ν, Integrable (fun x => g (t, x)) μ ∧
      (∀ᵐ x ∂μ, u (t, x) ∈ Icc (-1 : ℝ) 1) ∧
      Weak μ (fun x => g (t, x)) (fun x => u (t, x)) ∧
      μ {x | g (t, x) = 0} = 0) :
    ∀ᵐ z ∂ν.prod μ, u z = -1 ∨ u z = 1 := by
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [slices] with t ht
    obtain ⟨hi, box, vi, zero⟩ := ht
    have m : Measurable (fun x : X => (t, x)) :=
      measurable_const.prodMk measurable_id
    have sel := (weak_iff (hg.comp m) hi (hu.comp m) box).mp vi
    have hn : ∀ᵐ x ∂μ, g (t, x) ≠ 0 := ae_iff.mpr (by simpa using zero)
    filter_upwards [sel, hn] with x hx he
    exact Obstacle.pure hx he
  · exact (measurableSet_eq_fun hu measurable_const).union
      (measurableSet_eq_fun hu measurable_const)

#print axioms sharpSeparation

variable {E : Type*} [NormedAddCommGroup E]

-- claim: M7-result-3@1
/-- Theorem 3.5 and Corollary 3.1, H2 branch. Cross-test two variational
inequalities with the same load. The lower bound uses the inverse Laplacian
norm D, convolution constant C, and the extended L² length L. Assume the
exterior estimate L² ≤ Q ‖·‖², with Q = 1 regionally or 1 + C_P⁴ C_γ².
The product form of the time restriction also works when C vanishes. -/
theorem uniqueStep [NormedSpace ℝ E] (K : Set E) (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (f : E →ₗ[ℝ] ℝ) {τ ξ Q C : ℝ} (ht : 0 < τ) (hξ : 0 < ξ)
    (hq : 0 < Q) (small : τ * C ^ 2 * Q < 4 * ξ)
    (D L : E → ℝ) (u v : E) (hu : u ∈ K) (hv : v ∈ K)
    (vu : ∀ z ∈ K, f (z - u) ≤ A u (z - u)) (vv : ∀ z ∈ K, f (z - v) ≤ A v (z - v))
    (exterior : L (u - v) ^ 2 ≤ Q * ‖u - v‖ ^ 2)
    (lower : D (u - v) ^ 2 / τ + ξ * ‖u - v‖ ^ 2 -
      C * D (u - v) * L (u - v) ≤ A (u - v) (u - v)) : u = v := by
  have test : A (u - v) (u - v) ≤ 0 := by
    have u1 := vu _ hv
    have v1 := vv _ hu
    rw [← neg_sub u v, map_neg, map_neg] at u1
    rw [map_sub A, LinearMap.sub_apply]
    linarith only [u1, v1]
  let d := D (u - v)
  let m := L (u - v)
  have data : d ^ 2 + τ * ξ * ‖u - v‖ ^ 2 ≤ τ * C * d * m := by
    have e := mul_le_mul_of_nonneg_left (lower.trans test) ht.le
    field_simp at e
    dsimp [d, m]
    linarith only [e]
  have mixed : 1 * d ^ 2 + (τ * ξ / Q) * m ^ 2 ≤ (τ * C) * d * m := by
    apply le_trans _ data
    rw [one_mul, add_le_add_iff_left, div_mul_eq_mul_div, div_le_iff₀ hq]
    dsimp [m]
    nlinarith only [mul_le_mul_of_nonneg_left exterior (mul_pos ht hξ).le]
  have size : (τ * C) ^ 2 < 4 * 1 * (τ * ξ / Q) := by
    rw [← mul_div_assoc, lt_div_iff₀ hq]
    nlinarith only [mul_lt_mul_of_pos_left small ht]
  have vanish := Obstacle.gap zero_lt_one size mixed
  rw [vanish, mul_zero] at data
  by_contra ne
  exact (not_lt_of_ge data) (add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos (mul_pos ht hξ) (sq_pos_of_pos (norm_sub_pos_iff.mpr ne))))

#print axioms uniqueStep

-- claim: M7-result-6@2
/-- Equation (4.5). Under a *uniform* positive gap and absolute continuity
of the squared dual distance, integrate the almost everywhere mixed estimate.
The constant C includes the exterior extension bound. The derivation of the
mixed estimate and the energy chain rule for the PDE remain to be supplied. -/
theorem continuousDependence {T ξ C : ℝ} (ht : 0 ≤ T) (hξ : 0 < ξ)
    (u v : ℝ → E) (L : ℝ → ℝ)
    (ac : AbsolutelyContinuousOnInterval (fun t => ‖u t - v t‖ ^ 2) 0 T)
    (balance : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      deriv (fun s => ‖u s - v s‖ ^ 2) t / 2 + ξ * L t ^ 2 ≤ C * L t * ‖u t - v t‖) :
    ‖u T - v T‖ ^ 2 ≤ Real.exp (C ^ 2 / (2 * ξ) * T) * ‖u 0 - v 0‖ ^ 2 ∧
    (u 0 = v 0 → u T = v T) := by
  have bound := ACGrowth.gronwall (k := C ^ 2 / (2 * ξ)) ht ac
    (balance.mono (fun _ h => ACGrowth.mixed hξ h))
  refine ⟨bound, fun he => ?_⟩
  rw [he, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at bound
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm bound (sq_nonneg _))))

#print axioms continuousDependence

end NonLocalLib.Application.M7
