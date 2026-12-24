module

public import NonLocalLib.Kernel.Stability
public import NonLocalLib.Kernel.Symbol
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
/-! Leng–Tian–Trask–Foster, arXiv:2001.00649v2, §§2,4,5.
    Abstract energy, symbol and error arguments. Uniform constants, moments,
    interpolation and residual estimates for the specified RK space remain inputs.
    Stability and consistency are separate. Only the quasi-discrete
    quadrature branch uses a fixed ratio. -/
namespace NonLocalLib.Application.S12
open Real NonLocalLib.Kernel.Stability

-- claim: S12-T2.1@1
/-- Nonnegative dilatational energy preserves the lower bound of the bond term.
    This step uses the sign of λ - μ, and does not establish the bond Poincaré bound. -/
theorem lameLowerBound {μ lam bond dil c n : ℝ}
    (hμ : 0 < μ) (hlam : μ ≤ lam) (hd : 0 ≤ dil) (hc : 0 < c) (hb : c * n ^ 2 ≤ bond) :
    0 < μ * c ∧ μ * c * n ^ 2 ≤ μ * bond + (lam - μ) * dil :=
  ⟨mul_pos hμ hc, coercive_add hμ.le (sub_nonneg.mpr hlam) hd hb⟩
#print axioms lameLowerBound

-- claim: S12-T4.1@2
/-- Transfer a Galerkin energy bound to a collocation residual by comparison
    and duality. n measures the reconstructed displacement, r the sampled load.
    The symbol comparison, grid norm equivalence and uniform constants
    in the paper require separate proofs. -/
theorem collocationStability {g p c k n r : ℝ}
    (hn : 0 ≤ n) (hr : 0 ≤ r) (hk : 0 < k) (hc : 0 < c)
    (galerkin : c * n ^ 2 ≤ g) (compare : g ≤ k * p) (dual : p ≤ n * r) :
    0 < c / k ∧ (c / k) * n ≤ r :=
  ⟨div_pos hc hk, from_pairing hn hr hk galerkin compare dual⟩
#print axioms collocationStability

variable {V X Y : Type*} [NormedAddCommGroup V] [NormedAddCommGroup X] [NormedAddCommGroup Y]

-- claim: S12-T4.8@2
/-- Same load, fixed horizon. Pass the interpolation and consistency rates to the solution. -/
theorem fixedHorizon (R : V →+ X) (A : V →+ Y) (u : X) (p z : V) (f : Y)
    {c I J h : ℝ} (hc : 0 < c) (stable : ∀ w, c * ‖R w‖ ≤ ‖A w‖)
    (solve : A z = f) (interp : ‖u - R p‖ ≤ I * h ^ 2)
    (consistent : ‖A p - f‖ ≤ J * h ^ 2) :
    ‖u - R z‖ ≤ (I + J / c) * h ^ 2 := by
  refine (reconstruction R A u p z f hc stable solve interp consistent).trans_eq ?_
  ring
#print axioms fixedHorizon

-- claim: S12-T4.10@2
/-- Split the defect at the nonlocal load g before taking the two-parameter limit.
    No ratio restriction on h and δ. Both the discrete error and the
    localization error require uniform bounds. -/
theorem localRate (R : V →+ X) (A : V →+ Y) (u : X) (p z : V) (f g : Y)
    {c I J h δ : ℝ} (hc : 0 < c) (hI : 0 ≤ I) (stable : ∀ w, c * ‖R w‖ ≤ ‖A w‖)
    (solve : A z = f) (interp : ‖u - R p‖ ≤ I * h ^ 2)
    (grid : ‖A p - g‖ ≤ J * h ^ 2) (model : ‖g - f‖ ≤ J * δ ^ 2) :
    ‖u - R z‖ ≤ (I + J / c) * (h ^ 2 + δ ^ 2) := by
  refine (two_scales R A u p z f g hc stable solve interp grid model).trans ?_
  nlinarith only [mul_nonneg hI (sq_nonneg δ)]
#print axioms localRate

-- claim: S12-T5.1@2
/-- Strict positivity of a directional symbol at a fixed frequency.
    A single active node must have a nonzero projection and a non-resonant phase.
    A uniform lower bound over the entire frequency domain remains open. -/
theorem nonresonantSymbol {ι : Type*} (s : Finset ι) (w phase proj : ι → ℝ)
    (positive : ∀ i ∈ s, 0 < w i)
    (active : ∃ i ∈ s, cos (phase i) < 1 ∧ proj i ≠ 0) :
    0 < ∑ i ∈ s, w i * (1 - cos (phase i)) * proj i ^ 2 := by
  exact NonLocalLib.Kernel.Symbol.directional_pos s w phase proj positive active
#print axioms nonresonantSymbol

-- claim: S12-T5.1@2
/-- A lower bound at once for a whole frequency set if a subset of the
stencil remains in the principal phase interval and controls the second
moment. These are sufficient extra conditions, not consequences of positivity. -/
theorem principalStencil {ι Ω : Type*} {t s : Finset ι} (ht : t ⊆ s)
    (w : ι → ℝ) (phase proj : Ω → ι → ℝ) (m : Ω → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ ξ, ∀ i ∈ t, |phase ξ i| ≤ π)
    (hm : ∀ ξ, m ξ ≤ ∑ i ∈ t, w i * phase ξ i ^ 2 * proj ξ i ^ 2) (ξ : Ω) :
    2 / π ^ 2 * m ξ ≤ ∑ i ∈ s, w i * (1 - cos (phase ξ i)) * proj ξ i ^ 2 :=
  (mul_le_mul_of_nonneg_left (hm ξ) (by positivity)).trans
    (NonLocalLib.Kernel.Symbol.directional_lower ht w (phase ξ) (proj ξ) hw (hp ξ))
#print axioms principalStencil

-- claim: S12-T5.6@2
/-- Quasi-discrete branch, δ = M h. Constants may depend on M and the node family.
    Check the normalized stencil moments, non-resonance, smooth extension
    and compatibility of the load separately. -/
theorem quadratureRate (R : V →+ X) (A : V →+ Y) (u : X) (p z : V) (f : Y)
    {c I J M h : ℝ} (hc : 0 < c) (hI : 0 ≤ I) (hM : 0 < M) (hh : 0 < h)
    (stable : ∀ w, c * ‖R w‖ ≤ ‖A w‖) (solve : A z = f)
    (interp : ‖u - R p‖ ≤ I * h ^ 2)
    (defect : ∀ δ : ℝ, 0 < δ → δ = M * h → ‖A p - f‖ ≤ J * (h ^ 2 + δ ^ 2)) :
    ‖u - R z‖ ≤ (I + J / c) * (1 + M ^ 2) * h ^ 2 := by
  have hres := defect _ (mul_pos hM hh) rfl
  have hi : ‖u - R p‖ ≤ I * (h ^ 2 + (M * h) ^ 2) :=
    interp.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hI)
  refine (reconstruction R A u p z f hc stable solve hi hres).trans_eq ?_
  ring
#print axioms quadratureRate

end NonLocalLib.Application.S12
