import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Leng–Tian–Trask–Foster, arXiv:2001.00649v2, §§2,4,5.
    Abstract energy, symbol and error arguments. Uniform constants, moments,
    interpolation and residual estimates for the specified RK space remain inputs.
    先分离稳定性和一致性。固定比例条件只用于准离散求积分支。 -/
namespace Nonlocal.S12
open Real

-- claim: S12-T2.1@1
/-- Nonnegative dilatational energy preserves the lower bound of the bond term.
    This step uses the sign of λ - μ, and does not establish the bond Poincaré bound. -/
theorem lameLowerBound {μ lam bond dil c n : ℝ}
    (hμ : 0 < μ) (hlam : μ ≤ lam) (hd : 0 ≤ dil) (hb : c * n ^ 2 ≤ bond) :
    μ * c * n ^ 2 ≤ μ * bond + (lam - μ) * dil := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hb hμ.le).trans
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hlam) hd))
#print axioms lameLowerBound

-- claim: S12-T4.1@1
/-- Transfer a Galerkin energy bound to a collocation residual by comparison
    and duality. n measures the reconstructed displacement, r the sampled load.
    原文的符号比较、网格范数等价与统一常数仍需证明。 -/
theorem collocationStability {g p c k n r : ℝ}
    (hn : 0 ≤ n) (hr : 0 ≤ r) (hk : 0 < k)
    (galerkin : c * n ^ 2 ≤ g) (compare : g ≤ k * p) (dual : p ≤ n * r) :
    (c / k) * n ≤ r := by
  rcases hn.eq_or_lt with h | h
  · simpa [← h] using hr
  rw [div_mul_eq_mul_div, div_le_iff₀ hk]
  apply le_of_mul_le_mul_right _ h
  nlinarith only [galerkin, compare, mul_le_mul_of_nonneg_left dual hk.le]
#print axioms collocationStability

variable {V X Y : Type*} [NormedAddCommGroup V] [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- V = trial coefficients, X = displacement space, Y = sampled right hand sides.
    R is reconstruction. A acts on coefficients, never on an arbitrary exact solution. -/
theorem reconstruction (R : V →+ X) (A : V →+ Y) (u : X) (p z : V) (f : Y)
    {c I J : ℝ} (hc : 0 < c) (stable : ∀ w, c * ‖R w‖ ≤ ‖A w‖)
    (solve : A z = f) (interp : ‖u - R p‖ ≤ I) (consistency : ‖A p - f‖ ≤ J) :
    ‖u - R z‖ ≤ I + J / c := by
  have h := stable (p - z)
  rw [map_sub, map_sub, solve] at h
  apply (norm_sub_le_norm_sub_add_norm_sub u (R p) (R z)).trans
  exact add_le_add interp ((le_div_iff₀ hc).mpr (by rw [mul_comm]; exact h.trans consistency))

-- claim: S12-T4.8@1
/-- Same load, fixed horizon. Pass the interpolation and consistency rates to the solution. -/
theorem fixedHorizon (R : V →+ X) (A : V →+ Y) (u : X) (p z : V) (f : Y)
    {c I J h : ℝ} (hc : 0 < c) (stable : ∀ w, c * ‖R w‖ ≤ ‖A w‖)
    (solve : A z = f) (interp : ‖u - R p‖ ≤ I * h ^ 2)
    (consistent : ‖A p - f‖ ≤ J * h ^ 2) :
    ‖u - R z‖ ≤ (I + J / c) * h ^ 2 := by
  refine (reconstruction R A u p z f hc stable solve interp consistent).trans_eq ?_
  ring
#print axioms fixedHorizon

-- claim: S12-T4.10@1
/-- Split the defect at the nonlocal load g before taking the two-parameter limit.
    不限制 h 和 δ 的比例。离散误差和局部化误差必须具有统一界。 -/
theorem localRate (R : V →+ X) (A : V →+ Y) (u : X) (p z : V) (f g : Y)
    {c I J h δ : ℝ} (hc : 0 < c) (hI : 0 ≤ I) (stable : ∀ w, c * ‖R w‖ ≤ ‖A w‖)
    (solve : A z = f) (interp : ‖u - R p‖ ≤ I * h ^ 2)
    (grid : ‖A p - g‖ ≤ J * h ^ 2) (model : ‖g - f‖ ≤ J * δ ^ 2) :
    ‖u - R z‖ ≤ (I + J / c) * (h ^ 2 + δ ^ 2) := by
  have defect := (norm_sub_le_norm_sub_add_norm_sub (A p) g f).trans (add_le_add grid model)
  refine (reconstruction R A u p z f hc stable solve interp defect).trans ?_
  rw [← mul_add, add_mul, div_mul_eq_mul_div]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg δ)) hI)
    (le_refl _)
#print axioms localRate

-- claim: S12-T5.1@1
/-- Strict positivity of a directional symbol at a fixed frequency.
    A single active node must have a nonzero projection and a non-resonant phase.
    只给逐频正性，尚无对整个频域一致的下界。 -/
theorem nonresonantSymbol {ι : Type*} (s : Finset ι) (w phase proj : ι → ℝ)
    (positive : ∀ i ∈ s, 0 < w i)
    (active : ∃ i ∈ s, cos (phase i) < 1 ∧ proj i ≠ 0) :
    0 < ∑ i ∈ s, w i * (1 - cos (phase i)) * proj i ^ 2 := by
  apply Finset.sum_pos'
  · intro i hi
    exact mul_nonneg (mul_nonneg (positive i hi).le (sub_nonneg.mpr (cos_le_one _)))
      (sq_nonneg _)
  · obtain ⟨i, hi, hphase, hp⟩ := active
    exact ⟨i, hi, mul_pos (mul_pos (positive i hi) (sub_pos.mpr hphase)) (sq_pos_of_ne_zero hp)⟩
#print axioms nonresonantSymbol

-- claim: S12-T5.6@1
/-- Quasi-discrete branch, δ = M h. Constants may depend on M and the node family.
    需另外验证归一化点族的矩、非共振、光滑延拓与同一载荷的相容性。 -/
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

end Nonlocal.S12
