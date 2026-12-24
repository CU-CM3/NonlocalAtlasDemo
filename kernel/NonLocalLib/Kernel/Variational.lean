module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variational solution operators and conforming approximation

The first estimates use only an equation and bounds in a normed space.
On a real Hilbert space, mathlib's Lax–Milgram equivalence supplies the
actual solution and its linear dependence on the data. A separate map
from the energy space to the pivot space keeps the two norms distinct.
-/

@[expose] public section

noncomputable section

open Filter Metric Topology
open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.Variational

variable {H E : Type*} [NormedAddCommGroup H] [NormedAddCommGroup E]

/-- Cancel a norm in an energy estimate, including the vanishing solution. -/
theorem norm_le_div_of_energy (u : H) {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (bound : c * ‖u‖ ^ 2 ≤ r * ‖u‖) : ‖u‖ ≤ r / c := by
  rcases (norm_nonneg u).eq_or_lt with hz | hp
  · rw [← hz]
    exact div_nonneg hr hc.le
  rw [sq, ← mul_assoc] at bound
  rw [le_div_iff₀ hc, mul_comm]
  exact le_of_mul_le_mul_right bound hp

section Cea

variable [NormedSpace ℝ H]

/-- Galerkin orthogonality gives a pointwise comparison with every conforming
competitor. No symmetry or existence theorem is used here. -/
theorem cea (a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (rhs : H → ℝ)
    (u uh : H) (W : Submodule ℝ H)
    (c₁ c₂ : ℝ) (pos₁ : 0 < c₁) (pos₂ : 0 < c₂)
    (coercive : ∀ x, c₁ * ‖x‖ ^ 2 ≤ a x x)
    (bounded : ∀ x y, |a x y| ≤ c₂ * ‖x‖ * ‖y‖)
    (exactEq : ∀ v, a u v = rhs v)
    (conforming : uh ∈ W)
    (discreteEq : ∀ v ∈ W, a uh v = rhs v)
    (v : H) (hv : v ∈ W) : ‖uh - u‖ ≤ c₂ / c₁ * ‖v - u‖ := by
  rw [norm_sub_rev, norm_sub_rev v]
  let e := u - uh
  have orth : a e (v - uh) = 0 := by
    dsimp [e]
    rw [map_sub a, LinearMap.sub_apply, exactEq,
      discreteEq _ (W.sub_mem hv conforming), sub_self]
  have gal : a e e = a e (u - v) := by
    calc
      _ = a e ((u - v) + (v - uh)) := by rw [sub_add_sub_cancel]
      _ = _ := by rw [map_add, orth, add_zero]
  by_cases zero : e = 0
  · change ‖e‖ ≤ _
    rw [zero, norm_zero]
    exact mul_nonneg (div_pos pos₂ pos₁).le (norm_nonneg _)
  have step : c₁ * ‖e‖ ≤ c₂ * ‖u - v‖ := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr zero)
    calc
      _ = c₁ * ‖e‖ ^ 2 := by ring
      _ ≤ a e e := coercive e
      _ = a e (u - v) := gal
      _ ≤ |a e (u - v)| := le_abs_self _
      _ ≤ c₂ * ‖e‖ * ‖u - v‖ := bounded _ _
      _ = _ := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ pos₁, mul_comm]
  exact step

/-- Céa's bound with the best approximation error and convergence along any
filter admitting strong conforming approximants. -/
theorem cea_converges {ι : Type*} {l : Filter ι} (a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (rhs : H → ℝ)
    (u : H) (uh : ι → H) (W : ι → Submodule ℝ H)
    (c₁ c₂ : ℝ) (pos₁ : 0 < c₁) (pos₂ : 0 < c₂)
    (coercive : ∀ x, c₁ * ‖x‖ ^ 2 ≤ a x x)
    (bounded : ∀ x y, |a x y| ≤ c₂ * ‖x‖ * ‖y‖)
    (exactEq : ∀ v, a u v = rhs v)
    (conforming : ∀ n, uh n ∈ W n)
    (discreteEq : ∀ n, ∀ v ∈ W n, a (uh n) v = rhs v)
    (approx : ∃ v : ι → H, (∀ n, v n ∈ W n) ∧ Tendsto v l (𝓝 u)) :
    (∀ n, ‖uh n - u‖ ≤ c₂ / c₁ * ⨅ v : W n, ‖(v : H) - u‖) ∧
      Tendsto uh l (𝓝 u) := by
  have estimate (n : ι) (v : H) (hv : v ∈ W n) : ‖uh n - u‖ ≤ c₂ / c₁ * ‖v - u‖ :=
    cea a rhs u (uh n) (W n) c₁ c₂ pos₁ pos₂ coercive bounded exactEq (conforming n)
      (discreteEq n) v hv
  constructor
  · intro n
    rw [mul_comm, ← div_le_iff₀ (div_pos pos₂ pos₁)]
    apply le_ciInf
    intro v
    rw [div_le_iff₀ (div_pos pos₂ pos₁), mul_comm]
    exact estimate n v v.property
  · obtain ⟨v, hv, lim⟩ := approx
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => estimate n (v n) (hv n))
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp lim).const_mul (c₂ / c₁)

end Cea

section Solve

variable [InnerProductSpace ℝ E] [CompleteSpace E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)

/-- Continuous solution operator on the dual of a real Hilbert space. -/
def solve : StrongDual ℝ E →L[ℝ] E :=
  hB.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The variational equation holds against every energy test. -/
theorem solve_apply (ℓ : StrongDual ℝ E) (v : E) : B (solve B hB ℓ) v = ℓ v := by
  rw [← hB.continuousLinearEquivOfBilin_apply]
  change ⟪hB.continuousLinearEquivOfBilin
    (hB.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ E).symm ℓ)), v⟫ = _
  rw [ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]

/-- Uniqueness in the energy space. The hypotheses may fail in an ambient
space containing a nontrivial nullspace. -/
theorem eq_solve (ℓ : StrongDual ℝ E) {u : E} (hu : ∀ v, B u v = ℓ v) :
    u = solve B hB ℓ := by
  apply hB.continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro v
  rw [hB.continuousLinearEquivOfBilin_apply, hB.continuousLinearEquivOfBilin_apply,
    solve_apply, hu]

include hB in
theorem existsUnique (ℓ : StrongDual ℝ E) : ∃! u, ∀ v, B u v = ℓ v :=
  ⟨solve B hB ℓ, solve_apply B hB ℓ, fun _ => eq_solve B hB ℓ⟩

/-- If the Hilbert norm is the energy norm and the form is its inner
product, the inverse map is an isometry from the dual. This stronger
identity is generally unavailable for a nonsymmetric form. -/
theorem energy_solution (energy : ∀ u v, B u v = ⟪u, v⟫) (ℓ : StrongDual ℝ E) :
    IsCoercive B ∧ ∃! u, (∀ v, B u v = ℓ v) ∧ ‖u‖ = ‖ℓ‖ := by
  have h : IsCoercive B := by
    refine ⟨1, zero_lt_one, fun v => ?_⟩
    rw [one_mul, energy, real_inner_self_eq_norm_sq, sq]
  refine ⟨h, solve B h ℓ, ⟨solve_apply B h ℓ, ?_⟩,
    fun u hu => eq_solve B h ℓ hu.1⟩
  have repr : InnerProductSpace.toDual ℝ E (solve B h ℓ) = ℓ := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, ← energy, solve_apply]
  calc
    ‖solve B h ℓ‖ = ‖InnerProductSpace.toDual ℝ E (solve B h ℓ)‖ :=
      ((InnerProductSpace.toDual ℝ E).norm_map _).symm
    _ = _ := by rw [repr]

/-- Coercivity controls the solution norm with the chosen constant. -/
theorem solve_norm_le (ℓ : StrongDual ℝ E) {c : ℝ} (hc : 0 < c)
    (coercive : ∀ v, c * ‖v‖ ^ 2 ≤ B v v) :
    ‖solve B hB ℓ‖ ≤ ‖ℓ‖ / c := by
  apply norm_le_div_of_energy _ hc (norm_nonneg _)
  refine (coercive _).trans ?_
  rw [solve_apply]
  exact (le_abs_self _).trans (ℓ.le_opNorm _)

/-- The dual residual bounds the error of any approximation in the energy norm. -/
theorem residual_bound (ℓ : StrongDual ℝ E) (v : E) {c : ℝ} (hc : 0 < c)
    (coercive : ∀ w, c * ‖w‖ ^ 2 ≤ B w w) :
    ‖v - solve B hB ℓ‖ ≤ ‖B v - ℓ‖ / c := by
  have exactV : v = solve B hB (B v) := eq_solve B hB _ (fun _ => rfl)
  calc
    _ = ‖solve B hB (B v - ℓ)‖ := by rw [map_sub, ← exactV]
    _ ≤ _ := solve_norm_le B hB _ hc coercive

omit [CompleteSpace E] in
include hB in
/-- Restriction by inclusion preserves the coercivity constant. -/
theorem coerciveOn (W : Submodule ℝ E) :
    IsCoercive (B.bilinearComp W.subtypeL W.subtypeL) := by
  obtain ⟨c, hc, h⟩ := hB
  exact ⟨c, hc, fun w => h w⟩

/-- Exact Galerkin solution in a complete trial subspace, including every
finite-dimensional conforming space. -/
def galerkin (W : Submodule ℝ E) [CompleteSpace W] (ℓ : StrongDual ℝ E) : W :=
  solve _ (coerciveOn B hB W) (ℓ.comp W.subtypeL)

omit [CompleteSpace E] in
theorem galerkin_apply (W : Submodule ℝ E) [CompleteSpace W] (ℓ : StrongDual ℝ E)
    (v : E) (hv : v ∈ W) : B (galerkin B hB W ℓ) v = ℓ v :=
  solve_apply _ (coerciveOn B hB W) (ℓ.comp W.subtypeL) ⟨v, hv⟩

/-- Quasi-optimality for the *constructed* Galerkin solution. -/
theorem galerkin_bound (W : Submodule ℝ E) [CompleteSpace W] (ℓ : StrongDual ℝ E)
    {c M : ℝ} (hc : 0 < c) (hM : 0 < M)
    (coercive : ∀ v, c * ‖v‖ ^ 2 ≤ B v v)
    (bounded : ∀ v w, |B v w| ≤ M * ‖v‖ * ‖w‖) :
    ‖(galerkin B hB W ℓ : E) - solve B hB ℓ‖ ≤
      M / c * infDist (solve B hB ℓ) (W : Set E) := by
  rw [infDist_eq_iInf, mul_comm, ← div_le_iff₀ (div_pos hM hc)]
  apply le_ciInf
  intro v
  rw [div_le_iff₀ (div_pos hM hc), mul_comm, dist_eq_norm, norm_sub_rev (solve B hB ℓ)]
  exact cea B.toLinearMap₁₂ ℓ _ _ W c M hc hM coercive bounded
    (solve_apply B hB ℓ) (galerkin B hB W ℓ).property (galerkin_apply B hB W ℓ) v v.property

/-- Infimal distance to the trial spaces is sufficient. There is no need to
choose a best approximant. -/
theorem galerkin_converges {ι : Type*} {l : Filter ι} (W : ι → Submodule ℝ E)
    [∀ i, CompleteSpace (W i)] (ℓ : StrongDual ℝ E) {c M : ℝ}
    (hc : 0 < c) (hM : 0 < M)
    (coercive : ∀ v, c * ‖v‖ ^ 2 ≤ B v v)
    (bounded : ∀ v w, |B v w| ≤ M * ‖v‖ * ‖w‖)
    (approx : Tendsto (fun i => infDist (solve B hB ℓ) (W i : Set E)) l (𝓝 0)) :
    Tendsto (fun i => (galerkin B hB (W i) ℓ : E)) l (𝓝 (solve B hB ℓ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun i => galerkin_bound B hB (W i) ℓ hc hM coercive bounded)
  simpa only [mul_zero] using approx.const_mul (M / c)

end Solve

section Truncation

variable [NormedSpace ℝ E]

private theorem quadratic_sub (A : E →L[ℝ] E →L[ℝ] ℝ)
    (symm : ∀ u v, A u v = A v u) (x y : E) (c : ℝ) :
    A (x - c • y) (x - c • y) = A x x - 2 * c * A x y + c ^ 2 * A y y := by
  simp only [map_sub, map_smul, smul_eq_mul]
  change (A x x - c * A y x) - c * (A x y - c * A y y) = _
  rw [symm y x]
  ring

/-- Compare a truncated Galerkin solution w to a competitor v in its trial
space. A is the full energy inner product. B and the missing tail A - B
are positive forms. Completing squares for both forms avoids assuming that
the tail converges uniformly over a moving family of solutions. -/
theorem truncation_bound (A B : E →L[ℝ] E →L[ℝ] ℝ)
    (symA : ∀ x y, A x y = A y x) (symB : ∀ x y, B x y = B y x)
    (energy : ∀ x, A x x = ‖x‖ ^ 2) (dom : ∀ x, B x x ≤ A x x)
    {c : ℝ} (hc : 0 < c) (coercive : ∀ x, c * ‖x‖ ^ 2 ≤ B x x)
    (u w v : E) (eq : B w (w - v) = A u (w - v)) :
    c ^ 2 * ‖w - v‖ ^ 2 ≤ (A u u - B u u) + ‖u - v‖ ^ 2 := by
  let e := w - v
  have tail := dom (u - c • e)
  rw [quadratic_sub B symB, quadratic_sub A symA] at tail
  have pos : 0 ≤ B ((u - v) - c • e) ((u - v) - c • e) :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (coercive _)
  rw [quadratic_sub B symB] at pos
  have cancel : A u e - B u e + B (u - v) e = B e e := by
    change B w e = A u e at eq
    rw [← eq, map_sub B u v]
    change B w e - B u e + (B u e - B v e) = B (w - v) e
    rw [map_sub B w v]
    change _ = B w e - B v e
    ring
  have small := dom (u - v)
  rw [energy] at small
  rw [energy e] at tail
  change c ^ 2 * ‖e‖ ^ 2 ≤ _
  linarith only [tail, pos, small, congrArg (fun z => 2 * c * z) cancel,
    mul_le_mul_of_nonneg_left (coercive e) hc.le]

/-- Joint convergence by truncation and approximation on any path. Only the
missing energy of the fixed target u has to vanish. The test w i - v i may
depend on both radius and mesh. -/
theorem truncation_converges {ι : Type*} {l : Filter ι}
    (A : E →L[ℝ] E →L[ℝ] ℝ) (B : ι → E →L[ℝ] E →L[ℝ] ℝ)
    (symA : ∀ x y, A x y = A y x) (symB : ∀ i x y, B i x y = B i y x)
    (energy : ∀ x, A x x = ‖x‖ ^ 2) (dom : ∀ i x, B i x x ≤ A x x)
    {c : ℝ} (hc : 0 < c) (coercive : ∀ i x, c * ‖x‖ ^ 2 ≤ B i x x)
    (u : E) (w v : ι → E) (eq : ∀ i, B i (w i) (w i - v i) = A u (w i - v i))
    (tail : Tendsto (fun i => B i u u) l (𝓝 (A u u))) (approx : Tendsto v l (𝓝 u)) :
    Tendsto w l (𝓝 u) := by
  have h₁ : Tendsto (fun i => A u u - B i u u) l (𝓝 0) := by
    simpa only [sub_self] using tail.const_sub (A u u)
  have h₂ : Tendsto (fun i => ‖u - v i‖ ^ 2) l (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      (approx.const_sub u).norm.pow 2
  have sqLim : Tendsto (fun i => ‖w i - v i‖ ^ 2) l (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _)
      (fun i => (le_div_iff₀ (sq_pos_of_pos hc)).mpr
        ((mul_comm _ _).trans_le (truncation_bound A (B i) symA (symB i)
          energy (dom i) hc (coercive i) u (w i) (v i) (eq i))))
    simpa only [add_zero, zero_div] using (h₁.add h₂).div_const (c ^ 2)
  have diff : Tendsto (fun i => w i - v i) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using sqLim.sqrt
  simpa only [sub_add_cancel, zero_add] using diff.add approx

end Truncation

section Pivot

variable [InnerProductSpace ℝ E] [InnerProductSpace ℝ H]

/-- Test the weak equation with the solution and cancel its norm. The same
constant applies to a family if the coercive estimate holds uniformly. -/
theorem inverse_bound (S : H →L[ℝ] H) (B : H → H → ℝ) {c : ℝ} (hc : 0 < c)
    (coercive : ∀ f, c * ‖S f‖ ^ 2 ≤ B (S f) (S f))
    (weak : ∀ f, B (S f) (S f) = ⟪f, S f⟫) : ‖S‖ ≤ 1 / c := by
  apply S.opNorm_le_bound (div_nonneg zero_le_one hc.le)
  intro f
  rw [div_mul_eq_mul_div, one_mul]
  apply norm_le_div_of_energy _ hc (norm_nonneg _)
  exact (coercive f).trans ((weak f).trans_le (real_inner_le_norm _ _))

/-- The pivot load sends f to the functional v ↦ ⟪f, J v⟫. -/
def pivotLoad (J : E →L[ℝ] H) : H →L[ℝ] StrongDual ℝ E :=
  ContinuousLinearMap.toSesqForm J

variable [CompleteSpace E] (J : E →L[ℝ] H)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)

/-- Solve in E and observe the solution in H. -/
def pivotSolution : H →L[ℝ] H := J.comp ((solve B hB).comp (pivotLoad J))

theorem pivotSolution_apply (f : H) (v : E) :
    B (solve B hB (pivotLoad J f)) v = ⟪f, J v⟫ :=
  solve_apply B hB (pivotLoad J f) v

/-- A Poincaré inequality in the pivot norm gives the pivot operator norm
bound, even when the energy norm or coercivity constant varies. -/
theorem pivotSolution_norm_le {C : ℝ} (hC : 0 ≤ C)
    (poincare : ∀ v, ‖J v‖ ^ 2 ≤ C * B v v) :
    ‖pivotSolution J B hB‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro f
  let u := solve B hB (pivotLoad J f)
  change ‖J u‖ ≤ C * ‖f‖
  by_cases zero : J u = 0
  · rw [zero, norm_zero]
    exact mul_nonneg hC (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr zero)
  calc
    ‖J u‖ * ‖J u‖ = ‖J u‖ ^ 2 := (sq _).symm
    _ ≤ C * B u u := poincare _
    _ = C * ⟪f, J u⟫ := by rw [pivotSolution_apply J B hB f]
    _ ≤ C * (‖f‖ * ‖J u‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hC
    _ = C * ‖f‖ * ‖J u‖ := (mul_assoc _ _ _).symm

end Pivot

end NonLocalLib.Kernel.Variational
